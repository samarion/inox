/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Structural
public import Inox.Joined.InvCond
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Functions that recurse on parts of an argument, under the invariants of sorts

The class function of a quotient whose representations have invariants has a class only at the
representations whose parts satisfy them (`ClassOk.totalI`), and its classes satisfy them (`ClassOk.resI`).
`structAtI` checks, as `structAt` does, that a function has a value at all arguments whose parts satisfy the
invariants, and that its value then satisfies them too: its calls of such functions are at terms that satisfy
them (`goodT`), as is the term of its body. The invariants are those of the constructors of `is`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms
open Inox.Rules (FnDef DefOk guardOf guardOf_sound defCondsOf called_of_defCondsOf at_params RespOk)
open Inox.Certify (InvSig InvDeep PartIn ICond)

/-! ## Types whose values have no part of a constructor with an invariant -/

/-- The types of the fields of the constructors of a datatype, and of the components of a tuple. -/
def fieldTys (D : List Data) : Ty → List Ty
  | .ADTType n [] => D.flatMap fun d => if d.name = n then d.ctors.flatMap fun k => k.2.map Prod.snd else []
  | .TupleType Us => Us
  | _ => []

/-- The types `Ts` and those of their fields, `n` times over. -/
def invPartTys (D : List Data) : Nat → List Ty → List Ty
  | 0, Ts => Ts
  | n + 1, Ts => invPartTys D n (Ts ++ ((Ts.flatMap (fieldTys D)).filter fun U => !Ts.any (tyBeq U)))

/-- The types of the fields of the types `Ts` are among them. -/
def partsClosedB (D : List Data) (Ts : List Ty) : Bool :=
  Ts.all fun T => (fieldTys D T).all fun U => Ts.any (tyBeq U)

/-- No part of a value of the type `T` is a construction of one of the constructors of `is`. -/
def invFreeB (D : List Data) (is : List InvSig) (T : Ty) : Bool :=
  let Ts := invPartTys D (2 * D.length + 2) [T]
  Ts.any (tyBeq T) && partsClosedB D Ts && is.all fun i => match findCtor D i.ctor with
    | some (d, _, _) => !Ts.any (tyBeq (.ADTType d.name []))
    | none => true

/-- The conditions `is` select fields of integers and Booleans (`SigTys`). -/
def sigTysB (D : List Data) (is : List InvSig) : Bool :=
  is.all fun i => match findCtor D i.ctor with
    | some (_, _, fs) => decide (i.fields.length = fs.length) && i.cond.sels.all fun f =>
      match fieldPos i.fields f with
      | some p => match fs[p]? with
        | some (_, T) => tyBeq T .IntegerType || tyBeq T .BooleanType
        | none => false
      | none => true
    | none => true

/-! ## Terms whose values satisfy the invariants -/

/-- The value of a literal. -/
def smtLitV : SmtTerm → Option Value
  | .Numeral n => some (.IntV n)
  | .Boolean b => some (.BoolV b)
  | _ => none

/-- The condition holds of the fields `us`. -/
def condB (c : ICond) (src : Id) (fs : List Id) (us : List Value) : Bool :=
  match c.eval src fs us with
  | .Ok (.BoolV true) => true
  | _ => false

/-- The invariant of the constructor `c`, if it has one among `is`, holds of the fields `zs`, as it reads
only literals among them. -/
def condLitB (is : List InvSig) (c : Id) (zs : List SmtTerm) : Bool :=
  is.all fun i => !decide (i.ctor = c) || (decide (i.fields.length = zs.length) &&
    i.cond.sels.all (fun f => match fieldPos i.fields f with
      | some p => ((zs[p]?).bind smtLitV).isSome
      | none => false) &&
    condB i.cond i.src i.fields (zs.map fun z => (smtLitV z).getD (.IntV 0)))

/-- What `goodT` reads: the datatypes, the invariants, the terms that satisfy them as they are, and the conditions of
the values of terms (`ValsOk`). -/
structure GoodSig where
  data : List Data
  invs : List InvSig
  base : Ty → SmtTerm → Option (List SmtTerm)
  vals : Ty → SmtTerm → Option (List SmtTerm)

/-- The conditions of the construction `z` of a datatype. -/
def goodMk (c : GoodSig) (rec : Ty → SmtTerm → Option (List SmtTerm)) (A : Ty) (z : SmtTerm) :
    Option (List SmtTerm) :=
  match smtHead z, A with
  | .DtCons s dd i, .ADTType n [] =>
    match c.data.find? fun d => decide (d.name = n ∧ nm d.name = s ∧ d.decl = dd) with
    | none => none
    | some d => match d.ctors[i]? with
      | none => none
      | some (cn, fs) =>
        if condLitB c.invs cn (smtArgs z) then valArgs rec (fs.map Prod.snd) (smtArgs z) else none
  | _, _ => none

/-- The conditions of the choice `z`, or of the selection `z` of a field of a datatype value. -/
def goodOp (c : GoodSig) (rec : Ty → SmtTerm → Option (List SmtTerm)) (A : Ty) (z : SmtTerm) :
    Option (List SmtTerm) :=
  match z with
  | .ite g a b =>
    if __smtx_typeof g = .Bool then (rec A a).bind fun L => (rec A b).map fun L' =>
      L.map (.and g ·) ++ L'.map (.and (.not g) ·)
    else none
  | .Apply (.DtSel s dd i j) a =>
    match c.data.find? fun d => decide (nm d.name = s ∧ d.decl = dd) with
    | none => none
    | some d => if d.tuple then none else match d.ctors[i]? with
      | none => none
      | some (_, fs) => match fs[j]? with
        | none => none
        | some (_, T) => if tyBeq T A then (rec (.ADTType d.name []) a).map
            ((if d.ctors.length = 1 then [] else [.not (.Apply (.DtTester s dd i) a)]) ++ ·)
          else none
  | _ => none

/-- The conditions under which the value of the term may not be one of a value of the type whose parts
satisfy the invariants, for a term of depth `n`. -/
def goodT (c : GoodSig) : Nat → Ty → SmtTerm → Option (List SmtTerm)
  | 0, _, _ => none
  | n + 1, A, z =>
    (if invFreeB c.data c.invs A then c.vals A z else none).or
      ((c.base A z).or ((goodMk c (goodT c n) A z).or (goodOp c (goodT c n) A z)))

/-- The terms of the function `s` that satisfy the invariants as they are: its parameters, and, where their guards hold,
its calls among `J` of the functions `TI` and of itself. -/
def goodBase (D : List Data) (S : List Sig) (TI : List Id) (s : Sig) (J : List (SmtTerm × SmtTerm)) :
    Ty → SmtTerm → Option (List SmtTerm) := fun A z =>
  if ((paramConsts D s).zip (s.params.map Prod.snd)).any fun p => decide (p.1 = z) && tyBeq p.2 A then some []
  else match J.find? (fun q => decide (q.2 = z)), sigCall D S z with
    | some q, some s' =>
      if (TI.contains s'.name || s'.name == s.name) && tyBeq s'.ret A then some [.not q.1] else none
    | _, _ => none

/-- The conditions of `goodT` for the body of the function `s`, with its calls `J`. -/
def goodSigOf (D : List Data) (S : List Sig) (is : List InvSig) (TI : List Id) (s : Sig)
    (J : List (SmtTerm × SmtTerm)) : GoodSig :=
  ⟨D, is, goodBase D S TI s J, (queryVals D S (fun _ => none) s.params J).vals⟩

/-- `recCalls`, where the calls of the functions `TI` and the recursive calls are also at arguments that satisfy the invariants. -/
def recCallsI (D : List Data) (S : List Sig) (is : List InvSig) (T TI : List Id) (s : Sig) (k : Nat) (i : Bool)
    (J : List (SmtTerm × SmtTerm)) (C : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  let V := queryVals D S (fun _ => none) s.params J
  let gs := goodSigOf D S is TI s J
  C.filterMap fun c => (sigCall D S c).bind fun s' =>
    if T.contains s'.name then
      (valArgs V.vals (s'.params.map Prod.snd) (smtArgs c)).map fun A => (guardOf A, c)
    else if TI.contains s'.name then
      (valArgs (goodT gs 16) (s'.params.map Prod.snd) (smtArgs c)).map fun A => (guardOf A, c)
    else if s'.name == s.name then
      (valArgs (goodT gs 16) (s'.params.map Prod.snd) (smtArgs c)).bind fun A =>
        ((paramConsts D s)[k]?).bind fun x => ((smtArgs c)[k]?).bind fun a =>
          (smallC i V x a).map fun B => (guardOf (A ++ B), c)
    else none

/-- `recCallsI` with the calls that it finds before, `n` times over. -/
def recIterI (D : List Data) (S : List Sig) (is : List InvSig) (T TI : List Id) (s : Sig) (k : Nat) (i : Bool)
    (C : List SmtTerm) : Nat → List (SmtTerm × SmtTerm)
  | 0 => []
  | n + 1 =>
    let J := recIterI D S is T TI s k i C n
    J ++ (recCallsI D S is T TI s k i J C).filter fun q => !J.contains q

/-- The term that the body of `e` is, at the parameters, as `callFacts` equates the call with it. -/
def bodyTermAt (D : List Data) (S : List Sig) (es : List FnDef) (c : SmtTerm) : Option SmtTerm :=
  match callFacts D S es true (.Boolean true, c) with
  | .imp _ (.eq _ b) :: _ => some b
  | _ => none

/-- The function `e`, one of those of `es`, has a value at all arguments whose parts satisfy the invariants `is`, by
recursion on that of index `k`, an integer for `i`, where the functions `T` have values at all arguments and the
functions `TI` at those that satisfy the invariants; and its values then satisfy them too. -/
def structAtI (D : List Data) (S : List Sig) (es : List FnDef) (Rs : List Id) (is : List InvSig) (T TI : List Id)
    (e : FnDef) (k : Nat) (i : Bool) : Bool :=
  let s := e.sig
  let xs := paramConsts D s
  let J := recIterI D S is T TI s k i (structTerms D S Rs e) 3
  let G := defCondsOf D S J Rs e xs
  !e.answered && !s.app && !s.prop && paramsB (ptys D s.params) xs && !G.contains (.Boolean true) &&
  match bodyTermAt D S es (spine (.UConst (nm s.name) (s.toDef D).ty) xs) with
  | none => false
  | some b => match goodT (goodSigOf D S is TI s J) 16 s.ret b with
    | none => false
    | some L =>
      let F := J.flatMap (callFacts D S es true) ++ exhaustClauses D G
      let ts := (Inox.Rules.groundsSmt (G ++ L ++ F)).uniqT
      let B := if i then ((xs[k]?).map fun x => boundClauses x ts).getD [] else []
      (G ++ L).all (neverB ((F ++ B) ++ memClauses F ts))

/-- The functions among those of `es` that `structAt` accepts, after `T`, and those that `structAtI` accepts,
after `TI`, `n` times over; those of `structAtI` whose parameters are of types free of the invariants are also
among the former. -/
def structFnsI (D : List Data) (S : List Sig) (es : List FnDef) (Rs : List Id) (is : List InvSig) :
    Nat → List Id → List Id → List Id × List Id
  | 0, T, TI => (T, TI)
  | n + 1, T, TI =>
    let N := es.filter fun e => !T.contains e.sig.name &&
      (List.range (e.sig.params.length + 1)).any fun k => structAt D S es Rs T e k false ||
        (match (e.sig.params[k]?).map Prod.snd with
          | some .IntegerType => structAt D S es Rs T e k true
          | _ => false)
    let NI := es.filter fun e => !TI.contains e.sig.name &&
      (List.range (e.sig.params.length + 1)).any fun k => structAtI D S es Rs is T TI e k false ||
        (match (e.sig.params[k]?).map Prod.snd with
          | some .IntegerType => structAtI D S es Rs is T TI e k true
          | _ => false)
    let NF := NI.filter fun e => !T.contains e.sig.name && !N.any (fun e' => e'.sig.name == e.sig.name) &&
      e.sig.params.all fun p => invFreeB D is p.2
    if N.isEmpty && NI.isEmpty then (T, TI)
    else structFnsI D S es Rs is n (T ++ N.map (·.sig.name) ++ NF.map (·.sig.name)) (TI ++ NI.map (·.sig.name))

end Inox.Joined
