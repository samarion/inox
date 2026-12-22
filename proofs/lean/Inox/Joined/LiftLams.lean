/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Names
import Inox.Joined.LamSteps

/-!
# The lambdas that the steps of a certificate define as calls

A lambda that the body of a function or of another lambda creates is the call of a function of what
it captures (`Inox.liftLambdas`), at the arguments of an instance of the body: a step defines the
constant of the query that names the lambda as that call (`Inox.liftDefined`). `liftLams` are these
lambdas, with the equations of their applications.

A lambda whose body returns a lambda, or passes one, has the call of the function of the inner one
in its equation: `nestedLams` matches these functions with the lambdas of the bodies of the lambdas
of the input. They are only candidates, which the check of the link checks.
-/

namespace Inox.Joined

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Lowered Inox.Semantics

/-- The variables of the input that the lambda that `c` names captures, with those of the query. -/
def lamCaps (L : Link) (c : Id) : List (Id × Id) := (L.la.lookup c).getD []

/-- A variable that a lambda of the body of a function captures: `src` is the variable of the
input, `id` that of the lowered body, `ty` its type in the query and `tm` its value in the
instance. -/
structure LiftCap where
  src : Id
  id : Id
  ty : Ty
  tm : SmtTerm

/-- A lambda that an instance of the body of a function creates: the call of the function `sig` at
the terms of `caps`, whose applications `eq` states of the variables of `caps`. The steps of the
certificate define the constants of these terms by `defs`. -/
structure LiftLam where
  sig : Sig
  caps : List LiftCap
  eq : Equation
  defs : List (SmtTerm × SmtTerm) := []

/-- The captured variables, those of the input with those of the lowered body. -/
def LiftLam.vars (l : LiftLam) : List (Id × Id) := l.caps.map fun p => (p.src, p.id)

/-- The constant of the `i`-th variable that a lambda of the body of a function captures, of the
sort `T`: the declared constants of a certificate have smaller numbers. -/
def capConst (i : Nat) (T : Term) : Term := .UConst (1000000000 + i) T

/-- The definitions of `ds` that the term `u` and its arguments use, to the depth `n`. -/
def defsIn (ds : List (SmtTerm × SmtTerm)) : Nat → SmtTerm → List (SmtTerm × SmtTerm)
  | 0, _ => []
  | n + 1, u => match ds.find? fun d => decide (d.1 = u) with
    | some d => d :: defsIn ds n d.2
    | none => (smtArgs u).flatMap (defsIn ds n)

/-- The constants of what the lambda `c` captures and the equation of its applications that reads
them, from the function that lifts it (`TermSteps.lifts`). -/
def liftedEq (r : TermSteps) (c : Term) : Option (List Term × Equation) := do
  let d ← r.lifts.find? fun d => match d.term with
    | .Apply (.Apply (.UOp .eq) _) v => v == c
    | _ => false
  let e ← r.lifts.find? fun e => e.args.head? == some c
  some (d.args, e)

/-- The lambdas of the certificate that a step defines as the call of a function of the signatures
`S`, with the constants `capConst` in the place of what they capture: in the body of the lambda that
the function lifts, and otherwise in the place of the terms of the captures in the equation of the
lambda, which may have them also where the body doesn't read the captures. -/
def liftLams (r : TermSteps) (S : List Sig) (L : Link) : List LiftLam :=
  let ds := r.fresh.filterMap fun
    | .define k rhs => some (__eo_to_smt k, __eo_to_smt rhs)
    | _ => none
  r.lambdas.flatMap fun e => Option.getD (dflt := []) do
    let c ← e.args.head?
    let rhs ← r.fresh.findSome? fun
      | .define k rhs => if k == c then some rhs else none
      | _ => none
    let us ← callArgs rhs
    let f ← headOf (__eo_to_smt rhs)
    let s ← S.find? fun s => nm s.name == f
    let ks := us.zipIdx.map fun (u, i) => capConst i (__eo_typeof u)
    let ids ← ks.mapM fun k => (asConst (__eo_to_smt k)).map (idOf ·.1)
    let lift (e : Equation) (ts : List Term) : LiftLam := {
      sig := s
      caps := ((lamCaps L s.name).zip (ids.zip (s.params.zip us))).map
        fun (p, x, q, u) => ⟨p.1, x, q.2, __eo_to_smt u⟩
      eq := { e with
        term := replaceAll (ts.zip ks) e.term
        source := e.source.map (replaceAll (ts.zip ks))
        locals := ids }
      defs := (us.flatMap fun u => defsIn ds 1000 (__eo_to_smt u)).dedup }
    let l := lift e us
    some (match liftedEq r c with
      | some (xs, b) =>
        let l' := lift b xs
        if l'.eq.term == l.eq.term then [l] else [l', l]
      | none => [l])

/-- A function that lifts a lambda of the input, with the lets around the lambda, its parameters and
its body, and the variables that it captures, with their types. -/
abbrev Lifted := Id × List (Id × Expr) × List Param × Expr × List (Id × Ty)

/-- The functions of `ls`, followed by those that lift the lambdas of the bodies of their lambdas,
`n` deep: the calls of the equations of the lambdas that the certificate defines (`liftLams`), whose
bodies are those of the input or what the steps of the simplification make of these (`simpBodies`). -/
def nestedLams (R : InputRead) (r : TermSteps) (S : List Sig) (L : Link) : Nat → List Lifted → List Lifted
  | 0, ls => ls
  | n + 1, ls =>
    let more := (liftLams r S { L with la := ls.map fun (c, _, _, _, xs) =>
        (c, xs.map fun (x, _) => (x, x)) }).foldl (init := []) fun acc l =>
      match ls.lookup l.sig.name with
      | some (ds, ps, b, xs) =>
        let vars := (l.caps.filterMap fun p => (xs.lookup p.src).map fun T => (p.id, p.src, T)) ++
          ((sigOf l.eq).params.tail.map Prod.fst).zip
            ((param_ids ps).zip (erase_all (param_types ps)))
        let b0 := letsE ds b
        (b0 :: simpBodies R (lamBodyStep R false) (ds.map Prod.fst) ps b0).flatMap (fun b0 =>
            (pairs 1000 b0 (Inox.Bridge.bodyOf l.eq)).lfs) |>.foldl (init := acc)
          fun acc (c, ds', ps', b', ys) =>
            if (ls ++ acc).any (·.1 == c) then acc
            else match ys.mapM fun y => vars.lookup y with
              | some xs' => acc ++ [(c, ds', ps', b', xs')]
              | none => acc
      | none => acc
    if more.isEmpty then ls else nestedLams R r S L n (ls ++ more)

end Inox.Joined
