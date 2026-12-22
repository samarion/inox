/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Input
import Inox.BagNames
import Inox.BagInput.Typed
import Inox.EncTypes
import Inox.ArgTyping

/-!
# The input with bags and its encoding: the check

The input of a certificate may have bags, which the encoder of bags replaces by values of its
datatype before the solver sees them. `Inox.Joined.readInput` reads the input `R0` with its bags
and, of `Inox.Joined.encodedInput`, the encoded input `Re`, which is the one that the link lowers
to the query of Logos. `check` decides that a solution of `R0` gives one of `Re`
(`Inox.BagInput.solution_encoded`, in `Sound.lean`), so that where `Re` has no solution, neither
has `R0`:

* `Re` defines the encoder's datatypes and its functions as the encoder does (`bagsCheck`), with
  the names that its function `treeGet` gives, among the definitions that the witness of the
  certificate gives for the encoder of bags (`encoderSymbols`, `linkOf`);
* the constraints of `R0` and of `Re` are those that `covers_encoded` covers, with these names,
  and nothing else is in its signature: the input has no functions or datatypes of its own;
* the types of the elements of bags are types of elements (`elemsOk`), such as sets, tuples and
  bags;
* the variables of `R0` and `Re` are the same, of types that quantifiers of the encoding theorem
  may range over (`paramKindCheck`), which are of `closedOk` in `Re` (`varsOk`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined Inox.Lowered

deriving instance DecidableEq for Inox.Bags.Names

/-- The names of the encoder of bags in a program, with those of its invariant `inv` and of its
parameter `bi`, and those of its equality `eq` and of its parameters `b1` and `b2`. -/
structure BagLink where
  N : Inox.Bags.Names
  inv : Id
  bi : Id
  eq : Id
  b1 : Id
  b2 : Id

/-- The identifiers of the definitions that the encoder `name` adds, of the symbols that the
witness of the certificate gives for them in its block `encoders`, as the symbols of the sources
name them. -/
def encoderSymbols (certificate : Logos.Sexp) (name : String) : List Id :=
  let t := Table.of (sectionOf certificate "source-symbols")
  (sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "encoders" :: rows) => rows.flatMap fun
      | .expr (.atom n :: syms) =>
        if n == name then syms.filterMap fun | .atom a => some (t.id a) | _ => none else []
      | _ => []
    | _ => []

/-- The names of the encoder of bags in the encoded input: those that `namesOfGet` reads of the
first of the definitions `syms` of the encoder that is its function `get`, and those of the
invariant and the equality of its datatype. -/
def linkOf (syms : List Id) (Re : InputRead) : Option BagLink :=
  match syms.findSome? (namesOfGet Re.funs Re.ctors) with
  | some N => match lookup_sort Re.sorts N.bag, lookup_sort Re.sorts N.wbag with
    | .Ok (.Sort _ _ (some inv) _), .Ok (.Sort _ _ _ (some eq)) =>
      match lookup_fun Re.funs inv, lookup_fun Re.funs eq with
      | .Ok (.FunDef _ _ [bi] _ _ _), .Ok (.FunDef _ _ [b1, b2] _ _ _) => some ⟨N, inv, bi, eq, b1, b2⟩
      | _, _ => none
    | _, _ => none
  | none => none

/-- The types of the elements of bags of the coverage, by their number. -/
def elemTy (C : Coverage) (i : Nat) : Ty := (C.elems.lookup i).getD .IntegerType

/-- The kind of the values of the elements `i`: that of the signature, or that of the integers, which
the values of type parameters are, where the signature knows them only as these elements. -/
def elemKindAt (S : CSig) (i : Nat) : Kind :=
  match S.sig.elemKind i with
  | .elem _ => .int
  | k => k

/-- Whether `T` is a type of elements that quantifiers may range over, whose values are of the kind `k`
(`Inox.Encoded.ElemOf`): a type parameter, whose values are integers, a type without bags, or a type of
bags, sets, maps or tuples of these. The elements `i` of bags are of the type `T0 i`. -/
def elemOfCheck (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty) : Nat → Ty → Kind → Bool
  | 0, _, _ => false
  | n + 1, T, k =>
    (pureCheck S [] T && tyEq (encTy N T) T &&
      Inox.Local.plainTy (fun _ => false) (fun _ => true) T && kindEq k (pureKind S.paramKind T)) ||
    match k with
    | .elem i => tyEq (T0 i) T && inhKind (elemKindAt S i) && elemOfCheck N S T0 n T (elemKindAt S i)
    | .int => match T with
      | .TypeParameter _ => true
      | _ => false
    | .bag i => match T with
      | .BagType A => tyEq (T0 i) A && elemOfCheck N S T0 n A (elemKindAt S i)
      | _ => false
    | .set k => match T with
      | .SetType A => foCheck S k && elemOfCheck N S T0 n A k
      | _ => false
    | .map k k' => match T with
      | .MapType A B => foCheck S k && elemOfCheck N S T0 n A k && elemOfCheck N S T0 n B k'
      | _ => false
    | .tuple [] => match T with
      | .TupleType [] => true
      | _ => false
    | .tuple (k :: ks) => match T with
      | .TupleType (t :: ts) =>
        elemOfCheck N S T0 n t k && elemOfCheck N S T0 n (.TupleType ts) (.tuple ks)
      | _ => false
    | _ => false

/-- What the encoding theorem assumes of the elements `i` of bags (`Inox.Encoded.base_exists`):
their type has no refinements and doesn't mention the datatype of the encoder, their values have no
functions, nor bags where the signature says so, and they are of the kind of their type where
quantifiers range over them. -/
def elemOk (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty) (i : Nat) : Bool :=
  let k := elemKindAt S i
  (match S.sig.elemKind i with | .elem j => j == i | _ => true) &&
    tyEq (erase (T0 i)) (T0 i) && noBag N (T0 i) && foKind (fun _ => true) k &&
    (!S.sig.flatElem i || nbKind S.sig.flatElem (fun _ => true) k) &&
    (!S.sig.quant i || (elemOfCheck N S T0 1000 (T0 i) k &&
      ((match S.sig.elemKind i with | .elem _ => false | _ => true) || inhKind k)))

/-- Each element of the bags of the coverage is of one type, of `elemOk`. -/
def elemsOk (C : Coverage) : Bool :=
  C.elems.all (fun (i, T) => decide (i < C.sig.elems.length) && tyEq (elemTy C i) T) &&
    (List.range C.sig.elems.length).all fun i => elemOk C.names C.sig (elemTy C) i

/-- A variable of the type `T` in the input with bags and `U` in the encoded input is of the
kind `k`, and the types of its values in the encoded input are those of `OfTy`. -/
def varOk (C : Coverage) (ss : List ADTSort) (T U : Ty) (k : Kind) : Bool :=
  closedOk ss true U && match paramKindCheck C.names C.sig C.elems T U with
    | some k' => kindEq k' k
    | none => false

/-- The variables of the two inputs and of the coverage are the same, one by one (`varOk`). -/
def varsOk (C : Coverage) (ss : List ADTSort) :
    List (Id × Ty) → List (Id × Ty) → List (Id × Kind) → Bool
  | [], [], [] => true
  | (x, T) :: r0, (y, U) :: re, (z, k) :: rc =>
    x == y && x == z && varOk C ss T U k && varsOk C ss r0 re rc
  | _, _, _ => false

/-- The constraints of the two inputs are those of the coverage, one by one. -/
def queriesOk : List Expr → List Expr → List (Expr × Expr) → Bool
  | [], [], [] => true
  | q :: r0, q' :: re, p :: rc =>
    Inox.Lowered.exprEq 1000 p.1 q && Inox.Lowered.exprEq 1000 p.2 q' && queriesOk r0 re rc
  | _, _, _ => false

/-- The signature of the coverage is empty but for the elements of bags. -/
def sigEmpty (S : CSig) : Bool :=
  S.ctors.isEmpty && S.funs.isEmpty && S.unint.isEmpty && S.sorts.isEmpty && S.funsAt.isEmpty &&
    S.pctors.isEmpty && S.merge.isNone && S.calls.isEmpty

/-- A solution of the input `R0` of the certificate, with its bags, gives one of the encoded
input `Re` (`Inox.BagInput.solution_encoded`). -/
def check (certificate : Logos.Sexp) (R0 Re : InputRead) : Bool :=
  match linkOf (encoderSymbols certificate "bags") Re with
  | some L =>
    let C := coversRead (Inox.Input.readInput certificate (some L.N))
    decide (C.names = L.N) && bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 Re.program &&
      sigEmpty C.sig && elemsOk C && ctorsTyOk Re.ctors Re.sorts &&
      (C.sig.extEq || !R0.extEq) && R0.funTys.isEmpty && Re.funTys.isEmpty &&
      Re.unintTys.isEmpty && varsOk C Re.sorts R0.vars Re.vars C.vars &&
      queriesOk R0.query Re.query C.covered
  | none => false

end Inox.BagInput
