/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read

/-!
# The types of function values whose extensional equalities the link lowers

Extensional equality compares the results of two function values at every argument that the
semantics gives the types of their parameters. The link lowers it to the equality of the codes of
their classes, which only compare results at arguments that the typed relation relates to
themselves. At the types of `extTy` these are the same arguments, and the results are extensionally
equal exactly when they are of one class (`Inox/Joined/ExtFo.lean`): types of functions, curried
ones included, whose parameters and final results are of the first-order types of `shTy`. These are
the primitive types, type parameters, tuples, sets of elements and maps of keys that the semantics
compares as values, and datatypes without invariants, custom equalities nor refined fields, whose
fields are of such types.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The primitive types, whose formats exist. -/
def shPrim : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType => true
  | .BVType _ w => decide (0 < w)
  | .FPType e s => fp_format e s
  | _ => false

/-- The types whose values the semantics compares as values in sets and as keys of maps. -/
def keyTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType => true
  | .BVType _ w => decide (0 < w)
  | _ => false

/-- The sort `s` takes `n` type parameters. -/
def sortAr (ss : List ADTSort) (s : Id) (n : Nat) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => tparams.length == n
  | _ => false

mutual
/-- Types of values that the semantics types by their shapes, given the sorts `S` whose fields are
of such types and the type parameters `bd`: primitive types, tuples, sets of values of `keyTy`,
maps of such keys, and datatypes of the sorts of `S`. -/
def shTy (ss : List ADTSort) (S : List Id) (bd : Id → Bool) : Ty → Bool
  | .TypeParameter x => bd x
  | .TupleType Ts => shTys ss S bd Ts
  | .SetType T => keyTy T
  | .MapType K V => keyTy K && shTy ss S bd V
  | .ADTType s Ts => S.contains s && sortAr ss s Ts.length && shTys ss S bd Ts
  | T => shPrim T
/-- `shTy` of each type. -/
def shTys (ss : List ADTSort) (S : List Id) (bd : Id → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => shTy ss S bd T && shTys ss S bd Ts
end

/-- The sort `s` has no invariant and no custom equality, and the fields of its constructors are
of `shTy`, given the sorts `S`. -/
def sortFieldsSh (cs : List Constructor) (ss : List ADTSort) (S : List Id) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams none none) => cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all (shTy ss S (tparams.contains ·))
  | _ => false

/-- Removes, `k` times, the sorts of `S` whose fields are not of `shTy` given `S`. -/
def shSortsIter (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, S => S
  | k + 1, S => shSortsIter cs ss k (S.filter (sortFieldsSh cs ss S))

/-- First-order sorts whose fields are of `shTy` given these sorts: the greatest such set, computed
from all first-order sorts, and checked. -/
def shSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let S := shSortsIter cs ss (ss.length + 1) (foSorts cs ss)
  if S.all (fun s => sortFieldsSh cs ss S s && (foSorts cs ss).contains s) then S else []

/-- Types of functions whose parameters are of `shTy`, curried ones included, and whose final
results are too, and the types of `shTy`, given the constructors `cs` and the sorts `ss`. -/
def extTyOf (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => shTys ss (shSorts cs ss) (fun _ => true) Ts && extTyOf cs ss U
  | T => shTy ss (shSorts cs ss) (fun _ => true) T

/-- `extTyOf` of the constructors and the sorts of a program. -/
def extTy (P : Program) : Ty → Bool := extTyOf (pCs P) (pSs P)

/-- Where the input has extensional equalities of function values, those of the type `T` are
compared by their codes: the type is of `extTy`. -/
def InputRead.extOk (R : InputRead) (T : Ty) : Bool := !R.extEq || extTy R.program (erase T)

theorem InputRead.extOk_spec {R : InputRead} {T : Ty} (h : R.extOk T = true) (hx : R.extEq = true) :
    extTy R.program (erase T) = true := by
  simpa [InputRead.extOk, hx] using h

end Inox.Joined
