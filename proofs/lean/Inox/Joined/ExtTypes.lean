/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read
import Inox.Joined.ShTy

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

/-! ## The kinds of tuples and datatypes with function values -/

open Inox.Lowered in
mutual
/-- The kind `k` of values of the erased type `T` whose extensional equality is the equality of the
values that they are lowered to: codes of function values that `Fn` accepts, values of first-order
types whose equality the lowering keeps, tuples of such values, and datatypes at the type arguments
of `D`. -/
def xk (cs : List Constructor) (ss : List ADTSort) (E : Id → Bool) (Fn : Id → Ty → Bool)
    (D : Id → List Ty → Bool) : LK → Ty → Bool
  | .code g, T => Fn g T
  | .tuple ks, .TupleType Ts => xks cs ss E Fn D ks Ts
  | .data s, .ADTType s' tps => s == s' && D s tps ||
      eqLK E (.data s) && foTy ss (foSorts cs ss) (.ADTType s' tps)
  | k, T => eqLK E k && foTy ss (foSorts cs ss) T
/-- `xk` of each kind and of the type at its position. -/
def xks (cs : List Constructor) (ss : List ADTSort) (E : Id → Bool) (Fn : Id → Ty → Bool)
    (D : Id → List Ty → Bool) : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => xk cs ss E Fn D k T && xks cs ss E Fn D ks Ts
  | _, _ => false
end

open Inox.Lowered in
/-- The datatype `s` at the type arguments `tps` has no equality of its own, and the fields of its
constructors are of kinds and types of `xk`. -/
def xSort (P : Program) (E : Id → Bool) (Fn : Id → Ty → Bool) (D : Id → List Ty → Bool)
    (K : Id → Option (Id × List Ty × List LK)) (s : Id) (tps : List Ty) : Bool :=
  (pCs P).all fun | .Constructor c s' _ => s' != s || (sort_equality P c).isNone &&
    (match K c, ctorTys (pCs P) (pSs P) s tps c with
      | some (_, _, ks), some Fs => ks.all LK.plain && xks (pCs P) (pSs P) E Fn D ks (erase_all Fs)
      | _, _ => false)

end Inox.Joined
