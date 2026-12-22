/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ExtTypes

/-!
# The kinds and types of values with function values that the query tells apart by their classes

The query compares arguments of function values by the values that they are lowered to, with the
codes of the classes of the function values inside. `ck` says at which kinds and types two values
that are lowered to equal ones are of one class (`Inox/Joined/KindClasses.lean`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

mutual
/-- The kind `k` of values of the erased type `T` whose class the query knows from the values that
they are lowered to: function values at kinds that `Fn` accepts, values of first-order types and
kinds, of datatypes of `G`, tuples and sets of such values, maps of primitive keys to such values,
and datatypes at the type arguments of `D`. -/
def ck (cs : List Constructor) (ss : List ADTSort) (G : Id → Bool) (Fn : LK → Ty → Bool)
    (D : Id → List Ty → Bool) : LK → Ty → Bool
  | .tuple ks, .TupleType Ts => cks cs ss G Fn D ks Ts
  | .data s, .ADTType s' tps => s == s' && D s tps ||
      G s && foTy ss (foSorts cs ss) (.ADTType s' tps)
  | .mset A k, .SetType T => ck cs ss G Fn D k T ||
      foK G (.mset A k) && foTy ss (foSorts cs ss) (.SetType T)
  | .mmap A B k w, .MapType K V => foK G k && keyTy K && ck cs ss G Fn D w V ||
      foK G (.mmap A B k w) && foTy ss (foSorts cs ss) (.MapType K V)
  | k, .FunctionType Ts U => Fn k (.FunctionType Ts U)
  | k, T => foK G k && foTy ss (foSorts cs ss) T
/-- `ck` of each kind and of the type at its position. -/
def cks (cs : List Constructor) (ss : List ADTSort) (G : Id → Bool) (Fn : LK → Ty → Bool)
    (D : Id → List Ty → Bool) : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => ck cs ss G Fn D k T && cks cs ss G Fn D ks Ts
  | _, _ => false
end

/-- The datatype `s` at the type arguments `tps` has no equality of its own, and the fields of its
constructors that `K` gives kinds are of kinds and types of `ck`. -/
def ckSort (P : Program) (G : Id → Bool) (Fn : LK → Ty → Bool) (D : Id → List Ty → Bool)
    (K : Id → Option (Id × List Ty × List LK)) (s : Id) (tps : List Ty) : Bool :=
  !sortEq (pSs P) s && (pCs P).all fun | .Constructor c s' _ => s' != s ||
    (match K c, ctorTys (pCs P) (pSs P) s tps c with
      | some (_, _, ks), some Fs => cks (pCs P) (pSs P) G Fn D ks (erase_all Fs)
      | _, _ => false)

end Inox.Joined
