/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTR
public import Inox.Joined.KeyCheck
import all Inox.Semantics

@[expose] public section

/-!
# Maps whose normal forms the semantics compares

`FoKeys` (`KeyTy`, `Inox/Joined/KeyTy.lean`) holds of the types whose maps have keys of a type that
the program counts as infinite (`countless`), so that the normal forms decide their equality
(`value_eq_canonD`). The checkers check `foKeys` (`Inox/Joined/KeyCheck.lean`), which implies it.
Here: the parts of a type, for proofs by induction on first-order types.
-/

namespace Inox.Joined

open Inox.Semantics

/-! The check at the parts of a type, for proofs by induction on first-order types. -/
section Parts
variable {P : Program}

/-- The fields of a constructor of a datatype of `FoKeys` are of `FoKeys` types. -/
theorem FoKeys.ctorTys {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (h : FoKeys P (.ADTType s tps)) : ∀ F ∈ erase_all Fs, FoKeys P F :=
  KeyTy.ctorTys hF h

theorem FoKeys.tuple {Ts : List Ty} (h : FoKeys P (.TupleType Ts)) : ∀ T ∈ Ts, FoKeys P T :=
  KeyTy.tuple h

theorem FoKeys.tuple_cons {T : Ty} {Ts : List Ty} (h : FoKeys P (.TupleType (T :: Ts))) :
    FoKeys P T ∧ FoKeys P (.TupleType Ts) := KeyTy.tuple_cons h

theorem FoKeys.set {T : Ty} (h : FoKeys P (.SetType T)) : FoKeys P T := KeyTy.set h

theorem FoKeys.refine {x : Id} {T : Ty} {p : Expr} (h : FoKeys P (.RefinementType x T p)) :
    FoKeys P T := KeyTy.refine h

theorem FoKeys.countless {K V : Ty} (h : FoKeys P (.MapType K V)) : countless K = true :=
  KeyTy.countless h

theorem FoKeys.mapK {K V : Ty} (h : FoKeys P (.MapType K V)) : FoKeys P K := KeyTy.mapK h

theorem FoKeys.mapV {K V : Ty} (h : FoKeys P (.MapType K V)) : FoKeys P V := KeyTy.mapV h

/-- The types that the checkers check with `foKeys` are `FoKeys`. -/
theorem FoKeys.of_foKeys {T : Ty} (h : foKeys (pCs P) (pSs P) T = true) : FoKeys P T :=
  keyTy_of_foKeys h

end Parts

end Inox.Joined
