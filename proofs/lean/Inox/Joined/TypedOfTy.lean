/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.OfTyAll
import Inox.Joined.TypedEval

/-!
# Values of type-checked closures are values of their types
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Simplified (OfTy)

/-- A value of `TCVA` at the erasure of a type is a value of that type. -/
theorem ofTy_of_tcv {A : Ask} {P : Program} {T : Ty} {v : Value}
    (h : TCVA A P (erase T) v) : OfTy (pCs P) (pSs P) T v :=
  ofTy_of_tr_erase (Ws := fun _ => False) (tcv_tr h)

end Inox.Joined
