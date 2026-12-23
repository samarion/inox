/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.OfTyAll
import Inox.Joined.TypedEval

/-!
# Values of type-checked closures are values of their types
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Simplified (OfTy)

/-- A value of `TCV` at the erasure of a type is a value of that type. -/
theorem ofTy_of_tcv {O : Oracle} {P : Program} {T : Ty} {v : Value}
    (h : TCV O P (erase T) v) : OfTy (pCs P) (pSs P) T v :=
  ofTy_of_tr_erase (Ws := (· = O)) (tcv_tr h)

end Inox.Joined
