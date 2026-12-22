/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.TypedEval

namespace Inox.Joined

open Inox.Semantics
open Inox.Simplified (OfTy)

axiom ofTy_of_tcv {O : Oracle} {P : Program} {T : Ty} {v : Value}
    (h : TCV O P (erase T) v) : OfTy (pCs P) (pSs P) T v

axiom admissible_of_tcv {O : Oracle} {P : Program} {T : Ty} {v : Value}
    (h : TCV O P (erase T) v) : admissible O P T v = true

end Inox.Joined
