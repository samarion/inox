/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Names
import Inox.Joined.PropLink
import Inox.Joined.ExtTypes

/-!
# The kinds of function values whose extensional equalities the link lowers

`plowP` (`Inox/Joined/PropLink.lean`) lowers an extensional equality of two function values to
the equality of the expressions of the query that they are lowered to, where both are of kinds of
function values that the link compares by their integers. `fkL` says which: a variable of the
input of a type of function values of `extTy`, at which extensional equality is the equality of
the codes, lowered to the variable of the query that the link matches with it, at the kind of a
dispatcher of parameters of these types (`kindTys`). The query compares the closures of such a kind by their
integers (an equality of function values, `arrowTyB`), and the codes of the kind `.code` as
integers.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge

set_option linter.unusedSectionVars false

/-- The type of the function values of the kind `k`: that of its dispatcher. -/
def kindTy (R : InputRead) (L : Link) : LK → Ty
  | .fn h _ | .code h => (L.appTy R h).getD .UnitType
  | _ => .UnitType

/-- The types of the parameters of the function values of the kind `k`: those of the parameters
of the type of its dispatcher. -/
def kindTys (R : InputRead) (L : Link) : LK → List Ty
  | .fn h _ | .code h => match L.appTy R h with
    | some (.FunctionType Ts _) => Ts
    | _ => []
  | _ => []

end Inox.Joined
