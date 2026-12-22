/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Semantics

/-!
# The default function values of types of functions

The function value of a type of functions that the integers stand for that are the code of none of
its function values (`Inox.Joined.CodeOf`): one whose body is a closed literal of the type of the
result.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- A closed expression of a type, where the type has one without datatypes. -/
def dfltE : Ty → Option Expr
  | .IntegerType => some (.IntegerLiteral 0)
  | .BooleanType => some (.BooleanLiteral false)
  | .UnitType => some .UnitLiteral
  | .RealType => some (.FractionLiteral 0 1)
  | .StringType => some (.StringLiteral [])
  | .SetType T => some (.FiniteSet [] T)
  | .BagType T => some (.FiniteBag [] T)
  | .TupleType Ts => (dfltEs Ts).map .Tuple
  | .FunctionType Ts U => (dfltE U).map (.Lambda (Ts.map (.Param "$x")))
  | _ => none
/-- `dfltE` of each type. -/
def dfltEs : List Ty → Option (List Expr)
  | [] => some []
  | T :: Ts => match dfltE T, dfltEs Ts with
    | some e, some es => some (e :: es)
    | _, _ => none
end

/-- The default function value of a type of functions: one of any arguments whose body is
`dfltE`. -/
def dfltV : Ty → Option Value
  | .FunctionType Ts U =>
    (dfltE U).map fun b => .ClosureV (Ts.map (.Param "$x")) b (.Env [] [])
  | _ => none

end Inox.Joined
