/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTR
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The default function values of types of functions

The function value of a type of functions that the integers stand for that are the code of none of
its function values (`Inox.Joined.CodeOf`): one whose body is a closed literal of the type of the
result.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The types that default expressions may name: declared ones, and elements of bags. -/
structure DfltTys where
  /-- the types that lambdas and sets may name -/
  decl : Ty → Bool
  /-- the types of the elements of bags -/
  bag : Ty → Bool

/-- The types that a program declares, and those whose values it can compare. -/
def dfltTys (cs : List Constructor) (ss : List ADTSort) : DfltTys where
  decl := declared_type ss
  bag T := declared_type ss T && (compTy (compSorts cs ss) (erase T) &&
    eqTy ss (eqSorts cs ss true) true (erase T))

mutual
/-- A closed expression of a type, where the type has one without datatypes, which names types of `E`
only, without refinements. -/
def dfltE (E : DfltTys) : Ty → Option Expr
  | .IntegerType => some (.IntegerLiteral 0)
  | .BooleanType => some (.BooleanLiteral false)
  | .UnitType => some .UnitLiteral
  | .RealType => some (.FractionLiteral 0 1)
  | .StringType => some (.StringLiteral [])
  | .SetType T => if E.decl T then some (.FiniteSet [] (erase T)) else none
  | .BagType T => if E.bag T then some (.FiniteBag [] (erase T)) else none
  | .TupleType Ts => (dfltEs E Ts).map .Tuple
  | .FunctionType Ts U =>
    if Ts.all E.decl then (dfltE E U).map (.Lambda ((erase_all Ts).map (.Param "$x"))) else none
  | _ => none
/-- `dfltE` of each type. -/
def dfltEs (E : DfltTys) : List Ty → Option (List Expr)
  | [] => some []
  | T :: Ts => match dfltE E T, dfltEs E Ts with
    | some e, some es => some (e :: es)
    | _, _ => none
end

/-- The default function value of a type of functions: one of any arguments whose body is
`dfltE`. -/
def dfltV (E : DfltTys) : Ty → Option Value
  | .FunctionType Ts U =>
    (dfltE E U).map fun b => .ClosureV (Ts.map (.Param "$x")) b (.Env [] [])
  | _ => none

/-- `dfltTys` of a program. -/
abbrev compP (P : Program) : DfltTys := dfltTys (pCs P) (pSs P)

end Inox.Joined
