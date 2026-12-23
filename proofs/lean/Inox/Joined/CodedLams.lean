/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Lowered.Kinds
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
# The lambdas of an input that the query may name by codes

The lambdas of the constraints of an input that are not applied where they are written
(`InputRead.codedLams`). The query may name their closures by codes, as function values of the input:
the assumption that the solver makes of the function values of an input with quotients covers these
closures (`InputRead.Answers`), and the lowering doesn't reduce the applications of these lambdas
(`Link.sig`, `LSig.betas`). Which lambdas are in the list doesn't matter to soundness, only to which links
are accepted.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Lowered

/-- The lambdas of `e` that are not applied where they are written, `n` deep. -/
def codedLamsE : Nat → Expr → List (List Param × Expr)
  | 0, _ => []
  | n + 1, e =>
    match e with
    | .Lambda ps b => (ps, b) :: codedLamsE n b
    | .Let _ a b => codedLamsE n a ++ codedLamsE n b
    | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => codedLamsE n a
    | .FunctionInvocation _ _ es | .ADT _ _ es | .UninterpretedCall _ _ es => es.flatMap (codedLamsE n)
    | .Application f es =>
      (match f with
        | .Lambda _ b => codedLamsE n b
        | f => codedLamsE n f) ++ es.flatMap (codedLamsE n)
    | e => match kids e with
      | some (_, es) => es.flatMap (codedLamsE n)
      | none => []

/-- The lambdas of the constraints of the input that are not applied where they are written. -/
def InputRead.codedLams (R : InputRead) : List (List Param × Expr) :=
  R.final.flatMap (codedLamsE 1000)

/-- The expression is a lambda of `InputRead.codedLams`. -/
def InputRead.codes (R : InputRead) : Expr → Bool
  | .Lambda ps b => R.codedLams.any fun q => paramsEq 1000 q.1 ps && exprEq 1000 q.2 b
  | _ => false

/-- The input has variables of functions. -/
def InputRead.hasFnVars (R : InputRead) : Bool := R.vars.any fun p => isFunArrow p.2

end Inox.Joined
