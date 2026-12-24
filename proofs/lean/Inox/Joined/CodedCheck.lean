/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CodedLams
public import Inox.Lams
import all Inox.Semantics

@[expose] public section

/-!
# The check that the lambdas that the query may name by codes are closed

`InputRead.codedClosedB` checks that the lambdas in the bodies of the functions of the input, in the
bodies of the lambdas that the query may name by codes (`InputRead.codedLams`) and in the divisors of
these (`InputRead.codedDivs`), at any depth (`exprLams`), are lambdas that the query may name by codes
(`InputRead.Coded`). `CodedClosed` proves what this gives.
-/

namespace Inox.Joined
open Inox.Semantics

/-- The lambda of the parameters `ps` and the body `b` is one that the query may name by a code. -/
def InputRead.Coded (R : InputRead) (ps : List Param) (b : Expr) : Prop := R.codes (.Lambda ps b) = true

/-- The lambdas of `e`, at any depth, are lambdas that the query may name by codes. -/
def InputRead.lamsCoded (R : InputRead) (e : Expr) : Bool :=
  (Inox.Lams.exprLams (fun _ _ => none) [] e).all fun x => R.codes (.Lambda x.1 x.2.1)

/-- The lambdas of the bodies of the functions of the input, and of the lambdas that the query may
name by codes and of their divisors, are lambdas that the query may name by codes. -/
def InputRead.codedClosedB (R : InputRead) : Bool :=
  (R.funs.all fun | .FunDef _ _ _ _ _ body => R.lamsCoded body) &&
    R.codedLams.all (fun q => R.lamsCoded q.2) && R.codedDivs.all fun q => R.lamsCoded q.2

end Inox.Joined
