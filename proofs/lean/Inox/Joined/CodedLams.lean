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

The lambdas of the constraints of an input, and of the bodies of the functions that these reach, that are not
applied where they are written (`InputRead.codedLams`). The query may name their closures by codes, as function values of the input:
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

/-- The functions that `e` calls, `n` deep. -/
def calledE : Nat → Expr → List Id
  | 0, _ => []
  | n + 1, e =>
    let go (es : List Expr) : List Id := es.flatMap (calledE n)
    match e with
    | .FunctionInvocation f _ es => f :: go es
    | .ADT _ _ es | .UninterpretedCall _ _ es => go es
    | .Let _ a b => go [a, b]
    | .Lambda _ b | .Forall _ b => go [b]
    | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => go [a]
    | .Application f es => go (f :: es)
    | e => match kids e with
      | some (_, es) => go es
      | none => []

/-- The bodies of the functions `fs` of `funs`. -/
def calledBodies (funs : List FunDef) (fs : List Id) : List Expr := fs.filterMap fun f =>
  match lookup_fun funs f with
  | .Ok (.FunDef _ _ _ _ _ b) => some b
  | _ => none

/-- The functions `fs` of `funs`, and those that the functions `new` among them call, through others or not, in
at most `n` rounds. -/
def reachE (funs : List FunDef) : Nat → List Id → List Id → List Id
  | 0, fs, _ => fs
  | n + 1, fs, new =>
    let new := ((calledBodies funs new).flatMap (calledE 1000)).eraseDups.filter (!fs.contains ·)
    if new.isEmpty then fs else reachE funs n (fs ++ new) new

/-- The lambdas of the constraints of the input, and of the bodies of the functions that these call, through
others or not, that are not applied where they are written. -/
def InputRead.codedLams (R : InputRead) : List (List Param × Expr) :=
  let fs := (R.final.flatMap (calledE 1000)).eraseDups
  (R.final ++ calledBodies R.funs (reachE R.funs R.funs.length fs fs)).flatMap (codedLamsE 1000)

/-- The expression is a lambda of `InputRead.codedLams`. -/
def InputRead.codes (R : InputRead) : Expr → Bool
  | .Lambda ps b => R.codedLams.any fun q => paramsEq 1000 q.1 ps && exprEq 1000 q.2 b
  | _ => false

/-- The input has variables of functions. -/
def InputRead.hasFnVars (R : InputRead) : Bool := R.vars.any fun p => isFunArrow p.2

end Inox.Joined
