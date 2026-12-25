/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.OwnVars
public import Inox.Joined.NamedLets
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Constants of the solver for the lets that lambdas capture

A lambda of a constraint may capture the variable of a let, as `let m = n * n in k(x => x + m)` does. The
solver has a constant for the value, which the lambda of the query captures and which only a step of the
certificate defines. The input is then read with the variable of the let as one of its own
(`InputRead.nameLets`), which a constraint says to equal the expression that the let binds, and the query with
the definition of the constant (`withLets`), so that the lambdas are linked as others are. This assumes nothing more
of the query than the certificate does: the definition holds in the model that a solution of the input
gives, by the constraint.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Semantics

/-- The lets of `e`, outside of lambdas, `n` deep, whose variables lambdas capture, or other such lets mention:
each after those that it may mention. Those in quantifiers mention none of their variables. -/
def capturedLets : Nat → Expr → List (Id × Expr)
  | 0, _ => []
  | n + 1, e =>
    let all (es : List Expr) : List (Id × Expr) := es.flatMap (capturedLets n)
    match e with
    | .Let x v b =>
      let ls := capturedLets n b
      capturedLets n v ++
        (if (Inox.Joined.lamsIn 1000 b).any (fun l => occurs_free x (.Lambda l.1 l.2)) ||
          ls.any (fun l => occurs_free x l.2) then [(x, v)] else []) ++ ls
    | .Lambda _ _ => []
    | .Forall ps b => (capturedLets n b).filter fun l => !(param_ids ps).any (occurs_free · l.2)
    | .PropAssume _ a | .PropNot a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => capturedLets n a
    | .PropImplies a b | .PropEquals a b | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b => all [a, b]
    | .PropIf c a b => all [c, a, b]
    | .PropAnd es | .PropOr es | .FunctionInvocation _ _ es | .ADT _ _ es | .UninterpretedCall _ _ es => all es
    | .Application f es => all (f :: es)
    | e => match Inox.Joined.operands e with
      | some (_, es) => all es
      | none => []

/-- The name of a constant of the query. -/
def constId (c : Term) : Id := match __eo_to_smt c with
  | .UConst s _ => idOf s
  | _ => ""

/-- Whether the expression `e` of the input is lowered to the term `t` of the query, by the link `L`. -/
def lowersTo (R : InputRead) (r : TermSteps) (L : Link) (e : Expr) (t : Term) : Bool :=
  match Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R) e with
  | some (_, k) => (queryOf r.tuples (appIds r) [t]).any fun t' =>
    Inox.Lowered.lowersCheck (L.sig R) 1000 (L.ctx R) e (lamSub L t') k
  | none => false

/-- The lets of the constraints of `R` that lambdas capture (`capturedLets`), after the simplifications. -/
def letsOf (R : InputRead) : List (Id × Expr) := R.query.flatMap fun q => capturedLets 1000 (R.steppedOf q)

/-- The variables for the lets `lets` (`letsOf`), each with the constant that a step of `r` defines as what its expression is lowered to: one that a lambda of the
certificate mentions, if there is one. -/
def chooseLets (R : InputRead) (r : TermSteps) (L : Link) (lets : List (Id × Expr)) :
    List (NamedLet × Term × Term) :=
  let cs := r.lambdas.foldl (fun l e => constTerms l e.term) []
  let defs := r.fresh.filterMap fun
    | .define c t => some (c, t)
    | _ => none
  -- first those that a lambda of the certificate mentions
  let defs := defs.filter (cs.contains ·.1) ++ defs.filter (!cs.contains ·.1)
  (lets.foldl (fun ((R', L', ds) : InputRead × Link × List (NamedLet × Term × Term)) (x, e) =>
    let same := (R', L', ds)
    if ds.any (·.1.x == x) then same else
    let e := ds.foldl (fun e d => d.1.naming.expr e) e
    match tcE R.ctors R.sorts (R'.stepGt e) [] (sideCtx R' e) e with
    | some T =>
      match defs.find? fun (c, t) => ds.all (·.2.1 != c) && lowersTo R' r L' e t with
      | some (c, t) =>
        let d : NamedLet := ⟨x, e, erase T, !(shB R'.program (erase T) && foTy R.sorts (foSorts R.ctors R.sorts) (erase T))⟩
        (R'.nameLet d, { L' with
          ρ := L'.ρ ++ [(x, constId c)]
          ψ := L'.ψ ++ if isFunArrow d.T then ((fnTyGraph L'.fg d.T).map (x, ·)).toList else [] }, ds ++ [(d, c, t)])
      | none => same
    | none => same) (R, L, [])).2.2

/-- The steps `r` whose query has the definitions `ds` of constants, which its steps then don't have. -/
def withLets (r : TermSteps) (ds : List (Term × Term)) : TermSteps :=
  let es := ds.map fun (c, t) => Term.Apply (.Apply (.UOp .eq) c) t
  { r with
    base := r.base ++ es
    query := r.query.take r.expressions ++ es ++ r.query.drop r.expressions
    expressions := r.expressions + es.length
    fresh := r.fresh.filter fun
      | .define c _ => !ds.any (·.1 == c)
      | _ => true }

theorem withLets_same (r : TermSteps) (ds : List (Term × Term)) :
    (withLets r ds).assums = r.assums ∧ (withLets r ds).trusted = r.trusted := ⟨rfl, rfl⟩

end Inox.Certify
