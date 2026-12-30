/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Joined.StepIn
public import Inox.Lowered.Kinds

@[expose] public section

/-!
# Steps that put the value of a let into lambdas

The simplifier replaces `let m = n * n in k(x => x + m)` by `k(x => x + n * n)` in one step. The closures
of the two lambdas are different values, that capture `m` and `n`, so the two terms don't have the same value. They have ones up
to closures whose bodies differ by steps, though: `letStep` takes such a step as several ones, each at its position, that
expand the variable, drop the let, and then rewrite what the result has instead.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Simplified

/-- The operands of an expression with their positions, and the expression with others in their places. -/
def kidsAt (e : Expr) : List (List Nat × Expr) × (List Expr → Expr) :=
  let num (es : List Expr) : List (List Nat × Expr) := es.zipIdx.map fun (a, i) => ([i + 1], a)
  match e with
  | .Let x v b => ([([1, 0, 1], v), ([2], b)], fun | [v, b] => .Let x v b | _ => e)
  | .Lambda ps b => ([([2], b)], fun | [b] => .Lambda ps b | _ => e)
  | .Forall ps b => ([([2], b)], fun | [b] => .Forall ps b | _ => e)
  | .IfExpr c a b => (num [c, a, b], fun | [c, a, b] => .IfExpr c a b | _ => e)
  | .Assume c a => (num [c, a], fun | [c, a] => .Assume c a | _ => e)
  | .PropAssume c a => (num [c, a], fun | [c, a] => .PropAssume c a | _ => e)
  | .Implies a b => (num [a, b], fun | [a, b] => .Implies a b | _ => e)
  | .PropImplies a b => (num [a, b], fun | [a, b] => .PropImplies a b | _ => e)
  | .PropEquals a b => (num [a, b], fun | [a, b] => .PropEquals a b | _ => e)
  | .PropNot a => (num [a], fun | [a] => .PropNot a | _ => e)
  | .PropIf c a b => (num [c, a, b], fun | [c, a, b] => .PropIf c a b | _ => e)
  | .And es => (num es, .And)
  | .Or es => (num es, .Or)
  | .PropAnd es => (num es, .PropAnd)
  | .PropOr es => (num es, .PropOr)
  | e => match view e with
    | some (op, es) => (num es, op)
    | none => ([], fun _ => e)

/-- The positions of the variable `x` in `e`, `n` deep, each after `p`. -/
def usesAt (x : Id) : Nat → List Nat → Expr → List (List Nat)
  | 0, _, _ => []
  | n + 1, p, e => match e with
    | .Variable y => if y == x then [p] else []
    | .Let y v b => usesAt x n (p ++ [1, 0, 1]) v ++ if y == x then [] else usesAt x n (p ++ [2]) b
    | e =>
      let bound := match e with
        | .Lambda ps _ | .Forall ps _ => (param_ids ps).contains x
        | _ => false
      if bound then [] else (kidsAt e).1.flatMap fun (q, a) => usesAt x n (p ++ q) a

/-- The smallest subterms of `b` where `a` has others, `n` deep, with their positions after `p`. A sum, a product, a
conjunction or a disjunction with several other operands is one, as the simplifier rearranges them. -/
def diffsAt : Nat → List Nat → Expr → Expr → List (List Nat × Expr)
  | 0, p, _, b => [(p, b)]
  | n + 1, p, a, b =>
    if exprEq 1000 a b then [] else
    let (ks, op) := kidsAt a
    let es := (kidsAt b).1.map Prod.snd
    let rearranged := match a with
      | .Plus _ _ | .Minus _ _ | .Times _ _ | .And _ | .Or _ =>
        ((ks.zip es).filter fun ((_, a), b) => !exprEq 1000 a b).length != 1
      | _ => false
    if !ks.isEmpty && ks.length == es.length && !rearranged && exprEq 1000 (op es) b then
      (ks.zip es).flatMap fun ((q, a), b) => diffsAt n (p ++ q) a b
    else [(p, b)]

/-- `e` after the steps, if each of them holds by `step`. -/
def runSteps (step : Expr → Step → Option Expr) : List Step → Expr → Option Expr
  | [], e => some e
  | s :: ss, e => (step e s).bind (runSteps step ss)

/-- `e` after the step `s` of a let, as the steps that expand its variable, drop it, and rewrite what is
left to the result, if each of them holds by `step`. -/
def letStep (step : Expr → Step → Option Expr) (e : Expr) (s : Step) : Option Expr :=
  match Inox.Closures.subAt s.pos e with
  | some (.Let x v b) =>
    (runSteps step ((usesAt x 1000 (s.pos ++ [2]) b).map fun p => ⟨"expand", p, v⟩) e).bind fun e1 =>
      match Inox.Closures.subAt s.pos e1 with
      | some (.Let _ _ b1) =>
        runSteps step (⟨s.rule, s.pos, b1⟩ :: (diffsAt 1000 s.pos b1 s.result).map fun (p, t) => ⟨s.rule, p, t⟩) e1
      | _ => none
  | _ => none

/-- What relates an expression to each step of it relates it to several, where it is reflexive and transitive. -/
theorem runSteps_rel {Q : Expr → Expr → Prop} (hr : ∀ e, Q e e) (ht : ∀ {a b c}, Q a b → Q b c → Q a c)
    {step : Expr → Step → Option Expr} (hs : ∀ e s e', step e s = some e' → Q e e') :
    ∀ (ss : List Step) (e e' : Expr), runSteps step ss e = some e' → Q e e'
  | [], e, e', h => by
    simp only [runSteps, Option.some.injEq] at h; exact h ▸ hr e
  | s :: ss, e, e', h => by
    obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ht (hs _ _ _ h1) (runSteps_rel hr ht hs ss e1 e' h2)

theorem letStep_rel {Q : Expr → Expr → Prop} (hr : ∀ e, Q e e) (ht : ∀ {a b c}, Q a b → Q b c → Q a c)
    {step : Expr → Step → Option Expr} (hs : ∀ e s e', step e s = some e' → Q e e') {e e' : Expr} {s : Step}
    (h : letStep step e s = some e') : Q e e' := by
  unfold letStep at h
  split at h
  · obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    split at h2
    · exact ht (runSteps_rel hr ht hs _ _ _ h1) (runSteps_rel hr ht hs _ _ _ h2)
    · cases h2
  · cases h

end Inox.Joined
