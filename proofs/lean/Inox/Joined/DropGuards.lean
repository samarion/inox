/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FLocal
public import Inox.Lowered.Lower
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Expressions without the assumptions that hold

`dropG gs n e` is the expression `e` without the assumptions whose conditions, or all of whose
conjuncts, are among `gs`, at the positions where `e` is evaluated in its own environment: outside
bindings, lambdas and quantifiers. Where the conditions `gs` are true, both have the same value
(`dropG_eval`). `asmConds n e` are the conditions of the assumptions at these positions.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

/-- The conjuncts of `e`, or `e`. -/
def condParts : Expr → List Expr
  | .And es => es
  | e => [e]

/-- `f` of the parts of `e` that are evaluated in the environment of `e`, for the operators that
the query is made of: the others, bindings and quantifiers among them, stay. -/
def mapParts (f : Expr → Expr) : Expr → Expr
  | .Assume a b => .Assume (f a) (f b)
  | .IfExpr c a b => .IfExpr (f c) (f a) (f b)
  | .Not a => .Not (f a)
  | .And es => .And (es.map f)
  | .Or es => .Or (es.map f)
  | .Implies a b => .Implies (f a) (f b)
  | .Equals a b => .Equals (f a) (f b)
  | .Application a es => .Application (f a) (es.map f)
  | .FunctionInvocation g tps es => .FunctionInvocation g tps (es.map f)
  | .ADT c tps es => .ADT c tps (es.map f)
  | .ADTSelector a x => .ADTSelector (f a) x
  | .IsConstructor a c => .IsConstructor (f a) c
  | .Plus a b => .Plus (f a) (f b)
  | .Minus a b => .Minus (f a) (f b)
  | .UMinus a => .UMinus (f a)
  | .Times a b => .Times (f a) (f b)
  | .LessThan a b => .LessThan (f a) (f b)
  | .GreaterThan a b => .GreaterThan (f a) (f b)
  | .LessEquals a b => .LessEquals (f a) (f b)
  | .GreaterEquals a b => .GreaterEquals (f a) (f b)
  | .SetAdd a b => .SetAdd (f a) (f b)
  | .ElementOfSet a b => .ElementOfSet (f a) (f b)
  | .SubsetOf a b => .SubsetOf (f a) (f b)
  | .SetUnion a b => .SetUnion (f a) (f b)
  | .MapApply a b => .MapApply (f a) (f b)
  | .MapUpdated a b c => .MapUpdated (f a) (f b) (f c)
  | e => e

/-- The parts of `e` that `mapParts` maps. -/
def guardPartsOf : Expr → List Expr
  | .Assume a b | .Implies a b | .Equals a b | .Plus a b | .Minus a b | .Times a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .SetAdd a b
  | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b | .MapApply a b => [a, b]
  | .IfExpr c a b | .MapUpdated c a b => [c, a, b]
  | .Not a | .ADTSelector a _ | .IsConstructor a _ | .UMinus a => [a]
  | .And es | .Or es | .FunctionInvocation _ _ es | .ADT _ _ es => es
  | .Application a es => a :: es
  | _ => []

/-- `e` without the assumptions that `gs` has the conditions of, `n` deep. -/
def dropG (gs : List Expr) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, .Assume a b =>
    if (condParts a).all fun c => gs.any (exprEq 1000 c) then dropG gs n b
    else .Assume (dropG gs n a) (dropG gs n b)
  | n + 1, e => mapParts (dropG gs n) e

/-- The conjuncts of the conditions of the assumptions of `e`, `n` deep. -/
def asmConds : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => (match e with
      | .Assume a _ => condParts a
      | _ => []) ++ (guardPartsOf e).flatMap (asmConds n)

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}

theorem mapL_eval {f : Expr → Expr} (h : ∀ e, fevalA A G O P n env (f e) = fevalA A G O P n env e) :
    ∀ es, feval_listA A G O P n env (es.map f) = feval_listA A G O P n env es
  | [] => rfl
  | e :: es => by simp only [List.map_cons, feval_listA, h, mapL_eval h es]

theorem mapL_and {f : Expr → Expr} (h : ∀ e, fevalA A G O P n env (f e) = fevalA A G O P n env e) :
    ∀ es, feval_andA A G O P n env (es.map f) = feval_andA A G O P n env es
  | [] => rfl
  | e :: es => by simp only [List.map_cons, feval_andA, feval_boolA, h, mapL_and h es]

theorem mapL_or {f : Expr → Expr} (h : ∀ e, fevalA A G O P n env (f e) = fevalA A G O P n env e) :
    ∀ es, feval_orA A G O P n env (es.map f) = feval_orA A G O P n env es
  | [] => rfl
  | e :: es => by simp only [List.map_cons, feval_orA, feval_boolA, h, mapL_or h es]

/-- An expression has the value of the one with the same operator whose parts have the values of
its own. -/
theorem mapParts_eval {f : Expr → Expr}
    (h : ∀ e, fevalA A G O P n env (f e) = fevalA A G O P n env e) (e : Expr) :
    fevalA A G O P n env (mapParts f e) = fevalA A G O P n env e := by
  cases e <;> simp only [mapParts] <;>
    simp only [fevalA, feval_boolA, feval_setA, h, mapL_eval h, mapL_and h, mapL_or h]

/-- A condition whose conjuncts are true is true. -/
theorem condParts_true {a : Expr}
    (h : ∀ c ∈ condParts a, fevalA A G O P n env c = .Ok (.BoolV true)) :
    feval_boolA A G O P n env a = .Ok true := by
  have hand : ∀ es : List Expr, (∀ c ∈ es, fevalA A G O P n env c = .Ok (.BoolV true)) →
      feval_andA A G O P n env es = .Ok (.BoolV true) := by
    intro es
    induction es with
    | nil => intro _; simp [feval_andA]
    | cons e es ih =>
      intro h
      simp [feval_andA, feval_boolA, h e (.head _), ih fun c hc => h c (.tail _ hc)]
  unfold condParts at h
  split at h
  · simp [feval_boolA, fevalA, hand _ h]
  · simp [feval_boolA, h a (.head _)]

/-- Without the assumptions of conditions that are true, an expression has the same value. -/
theorem dropG_eval {gs : List Expr} (hg : ∀ g ∈ gs, fevalA A G O P n env g = .Ok (.BoolV true)) :
    ∀ k e, fevalA A G O P n env (dropG gs k e) = fevalA A G O P n env e
  | 0, e => rfl
  | k + 1, e => by
    have ih := dropG_eval hg k
    unfold dropG
    split
    · cases ‹_ = 0›
    · next k' a b hk =>
      cases hk
      split
      · next ha =>
        have := condParts_true (A := A) (G := G) (O := O) (P := P) (n := n) (env := env) (a := a)
          fun c hc => by
            obtain ⟨g, hgm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp ha c hc)
            rw [exprEq_eq _ _ _ he]
            exact hg g hgm
        rw [ih]
        simp [fevalA, this]
      · exact mapParts_eval ih (.Assume a b)
    · next k' _ hk =>
      cases (Nat.succ.inj ‹k + 1 = _›)
      exact mapParts_eval ih _

end

end Inox.Joined
