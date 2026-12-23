/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.GTMonoSpec
import Inox.Joined.GTCombine

/-!
# Functions that have no instance

The type check gives no type to calls of uninterpreted functions, so a function whose body calls one has
no instance that `instances_ok` accepts, and neither have the functions that call it in turn.
`stuckFns` computes these functions (`stuckFns_no_instance`).
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The subexpressions of `e` that `tcE` reads have a call of an uninterpreted function or of a function
of `U`, invariants of the sorts of constructed data values included. -/
def stuckE (cs : List Constructor) (ss : List ADTSort) (U : Id → Bool) (e : Expr) : Bool :=
  match e with
  | .Let _ v b | .Assume v b => stuckE cs ss U v || stuckE cs ss U b
  | .PropAssume _ b => stuckE cs ss U b
  | .And es | .Or es => stuckL cs ss U es
  | .IfExpr c t f => stuckE cs ss U c || stuckE cs ss U t || stuckE cs ss U f
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b | .Equals a b
  | .Implies a b | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b => stuckE cs ss U a || stuckE cs ss U b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => stuckE cs ss U a || stuckE cs ss U b || stuckE cs ss U c
  | .FPFMA a b c d => stuckE cs ss U a || stuckE cs ss U b || stuckE cs ss U c || stuckE cs ss U d
  | .UMinus a | .Not a | .TupleSelect a _ | .IsConstructor a _ | .StringLength a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a | .ADTSelector a _ => stuckE cs ss U a
  | .Tuple es | .FiniteSet es _ => stuckL cs ss U es
  | .FiniteBag ps _ => stuckP cs ss U ps
  | .FiniteMap ps d _ _ => stuckP cs ss U ps || stuckE cs ss U d
  | .ADT c _ args =>
    let inv := match ctorSortP cs c with
      | some s => match lookup_sort ss s with
        | .Ok (.Sort _ _ (some g) _) => U g
        | _ => false
      | none => false
    inv || stuckL cs ss U args
  | .Lambda _ b => stuckE cs ss U b
  | .Application f args => stuckE cs ss U f || stuckL cs ss U args
  | .FunctionInvocation g _ args => U g || stuckL cs ss U args
  | .UninterpretedCall _ _ args => stuckL cs ss U args
  | _ => false
/-- `stuckE` of one of the expressions. -/
def stuckL (cs : List Constructor) (ss : List ADTSort) (U : Id → Bool) (es : List Expr) : Bool :=
  match es with
  | [] => false
  | e :: rest => stuckE cs ss U e || stuckL cs ss U rest
/-- `stuckE` of one of the expressions of the pairs. -/
def stuckP (cs : List Constructor) (ss : List ADTSort) (U : Id → Bool) (es : List ExprPair) : Bool :=
  match es with
  | [] => false
  | .ExprPair a b :: rest => stuckE cs ss U a || stuckE cs ss U b || stuckP cs ss U rest
end

set_option hygiene false in
/-- Splits on the type of the subexpression `x`, and names the fact that it isn't stuck. -/
local macro "ssub " x:ident : tactic => do
  let n := Lean.mkIdent (x.getId.modifyBase fun b => .mkSimple ("h" ++ b.toString))
  `(tactic| (
    rcases hx : tcE cs ss GT σ Γ $x with _ | X
    on_goal 1 => first
      | (simp [hx, sc1, sc2, isTy] at h; done)
      | (rw [hx] at h; repeat' split at h
         all_goals simp_all [sc1, sc2, isTy]; done)
    on_goal 1 => (have $n := tcE_stuck hU $x _ X hx; rw [hx] at h; clear hx)))

set_option hygiene false in
/-- `ssub` for a list of subexpressions. -/
local macro "slist " x:ident : tactic => do
  let n := Lean.mkIdent (x.getId.modifyBase fun b => .mkSimple ("h" ++ b.toString))
  `(tactic| (
    rcases hx : tcL cs ss GT σ Γ $x with _ | Xs
    on_goal 1 => first
      | (simp [hx] at h; done)
      | (rw [hx] at h; repeat' split at h
         all_goals simp_all; done)
    on_goal 1 => (have $n := tcL_stuck hU $x _ Xs hx; rw [hx] at h; clear hx)))

variable {cs : List Constructor} {ss : List ADTSort} {σ : List (Id × Ty)}
  {GT : List (Callee × List Ty × List Ty × Ty)} {U : Id → Bool}

set_option maxHeartbeats 10000000 in
mutual
/-- An expression with a type isn't stuck on functions that have no instance. -/
theorem tcE_stuck (hU : ∀ g, U g = true → ∀ tps, findInst GT g tps = none) :
    ∀ (e : Expr) (Γ : List (Id × Ty)) (T : Ty), tcE cs ss GT σ Γ e = some T → stuckE cs ss U e = false
  | .Assume x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .Variable _, _, _, _ => by simp only [stuckE]
  | .Application x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    slist x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .Forall _ _, _, _, _ => by simp only [stuckE]
  | .UninterpretedCall _ _ x2, Γ, T, h => by
    simp only [tcE] at h
    slist x2
    simp only [stuckE, hx2]
  | .Error, _, _, _ => by simp only [stuckE]
  | .CharLiteral _, _, _, _ => by simp only [stuckE]
  | .BVLiteral _ _ _, _, _, _ => by simp only [stuckE]
  | .IntegerLiteral _, _, _, _ => by simp only [stuckE]
  | .FractionLiteral _ _, _, _, _ => by simp only [stuckE]
  | .FPLiteral _ _ _, _, _, _ => by simp only [stuckE]
  | .BooleanLiteral _, _, _, _ => by simp only [stuckE]
  | .StringLiteral _, _, _, _ => by simp only [stuckE]
  | .UnitLiteral, _, _, _ => by simp only [stuckE]
  | .RoundNearestTiesToEven, _, _, _ => by simp only [stuckE]
  | .RoundNearestTiesToAway, _, _, _ => by simp only [stuckE]
  | .RoundTowardPositive, _, _, _ => by simp only [stuckE]
  | .RoundTowardNegative, _, _, _ => by simp only [stuckE]
  | .RoundTowardZero, _, _, _ => by simp only [stuckE]
  | .IsConstructor x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .ADTSelector x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .Equals x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .And x0, Γ, T, h => by
    simp only [tcE] at h
    slist x0
    simp only [stuckE, hx0]
  | .Or x0, Γ, T, h => by
    simp only [tcE] at h
    slist x0
    simp only [stuckE, hx0]
  | .Implies x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .Not x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .StringConcat x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .SubString x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    ssub x2
    simp only [stuckE, hx0, hx1, hx2, Bool.or_false]
  | .StringLength x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .Plus x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .Minus x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .UMinus x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .Times x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .Division x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .Remainder x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .Modulo x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .LessThan x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .GreaterThan x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .LessEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .GreaterEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .BVNot x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .BVAnd x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .BVOr x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .BVXor x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .BVShiftLeft x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .BVAShiftRight x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .BVLShiftRight x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .BVNarrowingCast x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .BVWideningCast x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .BVUnsignedToSigned x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .BVSignedToUnsigned x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .BVToInt x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .IntToBV x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h
    ssub x2
    simp only [stuckE, hx2]
  | .FPEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .FPAdd x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    ssub x2
    simp only [stuckE, hx0, hx1, hx2, Bool.or_false]
  | .FPSub x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    ssub x2
    simp only [stuckE, hx0, hx1, hx2, Bool.or_false]
  | .FPUMinus x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .FPMul x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    ssub x2
    simp only [stuckE, hx0, hx1, hx2, Bool.or_false]
  | .FPDiv x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    ssub x2
    simp only [stuckE, hx0, hx1, hx2, Bool.or_false]
  | .FPAbs x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .FPMax x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .FPMin x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .FPRound x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .Sqrt x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .FPCast x0 x1 x2 x3, Γ, T, h => by
    simp only [tcE] at h
    ssub x2
    ssub x3
    simp only [stuckE, hx2, hx3, Bool.or_false]
  | .FPFromBinary x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h
    ssub x2
    simp only [stuckE, hx2]
  | .FPToBV x0 x1 x2 x3, Γ, T, h => by
    simp only [tcE] at h
    ssub x2
    ssub x3
    simp only [stuckE, hx2, hx3, Bool.or_false]
  | .FPToReal x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .FPLessThan x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .FPGreaterThan x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .FPLessEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .FPGreaterEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .FPIsZero x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .FPIsInfinite x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .FPIsNaN x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .FPIsNegative x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .FPIsPositive x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .FPIsNormal x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .FPIsSubnormal x0, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .Tuple x0, Γ, T, h => by
    simp only [tcE] at h
    slist x0
    simp only [stuckE, hx0]
  | .TupleSelect x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    simp only [stuckE, hx0]
  | .FiniteSet x0 x1, Γ, T, h => by
    simp only [tcE] at h
    slist x0
    simp only [stuckE, hx0]
  | .SetAdd x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .ElementOfSet x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .SubsetOf x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .SetIntersection x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .SetUnion x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .SetDifference x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .BagAdd x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .MultiplicityInBag x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .BagIntersection x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .BagUnion x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .BagDifference x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .MapApply x0 x1, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    simp only [stuckE, hx0, hx1, Bool.or_false]
  | .MapUpdated x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    ssub x2
    simp only [stuckE, hx0, hx1, hx2, Bool.or_false]
  | .MapMerge x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    ssub x2
    simp only [stuckE, hx0, hx1, hx2, Bool.or_false]
  | .PropAnd _, _, _, _ => by simp only [stuckE]
  | .PropOr _, _, _, _ => by simp only [stuckE]
  | .PropImplies _ _, _, _, _ => by simp only [stuckE]
  | .PropNot _, _, _, _ => by simp only [stuckE]
  | .PropEquals _ _, _, _, _ => by simp only [stuckE]
  | .PropIf _ _ _, _, _, _ => by simp only [stuckE]
  | .ExtEquals _ _, _, _, _ => by simp only [stuckE]
  | .ExtElementOfSet _ _, _, _, _ => by simp only [stuckE]
  | .ExtSubsetOf _ _, _, _, _ => by simp only [stuckE]
  | .Let y v b, Γ, T, h => by
    simp only [tcE] at h
    simp only [stuckE, Bool.or_eq_false_iff]
    ssub v
    exact ⟨hv, tcE_stuck hU b _ T h⟩
  | .IfExpr c t f, Γ, T, h => by
    simp only [tcE] at h
    simp only [stuckE, Bool.or_eq_false_iff]
    split at h
    · rename_i hc
      have h1 : stuckE cs ss U c = false := by
        cases hx : tcE cs ss GT σ Γ c with
        | none => simp [hx, isTy] at hc
        | some X => exact tcE_stuck hU c _ X hx
      have hE : ∀ e : Expr, isError e = true → stuckE cs ss U e = false := fun e he => by
        cases e <;> simp_all [isError, stuckE]
      refine ⟨⟨h1, ?_⟩, ?_⟩
      · split at h
        · rename_i he; exact hE t he
        · split at h
          · exact tcE_stuck hU t _ T h
          · cases hx : tcE cs ss GT σ Γ t with
            | none => simp [hx] at h
            | some X => exact tcE_stuck hU t _ X hx
      · split at h
        · exact tcE_stuck hU f _ T h
        · split at h
          · rename_i he; exact hE f he
          · cases hx : tcE cs ss GT σ Γ f with
            | none => simp [hx] at h
            | some X => exact tcE_stuck hU f _ X hx
    · cases h
  | .Lambda ps b, Γ, T, h => by
    simp only [tcE] at h
    simp only [stuckE]
    obtain ⟨X, hx, -⟩ := Option.map_eq_some_iff.mp h
    exact tcE_stuck hU b _ X hx
  | .ADT c tps args, Γ, T, h => by
    simp only [tcE] at h
    simp only [stuckE, Bool.or_eq_false_iff]
    slist args
    refine ⟨?_, hargs⟩
    split at h
    · rename_i s hs
      split at h
      · split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          have hi := hc.1.1.1
          simp only [hs]
          unfold invOk at hi
          split at hi
          · rename_i hl; simp only [hl]
          · rename_i hl
            simp only [hl]
            split at hi
            · rename_i hf
              cases hu : U _ with
              | false => rfl
              | true => rw [hU _ hu] at hf; cases hf
            · cases hi
          · cases hi
        · cases h
      · cases h
    · cases h
  | .FPFMA x0 x1 x2 x3, Γ, T, h => by
    simp only [tcE] at h
    ssub x0
    ssub x1
    ssub x3
    ssub x2
    simp only [stuckE, hx0, hx1, hx3, hx2, Bool.or_false]
  | .FunctionInvocation g tps args, Γ, T, h => by
    simp only [tcE] at h
    simp only [stuckE, Bool.or_eq_false_iff]
    slist args
    refine ⟨?_, hargs⟩
    cases hu : U g with
    | false => rfl
    | true => simp [hU g hu] at h
  | .FiniteBag es base, Γ, T, h => by
    simp only [tcE] at h
    simp only [stuckE]
    split at h
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact tcP_stuck hU es _ _ _ hc.2
    · cases h
  | .FiniteMap es d kt vt, Γ, T, h => by
    simp only [tcE] at h
    simp only [stuckE, Bool.or_eq_false_iff]
    ssub d
    simp only at h
    split at h
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact ⟨tcP_stuck hU es _ _ _ hc.1.1, hd⟩
    · cases h
  | .PropAssume p b, Γ, T, h => by
    simp only [tcE] at h
    simp only [stuckE]
    split at h
    · exact tcE_stuck hU b _ T h
    · cases h

/-- `tcE_stuck` for pairs. -/
theorem tcP_stuck (hU : ∀ g, U g = true → ∀ tps, findInst GT g tps = none) :
    ∀ (es : List ExprPair) (Γ : List (Id × Ty)) (K V : Ty), tcP cs ss GT σ Γ K V es = true →
      stuckP cs ss U es = false
  | [], _, _, _, _ => by simp only [stuckP]
  | .ExprPair k v :: rest, Γ, K, V, h => by
    simp only [tcP, Bool.and_eq_true] at h
    obtain ⟨⟨hk, hv⟩, hr⟩ := h
    simp only [stuckP, Bool.or_eq_false_iff]
    refine ⟨⟨?_, ?_⟩, tcP_stuck hU rest _ K V hr⟩
    · cases hx : tcE cs ss GT σ Γ k with
      | none => simp [hx] at hk
      | some X => exact tcE_stuck hU k _ X hx
    · cases hx : tcE cs ss GT σ Γ v with
      | none => simp [hx] at hv
      | some X => exact tcE_stuck hU v _ X hx

/-- `tcE_stuck` for lists. -/
theorem tcL_stuck (hU : ∀ g, U g = true → ∀ tps, findInst GT g tps = none) :
    ∀ (es : List Expr) (Γ : List (Id × Ty)) (Ts : List Ty), tcL cs ss GT σ Γ es = some Ts →
      stuckL cs ss U es = false
  | [], _, _, _ => by simp only [stuckL]
  | e :: rest, Γ, Ts, h => by
    simp only [tcL] at h
    ssub e
    slist rest
    simp only [stuckL, he, hrest, Bool.or_false]
end

/-- The functions of `fs` that have no instance, up to `n` calls away from a call of an uninterpreted
function. -/
def stuckFns (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Nat → List Id
  | 0 => []
  | n + 1 =>
    let U := stuckFns fs cs ss n
    fs.filterMap fun | .FunDef g _ _ _ _ _ => match lookup_fun fs g with
      | .Ok (.FunDef _ _ _ _ _ body) => if stuckE cs ss (fun h => U.contains h) body then some g else none
      | _ => none

/-- Consistent instances have none of the functions `stuckFns`. -/
theorem stuckFns_no_instance {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst}
    (hgt : instances_ok (.Program fs cs ss is' eqv ft) gt gt = true) : ∀ (n : Nat) (g : Id),
    g ∈ stuckFns fs cs ss n → ∀ us ts u, Inst.Instance g us ts u ∉ gt
  | 0, _, h => by simp [stuckFns] at h
  | n + 1, g, h => by
    intro us ts u hm
    have hU : ∀ g, (stuckFns fs cs ss n).contains g = true → ∀ tps, findInst (instL gt) g tps = none := by
      intro g hg tps
      cases hf : findInst (instL gt) g tps with
      | none => rfl
      | some r =>
        exfalso
        obtain ⟨⟨g2, us2, Ts2, U2⟩, hq, hg2, -, -⟩ := findInst_some hf
        obtain ⟨⟨a, b, c, d⟩ | _, hi, he⟩ := List.mem_map.1 hq
        · cases he; cases hg2
          exact stuckFns_no_instance hgt n _ (List.contains_iff_mem.1 hg) _ _ _ hi
        · cases he; cases hg2
    have hok := instances_ok_mem hgt _ hm
    simp only [stuckFns, List.mem_filterMap] at h
    obtain ⟨⟨g', _, _, _, _, _⟩, -, h⟩ := h
    dsimp only at h
    split at h
    · rename_i hl
      split at h
      · rename_i hs
        cases h
        simp only [instances_ok, hl, Bool.and_true, Bool.and_eq_true] at hok
        have ht := hok.2
        cases hT : type_of (.Program fs cs ss is' eqv ft) gt _ _ _ with
        | none => rw [hT] at ht; simp [is_type] at ht
        | some T =>
          rw [type_of_eq fs cs ss is' eqv ft gt _ _ (Nat.lt_succ_self _)] at hT
          rw [tcE_stuck hU _ _ _ hT] at hs
          cases hs
      · cases h
    · cases h

end Inox.Joined
