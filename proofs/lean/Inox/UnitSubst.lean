/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypeSubst
import all Inox.Semantics

@[expose] public section

/-!
# Expressions that name no type parameters

An expression that stays as it is where its type parameters are replaced by one type (`unitS`) names none, and
stays as it is under every substitution of type parameters (`esubst_free`).
-/

namespace Inox.TypeSubst

open Inox.Semantics

mutual
theorem dsubst_unitS (σ : Id → Option Ty) : ∀ t : Ty, dsubst σ (dsubst unitS t) = dsubst unitS t
  | .TypeParameter x => by simp [dsubst, unitS]
  | .TupleType ts => by simp only [dsubst, dsubsts_unitS σ ts]
  | .SetType u => by simp only [dsubst, dsubst_unitS σ u]
  | .BagType u => by simp only [dsubst, dsubst_unitS σ u]
  | .MapType u w => by simp only [dsubst, dsubst_unitS σ u, dsubst_unitS σ w]
  | .FunctionType ts u => by simp only [dsubst, dsubsts_unitS σ ts, dsubst_unitS σ u]
  | .ADTType s ts => by simp only [dsubst, dsubsts_unitS σ ts]
  | .RefinementType x b p => by simp only [dsubst, dsubst_unitS σ b, esubst_unitS σ p]
  | .PiType ps u => by simp only [dsubst, psubst_unitS σ ps, dsubst_unitS σ u]
  | .SigmaType ps u => by simp only [dsubst, psubst_unitS σ ps, dsubst_unitS σ u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by simp only [dsubst]
theorem dsubsts_unitS (σ : Id → Option Ty) : ∀ ts : List Ty, dsubsts σ (dsubsts unitS ts) = dsubsts unitS ts
  | [] => rfl
  | t :: ts => by simp only [dsubsts, dsubst_unitS σ t, dsubsts_unitS σ ts]
theorem psubst_unitS (σ : Id → Option Ty) : ∀ ps : List Param, psubst σ (psubst unitS ps) = psubst unitS ps
  | [] => rfl
  | .Param x t :: ps => by simp only [psubst, dsubst_unitS σ t, psubst_unitS σ ps]
theorem epsubst_unitS (σ : Id → Option Ty) : ∀ es : List ExprPair, epsubst σ (epsubst unitS es) = epsubst unitS es
  | [] => rfl
  | .ExprPair a b :: es => by simp only [epsubst, esubst_unitS σ a, esubst_unitS σ b, epsubst_unitS σ es]
theorem esubsts_unitS (σ : Id → Option Ty) : ∀ es : List Expr, esubsts σ (esubsts unitS es) = esubsts unitS es
  | [] => rfl
  | e :: es => by simp only [esubsts, esubst_unitS σ e, esubsts_unitS σ es]
theorem esubst_unitS (σ : Id → Option Ty) : ∀ e : Expr, esubst σ (esubst unitS e) = esubst unitS e
  | .Assume x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .Variable x0 => by simp only [esubst]
  | .Let x0 x1 x2 => by simp only [esubst, esubst_unitS σ x1, esubst_unitS σ x2]
  | .Application x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubsts_unitS σ x1]
  | .Lambda x0 x1 => by simp only [esubst, psubst_unitS σ x0, esubst_unitS σ x1]
  | .Forall x0 x1 => by simp only [esubst, psubst_unitS σ x0, esubst_unitS σ x1]
  | .UninterpretedCall x0 x1 x2 => by simp only [esubst, dsubsts_unitS σ x1, esubsts_unitS σ x2]
  | .Error => by simp only [esubst]
  | .FunctionInvocation x0 x1 x2 => by simp only [esubst, dsubsts_unitS σ x1, esubsts_unitS σ x2]
  | .IfExpr x0 x1 x2 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1, esubst_unitS σ x2]
  | .CharLiteral x0 => by simp only [esubst]
  | .BVLiteral x0 x1 x2 => by simp only [esubst]
  | .IntegerLiteral x0 => by simp only [esubst]
  | .FractionLiteral x0 x1 => by simp only [esubst]
  | .FPLiteral x0 x1 x2 => by simp only [esubst]
  | .BooleanLiteral x0 => by simp only [esubst]
  | .StringLiteral x0 => by simp only [esubst]
  | .UnitLiteral => by simp only [esubst]
  | .RoundNearestTiesToEven => by simp only [esubst]
  | .RoundNearestTiesToAway => by simp only [esubst]
  | .RoundTowardPositive => by simp only [esubst]
  | .RoundTowardNegative => by simp only [esubst]
  | .RoundTowardZero => by simp only [esubst]
  | .ADT x0 x1 x2 => by simp only [esubst, dsubsts_unitS σ x1, esubsts_unitS σ x2]
  | .IsConstructor x0 x1 => by simp only [esubst, esubst_unitS σ x0]
  | .ADTSelector x0 x1 => by simp only [esubst, esubst_unitS σ x0]
  | .Equals x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .And x0 => by simp only [esubst, esubsts_unitS σ x0]
  | .Or x0 => by simp only [esubst, esubsts_unitS σ x0]
  | .Implies x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .Not x0 => by simp only [esubst, esubst_unitS σ x0]
  | .StringConcat x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .SubString x0 x1 x2 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1, esubst_unitS σ x2]
  | .StringLength x0 => by simp only [esubst, esubst_unitS σ x0]
  | .Plus x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .Minus x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .UMinus x0 => by simp only [esubst, esubst_unitS σ x0]
  | .Times x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .Division x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .Remainder x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .Modulo x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .LessThan x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .GreaterThan x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .LessEquals x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .GreaterEquals x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .BVNot x0 => by simp only [esubst, esubst_unitS σ x0]
  | .BVAnd x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .BVOr x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .BVXor x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .BVShiftLeft x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .BVAShiftRight x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .BVLShiftRight x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .BVNarrowingCast x0 x1 => by simp only [esubst, esubst_unitS σ x0]
  | .BVWideningCast x0 x1 => by simp only [esubst, esubst_unitS σ x0]
  | .BVUnsignedToSigned x0 => by simp only [esubst, esubst_unitS σ x0]
  | .BVSignedToUnsigned x0 => by simp only [esubst, esubst_unitS σ x0]
  | .BVToInt x0 => by simp only [esubst, esubst_unitS σ x0]
  | .IntToBV x0 x1 x2 => by simp only [esubst, esubst_unitS σ x2]
  | .FPEquals x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .FPAdd x0 x1 x2 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1, esubst_unitS σ x2]
  | .FPSub x0 x1 x2 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1, esubst_unitS σ x2]
  | .FPUMinus x0 => by simp only [esubst, esubst_unitS σ x0]
  | .FPFMA x0 x1 x2 x3 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1, esubst_unitS σ x2, esubst_unitS σ x3]
  | .FPMul x0 x1 x2 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1, esubst_unitS σ x2]
  | .FPDiv x0 x1 x2 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1, esubst_unitS σ x2]
  | .FPAbs x0 => by simp only [esubst, esubst_unitS σ x0]
  | .FPMax x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .FPMin x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .FPRound x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .Sqrt x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .FPCast x0 x1 x2 x3 => by simp only [esubst, esubst_unitS σ x2, esubst_unitS σ x3]
  | .FPFromBinary x0 x1 x2 => by simp only [esubst, esubst_unitS σ x2]
  | .FPToBV x0 x1 x2 x3 => by simp only [esubst, esubst_unitS σ x2, esubst_unitS σ x3]
  | .FPToReal x0 => by simp only [esubst, esubst_unitS σ x0]
  | .FPLessThan x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .FPGreaterThan x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .FPLessEquals x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .FPGreaterEquals x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .FPIsZero x0 => by simp only [esubst, esubst_unitS σ x0]
  | .FPIsInfinite x0 => by simp only [esubst, esubst_unitS σ x0]
  | .FPIsNaN x0 => by simp only [esubst, esubst_unitS σ x0]
  | .FPIsNegative x0 => by simp only [esubst, esubst_unitS σ x0]
  | .FPIsPositive x0 => by simp only [esubst, esubst_unitS σ x0]
  | .FPIsNormal x0 => by simp only [esubst, esubst_unitS σ x0]
  | .FPIsSubnormal x0 => by simp only [esubst, esubst_unitS σ x0]
  | .Tuple x0 => by simp only [esubst, esubsts_unitS σ x0]
  | .TupleSelect x0 x1 => by simp only [esubst, esubst_unitS σ x0]
  | .FiniteSet x0 x1 => by simp only [esubst, esubsts_unitS σ x0, dsubst_unitS σ x1]
  | .SetAdd x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .ElementOfSet x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .SubsetOf x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .SetIntersection x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .SetUnion x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .SetDifference x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .FiniteBag x0 x1 => by simp only [esubst, epsubst_unitS σ x0, dsubst_unitS σ x1]
  | .BagAdd x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .MultiplicityInBag x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .BagIntersection x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .BagUnion x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .BagDifference x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .FiniteMap x0 x1 x2 x3 => by simp only [esubst, epsubst_unitS σ x0, esubst_unitS σ x1, dsubst_unitS σ x2, dsubst_unitS σ x3]
  | .MapApply x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .MapUpdated x0 x1 x2 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1, esubst_unitS σ x2]
  | .MapMerge x0 x1 x2 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1, esubst_unitS σ x2]
  | .PropAnd x0 => by simp only [esubst, esubsts_unitS σ x0]
  | .PropOr x0 => by simp only [esubst, esubsts_unitS σ x0]
  | .PropImplies x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .PropNot x0 => by simp only [esubst, esubst_unitS σ x0]
  | .PropEquals x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .PropIf x0 x1 x2 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1, esubst_unitS σ x2]
  | .PropAssume x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .ExtEquals x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .ExtElementOfSet x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
  | .ExtSubsetOf x0 x1 => by simp only [esubst, esubst_unitS σ x0, esubst_unitS σ x1]
end

/-- An expression that names no type parameters stays as it is under every substitution of these. -/
theorem esubst_free (σ : Id → Option Ty) {e : Expr} (h : esubst unitS e = e) : esubst σ e = e := by
  rw [← h, esubst_unitS]

end Inox.TypeSubst
