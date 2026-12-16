/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.GeneralStageA

namespace Inox.BagInput.General

section GeneralStageB

open Inox.Semantics
open Inox.Simplified
open Inox.Bags
open Inox.Bridge
open Classical

/-! ### Part 1: No-`PropAssume`, `eval_with = eval` on backward-safe terms, and `has_closure` -/

section NoPropAssume

private lemma sizeOf_lt_of_mem_list {α : Type} [SizeOf α] {x : α} :
    ∀ {xs : List α}, x ∈ xs → sizeOf x < sizeOf xs
  | _ :: _, .head _ => by simp +arith
  | _ :: xs, .tail _ h => by have := sizeOf_lt_of_mem_list h; simp +arith; omega

mutual
lemma exprNoPropAssume_of_exprBackwardSafe {safeFuns : List Semantics.Id} :
    ∀ (vars : List (Semantics.Id × Ty)) (e : Expr),
      exprBackwardSafe safeFuns vars e = true → exprNoPropAssume e = true
  | vars, .PropAssume _ _ => fun h => by simp only [exprBackwardSafe] at h; cases h
  | vars, .Assume p b => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoPropAssume_of_exprBackwardSafe vars p h.1, exprNoPropAssume_of_exprBackwardSafe vars b h.2⟩
  | vars, .Let x v b => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoPropAssume_of_exprBackwardSafe vars v h.1,
      exprNoPropAssume_of_exprBackwardSafe ((x, Ty.IntegerType) :: vars) b h.2⟩
  | vars, .Application f as => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoPropAssume_of_exprBackwardSafe vars f h.1, exprsNoPropAssume_of_exprsBackwardSafe vars as h.2⟩
  | vars, .Lambda ps b | vars, .Forall ps b => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume] at h ⊢
    exact exprNoPropAssume_of_exprBackwardSafe _ b h
  | vars, .IfExpr c t e | vars, .PropIf c t e => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprNoPropAssume_of_exprBackwardSafe vars c h.1.1,
      exprNoPropAssume_of_exprBackwardSafe vars t h.1.2⟩,
      exprNoPropAssume_of_exprBackwardSafe vars e h.2⟩
  | vars, .FunctionInvocation _ _ as => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume, Bool.and_eq_true] at h ⊢
    exact exprsNoPropAssume_of_exprsBackwardSafe vars as h.2
  | vars, .ADT _ _ as | vars, .And as | vars, .Or as | vars, .Tuple as
  | vars, .FiniteSet as _ | vars, .PropAnd as | vars, .PropOr as => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume] at h ⊢
    exact exprsNoPropAssume_of_exprsBackwardSafe vars as h
  | vars, .IsConstructor e _ | vars, .ADTSelector e _ | vars, .Not e | vars, .StringLength e
  | vars, .UMinus e | vars, .BVNot e | vars, .BVNarrowingCast e _ | vars, .BVWideningCast e _
  | vars, .BVUnsignedToSigned e | vars, .BVSignedToUnsigned e | vars, .BVToInt e | vars, .IntToBV _ _ e
  | vars, .FPUMinus e | vars, .FPAbs e | vars, .FPFromBinary _ _ e | vars, .FPToReal e
  | vars, .FPIsZero e | vars, .FPIsInfinite e | vars, .FPIsNaN e | vars, .FPIsNegative e
  | vars, .FPIsPositive e | vars, .FPIsNormal e | vars, .FPIsSubnormal e
  | vars, .TupleSelect e _ | vars, .PropNot e => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume] at h ⊢
    exact exprNoPropAssume_of_exprBackwardSafe vars e h
  | vars, .FPRound rm e | vars, .Sqrt rm e | vars, .FPCast _ _ rm e | vars, .FPToBV _ _ rm e => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoPropAssume_of_exprBackwardSafe vars rm h.1, exprNoPropAssume_of_exprBackwardSafe vars e h.2⟩
  | vars, .Equals a b | vars, .Implies a b | vars, .StringConcat a b
  | vars, .Plus a b | vars, .Minus a b | vars, .Times a b | vars, .Division a b | vars, .Remainder a b | vars, .Modulo a b
  | vars, .LessThan a b | vars, .GreaterThan a b | vars, .LessEquals a b | vars, .GreaterEquals a b
  | vars, .BVAnd a b | vars, .BVOr a b | vars, .BVXor a b | vars, .BVShiftLeft a b | vars, .BVAShiftRight a b | vars, .BVLShiftRight a b
  | vars, .FPEquals a b | vars, .FPMax a b | vars, .FPMin a b
  | vars, .FPLessThan a b | vars, .FPGreaterThan a b | vars, .FPLessEquals a b | vars, .FPGreaterEquals a b
  | vars, .SetAdd a b | vars, .ElementOfSet a b | vars, .SubsetOf a b | vars, .SetIntersection a b | vars, .SetUnion a b | vars, .SetDifference a b
  | vars, .BagAdd a b | vars, .MultiplicityInBag a b | vars, .BagIntersection a b | vars, .BagUnion a b | vars, .BagDifference a b
  | vars, .MapApply a b | vars, .PropImplies a b | vars, .PropEquals a b
  | vars, .ExtEquals a b | vars, .ExtElementOfSet a b | vars, .ExtSubsetOf a b => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoPropAssume_of_exprBackwardSafe vars a h.1, exprNoPropAssume_of_exprBackwardSafe vars b h.2⟩
  | vars, .SubString a b c | vars, .FPAdd a b c | vars, .FPSub a b c | vars, .FPMul a b c | vars, .FPDiv a b c
  | vars, .MapUpdated a b c | vars, .MapMerge a b c => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprNoPropAssume_of_exprBackwardSafe vars a h.1.1,
      exprNoPropAssume_of_exprBackwardSafe vars b h.1.2⟩,
      exprNoPropAssume_of_exprBackwardSafe vars c h.2⟩
  | vars, .FPFMA a b c d => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨exprNoPropAssume_of_exprBackwardSafe vars a h.1.1.1, exprNoPropAssume_of_exprBackwardSafe vars b h.1.1.2⟩,
      exprNoPropAssume_of_exprBackwardSafe vars c h.1.2⟩, exprNoPropAssume_of_exprBackwardSafe vars d h.2⟩
  | vars, .FiniteBag ps _ => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume, Bool.and_eq_true] at h ⊢
    exact pairsNoPropAssume_of_pairsBackwardSafe vars ps h.2
  | vars, .FiniteMap ps d _ _ => fun h => by
    simp only [exprBackwardSafe, exprNoPropAssume, Bool.and_eq_true] at h ⊢
    exact ⟨pairsNoPropAssume_of_pairsBackwardSafe vars ps h.1, exprNoPropAssume_of_exprBackwardSafe vars d h.2⟩
  | _, .Error => fun _ => rfl
  | _, .Variable _ => fun _ => rfl
  | _, .IntegerLiteral _ => fun _ => rfl
  | _, .BooleanLiteral _ => fun _ => rfl
  | _, .UnitLiteral => fun _ => rfl
  | _, .CharLiteral _ => fun _ => rfl
  | _, .FractionLiteral _ _ => fun _ => rfl
  | _, .BVLiteral _ _ _ => fun _ => rfl
  | _, .FPLiteral _ _ _ => fun _ => rfl
  | _, .StringLiteral _ => fun _ => rfl
  | _, .RoundNearestTiesToEven => fun _ => rfl
  | _, .RoundNearestTiesToAway => fun _ => rfl
  | _, .RoundTowardPositive => fun _ => rfl
  | _, .RoundTowardNegative => fun _ => rfl
  | _, .RoundTowardZero => fun _ => rfl
  | _, .UninterpretedCall _ _ _ => fun _ => rfl
termination_by _ e => sizeOf e

lemma exprsNoPropAssume_of_exprsBackwardSafe {safeFuns : List Semantics.Id} :
    ∀ (vars : List (Semantics.Id × Ty)) (es : List Expr),
      exprsBackwardSafe safeFuns vars es = true → exprsNoPropAssume es = true
  | _, [] => fun _ => rfl
  | vars, e :: es => fun h => by
    simp only [exprsBackwardSafe, exprsNoPropAssume, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoPropAssume_of_exprBackwardSafe vars e h.1, exprsNoPropAssume_of_exprsBackwardSafe vars es h.2⟩
termination_by _ es => sizeOf es

lemma pairsNoPropAssume_of_pairsBackwardSafe {safeFuns : List Semantics.Id} :
    ∀ (vars : List (Semantics.Id × Ty)) (ps : List ExprPair),
      pairsBackwardSafe safeFuns vars ps = true → pairsNoPropAssume ps = true
  | _, [] => fun _ => rfl
  | vars, .ExprPair a b :: ps => fun h => by
    simp only [pairsBackwardSafe, pairsNoPropAssume, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprNoPropAssume_of_exprBackwardSafe vars a h.1.1, exprNoPropAssume_of_exprBackwardSafe vars b h.1.2⟩,
      pairsNoPropAssume_of_pairsBackwardSafe vars ps h.2⟩
termination_by _ ps => sizeOf ps
end

mutual
def exprNoUninterp : Expr → Bool
  | .UninterpretedCall _ _ _ => false
  | .Assume p b | .PropAssume p b | .Let _ p b => exprNoUninterp p && exprNoUninterp b
  | .Application f as => exprNoUninterp f && exprsNoUninterp as
  | .Lambda _ b | .Forall _ b => exprNoUninterp b
  | .IfExpr c t e | .PropIf c t e => exprNoUninterp c && exprNoUninterp t && exprNoUninterp e
  | .ADT _ _ as | .FunctionInvocation _ _ as | .And as | .Or as
  | .Tuple as | .FiniteSet as _ | .PropAnd as | .PropOr as => exprsNoUninterp as
  | .IsConstructor e _ | .ADTSelector e _ | .Not e | .StringLength e
  | .UMinus e | .BVNot e | .BVNarrowingCast e _ | .BVWideningCast e _
  | .BVUnsignedToSigned e | .BVSignedToUnsigned e | .BVToInt e | .IntToBV _ _ e
  | .FPUMinus e | .FPAbs e | .FPFromBinary _ _ e | .FPToReal e
  | .FPIsZero e | .FPIsInfinite e | .FPIsNaN e | .FPIsNegative e
  | .FPIsPositive e | .FPIsNormal e | .FPIsSubnormal e
  | .TupleSelect e _ | .PropNot e => exprNoUninterp e
  | .FPRound rm e | .Sqrt rm e | .FPCast _ _ rm e | .FPToBV _ _ rm e =>
    exprNoUninterp rm && exprNoUninterp e
  | .Equals a b | .Implies a b | .StringConcat a b
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b
  | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b | .SetDifference a b
  | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b | .BagUnion a b | .BagDifference a b
  | .MapApply a b | .PropImplies a b | .PropEquals a b
  | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b => exprNoUninterp a && exprNoUninterp b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => exprNoUninterp a && exprNoUninterp b && exprNoUninterp c
  | .FPFMA a b c d => exprNoUninterp a && exprNoUninterp b && exprNoUninterp c && exprNoUninterp d
  | .FiniteBag ps _ => pairsNoUninterp ps
  | .FiniteMap ps d _ _ => pairsNoUninterp ps && exprNoUninterp d
  | _ => true
termination_by e => sizeOf e

def exprsNoUninterp : List Expr → Bool
  | [] => true
  | e :: es => exprNoUninterp e && exprsNoUninterp es
termination_by es => sizeOf es

def pairsNoUninterp : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: ps => exprNoUninterp a && exprNoUninterp b && pairsNoUninterp ps
termination_by ps => sizeOf ps
end

mutual
def ExprCallsSafe (FS : Semantics.Id → Prop) : Expr → Prop
  | .FunctionInvocation f _ as => FS f ∧ ExprsCallsSafe FS as
  | .Assume p b | .PropAssume p b | .Let _ p b => ExprCallsSafe FS p ∧ ExprCallsSafe FS b
  | .Application f as => ExprCallsSafe FS f ∧ ExprsCallsSafe FS as
  | .Lambda _ b | .Forall _ b => ExprCallsSafe FS b
  | .IfExpr c t e | .PropIf c t e => ExprCallsSafe FS c ∧ ExprCallsSafe FS t ∧ ExprCallsSafe FS e
  | .ADT _ _ as | .And as | .Or as
  | .Tuple as | .FiniteSet as _ | .PropAnd as | .PropOr as => ExprsCallsSafe FS as
  | .IsConstructor e _ | .ADTSelector e _ | .Not e | .StringLength e
  | .UMinus e | .BVNot e | .BVNarrowingCast e _ | .BVWideningCast e _
  | .BVUnsignedToSigned e | .BVSignedToUnsigned e | .BVToInt e | .IntToBV _ _ e
  | .FPUMinus e | .FPAbs e | .FPFromBinary _ _ e | .FPToReal e
  | .FPIsZero e | .FPIsInfinite e | .FPIsNaN e | .FPIsNegative e
  | .FPIsPositive e | .FPIsNormal e | .FPIsSubnormal e
  | .TupleSelect e _ | .PropNot e => ExprCallsSafe FS e
  | .FPRound rm e | .Sqrt rm e | .FPCast _ _ rm e | .FPToBV _ _ rm e =>
    ExprCallsSafe FS rm ∧ ExprCallsSafe FS e
  | .Equals a b | .Implies a b | .StringConcat a b
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b
  | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b | .SetDifference a b
  | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b | .BagUnion a b | .BagDifference a b
  | .MapApply a b | .PropImplies a b | .PropEquals a b
  | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b => ExprCallsSafe FS a ∧ ExprCallsSafe FS b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => ExprCallsSafe FS a ∧ ExprCallsSafe FS b ∧ ExprCallsSafe FS c
  | .FPFMA a b c d => ExprCallsSafe FS a ∧ ExprCallsSafe FS b ∧ ExprCallsSafe FS c ∧ ExprCallsSafe FS d
  | .FiniteBag ps _ => PairsCallsSafe FS ps
  | .FiniteMap ps d _ _ => PairsCallsSafe FS ps ∧ ExprCallsSafe FS d
  | _ => True
termination_by e => sizeOf e

def ExprsCallsSafe (FS : Semantics.Id → Prop) : List Expr → Prop
  | [] => True
  | e :: es => ExprCallsSafe FS e ∧ ExprsCallsSafe FS es
termination_by es => sizeOf es

def PairsCallsSafe (FS : Semantics.Id → Prop) : List ExprPair → Prop
  | [] => True
  | .ExprPair a b :: ps => ExprCallsSafe FS a ∧ ExprCallsSafe FS b ∧ PairsCallsSafe FS ps
termination_by ps => sizeOf ps
end

mutual
lemma exprCallsSafe_mono {FS1 FS2 : Semantics.Id → Prop} (hsub : ∀ f, FS1 f → FS2 f) :
    ∀ e, ExprCallsSafe FS1 e → ExprCallsSafe FS2 e
  | .FunctionInvocation f _ as, h => by
    simp only [ExprCallsSafe] at h ⊢; exact ⟨hsub f h.1, exprsCallsSafe_mono hsub as h.2⟩
  | .Assume p b, h | .PropAssume p b, h | .Let _ p b, h => by
    simp only [ExprCallsSafe] at h ⊢
    exact ⟨exprCallsSafe_mono hsub p h.1, exprCallsSafe_mono hsub b h.2⟩
  | .Application f as, h => by
    simp only [ExprCallsSafe] at h ⊢
    exact ⟨exprCallsSafe_mono hsub f h.1, exprsCallsSafe_mono hsub as h.2⟩
  | .Lambda _ b, h | .Forall _ b, h => by
    simp only [ExprCallsSafe] at h ⊢; exact exprCallsSafe_mono hsub b h
  | .IfExpr c t e, h | .PropIf c t e, h => by
    simp only [ExprCallsSafe] at h ⊢
    exact ⟨exprCallsSafe_mono hsub c h.1, exprCallsSafe_mono hsub t h.2.1, exprCallsSafe_mono hsub e h.2.2⟩
  | .ADT _ _ as, h | .And as, h | .Or as, h
  | .Tuple as, h | .FiniteSet as _, h | .PropAnd as, h | .PropOr as, h => by
    simp only [ExprCallsSafe] at h ⊢; exact exprsCallsSafe_mono hsub as h
  | .IsConstructor e _, h | .ADTSelector e _, h | .Not e, h | .StringLength e, h
  | .UMinus e, h | .BVNot e, h | .BVNarrowingCast e _, h | .BVWideningCast e _, h
  | .BVUnsignedToSigned e, h | .BVSignedToUnsigned e, h | .BVToInt e, h | .IntToBV _ _ e, h
  | .FPUMinus e, h | .FPAbs e, h | .FPFromBinary _ _ e, h | .FPToReal e, h
  | .FPIsZero e, h | .FPIsInfinite e, h | .FPIsNaN e, h | .FPIsNegative e, h
  | .FPIsPositive e, h | .FPIsNormal e, h | .FPIsSubnormal e, h
  | .TupleSelect e _, h | .PropNot e, h => by
    simp only [ExprCallsSafe] at h ⊢; exact exprCallsSafe_mono hsub e h
  | .FPRound rm e, h | .Sqrt rm e, h | .FPCast _ _ rm e, h | .FPToBV _ _ rm e, h => by
    simp only [ExprCallsSafe] at h ⊢
    exact ⟨exprCallsSafe_mono hsub rm h.1, exprCallsSafe_mono hsub e h.2⟩
  | .Equals a b, h | .Implies a b, h | .StringConcat a b, h
  | .Plus a b, h | .Minus a b, h | .Times a b, h | .Division a b, h | .Remainder a b, h | .Modulo a b, h
  | .LessThan a b, h | .GreaterThan a b, h | .LessEquals a b, h | .GreaterEquals a b, h
  | .BVAnd a b, h | .BVOr a b, h | .BVXor a b, h | .BVShiftLeft a b, h | .BVAShiftRight a b, h | .BVLShiftRight a b, h
  | .FPEquals a b, h | .FPMax a b, h | .FPMin a b, h
  | .FPLessThan a b, h | .FPGreaterThan a b, h | .FPLessEquals a b, h | .FPGreaterEquals a b, h
  | .SetAdd a b, h | .ElementOfSet a b, h | .SubsetOf a b, h | .SetIntersection a b, h | .SetUnion a b, h | .SetDifference a b, h
  | .BagAdd a b, h | .MultiplicityInBag a b, h | .BagIntersection a b, h | .BagUnion a b, h | .BagDifference a b, h
  | .MapApply a b, h | .PropImplies a b, h | .PropEquals a b, h
  | .ExtEquals a b, h | .ExtElementOfSet a b, h | .ExtSubsetOf a b, h => by
    simp only [ExprCallsSafe] at h ⊢
    exact ⟨exprCallsSafe_mono hsub a h.1, exprCallsSafe_mono hsub b h.2⟩
  | .SubString a b c, h | .FPAdd a b c, h | .FPSub a b c, h | .FPMul a b c, h | .FPDiv a b c, h
  | .MapUpdated a b c, h | .MapMerge a b c, h => by
    simp only [ExprCallsSafe] at h ⊢
    exact ⟨exprCallsSafe_mono hsub a h.1, exprCallsSafe_mono hsub b h.2.1, exprCallsSafe_mono hsub c h.2.2⟩
  | .FPFMA a b c d, h => by
    simp only [ExprCallsSafe] at h ⊢
    exact ⟨exprCallsSafe_mono hsub a h.1, exprCallsSafe_mono hsub b h.2.1,
      exprCallsSafe_mono hsub c h.2.2.1, exprCallsSafe_mono hsub d h.2.2.2⟩
  | .FiniteBag ps _, h => by
    simp only [ExprCallsSafe] at h ⊢; exact pairsCallsSafe_mono hsub ps h
  | .FiniteMap ps d _ _, h => by
    simp only [ExprCallsSafe] at h ⊢
    exact ⟨pairsCallsSafe_mono hsub ps h.1, exprCallsSafe_mono hsub d h.2⟩
  | .Error, _ | .Variable _, _ | .IntegerLiteral _, _ | .BooleanLiteral _, _ | .UnitLiteral, _
  | .CharLiteral _, _ | .FractionLiteral _ _, _ | .BVLiteral _ _ _, _ | .FPLiteral _ _ _, _ | .StringLiteral _, _
  | .RoundNearestTiesToEven, _ | .RoundNearestTiesToAway, _ | .RoundTowardPositive, _
  | .RoundTowardNegative, _ | .RoundTowardZero, _ | .UninterpretedCall _ _ _, _ => by
    simp only [ExprCallsSafe]
termination_by e _ => sizeOf e

lemma exprsCallsSafe_mono {FS1 FS2 : Semantics.Id → Prop} (hsub : ∀ f, FS1 f → FS2 f) :
    ∀ es, ExprsCallsSafe FS1 es → ExprsCallsSafe FS2 es
  | [], _ => by simp only [ExprsCallsSafe]
  | e :: es, h => by
    simp only [ExprsCallsSafe] at h ⊢
    exact ⟨exprCallsSafe_mono hsub e h.1, exprsCallsSafe_mono hsub es h.2⟩
termination_by es _ => sizeOf es

lemma pairsCallsSafe_mono {FS1 FS2 : Semantics.Id → Prop} (hsub : ∀ f, FS1 f → FS2 f) :
    ∀ ps, PairsCallsSafe FS1 ps → PairsCallsSafe FS2 ps
  | [], _ => by simp only [PairsCallsSafe]
  | .ExprPair a b :: ps, h => by
    simp only [PairsCallsSafe] at h ⊢
    exact ⟨exprCallsSafe_mono hsub a h.1, exprCallsSafe_mono hsub b h.2.1, pairsCallsSafe_mono hsub ps h.2.2⟩
termination_by ps _ => sizeOf ps
end

mutual
lemma exprCallsSafe_of_exprBackwardSafe {safeFuns : List Semantics.Id} :
    ∀ (vars : List (Semantics.Id × Ty)) (e : Expr),
      exprBackwardSafe safeFuns vars e = true → ExprCallsSafe (· ∈ safeFuns) e
  | vars, .FunctionInvocation f _ as => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, exprsCallsSafe_of_exprsBackwardSafe vars as h.2⟩
  | vars, .PropAssume _ _ => fun h => by simp only [exprBackwardSafe] at h; cases h
  | vars, .Assume p b => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprCallsSafe_of_exprBackwardSafe vars p h.1, exprCallsSafe_of_exprBackwardSafe vars b h.2⟩
  | vars, .Let x v b => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprCallsSafe_of_exprBackwardSafe vars v h.1,
      exprCallsSafe_of_exprBackwardSafe ((x, Ty.IntegerType) :: vars) b h.2⟩
  | vars, .Application f as => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprCallsSafe_of_exprBackwardSafe vars f h.1, exprsCallsSafe_of_exprsBackwardSafe vars as h.2⟩
  | vars, .Lambda _ b | vars, .Forall _ b => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe] at h ⊢
    exact exprCallsSafe_of_exprBackwardSafe _ b h
  | vars, .IfExpr c t e | vars, .PropIf c t e => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprCallsSafe_of_exprBackwardSafe vars c h.1.1, exprCallsSafe_of_exprBackwardSafe vars t h.1.2,
      exprCallsSafe_of_exprBackwardSafe vars e h.2⟩
  | vars, .ADT _ _ as | vars, .And as | vars, .Or as | vars, .Tuple as
  | vars, .FiniteSet as _ | vars, .PropAnd as | vars, .PropOr as => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe] at h ⊢
    exact exprsCallsSafe_of_exprsBackwardSafe vars as h
  | vars, .IsConstructor e _ | vars, .ADTSelector e _ | vars, .Not e | vars, .StringLength e
  | vars, .UMinus e | vars, .BVNot e | vars, .BVNarrowingCast e _ | vars, .BVWideningCast e _
  | vars, .BVUnsignedToSigned e | vars, .BVSignedToUnsigned e | vars, .BVToInt e | vars, .IntToBV _ _ e
  | vars, .FPUMinus e | vars, .FPAbs e | vars, .FPFromBinary _ _ e | vars, .FPToReal e
  | vars, .FPIsZero e | vars, .FPIsInfinite e | vars, .FPIsNaN e | vars, .FPIsNegative e
  | vars, .FPIsPositive e | vars, .FPIsNormal e | vars, .FPIsSubnormal e
  | vars, .TupleSelect e _ | vars, .PropNot e => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe] at h ⊢
    exact exprCallsSafe_of_exprBackwardSafe vars e h
  | vars, .FPRound rm e | vars, .Sqrt rm e | vars, .FPCast _ _ rm e | vars, .FPToBV _ _ rm e => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprCallsSafe_of_exprBackwardSafe vars rm h.1, exprCallsSafe_of_exprBackwardSafe vars e h.2⟩
  | vars, .Equals a b | vars, .Implies a b | vars, .StringConcat a b
  | vars, .Plus a b | vars, .Minus a b | vars, .Times a b | vars, .Division a b | vars, .Remainder a b | vars, .Modulo a b
  | vars, .LessThan a b | vars, .GreaterThan a b | vars, .LessEquals a b | vars, .GreaterEquals a b
  | vars, .BVAnd a b | vars, .BVOr a b | vars, .BVXor a b | vars, .BVShiftLeft a b | vars, .BVAShiftRight a b | vars, .BVLShiftRight a b
  | vars, .FPEquals a b | vars, .FPMax a b | vars, .FPMin a b
  | vars, .FPLessThan a b | vars, .FPGreaterThan a b | vars, .FPLessEquals a b | vars, .FPGreaterEquals a b
  | vars, .SetAdd a b | vars, .ElementOfSet a b | vars, .SubsetOf a b | vars, .SetIntersection a b | vars, .SetUnion a b | vars, .SetDifference a b
  | vars, .BagAdd a b | vars, .MultiplicityInBag a b | vars, .BagIntersection a b | vars, .BagUnion a b | vars, .BagDifference a b
  | vars, .MapApply a b | vars, .PropImplies a b | vars, .PropEquals a b
  | vars, .ExtEquals a b | vars, .ExtElementOfSet a b | vars, .ExtSubsetOf a b => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprCallsSafe_of_exprBackwardSafe vars a h.1, exprCallsSafe_of_exprBackwardSafe vars b h.2⟩
  | vars, .SubString a b c | vars, .FPAdd a b c | vars, .FPSub a b c | vars, .FPMul a b c | vars, .FPDiv a b c
  | vars, .MapUpdated a b c | vars, .MapMerge a b c => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprCallsSafe_of_exprBackwardSafe vars a h.1.1, exprCallsSafe_of_exprBackwardSafe vars b h.1.2,
      exprCallsSafe_of_exprBackwardSafe vars c h.2⟩
  | vars, .FPFMA a b c d => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprCallsSafe_of_exprBackwardSafe vars a h.1.1.1, exprCallsSafe_of_exprBackwardSafe vars b h.1.1.2,
      exprCallsSafe_of_exprBackwardSafe vars c h.1.2, exprCallsSafe_of_exprBackwardSafe vars d h.2⟩
  | vars, .FiniteBag ps _ => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe, Bool.and_eq_true] at h ⊢
    exact pairsCallsSafe_of_pairsBackwardSafe vars ps h.2
  | vars, .FiniteMap ps d _ _ => fun h => by
    simp only [exprBackwardSafe, ExprCallsSafe, Bool.and_eq_true] at h ⊢
    exact ⟨pairsCallsSafe_of_pairsBackwardSafe vars ps h.1, exprCallsSafe_of_exprBackwardSafe vars d h.2⟩
  | _, .Error | _, .Variable _ | _, .IntegerLiteral _ | _, .BooleanLiteral _ | _, .UnitLiteral
  | _, .CharLiteral _ | _, .FractionLiteral _ _ | _, .BVLiteral _ _ _ | _, .FPLiteral _ _ _ | _, .StringLiteral _
  | _, .RoundNearestTiesToEven | _, .RoundNearestTiesToAway | _, .RoundTowardPositive
  | _, .RoundTowardNegative | _, .RoundTowardZero | _, .UninterpretedCall _ _ _ => fun _ => by
    simp only [ExprCallsSafe]
termination_by _ e => sizeOf e

lemma exprsCallsSafe_of_exprsBackwardSafe {safeFuns : List Semantics.Id} :
    ∀ (vars : List (Semantics.Id × Ty)) (es : List Expr),
      exprsBackwardSafe safeFuns vars es = true → ExprsCallsSafe (· ∈ safeFuns) es
  | _, [] => fun _ => by simp only [ExprsCallsSafe]
  | vars, e :: es => fun h => by
    simp only [exprsBackwardSafe, ExprsCallsSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprCallsSafe_of_exprBackwardSafe vars e h.1, exprsCallsSafe_of_exprsBackwardSafe vars es h.2⟩
termination_by _ es => sizeOf es

lemma pairsCallsSafe_of_pairsBackwardSafe {safeFuns : List Semantics.Id} :
    ∀ (vars : List (Semantics.Id × Ty)) (ps : List ExprPair),
      pairsBackwardSafe safeFuns vars ps = true → PairsCallsSafe (· ∈ safeFuns) ps
  | _, [] => fun _ => by simp only [PairsCallsSafe]
  | vars, .ExprPair a b :: ps => fun h => by
    simp only [pairsBackwardSafe, PairsCallsSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprCallsSafe_of_exprBackwardSafe vars a h.1.1, exprCallsSafe_of_exprBackwardSafe vars b h.1.2,
      pairsCallsSafe_of_pairsBackwardSafe vars ps h.2⟩
termination_by _ ps => sizeOf ps
end

private def funsOf : Program → List FunDef | .Program fs _ _ _ _ _ => fs
private def bagEntryK : BagEntry → Value | .BagEntry k _ => k
private def bindingVal : Binding → Value | .Binding _ v => v

private lemma sizeOf_bagEntryK_lt {e : BagEntry} {xs : List BagEntry} (h : e ∈ xs) :
    sizeOf (bagEntryK e) < sizeOf xs := by
  have := sizeOf_lt_of_mem_list h; cases e; simp only [bagEntryK]; simp +arith at *; omega

private lemma sizeOf_mapEntryK_lt {e : MapEntry} {xs : List MapEntry} (h : e ∈ xs) :
    sizeOf (mapEntryK e) < sizeOf xs := by
  have := sizeOf_lt_of_mem_list h; cases e; simp only [mapEntryK]; simp +arith at *; omega

private lemma sizeOf_mapEntryV_lt {e : MapEntry} {xs : List MapEntry} (h : e ∈ xs) :
    sizeOf (mapEntryV e) < sizeOf xs := by
  have := sizeOf_lt_of_mem_list h; cases e; simp only [mapEntryV]; simp +arith at *; omega

private lemma sizeOf_bindingVal_lt {p : Binding} {cenv : Env} (h : p ∈ env_vars cenv) :
    sizeOf (bindingVal p) < sizeOf cenv := by
  cases cenv; simp only [env_vars] at h
  have := sizeOf_lt_of_mem_list h; cases p; simp only [bindingVal]; simp +arith at *; omega

def ProgSafe (P : Program) (FS : Semantics.Id → Prop) : Prop :=
  (∀ f ftps ps b, FS f → lookup_fun (funsOf P) f = .Ok (.FunDef f ftps ps b) →
    exprNoPropAssume b = true ∧ exprNoUninterp b = true ∧ ExprCallsSafe FS b) ∧
  (∀ c s fs tps inv0 eq0,
    lookup_ctor (ctorsOf P) c = .Ok (.Constructor c s fs) →
    lookup_sort (sortsOf P) s = .Ok (.Sort s tps (some inv0) eq0) →
    FS inv0)

def ValSafe (FS : Semantics.Id → Prop) : Value → Prop
  | .ClosureV _ b cenv =>
    exprNoPropAssume b = true ∧ exprNoUninterp b = true ∧ ExprCallsSafe FS b ∧
      ∀ p ∈ env_vars cenv, ValSafe FS (bindingVal p)
  | .TupleV vs => ∀ v ∈ vs, ValSafe FS v
  | .SetV _ vs => ∀ v ∈ vs, ValSafe FS v
  | .ADTV _ _ vs => ∀ v ∈ vs, ValSafe FS v
  | .BagV _ xs => ∀ e ∈ xs, ValSafe FS (bagEntryK e)
  | .MapV _ _ xs d => ValSafe FS d ∧ ∀ e ∈ xs, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e)
  | _ => True
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Nat.lt_trans (sizeOf_bindingVal_lt ‹_›) (by simp +arith)
    | exact Nat.lt_trans (sizeOf_bagEntryK_lt ‹_›) (by simp +arith)
    | exact Nat.lt_trans (sizeOf_mapEntryK_lt ‹_›) (by simp +arith)
    | exact Nat.lt_trans (sizeOf_mapEntryV_lt ‹_›) (by simp +arith)
    | exact Nat.lt_trans (sizeOf_lt_of_mem_list ‹_›) (by simp +arith)
    | simp +arith

def EnvSafe (FS : Semantics.Id → Prop) (env : Env) : Prop :=
  ∀ p ∈ env_vars env, ValSafe FS (bindingVal p)

private lemma valSafe_lookup_var {FS : Semantics.Id → Prop} :
    ∀ {vars : List Binding} {x : Semantics.Id} {v : Value},
      (∀ p ∈ vars, ValSafe FS (bindingVal p)) → lookup_var vars x = .Ok v → ValSafe FS v
  | [], _, _, _, h => by simp [lookup_var] at h
  | .Binding y w :: vars, x, v, hall, h => by
    simp only [lookup_var] at h
    split at h
    · cases h; exact hall (.Binding y w) List.mem_cons_self
    · exact valSafe_lookup_var (fun p hp => hall p (List.mem_cons_of_mem _ hp)) h

private lemma envSafe_bind {FS : Semantics.Id → Prop} {env : Env} {x : Semantics.Id} {v : Value}
    (henv : EnvSafe FS env) (hv : ValSafe FS v) : EnvSafe FS (env_bind env x v) := by
  intro p hp
  cases env with
  | Env tys vars =>
    simp only [env_bind, env_vars] at hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hv
    · exact henv p hmem

private lemma envSafe_append {FS : Semantics.Id → Prop} :
    ∀ {bs vars : List Binding} {tys : List TypeBinding},
      (∀ p ∈ bs, ValSafe FS (bindingVal p)) →
      (∀ p ∈ vars, ValSafe FS (bindingVal p)) →
      EnvSafe FS (.Env tys (append_env bs vars))
  | [], vars, tys, _, hvars => fun p hp => hvars p hp
  | .Binding x v :: bs, vars, tys, hbs, hvars => fun p hp => by
    simp only [append_env, env_vars] at hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hbs (.Binding x v) List.mem_cons_self
    · exact envSafe_append (tys := tys) (fun q hq => hbs q (List.mem_cons_of_mem _ hq)) hvars p hmem

private lemma envSafe_of_bind_all {FS : Semantics.Id → Prop} :
    ∀ {ps : List Semantics.Id} {vs : List Value} {bs : List Binding},
      (∀ v ∈ vs, ValSafe FS v) → bind_all ps vs = .Ok bs → ∀ p ∈ bs, ValSafe FS (bindingVal p)
  | [], [], _, _, h => by cases h; intro _ hm; cases hm
  | _ :: ps, v :: vs, bs, hvs, h => by
    simp only [bind_all] at h
    cases hrest : bind_all ps vs with
    | Stuck => rw [hrest] at h; cases h
    | OutOfFuel => rw [hrest] at h; cases h
    | Ok bs' =>
      rw [hrest] at h; cases h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hvs v List.mem_cons_self
      · exact envSafe_of_bind_all (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) hrest p hmem
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [bind_all] at h

private lemma mem_insert_binding {b x : Binding} :
    ∀ {bs : List Binding}, x ∈ insert_binding b bs → x = b ∨ x ∈ bs
  | [], h => by simp [insert_binding] at h; exact Or.inl h
  | c :: rest, h => by
    simp only [insert_binding] at h
    cases b with
    | Binding bx _ =>
      cases c with
      | Binding cy _ =>
        dsimp only at h
        split at h
        · rcases List.mem_cons.mp h with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr hm
        · rcases List.mem_cons.mp h with rfl | hm
          · exact Or.inr List.mem_cons_self
          · rcases mem_insert_binding hm with rfl | hmr
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ hmr)

private lemma mem_sort_bindings {x : Binding} :
    ∀ {bs : List Binding}, x ∈ sort_bindings bs → x ∈ bs
  | [], h => by simp [sort_bindings] at h
  | b :: rest, h => by
    simp only [sort_bindings] at h
    rcases mem_insert_binding h with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_sort_bindings hm)

private lemma mem_trim_vars {e : Expr} {x : Binding} :
    ∀ {seen : List Semantics.Id} {vars : List Binding}, x ∈ trim_vars e seen vars → x ∈ vars
  | _, [], h => by simp [trim_vars] at h
  | seen, .Binding y v :: rest, h => by
    simp only [trim_vars] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_trim_vars hm)
    · exact List.mem_cons_of_mem _ (mem_trim_vars h)

private lemma envSafe_capture {FS : Semantics.Id → Prop} {env : Env} {e : Expr}
    (henv : EnvSafe FS env) : EnvSafe FS (capture env e) := by
  cases env with
  | Env tys vars =>
    intro p hp
    simp only [capture, env_vars] at hp
    exact henv p (mem_trim_vars (mem_sort_bindings hp))

private lemma valSafe_select_field {FS : Semantics.Id → Prop} :
    ∀ {fs : List Param} {vs : List Value} {sel : Semantics.Id} {v : Value},
      (∀ w ∈ vs, ValSafe FS w) → select_field fs vs sel = .Ok v → ValSafe FS v
  | .Param fn _ :: fs, w :: vs, sel, v, hvs, h => by
    simp only [select_field] at h
    split at h
    · cases h; exact hvs w List.mem_cons_self
    · exact valSafe_select_field (fun z hz => hvs z (List.mem_cons_of_mem _ hz)) h
  | [], [], _, _, _, h | [], _ :: _, _, _, _, h | .Param _ _ :: _, [], _, _, _, h => by
    simp [select_field] at h

private lemma valSafe_set_insert {O : Oracle} (_hO : O.Sound) {P : Program} {FS : Semantics.Id → Prop}
    {fuel : ℤ} {xs ys : List Value} {v : Value}
    (hxs : ∀ w ∈ xs, ValSafe FS w) (hv : ValSafe FS v)
    (h : set_insert O P fuel xs v = .Ok ys) : ∀ w ∈ ys, ValSafe FS w := by
  simp only [set_insert] at h
  split at h
  · cases h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hm
    · exact hv
    · exact hxs w hm
  · cases hc : O.set_contains P fuel xs v with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h; dsimp only at h
      split at h <;> cases h
      · exact hxs
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hm
        · exact hv
        · exact hxs w hm

private lemma valSafe_set_insert_all {O : Oracle} (hO : O.Sound) {P : Program} {FS : Semantics.Id → Prop}
    {fuel : ℤ} :
    ∀ {acc xs ys : List Value},
      (∀ w ∈ acc, ValSafe FS w) → (∀ w ∈ xs, ValSafe FS w) →
      set_insert_all O P fuel acc xs = .Ok ys → ∀ w ∈ ys, ValSafe FS w
  | acc, [], ys, hacc, _, h => by simp [set_insert_all] at h; subst ys; exact hacc
  | acc, x :: xs, ys, hacc, hxs, h => by
    simp only [set_insert_all] at h
    cases hi : set_insert O P fuel acc x with
    | Stuck => rw [hi] at h; cases h
    | OutOfFuel => rw [hi] at h; cases h
    | Ok acc2 =>
      rw [hi] at h
      exact valSafe_set_insert_all hO (valSafe_set_insert hO hacc (hxs x List.mem_cons_self) hi)
        (fun w hw => hxs w (List.mem_cons_of_mem _ hw)) h

private lemma valSafe_set_filter {O : Oracle} (hO : O.Sound) {P : Program} {FS : Semantics.Id → Prop}
    {fuel : ℤ} {keep : Bool} :
    ∀ {xs ys zs : List Value},
      (∀ w ∈ xs, ValSafe FS w) →
      set_filter O P fuel xs ys keep = .Ok zs → ∀ w ∈ zs, ValSafe FS w
  | [], ys, zs, _, h => by simp [set_filter] at h; subst zs; intro _ hm; cases hm
  | x :: xs, ys, zs, hxs, h => by
    simp only [set_filter] at h
    cases hc : O.set_contains P fuel ys x with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h; dsimp only at h
      cases hf : set_filter O P fuel xs ys keep with
      | Stuck => rw [hf] at h; cases h
      | OutOfFuel => rw [hf] at h; cases h
      | Ok rest =>
        rw [hf] at h; dsimp only at h
        have hrest := valSafe_set_filter hO (fun w hw => hxs w (List.mem_cons_of_mem _ hw)) hf
        split at h
        · simp only [Result.Ok.injEq] at h; subst zs
          intro w hw
          rcases List.mem_cons.mp hw with hweq | hm
          · rw [hweq]; exact hxs x List.mem_cons_self
          · exact hrest w hm
        · simp only [Result.Ok.injEq] at h; subst zs
          exact hrest

private lemma valSafe_bag_remove {O : Oracle} (_hO : O.Sound) {P : Program} {FS : Semantics.Id → Prop}
    {fuel : ℤ} {v : Value} :
    ∀ {xs ys : List BagEntry},
      (∀ e ∈ xs, ValSafe FS (bagEntryK e)) →
      bag_remove O P fuel xs v = .Ok ys → ∀ e ∈ ys, ValSafe FS (bagEntryK e)
  | [], ys, _, h => by simp [bag_remove] at h; subst ys; intro _ hm; cases hm
  | .BagEntry k n :: xs, ys, hxs, h => by
    simp only [bag_remove] at h
    cases hv : O.value_eq P fuel k v with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h; dsimp only at h
      split at h
      · cases h; exact fun e he => hxs e (List.mem_cons_of_mem _ he)
      · cases hr : bag_remove O P fuel xs v with
        | Stuck => rw [hr] at h; cases h
        | OutOfFuel => rw [hr] at h; cases h
        | Ok rest =>
          rw [hr] at h; cases h
          have hrest := valSafe_bag_remove _hO (fun e he => hxs e (List.mem_cons_of_mem _ he)) hr
          intro e he
          rcases List.mem_cons.mp he with hweq | hm
          · rw [hweq]; exact hxs (.BagEntry k n) List.mem_cons_self
          · exact hrest e hm

private lemma valSafe_bag_set {O : Oracle} (hO : O.Sound) {P : Program} {FS : Semantics.Id → Prop}
    {fuel n : ℤ} {v : Value} {xs ys : List BagEntry}
    (hxs : ∀ e ∈ xs, ValSafe FS (bagEntryK e)) (hv : ValSafe FS v)
    (h : bag_set O P fuel xs v n = .Ok ys) : ∀ e ∈ ys, ValSafe FS (bagEntryK e) := by
  simp only [bag_set] at h
  cases hr : bag_remove O P fuel xs v with
  | Stuck => rw [hr] at h; cases h
  | OutOfFuel => rw [hr] at h; cases h
  | Ok rest =>
    rw [hr] at h; dsimp only at h
    have hrest := valSafe_bag_remove hO hxs hr
    split at h <;> cases h
    · intro e he
      rcases List.mem_cons.mp he with rfl | hm
      · exact hv
      · exact hrest e hm
    · exact hrest

private lemma valSafe_bag_add_all {O : Oracle} (hO : O.Sound) {P : Program} {FS : Semantics.Id → Prop}
    {fuel : ℤ} :
    ∀ {xs ys zs : List BagEntry},
      (∀ e ∈ xs, ValSafe FS (bagEntryK e)) → (∀ e ∈ ys, ValSafe FS (bagEntryK e)) →
      bag_add_all O P fuel xs ys = .Ok zs → ∀ e ∈ zs, ValSafe FS (bagEntryK e)
  | xs, [], zs, hxs, _, h => by simp [bag_add_all] at h; subst zs; exact hxs
  | xs, .BagEntry k n :: ys, zs, hxs, hys, h => by
    simp only [bag_add_all] at h
    cases hg : O.bag_get P fuel xs k with
    | Stuck => rw [hg] at h; cases h
    | OutOfFuel => rw [hg] at h; cases h
    | Ok m =>
      rw [hg] at h; dsimp only at h
      cases hs : bag_set O P fuel xs k (m + n) with
      | Stuck => rw [hs] at h; cases h
      | OutOfFuel => rw [hs] at h; cases h
      | Ok acc =>
        rw [hs] at h; dsimp only at h
        exact valSafe_bag_add_all hO
          (valSafe_bag_set hO hxs (hys (.BagEntry k n) List.mem_cons_self) hs)
          (fun e he => hys e (List.mem_cons_of_mem _ he)) h

private lemma valSafe_bag_merge {O : Oracle} (hO : O.Sound) {P : Program} {FS : Semantics.Id → Prop}
    {fuel : ℤ} {op : BagOp} :
    ∀ {acc xs ys zs : List BagEntry},
      (∀ e ∈ acc, ValSafe FS (bagEntryK e)) → (∀ e ∈ xs, ValSafe FS (bagEntryK e)) →
      bag_merge O P fuel op acc xs ys = .Ok zs → ∀ e ∈ zs, ValSafe FS (bagEntryK e)
  | acc, [], ys, zs, hacc, _, h => by simp [bag_merge] at h; subst zs; exact hacc
  | acc, .BagEntry k n :: xs, ys, zs, hacc, hxs, h => by
    simp only [bag_merge] at h
    cases hg : O.bag_get P fuel ys k with
    | Stuck => rw [hg] at h; cases h
    | OutOfFuel => rw [hg] at h; cases h
    | Ok m =>
      rw [hg] at h; dsimp only at h
      cases hs : bag_set O P fuel acc k (bag_combine op n m) with
      | Stuck => rw [hs] at h; cases h
      | OutOfFuel => rw [hs] at h; cases h
      | Ok acc2 =>
        rw [hs] at h; dsimp only at h
        exact valSafe_bag_merge hO
          (valSafe_bag_set hO hacc (hxs (.BagEntry k n) List.mem_cons_self) hs)
          (fun e he => hxs e (List.mem_cons_of_mem _ he)) h

private lemma valSafe_map_get {O : Oracle} (hO : O.Sound) {P : Program} {FS : Semantics.Id → Prop}
    {fuel : ℤ} {k d v : Value} :
    ∀ {xs : List MapEntry},
      (∀ e ∈ xs, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e)) → ValSafe FS d →
      O.map_get P fuel xs k d = .Ok v → ValSafe FS v
  | [], _, hd, h => by rw [hO.map_get] at h; cases h; exact hd
  | .MapEntry x w :: xs, hxs, hd, h => by
    rw [hO.map_get] at h; dsimp only at h
    cases hv : O.value_eq P fuel x k with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h; dsimp only at h
      cases same
      · exact valSafe_map_get hO (fun e he => hxs e (List.mem_cons_of_mem _ he)) hd h
      · split at h
        · cases h; exact (hxs (.MapEntry x w) List.mem_cons_self).2
        · rename_i hne; simp at hne

private lemma valSafe_map_remove {O : Oracle} (hO : O.Sound) {P : Program} {FS : Semantics.Id → Prop}
    {fuel : ℤ} {k : Value} :
    ∀ {xs ys : List MapEntry},
      (∀ e ∈ xs, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e)) →
      map_remove O P fuel xs k = .Ok ys →
      ∀ e ∈ ys, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e)
  | [], ys, _, h => by simp [map_remove] at h; subst ys; intro _ hm; cases hm
  | .MapEntry x w :: xs, ys, hxs, h => by
    simp only [map_remove] at h
    cases hv : O.value_eq P fuel x k with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h; dsimp only at h
      split at h
      · cases h; exact fun e he => hxs e (List.mem_cons_of_mem _ he)
      · cases hr : map_remove O P fuel xs k with
        | Stuck => rw [hr] at h; cases h
        | OutOfFuel => rw [hr] at h; cases h
        | Ok rest =>
          rw [hr] at h; cases h
          have hrest := valSafe_map_remove hO (fun e he => hxs e (List.mem_cons_of_mem _ he)) hr
          intro e he
          rcases List.mem_cons.mp he with rfl | hm
          · exact hxs (.MapEntry x w) List.mem_cons_self
          · exact hrest e hm

private lemma valSafe_map_put {O : Oracle} (hO : O.Sound) {P : Program} {FS : Semantics.Id → Prop}
    {fuel : ℤ} {k v : Value} {xs ys : List MapEntry}
    (hxs : ∀ e ∈ xs, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e))
    (hk : ValSafe FS k) (hv : ValSafe FS v) (h : map_put O P fuel xs k v = .Ok ys) :
    ∀ e ∈ ys, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e) := by
  simp only [map_put] at h
  cases hr : map_remove O P fuel xs k with
  | Stuck => rw [hr] at h; cases h
  | OutOfFuel => rw [hr] at h; cases h
  | Ok rest =>
    rw [hr] at h; cases h
    have hrest := valSafe_map_remove hO hxs hr
    intro e he
    rcases List.mem_cons.mp he with rfl | hm
    · exact ⟨hk, hv⟩
    · exact hrest e hm

private lemma valSafe_map_without {O : Oracle} (hO : O.Sound) {P : Program} {FS : Semantics.Id → Prop}
    {fuel : ℤ} :
    ∀ {xs : List MapEntry} {ks : List Value} {zs : List MapEntry},
      (∀ e ∈ xs, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e)) →
      map_without O P fuel xs ks = .Ok zs →
      ∀ e ∈ zs, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e)
  | [], ks, zs, _, h => by simp [map_without] at h; subst zs; intro _ hm; cases hm
  | .MapEntry k v :: rest, ks, zs, hxs, h => by
    simp only [map_without] at h
    cases hc : O.set_contains P fuel ks k with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h; dsimp only at h
      cases hr : map_without O P fuel rest ks with
      | Stuck => rw [hr] at h; cases h
      | OutOfFuel => rw [hr] at h; cases h
      | Ok ys =>
        rw [hr] at h; dsimp only at h
        have hrest := valSafe_map_without hO (fun e he => hxs e (List.mem_cons_of_mem _ he)) hr
        split at h <;> cases h
        · exact hrest
        · intro e he
          rcases List.mem_cons.mp he with rfl | hm
          · exact hxs (.MapEntry k v) List.mem_cons_self
          · exact hrest e hm

private lemma valSafe_map_take {O : Oracle} (hO : O.Sound) {P : Program} {FS : Semantics.Id → Prop}
    {fuel : ℤ} {d : Value} :
    ∀ {acc xs zs : List MapEntry} {ks : List Value},
      (∀ e ∈ acc, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e)) →
      (∀ e ∈ xs, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e)) →
      (∀ w ∈ ks, ValSafe FS w) → ValSafe FS d →
      map_take O P fuel acc ks xs d = .Ok zs →
      ∀ e ∈ zs, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e)
  | acc, xs, zs, [], hacc, _, _, _, h => by simp [map_take] at h; subst zs; exact hacc
  | acc, xs, zs, k :: ks, hacc, hxs, hks, hd, h => by
    simp only [map_take] at h
    cases hg : O.map_get P fuel xs k d with
    | Stuck => rw [hg] at h; cases h
    | OutOfFuel => rw [hg] at h; cases h
    | Ok v =>
      rw [hg] at h; dsimp only at h
      have hv := valSafe_map_get hO hxs hd hg
      cases hp : map_put O P fuel acc k v with
      | Stuck => rw [hp] at h; cases h
      | OutOfFuel => rw [hp] at h; cases h
      | Ok acc2 =>
        rw [hp] at h; dsimp only at h
        exact valSafe_map_take hO
          (valSafe_map_put hO hacc (hks k List.mem_cons_self) hv hp)
          hxs (fun w hw => hks w (List.mem_cons_of_mem _ hw)) hd h

private lemma lookup_fun_id :
    ∀ {fs : List FunDef} {f fid : Semantics.Id} {ftps ps b},
      lookup_fun fs f = .Ok (.FunDef fid ftps ps b) → f = fid
  | [], _, _, _, _, _, h => by simp [lookup_fun] at h
  | .FunDef g _ _ _ :: _, f, _, _, _, _, h => by
    simp only [lookup_fun] at h; split at h
    · cases h; assumption
    · exact lookup_fun_id h

private lemma lookup_ctor_id :
    ∀ {cs : List Constructor} {c cid s fs},
      lookup_ctor cs c = .Ok (.Constructor cid s fs) → c = cid
  | [], _, _, _, _, h => by simp [lookup_ctor] at h
  | .Constructor g _ _ :: _, c, _, _, _, h => by
    simp only [lookup_ctor] at h; split at h
    · cases h; assumption
    · exact lookup_ctor_id h

private lemma lookup_sort_id :
    ∀ {ss : List ADTSort} {s sid stps invOpt eqOpt},
      lookup_sort ss s = .Ok (.Sort sid stps invOpt eqOpt) → s = sid
  | [], _, _, _, _, _, h => by simp [lookup_sort] at h
  | .Sort g _ _ _ :: _, s, _, _, _, _, h => by
    simp only [lookup_sort] at h; split at h
    · cases h; assumption
    · exact lookup_sort_id h

private lemma valSafe_real {FS : Semantics.Id → Prop} {n d : ℤ} {v : Value}
    (h : real n d = .Ok v) : ValSafe FS v := by
  simp only [real] at h; split at h <;> cases h; simp only [ValSafe]

private lemma valSafe_arith_plus {FS : Semantics.Id → Prop} {a b v : Value}
    (h : arith_plus a b = .Ok v) : ValSafe FS v := by
  cases a <;> cases b <;> simp [arith_plus] at h
  · cases h; simp only [ValSafe]
  · exact valSafe_real h
  · split at h <;> cases h; simp only [bv, ValSafe]

private lemma valSafe_arith_minus {FS : Semantics.Id → Prop} {a b v : Value}
    (h : arith_minus a b = .Ok v) : ValSafe FS v := by
  cases a <;> cases b <;> simp [arith_minus] at h
  · cases h; simp only [ValSafe]
  · exact valSafe_real h
  · split at h <;> cases h; simp only [bv, ValSafe]

private lemma valSafe_arith_times {FS : Semantics.Id → Prop} {a b v : Value}
    (h : arith_times a b = .Ok v) : ValSafe FS v := by
  cases a <;> cases b <;> simp [arith_times] at h
  · cases h; simp only [ValSafe]
  · exact valSafe_real h
  · split at h <;> cases h; simp only [bv, ValSafe]

private lemma valSafe_bv {FS : Semantics.Id → Prop} {s : Bool} {w x : ℤ} :
    ValSafe FS (bv s w x) := by simp only [bv, ValSafe]

private lemma valSafe_arith_div {FS : Semantics.Id → Prop} {a b v : Value}
    (h : arith_div a b = .Ok v) : ValSafe FS v := by
  cases a with
  | IntV x => cases b with
    | IntV y => simp only [arith_div] at h; split at h <;> cases h; simp only [ValSafe]
    | _ => simp [arith_div] at h
  | RealV n d => cases b with
    | RealV m e => simp only [arith_div] at h; split at h; cases h; exact valSafe_real h
    | _ => simp [arith_div] at h
  | BVV s w x => cases b with
    | BVV t u y =>
      simp only [arith_div] at h
      split at h; swap; cases h
      dsimp only at h
      split at h
      · split at h <;> cases h <;> exact valSafe_bv
      · cases h; exact valSafe_bv
    | _ => simp [arith_div] at h
  | _ => simp [arith_div] at h

private lemma valSafe_arith_rem {FS : Semantics.Id → Prop} {a b v : Value}
    (h : arith_rem a b = .Ok v) : ValSafe FS v := by
  cases a with
  | IntV x => cases b with
    | IntV y => simp only [arith_rem] at h; split at h <;> cases h; simp only [ValSafe]
    | _ => simp [arith_rem] at h
  | BVV s w x => cases b with
    | BVV t u y =>
      simp only [arith_rem] at h
      split at h; swap; cases h
      dsimp only at h
      split at h
      · cases h; simp only [ValSafe]
      · cases h; exact valSafe_bv
    | _ => simp [arith_rem] at h
  | _ => simp [arith_rem] at h

private lemma valSafe_arith_mod {FS : Semantics.Id → Prop} {a b v : Value}
    (h : arith_mod a b = .Ok v) : ValSafe FS v := by
  cases a with
  | IntV x => cases b with
    | IntV y => simp only [arith_mod] at h; split at h <;> cases h; simp only [ValSafe]
    | _ => simp [arith_mod] at h
  | BVV s w x => cases b with
    | BVV t u y =>
      simp only [arith_mod] at h
      split at h; swap; cases h
      dsimp only at h
      split at h
      · cases h; simp only [ValSafe]
      · dsimp only at h; cases h; exact valSafe_bv
    | _ => simp [arith_mod] at h
  | _ => simp [arith_mod] at h

private lemma valSafe_arith_neg {FS : Semantics.Id → Prop} {a v : Value}
    (h : arith_neg a = .Ok v) : ValSafe FS v := by
  cases a <;> simp only [arith_neg] at h <;> cases h <;> simp only [bv, ValSafe]

private lemma valSafe_bit_op {FS : Semantics.Id → Prop} (op : BitOp) (s : Bool) (w x y : ℤ) :
    ValSafe FS (bit_op op s w x y) := by
  cases op <;> simp only [bit_op, bv, ValSafe]

private lemma valSafe_bv_binary {FS : Semantics.Id → Prop} {op : BitOp} {a b v : Value}
    (h : bv_binary op a b = .Ok v) : ValSafe FS v := by
  cases a with
  | BVV s w x =>
    cases b with
    | BVV t u y =>
      simp only [bv_binary] at h; split at h <;> cases h; exact valSafe_bit_op op s w x y
    | _ => simp [bv_binary] at h
  | _ => simp [bv_binary] at h

private lemma valSafe_fp_rel {FS : Semantics.Id → Prop} {rel : FPRel} {a b v : Value}
    (h : fp_rel rel a b = .Ok v) : ValSafe FS v := by
  cases a with
  | FPV e s x =>
    cases b with
    | FPV e2 s2 y =>
      simp only [fp_rel] at h
      split at h; swap; cases h
      split at h
      · cases h; simp only [ValSafe]
      · cases rel <;> cases h <;> simp only [ValSafe]
    | _ => simp [fp_rel] at h
  | _ => simp [fp_rel] at h

private lemma valSafe_fp_binary {FS : Semantics.Id → Prop} {op : FPOp} {rm : RoundingMode} {a b v : Value}
    (h : fp_binary op rm a b = .Ok v) : ValSafe FS v := by
  cases a with
  | FPV e s x =>
    cases b with
    | FPV e2 s2 y =>
      simp only [fp_binary] at h; split at h <;> cases h; simp only [ValSafe]
    | _ => simp [fp_binary] at h
  | _ => simp [fp_binary] at h

private lemma valSafe_fp_class {FS : Semantics.Id → Prop} {k : FPClass} {a v : Value}
    (h : fp_class k a = .Ok v) : ValSafe FS v := by
  cases a with
  | FPV e s x => cases k <;> simp only [fp_class] at h <;> cases h <;> simp only [ValSafe]
  | _ => simp [fp_class] at h

private lemma eval_with_eq_unguarded_aux {O : Oracle} (hO : O.Sound) {qa : Question → Bool}
    {P : Program} {FS : Semantics.Id → Prop} (hP : ProgSafe P FS) :
    ∀ (F : ℕ),
      (∀ (g : Bool) (fuel : ℤ) (env : Env) (e : Expr),
        fuel.toNat ≤ F → EnvSafe FS env →
        exprNoPropAssume e = true → exprNoUninterp e = true → ExprCallsSafe FS e →
        eval_with O qa P g fuel env e = eval_with O qa P false fuel env e ∧
          ∀ v, eval_with O qa P false fuel env e = .Ok v → ValSafe FS v) ∧
      (∀ (g : Bool) (fuel : ℤ) (f : Semantics.Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value),
        fuel.toNat ≤ F → FS f → (∀ v ∈ vs, ValSafe FS v) →
        call_with O qa P g fuel f tps tenv vs = call_with O qa P false fuel f tps tenv vs ∧
          ∀ v, call_with O qa P false fuel f tps tenv vs = .Ok v → ValSafe FS v) ∧
      (∀ (g : Bool) (fuel : ℤ) (fn : Value) (vs : List Value),
        fuel.toNat ≤ F → ValSafe FS fn → (∀ v ∈ vs, ValSafe FS v) →
        apply_with O qa P g fuel fn vs = apply_with O qa P false fuel fn vs ∧
          ∀ v, apply_with O qa P false fuel fn vs = .Ok v → ValSafe FS v)
  | F => by
    have ihPrev : ∀ (m : ℕ), m < F →
        (∀ (g : Bool) (fuel : ℤ) (env : Env) (e : Expr),
          fuel.toNat ≤ m → EnvSafe FS env →
          exprNoPropAssume e = true → exprNoUninterp e = true → ExprCallsSafe FS e →
          eval_with O qa P g fuel env e = eval_with O qa P false fuel env e ∧
            ∀ v, eval_with O qa P false fuel env e = .Ok v → ValSafe FS v) :=
      fun m hm => (eval_with_eq_unguarded_aux hO hP m).1
    have hCall : ∀ (g : Bool) (fuel : ℤ) (f : Semantics.Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value),
        fuel.toNat ≤ F → FS f → (∀ v ∈ vs, ValSafe FS v) →
        call_with O qa P g fuel f tps tenv vs = call_with O qa P false fuel f tps tenv vs ∧
          ∀ v, call_with O qa P false fuel f tps tenv vs = .Ok v → ValSafe FS v := by
      intro g fuel f tps tenv vs hfuel hf hvs
      rw [call_with, call_with]
      by_cases hle : fuel ≤ 0
      · simp [hle]
      · simp only [hle, ↓reduceDIte]
        have hlt : (fuel - 1).toNat < F := by omega
        cases P with
        | Program fs cs ss is eq fts =>
          cases hlu : lookup_fun fs f with
          | Stuck => simp
          | OutOfFuel => simp
          | Ok fd =>
            dsimp only
            cases fd with
            | FunDef fid ftparams params body =>
              cases hba : bind_all params vs with
              | Stuck => simp
              | OutOfFuel => simp
              | Ok bs =>
                dsimp only
                have hfb := by
                  rcases lookup_fun_id hlu with rfl
                  exact hP.1 f ftparams params body hf (by simp only [funsOf]; exact hlu)
                have henv : EnvSafe FS (.Env (bind_types ftparams tps tenv) bs) :=
                  fun p hp => envSafe_of_bind_all hvs hba p hp
                exact ihPrev (fuel - 1).toNat hlt g (fuel - 1) (.Env (bind_types ftparams tps tenv) bs) body
                  (le_refl _) henv hfb.1 hfb.2.1 hfb.2.2
    have hApply : ∀ (g : Bool) (fuel : ℤ) (fn : Value) (vs : List Value),
        fuel.toNat ≤ F → ValSafe FS fn → (∀ v ∈ vs, ValSafe FS v) →
        apply_with O qa P g fuel fn vs = apply_with O qa P false fuel fn vs ∧
          ∀ v, apply_with O qa P false fuel fn vs = .Ok v → ValSafe FS v := by
      intro g fuel fn vs hfuel hfn hvs
      cases fn with
      | ClosureV ps body cenv =>
        cases cenv with
        | Env tys vars =>
          rw [apply_with, apply_with]
          by_cases hle : fuel ≤ 0
          · simp [hle]
          · simp only [hle, ↓reduceDIte]
            have hlt : (fuel - 1).toNat < F := by omega
            cases hba : bind_all (param_ids ps) vs with
            | Stuck => simp
            | OutOfFuel => simp
            | Ok bs =>
              dsimp only
              simp only [ValSafe] at hfn
              have henv : EnvSafe FS (.Env tys (append_env bs vars)) :=
                envSafe_append (envSafe_of_bind_all hvs hba) hfn.2.2.2
              exact ihPrev (fuel - 1).toNat hlt g (fuel - 1) (.Env tys (append_env bs vars)) body
                (le_refl _) henv hfn.1 hfn.2.1 hfn.2.2.1
      | _ => simp [apply_with]
    have hEval : ∀ (g : Bool) (fuel : ℤ) (env : Env) (e : Expr),
        fuel.toNat ≤ F → EnvSafe FS env →
        exprNoPropAssume e = true → exprNoUninterp e = true → ExprCallsSafe FS e →
        eval_with O qa P g fuel env e = eval_with O qa P false fuel env e ∧
          ∀ v, eval_with O qa P false fuel env e = .Ok v → ValSafe FS v := by
      intro g fuel env e hfuel henv hnp hnu hcs
      have step : ∀ (g : Bool) (env : Env) (e : Expr),
          EnvSafe FS env → exprNoPropAssume e = true → exprNoUninterp e = true → ExprCallsSafe FS e →
          eval_with O qa P g fuel env e = eval_with O qa P false fuel env e ∧
            ∀ v, eval_with O qa P false fuel env e = .Ok v → ValSafe FS v := by
        intro g env e henv hnp hnu hcs
        have hevalList : ∀ (env' : Env) (es : List Expr),
            exprsNoPropAssume es = true → exprsNoUninterp es = true → ExprsCallsSafe FS es →
            (∀ e' ∈ es, sizeOf e' < sizeOf es + 1 →
              exprNoPropAssume e' = true → exprNoUninterp e' = true → ExprCallsSafe FS e' →
              eval_with O qa P g fuel env' e' = eval_with O qa P false fuel env' e' ∧
                ∀ v, eval_with O qa P false fuel env' e' = .Ok v → ValSafe FS v) →
            eval_list_with O qa P g fuel env' es = eval_list_with O qa P false fuel env' es ∧
              ∀ vs, eval_list_with O qa P false fuel env' es = .Ok vs → ∀ w ∈ vs, ValSafe FS w := by
          intro env' es
          induction es with
          | nil =>
            intro _ _ _ _
            rw [eval_list_with, eval_list_with]
            refine ⟨rfl, fun vs h => by cases h; intro _ hm; cases hm⟩
          | cons e1 rest ihL =>
            intro hn1 hu1 hc1 hsub
            simp only [exprsNoPropAssume, exprsNoUninterp, ExprsCallsSafe, Bool.and_eq_true] at hn1 hu1 hc1
            have h1 := hsub e1 List.mem_cons_self (by simp +arith) hn1.1 hu1.1 hc1.1
            have hr := ihL hn1.2 hu1.2 hc1.2 fun e' hm hs hn hu hc =>
              hsub e' (List.mem_cons_of_mem _ hm) (Nat.lt_trans hs (by simp +arith)) hn hu hc
            rw [eval_list_with, eval_list_with, h1.1]
            constructor
            · cases eval_with O qa P false fuel env' e1 <;> simp [hr.1]
            · intro vs h
              cases he1 : eval_with O qa P false fuel env' e1 with
              | Stuck => rw [he1] at h; cases h
              | OutOfFuel => rw [he1] at h; cases h
              | Ok v1 =>
                rw [he1] at h
                cases hrl : eval_list_with O qa P false fuel env' rest with
                | Stuck => rw [hrl] at h; cases h
                | OutOfFuel => rw [hrl] at h; cases h
                | Ok vs' =>
                  rw [hrl] at h; simp only [Result.Ok.injEq] at h; subst vs
                  intro w hw
                  rcases List.mem_cons.mp hw with hweq | hwm
                  · rw [hweq]; exact h1.2 v1 he1
                  · exact hr.2 vs' hrl w hwm
        have aux : ∀ (N : ℕ) (e : Expr) (env : Env),
            sizeOf e ≤ N → EnvSafe FS env →
            exprNoPropAssume e = true → exprNoUninterp e = true → ExprCallsSafe FS e →
            eval_with O qa P g fuel env e = eval_with O qa P false fuel env e ∧
              ∀ v, eval_with O qa P false fuel env e = .Ok v → ValSafe FS v := by
          intro N
          induction N with
          | zero => intro e _ hsz; cases e <;> simp +arith at hsz
          | succ N ih =>
            intro e env hsz henv hnp hnu hcs
            have recE : ∀ {e' : Expr} {env' : Env}, sizeOf e' < sizeOf e → EnvSafe FS env' →
                exprNoPropAssume e' = true → exprNoUninterp e' = true → ExprCallsSafe FS e' →
                eval_with O qa P g fuel env' e' = eval_with O qa P false fuel env' e' ∧
                  ∀ v, eval_with O qa P false fuel env' e' = .Ok v → ValSafe FS v :=
              fun hs => ih _ _ (by omega)
            have recBool : ∀ {e' : Expr}, sizeOf e' < sizeOf e →
                exprNoPropAssume e' = true → exprNoUninterp e' = true → ExprCallsSafe FS e' →
                eval_bool_with O qa P g fuel env e' = eval_bool_with O qa P false fuel env e' := by
              intro e' hs hn hu hc
              rw [eval_bool_with, eval_bool_with, (recE hs henv hn hu hc).1]
            have recInt : ∀ {e' : Expr}, sizeOf e' < sizeOf e →
                exprNoPropAssume e' = true → exprNoUninterp e' = true → ExprCallsSafe FS e' →
                eval_int_with O qa P g fuel env e' = eval_int_with O qa P false fuel env e' := by
              intro e' hs hn hu hc
              rw [eval_int_with, eval_int_with, (recE hs henv hn hu hc).1]
            have recStr : ∀ {e' : Expr}, sizeOf e' < sizeOf e →
                exprNoPropAssume e' = true → exprNoUninterp e' = true → ExprCallsSafe FS e' →
                eval_string_with O qa P g fuel env e' = eval_string_with O qa P false fuel env e' := by
              intro e' hs hn hu hc
              rw [eval_string_with, eval_string_with, (recE hs henv hn hu hc).1]
            have recRm : ∀ {e' : Expr}, sizeOf e' < sizeOf e →
                exprNoPropAssume e' = true → exprNoUninterp e' = true → ExprCallsSafe FS e' →
                eval_rm_with O qa P g fuel env e' = eval_rm_with O qa P false fuel env e' := by
              intro e' hs hn hu hc
              rw [eval_rm_with, eval_rm_with, (recE hs henv hn hu hc).1]
            have recSet : ∀ {e' : Expr}, sizeOf e' < sizeOf e →
                exprNoPropAssume e' = true → exprNoUninterp e' = true → ExprCallsSafe FS e' →
                eval_set_with O qa P g fuel env e' = eval_set_with O qa P false fuel env e' ∧
                  ∀ v, eval_set_with O qa P false fuel env e' = .Ok v → ValSafe FS v := by
              intro e' hs hn hu hc
              have h1 := recE hs henv hn hu hc
              rw [eval_set_with, eval_set_with, h1.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases he : eval_with O qa P false fuel env e' with
              | Stuck => rw [he] at h; cases h
              | OutOfFuel => rw [he] at h; cases h
              | Ok w =>
                rw [he] at h
                cases w with
                | SetV _ _ => cases h; exact h1.2 _ he
                | _ => cases h
            have recBag : ∀ {e' : Expr}, sizeOf e' < sizeOf e →
                exprNoPropAssume e' = true → exprNoUninterp e' = true → ExprCallsSafe FS e' →
                eval_bag_with O qa P g fuel env e' = eval_bag_with O qa P false fuel env e' ∧
                  ∀ v, eval_bag_with O qa P false fuel env e' = .Ok v → ValSafe FS v := by
              intro e' hs hn hu hc
              have h1 := recE hs henv hn hu hc
              rw [eval_bag_with, eval_bag_with, h1.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases he : eval_with O qa P false fuel env e' with
              | Stuck => rw [he] at h; cases h
              | OutOfFuel => rw [he] at h; cases h
              | Ok w =>
                rw [he] at h
                cases w with
                | BagV _ _ => cases h; exact h1.2 _ he
                | _ => cases h
            cases e with
            | PropAssume _ _ => simp [exprNoPropAssume] at hnp
            | UninterpretedCall _ _ _ => simp [exprNoUninterp] at hnu
            | Error => rw [eval_with, eval_with]; exact ⟨rfl, fun _ h => by cases h⟩
            | Variable x =>
              rw [eval_with, eval_with]
              exact ⟨rfl, fun v h => valSafe_lookup_var henv h⟩
            | IntegerLiteral _ | BooleanLiteral _ | UnitLiteral | CharLiteral _ | BVLiteral _ _ _
            | FPLiteral _ _ _ | StringLiteral _ | RoundNearestTiesToEven | RoundNearestTiesToAway
            | RoundTowardPositive | RoundTowardNegative | RoundTowardZero =>
              rw [eval_with, eval_with]
              exact ⟨rfl, fun v h => by cases h; simp only [ValSafe]⟩
            | FractionLiteral n d =>
              rw [eval_with, eval_with]
              refine ⟨rfl, fun v h => ?_⟩
              simp only [real] at h
              split at h <;> cases h <;> simp only [ValSafe]
            | Lambda ps b =>
              rw [eval_with, eval_with]
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              refine ⟨rfl, fun v h => ?_⟩
              cases h
              simp only [ValSafe]
              exact ⟨hnp, hnu, hcs, envSafe_capture henv⟩
            | Forall _ _ | PropAnd _ | PropOr _ | PropImplies _ _ | PropNot _
            | PropEquals _ _ | PropIf _ _ _ | ExtEquals _ _ | ExtElementOfSet _ _ | ExtSubsetOf _ _ =>
              rw [eval_with, eval_with]
              exact ⟨rfl, fun v h => by cases h; simp only [ValSafe]⟩
            | Assume p b =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hp := recBool (by simp +arith) hnp.1 hnu.1 hcs.1
              have hb := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hp]
              constructor
              · cases eval_bool_with O qa P false fuel env p with
                | Stuck => rfl
                | OutOfFuel => rfl
                | Ok bv => by_cases hbv : bv = true <;> simp [hbv, hb.1]
              · intro v h
                cases hpe : eval_bool_with O qa P false fuel env p with
                | Stuck => rw [hpe] at h; cases h
                | OutOfFuel => rw [hpe] at h; cases h
                | Ok bv =>
                  rw [hpe] at h; by_cases hbv : bv = true
                  · simp only [hbv, ↓reduceDIte] at h; exact hb.2 v h
                  · simp only [hbv, ↓reduceDIte] at h; cases h
            | Let x ve be =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hv := recE (by simp +arith) henv hnp.1 hnu.1 hcs.1
              rw [eval_with, eval_with, hv.1]
              constructor
              · cases hve : eval_with O qa P false fuel env ve with
                | Stuck => rfl
                | OutOfFuel => rfl
                | Ok w => exact (recE (by simp +arith) (envSafe_bind henv (hv.2 w hve)) hnp.2 hnu.2 hcs.2).1
              · intro v h
                cases hve : eval_with O qa P false fuel env ve with
                | Stuck => rw [hve] at h; cases h
                | OutOfFuel => rw [hve] at h; cases h
                | Ok w =>
                  rw [hve] at h
                  exact (recE (by simp +arith) (envSafe_bind henv (hv.2 w hve)) hnp.2 hnu.2 hcs.2).2 v h
            | IfExpr c t f =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hc := recBool (by simp +arith) hnp.1.1 hnu.1.1 hcs.1
              have ht := recE (by simp +arith) henv hnp.1.2 hnu.1.2 hcs.2.1
              have hf := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2.2
              rw [eval_with, eval_with, hc]
              constructor
              · cases eval_bool_with O qa P false fuel env c with
                | Stuck => rfl
                | OutOfFuel => rfl
                | Ok bv => by_cases hbv : bv = true <;> simp [hbv, ht.1, hf.1]
              · intro v h
                cases hce : eval_bool_with O qa P false fuel env c with
                | Stuck => rw [hce] at h; cases h
                | OutOfFuel => rw [hce] at h; cases h
                | Ok bv =>
                  rw [hce] at h; by_cases hbv : bv = true
                  · simp only [hbv, ↓reduceDIte] at h; exact ht.2 v h
                  · simp only [hbv, ↓reduceDIte] at h; exact hf.2 v h
            | Application fn as =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hfn := recE (by simp +arith) henv hnp.1 hnu.1 hcs.1
              have has := hevalList env as hnp.2 hnu.2 hcs.2 fun e' hm _ hn hu hc =>
                recE (Nat.lt_trans (sizeOf_lt_of_mem_list hm) (by simp +arith)) henv hn hu hc
              rw [eval_with, eval_with, hfn.1, has.1]
              constructor
              · cases hfe : eval_with O qa P false fuel env fn with
                | Stuck => rfl
                | OutOfFuel => rfl
                | Ok f =>
                  cases hase : eval_list_with O qa P false fuel env as with
                  | Stuck => rfl
                  | OutOfFuel => rfl
                  | Ok vs => exact (hApply g fuel f vs hfuel (hfn.2 f hfe) (has.2 vs hase)).1
              · intro v h
                cases hfe : eval_with O qa P false fuel env fn with
                | Stuck => rw [hfe] at h; cases h
                | OutOfFuel => rw [hfe] at h; cases h
                | Ok f =>
                  rw [hfe] at h
                  cases hase : eval_list_with O qa P false fuel env as with
                  | Stuck => rw [hase] at h; cases h
                  | OutOfFuel => rw [hase] at h; cases h
                  | Ok vs =>
                    rw [hase] at h
                    exact (hApply g fuel f vs hfuel (hfn.2 f hfe) (has.2 vs hase)).2 v h
            | FunctionInvocation f tps as =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have has := hevalList env as hnp hnu hcs.2 fun e' hm _ hn hu hc =>
                recE (Nat.lt_trans (sizeOf_lt_of_mem_list hm) (by simp +arith)) henv hn hu hc
              rw [eval_with, eval_with, has.1]
              constructor
              · cases hase : eval_list_with O qa P false fuel env as with
                | Stuck => rfl
                | OutOfFuel => rfl
                | Ok vs => exact (hCall g fuel f tps (env_types env) vs hfuel hcs.1 (has.2 vs hase)).1
              · intro v h
                cases hase : eval_list_with O qa P false fuel env as with
                | Stuck => rw [hase] at h; cases h
                | OutOfFuel => rw [hase] at h; cases h
                | Ok vs =>
                  rw [hase] at h
                  exact (hCall g fuel f tps (env_types env) vs hfuel hcs.1 (has.2 vs hase)).2 v h
            | ADT c tps as =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have has := hevalList env as hnp hnu hcs fun e' hm _ hn hu hc =>
                recE (Nat.lt_trans (sizeOf_lt_of_mem_list hm) (by simp +arith)) henv hn hu hc
              rw [eval_with, eval_with, has.1]
              have hCtor : ∀ vs, (∀ w ∈ vs, ValSafe FS w) →
                  construct_with O qa P g fuel env c tps vs = construct_with O qa P false fuel env c tps vs ∧
                    ∀ v, construct_with O qa P false fuel env c tps vs = .Ok v → ValSafe FS v := by
                intro vs hvs
                rw [construct_with, construct_with]
                cases P with
                | Program fs cs ss is eq fts =>
                  cases hc : lookup_ctor cs c with
                  | Stuck => simp
                  | OutOfFuel => simp
                  | Ok k =>
                    dsimp only
                    cases k with
                    | Constructor kid s flds =>
                      cases hs : lookup_sort ss s with
                      | Stuck => simp
                      | OutOfFuel => simp
                      | Ok srt =>
                        dsimp only
                        obtain ⟨sid, stps, invOpt, eqOpt⟩ := srt
                        rcases lookup_ctor_id hc with rfl
                        rcases lookup_sort_id hs with rfl
                        cases invOpt with
                        | none => exact ⟨rfl, fun v h => by cases h; simp only [ValSafe]; exact hvs⟩
                        | some fi =>
                          have hfi : FS fi :=
                            hP.2 c s flds stps fi eqOpt (by simp only [ctorsOf]; exact hc)
                              (by simp only [sortsOf]; exact hs)
                          have hvc : ValSafe FS (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) := by
                            simp only [ValSafe]; exact hvs
                          have hcall := hCall g fuel fi tps (env_types env)
                            [Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs]
                            hfuel hfi (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact hvc)
                          constructor
                          · simp only [hcall.1]
                          · intro v h
                            dsimp only at h
                            cases hci : call_with O qa (.Program fs cs ss is eq fts) false fuel fi tps (env_types env)
                                [Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] with
                            | Stuck | OutOfFuel => rw [hci] at h; cases h
                            | Ok r =>
                              rw [hci] at h; dsimp only at h
                              cases r with
                              | BoolV b => cases b <;> cases h; simp only [ValSafe]; exact hvs
                              | PropV _ _ => cases h; simp only [ValSafe]; exact hvs
                              | _ => cases h
              constructor
              · cases hase : eval_list_with O qa P false fuel env as with
                | Stuck => rfl
                | OutOfFuel => rfl
                | Ok vs => exact (hCtor vs (has.2 vs hase)).1
              · intro v h
                cases hase : eval_list_with O qa P false fuel env as with
                | Stuck => rw [hase] at h; cases h
                | OutOfFuel => rw [hase] at h; cases h
                | Ok vs => rw [hase] at h; exact (hCtor vs (has.2 vs hase)).2 v h
            | IsConstructor adt c =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp hnu hcs
              rw [eval_with, eval_with, ha.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases hea : eval_with O qa P false fuel env adt with
              | Stuck => rw [hea] at h; cases h
              | OutOfFuel => rw [hea] at h; cases h
              | Ok w => rw [hea] at h; cases w <;> cases h; simp only [ValSafe]
            | ADTSelector adt sel =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp hnu hcs
              rw [eval_with, eval_with, ha.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases hea : eval_with O qa P false fuel env adt with
              | Stuck => rw [hea] at h; cases h
              | OutOfFuel => rw [hea] at h; cases h
              | Ok w =>
                rw [hea] at h
                cases w with
                | ADTV c tps vs =>
                  cases P with
                  | Program _ cs _ _ _ _ =>
                    dsimp only at h
                    cases hc : lookup_ctor cs c with
                    | Stuck => rw [hc] at h; cases h
                    | OutOfFuel => rw [hc] at h; cases h
                    | Ok k =>
                      rw [hc] at h
                      cases k with
                      | Constructor _ _ flds =>
                        have ha2 := ha.2 _ hea
                        simp only [ValSafe] at ha2
                        exact valSafe_select_field ha2 h
                | _ => cases h
            | Equals lhs rhs =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hl := recE (by simp +arith) henv hnp.1 hnu.1 hcs.1
              have hr := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hl.1, hr.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env lhs <;>
                cases h2 : eval_with O qa P false fuel env rhs <;> simp [h1, h2] at h
              rename_i v1 v2
              cases h3 : O.value_eq P fuel v1 v2 <;> simp [h3] at h; cases h; simp only [ValSafe]
            | And es =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have hev : ∀ (es' : List Expr),
                  exprsNoPropAssume es' = true → exprsNoUninterp es' = true → ExprsCallsSafe FS es' →
                  (∀ e' ∈ es', sizeOf e' < sizeOf es + 1) →
                  eval_and_with O qa P g fuel env es' = eval_and_with O qa P false fuel env es' ∧
                    ∀ v, eval_and_with O qa P false fuel env es' = .Ok v → ValSafe FS v := by
                intro es'
                induction es' with
                | nil =>
                  intro _ _ _ _
                  rw [eval_and_with, eval_and_with]
                  exact ⟨rfl, fun v h => by cases h; simp only [ValSafe]⟩
                | cons e1 rest ihA =>
                  intro hn1 hu1 hc1 hlt
                  simp only [exprsNoPropAssume, exprsNoUninterp, ExprsCallsSafe, Bool.and_eq_true] at hn1 hu1 hc1
                  have hb := recBool (Nat.lt_of_lt_of_le (hlt e1 List.mem_cons_self) (by simp +arith)) hn1.1 hu1.1 hc1.1
                  have hr := ihA hn1.2 hu1.2 hc1.2 fun e' hm =>
                    hlt e' (List.mem_cons_of_mem _ hm)
                  rw [eval_and_with, eval_and_with, hb]
                  constructor
                  · cases eval_bool_with O qa P false fuel env e1 with
                    | Stuck => rfl
                    | OutOfFuel => rfl
                    | Ok b => by_cases hbt : b = true <;> simp [hbt, hr.1]
                  · intro v h
                    cases he1 : eval_bool_with O qa P false fuel env e1 with
                    | Stuck => rw [he1] at h; cases h
                    | OutOfFuel => rw [he1] at h; cases h
                    | Ok b =>
                      rw [he1] at h
                      by_cases hbt : b = true
                      · simp only [hbt, ↓reduceDIte] at h; exact hr.2 v h
                      · simp only [hbt, ↓reduceDIte] at h; cases h; simp only [ValSafe]
              rw [eval_with, eval_with]
              exact hev es hnp hnu hcs fun _ hm => by have := sizeOf_lt_of_mem_list hm; simp +arith; omega
            | Or es =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have hev : ∀ (es' : List Expr),
                  exprsNoPropAssume es' = true → exprsNoUninterp es' = true → ExprsCallsSafe FS es' →
                  (∀ e' ∈ es', sizeOf e' < sizeOf es + 1) →
                  eval_or_with O qa P g fuel env es' = eval_or_with O qa P false fuel env es' ∧
                    ∀ v, eval_or_with O qa P false fuel env es' = .Ok v → ValSafe FS v := by
                intro es'
                induction es' with
                | nil =>
                  intro _ _ _ _
                  rw [eval_or_with, eval_or_with]
                  exact ⟨rfl, fun v h => by cases h; simp only [ValSafe]⟩
                | cons e1 rest ihO =>
                  intro hn1 hu1 hc1 hlt
                  simp only [exprsNoPropAssume, exprsNoUninterp, ExprsCallsSafe, Bool.and_eq_true] at hn1 hu1 hc1
                  have hb := recBool (Nat.lt_of_lt_of_le (hlt e1 List.mem_cons_self) (by simp +arith)) hn1.1 hu1.1 hc1.1
                  have hr := ihO hn1.2 hu1.2 hc1.2 fun e' hm =>
                    hlt e' (List.mem_cons_of_mem _ hm)
                  rw [eval_or_with, eval_or_with, hb]
                  constructor
                  · cases eval_bool_with O qa P false fuel env e1 with
                    | Stuck => rfl
                    | OutOfFuel => rfl
                    | Ok b => by_cases hbt : b = true <;> simp [hbt, hr.1]
                  · intro v h
                    cases he1 : eval_bool_with O qa P false fuel env e1 with
                    | Stuck => rw [he1] at h; cases h
                    | OutOfFuel => rw [he1] at h; cases h
                    | Ok b =>
                      rw [he1] at h
                      by_cases hbt : b = true
                      · simp only [hbt, ↓reduceDIte] at h; cases h; simp only [ValSafe]
                      · simp only [hbt, ↓reduceDIte] at h; exact hr.2 v h
              rw [eval_with, eval_with]
              exact hev es hnp hnu hcs fun _ hm => by have := sizeOf_lt_of_mem_list hm; simp +arith; omega
            | Implies lhs rhs =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hl := recBool (by simp +arith) hnp.1 hnu.1 hcs.1
              have hr := recBool (by simp +arith) hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hl, hr]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_bool_with O qa P false fuel env lhs <;> simp [h1] at h
              rename_i b; by_cases hbt : b = true
              · simp only [hbt, ↓reduceDIte] at h
                cases h2 : eval_bool_with O qa P false fuel env rhs <;> simp [h2] at h
                cases h; simp only [ValSafe]
              · simp only [hbt, ↓reduceDIte] at h; cases h; simp only [ValSafe]
            | Not e1 =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have h1 := recBool (by simp +arith) hnp hnu hcs
              rw [eval_with, eval_with, h1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h2 : eval_bool_with O qa P false fuel env e1 <;> simp [h2] at h; cases h; simp only [ValSafe]
            | StringConcat lhs rhs =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hl := recStr (by simp +arith) hnp.1 hnu.1 hcs.1
              have hr := recStr (by simp +arith) hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hl, hr]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_string_with O qa P false fuel env lhs <;>
                cases h2 : eval_string_with O qa P false fuel env rhs <;> simp [h1, h2] at h; cases h; simp only [ValSafe]
            | SubString e1 s1 e2 =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have h1 := recStr (by simp +arith) hnp.1.1 hnu.1.1 hcs.1
              have h2 := recInt (by simp +arith) hnp.1.2 hnu.1.2 hcs.2.1
              have h3 := recInt (by simp +arith) hnp.2 hnu.2 hcs.2.2
              rw [eval_with, eval_with, h1, h2, h3]
              refine ⟨rfl, fun v h => ?_⟩
              cases he1 : eval_string_with O qa P false fuel env e1 <;>
                cases he2 : eval_int_with O qa P false fuel env s1 <;>
                cases he3 : eval_int_with O qa P false fuel env e2 <;> simp [he1, he2, he3] at h
              split at h <;> cases h <;> simp only [ValSafe]
            | StringLength e1 =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have h1 := recStr (by simp +arith) hnp hnu hcs
              rw [eval_with, eval_with, h1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h2 : eval_string_with O qa P false fuel env e1 <;> simp [h2] at h; cases h; simp only [ValSafe]
            | Plus a b | Minus a b | Times a b | Division a b | Remainder a b | Modulo a b =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp.1 hnu.1 hcs.1
              have hb := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, ha.1, hb.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env a <;>
                cases h2 : eval_with O qa P false fuel env b <;> simp [h1, h2] at h
              all_goals first
                | exact valSafe_arith_plus h
                | exact valSafe_arith_minus h
                | exact valSafe_arith_times h
                | exact valSafe_arith_div h
                | exact valSafe_arith_rem h
                | exact valSafe_arith_mod h
            | UMinus a =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp hnu hcs
              rw [eval_with, eval_with, ha.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env a <;> simp [h1] at h
              exact valSafe_arith_neg h
            | LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp.1 hnu.1 hcs.1
              have hb := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, ha.1, hb.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env a <;>
                cases h2 : eval_with O qa P false fuel env b <;> simp [h1, h2] at h
              all_goals (split at h <;> cases h <;> simp only [ValSafe])
            | BVNot a =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp hnu hcs
              rw [eval_with, eval_with, ha.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env a <;> simp [h1] at h
              rename_i va; cases va <;> simp at h; cases h; simp only [ValSafe]
            | BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp.1 hnu.1 hcs.1
              have hb := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, ha.1, hb.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env a <;>
                cases h2 : eval_with O qa P false fuel env b <;> simp [h1, h2] at h
              all_goals exact valSafe_bv_binary h
            | BVNarrowingCast a _ | BVWideningCast a _ =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp hnu hcs
              rw [eval_with, eval_with, ha.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env a <;> simp [h1] at h
              rename_i va; cases va <;> simp [bv_cast, bv] at h; cases h; simp only [ValSafe]
            | BVUnsignedToSigned a | BVSignedToUnsigned a | BVToInt a =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp hnu hcs
              rw [eval_with, eval_with, ha.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env a <;> simp [h1] at h
              rename_i va; cases va <;> simp at h
              all_goals (try (repeat (split at h)))
              all_goals (cases h <;> simp only [bv, ValSafe])
            | IntToBV _ _ a =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have ha := recInt (by simp +arith) hnp hnu hcs
              rw [eval_with, eval_with, ha]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_int_with O qa P false fuel env a <;> simp [h1] at h; cases h; simp [bv, ValSafe]
            | FPEquals a b | FPMax a b | FPMin a b | FPLessThan a b | FPGreaterThan a b | FPLessEquals a b | FPGreaterEquals a b =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp.1 hnu.1 hcs.1
              have hb := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, ha.1, hb.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env a <;>
                cases h2 : eval_with O qa P false fuel env b <;> simp [h1, h2] at h
              all_goals first | exact valSafe_fp_rel h | exact valSafe_fp_binary h
            | FPAdd rm a b | FPSub rm a b | FPMul rm a b | FPDiv rm a b =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hrm := recRm (by simp +arith) hnp.1.1 hnu.1.1 hcs.1
              have ha := recE (by simp +arith) henv hnp.1.2 hnu.1.2 hcs.2.1
              have hb := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2.2
              rw [eval_with, eval_with, hrm, ha.1, hb.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h0 : eval_rm_with O qa P false fuel env rm <;>
                cases h1 : eval_with O qa P false fuel env a <;>
                cases h2 : eval_with O qa P false fuel env b <;> simp [h0, h1, h2] at h
              all_goals exact valSafe_fp_binary h
            | FPFMA rm a b c =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hrm := recRm (by simp +arith) hnp.1.1.1 hnu.1.1.1 hcs.1
              have ha := recE (by simp +arith) henv hnp.1.1.2 hnu.1.1.2 hcs.2.1
              have hb := recE (by simp +arith) henv hnp.1.2 hnu.1.2 hcs.2.2.1
              have hc := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2.2.2
              rw [eval_with, eval_with, hrm, ha.1, hb.1, hc.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h0 : eval_rm_with O qa P false fuel env rm <;>
                cases h1 : eval_with O qa P false fuel env a <;>
                cases h2 : eval_with O qa P false fuel env b <;>
                cases h3 : eval_with O qa P false fuel env c <;> simp [h0, h1, h2, h3] at h
              rename_i r0 va vb vc
              cases va with
              | FPV e1 s1 x1 =>
                cases vb with
                | FPV e2 s2 x2 =>
                  cases vc with
                  | FPV e3 s3 x3 => dsimp only at h; split at h <;> cases h; simp only [ValSafe]
                  | _ => simp at h
                | _ => simp at h
              | _ => simp at h
            | FPUMinus a | FPAbs a | FPIsZero a | FPIsInfinite a | FPIsNaN a
            | FPIsNegative a | FPIsPositive a | FPIsNormal a | FPIsSubnormal a =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp hnu hcs
              rw [eval_with, eval_with, ha.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env a <;> simp [h1] at h
              all_goals exact valSafe_fp_class h
            | FPRound rm a | Sqrt rm a | FPCast _ _ rm a | FPToBV _ _ rm a =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hrm := recRm (by simp +arith) hnp.1 hnu.1 hcs.1
              have ha := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hrm, ha.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h0 : eval_rm_with O qa P false fuel env rm <;>
                cases h1 : eval_with O qa P false fuel env a <;> simp [h0, h1] at h
              all_goals (
                first
                | (rename_i _ va; cases va <;> simp [bv] at h; cases h; simp only [ValSafe])
                | (cases h2 : fp_cast _ _ _ _ <;> simp [h2] at h; cases h; simp only [ValSafe]))
            | FPFromBinary _ _ a =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp hnu hcs
              rw [eval_with, eval_with, ha.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env a <;> simp [h1] at h
              rename_i va; cases va <;> simp at h; split at h <;> cases h; simp only [ValSafe]
            | FPToReal a =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp hnu hcs
              rw [eval_with, eval_with, ha.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env a <;> simp [h1] at h
              rename_i va; cases va <;> simp at h; split at h <;> simp [real] at h
              split at h <;> cases h; simp only [ValSafe]
            | Tuple es =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have has := hevalList env es hnp hnu hcs fun e' hm _ hn hu hc =>
                recE (Nat.lt_trans (sizeOf_lt_of_mem_list hm) (by simp +arith)) henv hn hu hc
              rw [eval_with, eval_with, has.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_list_with O qa P false fuel env es <;> simp [h1] at h
              cases h; simp only [ValSafe]; exact has.2 _ h1
            | TupleSelect a i =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have ha := recE (by simp +arith) henv hnp hnu hcs
              rw [eval_with, eval_with, ha.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env a with
              | Stuck => rw [h1] at h; cases h
              | OutOfFuel => rw [h1] at h; cases h
              | Ok w =>
                rw [h1] at h
                cases w with
                | TupleV vs =>
                  have hvs := ha.2 _ h1
                  simp only [ValSafe] at hvs
                  have hnth : ∀ {xs : List Value} {j : ℤ}, (∀ z ∈ xs, ValSafe FS z) → nth xs j = .Ok v → ValSafe FS v := by
                    intro xs
                    induction xs with
                    | nil => intro j _ hn; rw [nth] at hn; cases hn
                    | cons y ys ihn =>
                      intro j hys hn
                      rw [nth] at hn; dsimp only at hn
                      split at hn
                      · cases hn
                      · split at hn
                        · cases hn; exact hys y List.mem_cons_self
                        · exact ihn (fun z hz => hys z (List.mem_cons_of_mem _ hz)) hn
                  exact hnth hvs h
                | _ => cases h
            | FiniteSet es base =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have has := hevalList env es hnp hnu hcs fun e' hm _ hn hu hc =>
                recE (Nat.lt_trans (sizeOf_lt_of_mem_list hm) (by simp +arith)) henv hn hu hc
              rw [eval_with, eval_with, has.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_list_with O qa P false fuel env es <;> simp [h1] at h
              cases h2 : set_insert_all O P fuel [] _ <;> simp [h2] at h; cases h
              simp only [ValSafe]
              exact valSafe_set_insert_all hO (fun _ hm => by cases hm) (has.2 _ h1) h2
            | SetAdd s el =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hs := recSet (by simp +arith) hnp.1 hnu.1 hcs.1
              have hel := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hs.1, hel.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_set_with O qa P false fuel env s <;>
                cases h2 : eval_with O qa P false fuel env el <;> simp [h1, h2] at h
              cases h3 : set_insert O P fuel (set_elems _) _ <;> simp [h3] at h; cases h
              rename_i sv _
              have hsv := hs.2 sv h1
              cases sv <;> simp [set_elems, set_with, ValSafe] at hsv h3 ⊢
              exact valSafe_set_insert hO hsv (hel.2 _ h2) h3
            | ElementOfSet el s =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hel := recE (by simp +arith) henv hnp.1 hnu.1 hcs.1
              have hs := recSet (by simp +arith) hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hel.1, hs.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env el <;>
                cases h2 : eval_set_with O qa P false fuel env s <;> simp [h1, h2] at h
              cases h3 : O.set_contains P fuel _ _ <;> simp [h3] at h; cases h; simp only [ValSafe]
            | SubsetOf s1 s2 =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hs1 := recSet (by simp +arith) hnp.1 hnu.1 hcs.1
              have hs2 := recSet (by simp +arith) hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hs1.1, hs2.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_set_with O qa P false fuel env s1 <;>
                cases h2 : eval_set_with O qa P false fuel env s2 <;> simp [h1, h2] at h
              cases h3 : O.subset P fuel _ _ <;> simp [h3] at h; cases h; simp only [ValSafe]
            | SetIntersection s1 s2 | SetDifference s1 s2 =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hs1 := recSet (by simp +arith) hnp.1 hnu.1 hcs.1
              have hs2 := recSet (by simp +arith) hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hs1.1, hs2.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_set_with O qa P false fuel env s1 <;>
                cases h2 : eval_set_with O qa P false fuel env s2 <;> simp [h1, h2] at h
              all_goals (
                cases h3 : set_filter O P fuel _ _ _ <;> simp [h3] at h; cases h
                rename_i sv _
                have hsv := hs1.2 sv h1
                cases sv <;> simp [set_elems, set_with, ValSafe] at hsv h3 ⊢
                exact valSafe_set_filter hO hsv h3)
            | SetUnion s1 s2 =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hs1 := recSet (by simp +arith) hnp.1 hnu.1 hcs.1
              have hs2 := recSet (by simp +arith) hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hs1.1, hs2.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_set_with O qa P false fuel env s1 <;>
                cases h2 : eval_set_with O qa P false fuel env s2 <;> simp [h1, h2] at h
              cases h3 : set_insert_all O P fuel _ _ <;> simp [h3] at h; cases h
              rename_i sv1 sv2
              have hsv1 := hs1.2 sv1 h1
              have hsv2 := hs2.2 sv2 h2
              cases sv1 <;> cases sv2 <;> simp [set_elems, set_with, ValSafe] at hsv1 hsv2 h3 ⊢
              exact valSafe_set_insert_all hO hsv1 hsv2 h3
            | FiniteBag ps base =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe] at hnp hnu hcs
              have hev : ∀ (ps' : List ExprPair) (acc : List BagEntry),
                  pairsNoPropAssume ps' = true → pairsNoUninterp ps' = true → PairsCallsSafe FS ps' →
                  (∀ e ∈ acc, ValSafe FS (bagEntryK e)) →
                  (∀ p ∈ ps', sizeOf p < sizeOf ps + 1) →
                  eval_bag_entries_with O qa P g fuel env acc ps' = eval_bag_entries_with O qa P false fuel env acc ps' ∧
                    ∀ zs, eval_bag_entries_with O qa P false fuel env acc ps' = .Ok zs → ∀ e ∈ zs, ValSafe FS (bagEntryK e) := by
                intro ps'
                induction ps' with
                | nil =>
                  intro acc _ _ _ hacc _
                  rw [eval_bag_entries_with, eval_bag_entries_with]
                  exact ⟨rfl, fun zs h => by cases h; exact hacc⟩
                | cons p rest ihB =>
                  intro acc hn1 hu1 hc1 hacc hlt
                  cases p with
                  | ExprPair k c =>
                    simp only [pairsNoPropAssume, pairsNoUninterp, PairsCallsSafe, Bool.and_eq_true] at hn1 hu1 hc1
                    have hmem : sizeOf (ExprPair.ExprPair k c) < sizeOf ps + 1 := hlt _ List.mem_cons_self
                    have hk := recE (by simp +arith at hmem ⊢; omega) henv hn1.1.1 hu1.1.1 hc1.1
                    have hc := recInt (by simp +arith at hmem ⊢; omega) hn1.1.2 hu1.1.2 hc1.2.1
                    rw [eval_bag_entries_with, eval_bag_entries_with, hk.1, hc]
                    have hr : ∀ acc2, (∀ e ∈ acc2, ValSafe FS (bagEntryK e)) →
                        eval_bag_entries_with O qa P g fuel env acc2 rest =
                          eval_bag_entries_with O qa P false fuel env acc2 rest ∧
                        ∀ zs, eval_bag_entries_with O qa P false fuel env acc2 rest = .Ok zs →
                          ∀ e ∈ zs, ValSafe FS (bagEntryK e) := fun acc2 hacc2 =>
                      ihB acc2 hn1.2 hu1.2 hc1.2 hacc2 fun q hq => hlt q (List.mem_cons_of_mem _ hq)
                    constructor
                    · cases hke : eval_with O qa P false fuel env k <;>
                        cases hce : eval_int_with O qa P false fuel env c <;> simp [hke, hce]
                      cases hbs : bag_set O P fuel acc _ _ <;> simp [hbs]
                      exact (hr _ (valSafe_bag_set hO hacc (hk.2 _ hke) hbs)).1
                    · intro zs h
                      cases hke : eval_with O qa P false fuel env k with
                      | Stuck => rw [hke] at h; cases h
                      | OutOfFuel => rw [hke] at h; cases h
                      | Ok kv =>
                        rw [hke] at h
                        cases hce : eval_int_with O qa P false fuel env c with
                        | Stuck => rw [hce] at h; cases h
                        | OutOfFuel => rw [hce] at h; cases h
                        | Ok cv =>
                          rw [hce] at h
                          cases hbs : bag_set O P fuel acc kv cv with
                          | Stuck => rw [hbs] at h; cases h
                          | OutOfFuel => rw [hbs] at h; cases h
                          | Ok acc2 =>
                            rw [hbs] at h
                            exact (hr acc2 (valSafe_bag_set hO hacc (hk.2 _ hke) hbs)).2 zs h
              have hbe := hev ps [] hnp hnu hcs (fun _ hm => by cases hm) fun _ hm => by
                have := sizeOf_lt_of_mem_list hm; simp +arith; omega
              rw [eval_with, eval_with, hbe.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_bag_entries_with O qa P false fuel env [] ps <;> simp [h1] at h; cases h
              simp only [ValSafe]; exact hbe.2 _ h1
            | BagAdd b el =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hb := recBag (by simp +arith) hnp.1 hnu.1 hcs.1
              have hel := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hb.1, hel.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_bag_with O qa P false fuel env b <;>
                cases h2 : eval_with O qa P false fuel env el <;> simp [h1, h2] at h
              cases h3 : O.bag_get P fuel _ _ <;> simp [h3] at h
              cases h4 : bag_set O P fuel _ _ _ <;> simp [h4] at h; cases h
              rename_i bv _
              have hbv := hb.2 bv h1
              cases bv <;> simp [bag_entries, bag_with, ValSafe] at hbv h4 ⊢
              exact valSafe_bag_set hO hbv (hel.2 _ h2) h4
            | MultiplicityInBag el b =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hel := recE (by simp +arith) henv hnp.1 hnu.1 hcs.1
              have hb := recBag (by simp +arith) hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hel.1, hb.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env el <;>
                cases h2 : eval_bag_with O qa P false fuel env b <;> simp [h1, h2] at h
              cases h3 : O.bag_get P fuel _ _ <;> simp [h3] at h; cases h; simp only [ValSafe]
            | BagIntersection b1 b2 | BagDifference b1 b2 =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hb1 := recBag (by simp +arith) hnp.1 hnu.1 hcs.1
              have hb2 := recBag (by simp +arith) hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hb1.1, hb2.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_bag_with O qa P false fuel env b1 <;>
                cases h2 : eval_bag_with O qa P false fuel env b2 <;> simp [h1, h2] at h
              all_goals (
                cases h3 : bag_merge O P fuel _ [] _ _ <;> simp [h3] at h; cases h
                rename_i bv _
                have hbv := hb1.2 bv h1
                cases bv <;> simp [bag_entries, bag_with, ValSafe] at hbv h3 ⊢
                exact valSafe_bag_merge hO (fun _ hm => by cases hm) hbv h3)
            | BagUnion b1 b2 =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hb1 := recBag (by simp +arith) hnp.1 hnu.1 hcs.1
              have hb2 := recBag (by simp +arith) hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hb1.1, hb2.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_bag_with O qa P false fuel env b1 <;>
                cases h2 : eval_bag_with O qa P false fuel env b2 <;> simp [h1, h2] at h
              cases h3 : bag_add_all O P fuel _ _ <;> simp [h3] at h; cases h
              rename_i bv1 bv2
              have hbv1 := hb1.2 bv1 h1
              have hbv2 := hb2.2 bv2 h2
              cases bv1 <;> cases bv2 <;> simp [bag_entries, bag_with, ValSafe] at hbv1 hbv2 h3 ⊢
              exact valSafe_bag_add_all hO hbv1 hbv2 h3
            | FiniteMap ps d _ _ =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hev : ∀ (ps' : List ExprPair) (acc : List MapEntry),
                  pairsNoPropAssume ps' = true → pairsNoUninterp ps' = true → PairsCallsSafe FS ps' →
                  (∀ e ∈ acc, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e)) →
                  (∀ p ∈ ps', sizeOf p < sizeOf ps + 1) →
                  eval_map_entries_with O qa P g fuel env acc ps' = eval_map_entries_with O qa P false fuel env acc ps' ∧
                    ∀ zs, eval_map_entries_with O qa P false fuel env acc ps' = .Ok zs →
                      ∀ e ∈ zs, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e) := by
                intro ps'
                induction ps' with
                | nil =>
                  intro acc _ _ _ hacc _
                  rw [eval_map_entries_with, eval_map_entries_with]
                  exact ⟨rfl, fun zs h => by cases h; exact hacc⟩
                | cons p rest ihM =>
                  intro acc hn1 hu1 hc1 hacc hlt
                  cases p with
                  | ExprPair k v =>
                    simp only [pairsNoPropAssume, pairsNoUninterp, PairsCallsSafe, Bool.and_eq_true] at hn1 hu1 hc1
                    have hmem : sizeOf (ExprPair.ExprPair k v) < sizeOf ps + 1 := hlt _ List.mem_cons_self
                    have hk := recE (by simp +arith at hmem ⊢; omega) henv hn1.1.1 hu1.1.1 hc1.1
                    have hv := recE (by simp +arith at hmem ⊢; omega) henv hn1.1.2 hu1.1.2 hc1.2.1
                    rw [eval_map_entries_with, eval_map_entries_with, hk.1, hv.1]
                    have hr : ∀ acc2, (∀ e ∈ acc2, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e)) →
                        eval_map_entries_with O qa P g fuel env acc2 rest =
                          eval_map_entries_with O qa P false fuel env acc2 rest ∧
                        ∀ zs, eval_map_entries_with O qa P false fuel env acc2 rest = .Ok zs →
                          ∀ e ∈ zs, ValSafe FS (mapEntryK e) ∧ ValSafe FS (mapEntryV e) := fun acc2 hacc2 =>
                      ihM acc2 hn1.2 hu1.2 hc1.2 hacc2 fun q hq => hlt q (List.mem_cons_of_mem _ hq)
                    constructor
                    · cases hke : eval_with O qa P false fuel env k <;>
                        cases hve : eval_with O qa P false fuel env v <;> simp [hke, hve]
                      cases hmp : map_put O P fuel acc _ _ <;> simp [hmp]
                      exact (hr _ (valSafe_map_put hO hacc (hk.2 _ hke) (hv.2 _ hve) hmp)).1
                    · intro zs h
                      cases hke : eval_with O qa P false fuel env k with
                      | Stuck => rw [hke] at h; cases h
                      | OutOfFuel => rw [hke] at h; cases h
                      | Ok kv =>
                        rw [hke] at h
                        cases hve : eval_with O qa P false fuel env v with
                        | Stuck => rw [hve] at h; cases h
                        | OutOfFuel => rw [hve] at h; cases h
                        | Ok vv =>
                          rw [hve] at h
                          cases hmp : map_put O P fuel acc kv vv with
                          | Stuck => rw [hmp] at h; cases h
                          | OutOfFuel => rw [hmp] at h; cases h
                          | Ok acc2 =>
                            rw [hmp] at h
                            exact (hr acc2 (valSafe_map_put hO hacc (hk.2 _ hke) (hv.2 _ hve) hmp)).2 zs h
              have hme := hev ps [] hnp.1 hnu.1 hcs.1 (fun _ hm => by cases hm) fun _ hm => by
                have := sizeOf_lt_of_mem_list hm; simp +arith; omega
              have hd := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hme.1, hd.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_map_entries_with O qa P false fuel env [] ps <;>
                cases h2 : eval_with O qa P false fuel env d <;> simp [h1, h2] at h
              cases h; simp only [ValSafe]; exact ⟨hd.2 _ h2, hme.2 _ h1⟩
            | MapApply m k =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hm := recE (by simp +arith) henv hnp.1 hnu.1 hcs.1
              have hk := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2
              rw [eval_with, eval_with, hm.1, hk.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env m <;>
                cases h2 : eval_with O qa P false fuel env k <;> simp [h1, h2] at h
              rename_i mv kv
              cases mv <;> simp at h
              rename_i xs d
              have hmv := hm.2 _ h1
              simp only [ValSafe] at hmv
              exact valSafe_map_get hO hmv.2 hmv.1 h
            | MapUpdated m k val =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hm := recE (by simp +arith) henv hnp.1.1 hnu.1.1 hcs.1
              have hk := recE (by simp +arith) henv hnp.1.2 hnu.1.2 hcs.2.1
              have hv := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2.2
              rw [eval_with, eval_with, hm.1, hk.1, hv.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h1 : eval_with O qa P false fuel env m <;>
                cases h2 : eval_with O qa P false fuel env k <;>
                cases h3 : eval_with O qa P false fuel env val <;> simp [h1, h2, h3] at h
              rename_i mv kv vv
              cases mv <;> simp at h
              rename_i xs d
              cases hmp : map_put O P fuel xs kv vv <;> simp [hmp] at h; cases h
              have hmv := hm.2 _ h1
              simp only [ValSafe, map_with] at hmv ⊢
              exact ⟨hmv.1, valSafe_map_put hO hmv.2 (hk.2 _ h2) (hv.2 _ h3) hmp⟩
            | MapMerge mask m1 m2 =>
              simp only [exprNoPropAssume, exprNoUninterp, ExprCallsSafe, Bool.and_eq_true] at hnp hnu hcs
              have hmk := recSet (by simp +arith) hnp.1.1 hnu.1.1 hcs.1
              have hm1 := recE (by simp +arith) henv hnp.1.2 hnu.1.2 hcs.2.1
              have hm2 := recE (by simp +arith) henv hnp.2 hnu.2 hcs.2.2
              rw [eval_with, eval_with, hmk.1, hm1.1, hm2.1]
              refine ⟨rfl, fun v h => ?_⟩
              cases h0 : eval_set_with O qa P false fuel env mask <;>
                cases h1 : eval_with O qa P false fuel env m1 <;>
                cases h2 : eval_with O qa P false fuel env m2 <;> simp [h0, h1, h2] at h
              rename_i skv mv1 mv2
              cases mv1 <;> cases mv2 <;> simp at h
              cases hmw : map_without O P fuel _ _ <;> simp [hmw] at h
              cases hmt : map_take O P fuel _ _ _ _ <;> simp [hmt] at h; cases h
              have hsk := hmk.2 _ h0
              cases skv <;> simp [set_elems, ValSafe] at hsk hmw hmt
              have hmv1 := hm1.2 _ h1
              have hmv2 := hm2.2 _ h2
              simp only [ValSafe, map_with] at hmv1 hmv2 ⊢
              exact ⟨hmv2.1, valSafe_map_take hO (valSafe_map_without hO hmv2.2 hmw) hmv1.2 hsk hmv1.1 hmt⟩
        exact aux (sizeOf e) e env (le_refl _) henv hnp hnu hcs
      exact step g env e henv hnp hnu hcs
    exact ⟨hEval, hCall, hApply⟩

lemma eval_with_eq_unguarded_of_noProp {O : Oracle} (hO : O.Sound) {qa : Question → Bool}
    {P : Program} {FS : Semantics.Id → Prop} (hP : ProgSafe P FS)
    {g : Bool} {fuel : ℤ} {env : Env} {e : Expr}
    (henv : EnvSafe FS env) (hnp : exprNoPropAssume e = true)
    (hnu : exprNoUninterp e = true) (hcs : ExprCallsSafe FS e) :
    eval_with O qa P g fuel env e = eval O P false fuel env e := by
  rw [((eval_with_eq_unguarded_aux hO hP fuel.toNat).1 g fuel env e (le_refl _) henv hnp hnu hcs).1,
    eval_with_false_eq]

lemma call_with_eq_unguarded_of_noProp {O : Oracle} (hO : O.Sound) {qa : Question → Bool}
    {P : Program} {FS : Semantics.Id → Prop} (hP : ProgSafe P FS)
    {g : Bool} {fuel : ℤ} {f : Semantics.Id} {tps : List Ty} {tenv : List TypeBinding} {vs : List Value}
    (hf : FS f) (hvs : ∀ v ∈ vs, ValSafe FS v) :
    call_with O qa P g fuel f tps tenv vs = call O P false fuel f tps tenv vs := by
  rw [((eval_with_eq_unguarded_aux hO hP fuel.toNat).2.1 g fuel f tps tenv vs (le_refl _) hf hvs).1]
  rw [call_with, call]
  by_cases hle : fuel ≤ 0
  · simp only [hle, ↓reduceDIte]
  · simp only [hle, ↓reduceDIte]
    cases P with
    | Program fs _ _ _ _ _ =>
      cases lookup_fun fs f with
      | Stuck | OutOfFuel => rfl
      | Ok fd =>
        cases fd with
        | FunDef _ _ params body =>
          cases bind_all params vs with
          | Stuck | OutOfFuel => rfl
          | Ok _ => rw [eval_with_false_eq]

lemma apply_with_eq_unguarded_of_noProp {O : Oracle} (hO : O.Sound) {qa : Question → Bool}
    {P : Program} {FS : Semantics.Id → Prop} (hP : ProgSafe P FS)
    {g : Bool} {fuel : ℤ} {fn : Value} {vs : List Value}
    (hfn : ValSafe FS fn) (hvs : ∀ v ∈ vs, ValSafe FS v) :
    apply_with O qa P g fuel fn vs = apply O P false fuel fn vs := by
  rw [((eval_with_eq_unguarded_aux hO hP fuel.toNat).2.2 g fuel fn vs (le_refl _) hfn hvs).1]
  rw [apply_with, apply]
  cases fn with
  | ClosureV ps body cenv =>
    cases cenv with
    | Env _ _ =>
      by_cases hle : fuel ≤ 0
      · simp only [hle, ↓reduceDIte]
      · simp only [hle, ↓reduceDIte]
        cases bind_all (param_ids ps) vs with
        | Stuck | OutOfFuel => rfl
        | Ok _ => rw [eval_with_false_eq]
  | _ => simp

end NoPropAssume

section HasClosure

private lemma list_any_has_closure_of_rel {R : Value → Value → Prop}
    (hR : ∀ a b, R a b → has_closure a = has_closure b) :
    ∀ {xs ys : List Value},
      xs.length = ys.length →
      (∀ (i : Nat) (h0 : i < xs.length) (h1 : i < ys.length), R xs[i] ys[i]) →
      xs.any has_closure = ys.any has_closure
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hmem => by
    simp only [List.any_cons]
    have h0 := hR x y (hmem 0 (by simp) (by simp))
    have hr := list_any_has_closure_of_rel hR (Nat.succ.inj hlen) fun i h0 h1 =>
      hmem (i + 1) (Nat.succ_lt_succ h0) (Nat.succ_lt_succ h1)
    rw [h0, hr]
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by cases hlen

private lemma has_closure_tuple (vs : List Value) :
    has_closure (Value.TupleV vs) = vs.any has_closure := by
  rw [has_closure]
  induction vs with
  | nil => rw [any_has_closure]; rfl
  | cons v vs ih => rw [any_has_closure]; simp [List.any_cons, ih]

private lemma has_closure_adt (c : Semantics.Id) (tps : List Ty) (vs : List Value) :
    has_closure (Value.ADTV c tps vs) = vs.any has_closure := by
  rw [has_closure]
  induction vs with
  | nil => rw [any_has_closure]; rfl
  | cons v vs ih => rw [any_has_closure]; simp [List.any_cons, ih]

private lemma keyVals_mem {cs : List Constructor} {ss : List ADTSort} :
    ∀ {Ts : List Ty} {vs : List Value}, KeyVals cs ss Ts vs → ∀ v ∈ vs, ∃ T, KeyVal cs ss T v
  | [], [], .nil, _, hv => by cases hv
  | _ :: _, _ :: _, .cons hk hr, w, hw => by
    rcases List.mem_cons.mp hw with hweq | hwm
    · rw [hweq]; exact ⟨_, hk⟩
    · exact keyVals_mem hr w hwm

private lemma has_closure_eq_false_of_keyVal_aux :
    ∀ (M : ℕ) {cs ss T v}, sizeOf v ≤ M → KeyVal cs ss T v → has_closure v = false
  | M, cs, ss, T, v, hsz, h => by
    cases h with
    | int _ | bool _ | unit | char _ | real _ _ | str _ | bv _ _ | fp _ _ | rm _ | tparam _ _ =>
      simp [has_closure]
    | tuple hvs =>
      cases M with
      | zero => simp +arith at hsz
      | succ M =>
        rw [has_closure_tuple, List.any_eq_false]
        intro w hw
        obtain ⟨Tw, hkw⟩ := keyVals_mem hvs w hw
        have hlt : sizeOf w ≤ M := by
          have := sizeOf_lt_of_mem_list hw; simp +arith at hsz; omega
        simp [has_closure_eq_false_of_keyVal_aux M hlt hkw]
    | adt _ _ _ hvs _ =>
      cases M with
      | zero => simp +arith at hsz
      | succ M =>
        rw [has_closure_adt, List.any_eq_false]
        intro w hw
        obtain ⟨Tw, hkw⟩ := keyVals_mem hvs w hw
        have hlt : sizeOf w ≤ M := by
          have := sizeOf_lt_of_mem_list hw; simp +arith at hsz; omega
        simp [has_closure_eq_false_of_keyVal_aux M hlt hkw]

private lemma has_closure_eq_false_of_keyVal {cs ss T v} (h : KeyVal cs ss T v) :
    has_closure v = false :=
  has_closure_eq_false_of_keyVal_aux (sizeOf v) (le_refl _) h

private lemma enc_has_closure_false {O : Oracle} {P : Program} {N : BagNames}
    {K : Value → Prop} {E : Value → Value → Bool} {xs : List BagEntry} {t1 : Value}
    (hK : ∀ v, K v → has_closure v = false) (h : Enc O P N K E xs t1) :
    has_closure t1 = false := by
  obtain ⟨⟨d, ks, hsh⟩, -⟩ := h
  induction hsh with
  | leaf _ => rw [has_closure_adt]; rfl
  | elem _ k n hk =>
    rw [has_closure_adt]
    simp [List.any_cons, hK _ hk, has_closure]
  | node _ op l r _ _ _ _ _ _ ih1 ih2 =>
    rw [has_closure_adt]
    simp [List.any_cons, has_closure, ih1, ih2]

lemma genValRel_has_closure {O : Oracle} {hG : CheckedGen N inv bi eq b1 b2 R0 Re} :
    ∀ {T : Ty} {v0 v1 : Value}, GenValRel O hG T v0 v1 → has_closure v0 = has_closure v1 := by
  intro T v0 v1 h
  have aux : ∀ (M : ℕ) {T : Ty} {v0 v1 : Value},
      sizeOf v0 ≤ M → GenValRel O hG T v0 v1 → has_closure v0 = has_closure v1 := by
    intro M
    induction M with
    | zero => intro T v0 _ _; cases v0 <;> simp +arith at *
    | succ M ih =>
      intro T v0 v1 hsz hrel
      cases T with
      | IntegerType => obtain ⟨i, rfl, rfl⟩ := genValRel_int_of hrel; rfl
      | BooleanType => obtain ⟨b, rfl, rfl⟩ := genValRel_bool_of hrel; rfl
      | UnitType =>
        cases v0 <;> cases v1 <;> simp only [GenValRel] at hrel
        all_goals first | rfl | exact False.elim hrel
      | StringType => obtain ⟨s, rfl, rfl, _⟩ := genValRel_string_of hrel; rfl
      | RoundingModeType => obtain ⟨m, rfl, rfl⟩ := genValRel_rm_of hrel; rfl
      | CharType => obtain ⟨c, _, rfl, rfl⟩ := genValRel_char_of hrel; rfl
      | RealType => obtain ⟨n, d, _, rfl, rfl⟩ := genValRel_real_of hrel; rfl
      | BVType s w => obtain ⟨x, _, rfl, rfl⟩ := genValRel_bv_of hrel; rfl
      | FPType e s => obtain ⟨x, _, rfl, rfl⟩ := genValRel_fp_of hrel; rfl
      | TypeParameter a => obtain ⟨i, rfl, rfl⟩ := genValRel_tparam_of hrel; rfl
      | TupleType ts0 =>
        obtain ⟨vs0, vs1, rfl, rfl, hlen1, hlen2, hmem⟩ := genValRel_tuple_of hrel
        rw [has_closure_tuple, has_closure_tuple]
        refine list_any_has_closure_of_rel (fun a b hab => ?_) hlen2 fun i hi0 hi1 => ?_
        · exact hab
        · have hlt : sizeOf vs0[i] < sizeOf (Value.TupleV vs0) :=
            Nat.lt_trans (sizeOf_lt_of_mem_list (List.getElem_mem hi0)) (by simp +arith)
          exact ih (by omega) (hmem i hi0 hi1 (hlen1 ▸ hi0))
      | SetType u0 =>
        obtain ⟨b0, b1, xs0, xs1, rfl, rfl, _, _, _, _⟩ := genValRel_set_of hrel
        simp [has_closure]
      | BagType u0 =>
        rw [genValRel_bag_iff] at hrel
        obtain ⟨t0, xs0, rfl, _, _, _, ys0, _, henc, _⟩ := valRel_bag_of hrel
        simp only [has_closure]
        symm
        exact enc_has_closure_false (fun v hv => has_closure_eq_false_of_keyVal hv) henc
      | MapType k0 v0_ty =>
        obtain ⟨kt0, vt0, es0, d0, kt1, vt1, es1, d1, rfl, rfl, _, _, _, _, _, _, _⟩ := genValRel_map_of hrel
        simp [has_closure]
      | FunctionType ts0 u0 =>
        cases v0 with
        | ClosureV ps0 b0 cenv0 =>
          cases v1 with
          | ClosureV ps1 b1 cenv1 => simp [has_closure]
          | _ => simp only [GenValRel] at hrel; cases hrel
        | _ => simp only [GenValRel] at hrel; cases hrel
      | ADTType s args0 =>
        obtain ⟨c, vtps0, vs0, vtps1, vs1, stps, si0, se0, fs0, rfl, rfl, _, _, _, _, _, hlen1, hlen2, hmem⟩ :=
          genValRel_adt_of hrel
        rw [has_closure_adt, has_closure_adt]
        refine list_any_has_closure_of_rel (fun a b hab => hab) (hlen1.trans hlen2.symm) fun i hi0 hi1 => ?_
        have hlt : sizeOf vs0[i] < sizeOf (Value.ADTV c vtps0 vs0) :=
          Nat.lt_trans (sizeOf_lt_of_mem_list (List.getElem_mem hi0)) (by simp +arith)
        exact ih (by omega) (hmem i hi0 hi1 (hlen1 ▸ hi0))
      | PropType =>
        cases v0 <;> cases v1 <;> simp only [has_closure]
        all_goals (try rfl)
        all_goals (simp only [GenValRel] at hrel; exact False.elim hrel)
      | RefinementType _ _ _ => simp only [GenValRel] at hrel; exact False.elim hrel
      | PiType _ _ => simp only [GenValRel] at hrel; exact False.elim hrel
      | SigmaType _ _ => simp only [GenValRel] at hrel; exact False.elim hrel
  exact aux (sizeOf v0) (le_refl _) h

end HasClosure

/-! ### Part 2: Symmetric Fixed-Fuel Collection Simulation Helpers -/

section CollectionSim

lemma values_eq_sim_lockstep {O : Oracle} (hO : O.Sound) {P0 P1 : Program} {n0 : Int} :
    ∀ {xs0 xs1 ys0 ys1 : List Value},
      xs0.length = xs1.length → ys0.length = ys1.length →
      (∀ (i : Nat) (h0 : i < xs0.length) (h1 : i < xs1.length)
        (h2 : i < ys0.length) (h3 : i < ys1.length) same,
        O.value_eq P0 n0 xs0[i] ys0[i] = .Ok same →
        ∃ n1, O.value_eq P1 n1 xs1[i] ys1[i] = .Ok same) →
      ∀ r, O.values_eq P0 n0 xs0 ys0 = .Ok r → ∃ n1, O.values_eq P1 n1 xs1 ys1 = .Ok r
  | [], [], [], [], _, _, _, r, h => by
    rw [hO.values_eq] at h; cases h; exact ⟨0, by rw [hO.values_eq]⟩
  | [], [], _ :: _, _ :: _, _, _, _, r, h => by
    rw [hO.values_eq] at h; cases h; exact ⟨0, by rw [hO.values_eq]⟩
  | _ :: _, _ :: _, [], [], _, _, _, r, h => by
    rw [hO.values_eq] at h; cases h; exact ⟨0, by rw [hO.values_eq]⟩
  | x0 :: xs0, x1 :: xs1, y0 :: ys0, y1 :: ys1, hxl, hyl, hve, r, h => by
    rw [hO.values_eq] at h
    dsimp only at h
    cases hv : O.value_eq P0 n0 x0 y0 with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h; dsimp only at h
      obtain ⟨n1a, h1a⟩ := hve 0 (by simp) (by simp) (by simp) (by simp) same hv
      simp only [List.getElem_cons_zero] at h1a
      cases same
      · cases h
        exact ⟨n1a, by rw [hO.values_eq]; dsimp only; rw [h1a]; rfl⟩
      · obtain ⟨n1b, h1b⟩ := values_eq_sim_lockstep hO (Nat.succ.inj hxl) (Nat.succ.inj hyl)
          (fun i h0 h1 h2 h3 => hve (i + 1) (Nat.succ_lt_succ h0) (Nat.succ_lt_succ h1)
            (Nat.succ_lt_succ h2) (Nat.succ_lt_succ h3)) r h
        refine ⟨max n1a n1b, ?_⟩
        rw [hO.values_eq]; dsimp only
        rw [value_eq_mono hO (le_max_left n1a n1b) h1a]; dsimp only
        exact values_eq_mono hO (le_max_right n1a n1b) h1b
  | [], _ :: _, _, _, hxl, _, _, _, _ | _ :: _, [], _, _, hxl, _, _, _, _ => by cases hxl
  | _, _, [], _ :: _, _, hyl, _, _, _ | _, _, _ :: _, [], _, hyl, _, _, _ => by cases hyl

lemma set_contains_sim {O : Oracle} (hO : O.Sound) {P0 P1 : Program}
    {R : Value → Value → Prop} {S : Value → Prop} {n0 : Int} :
    ∀ {xs0 xs1 : List Value} {v0 v1 : Value},
      List.Forall₂ R xs0 xs1 → R v0 v1 →
      (∀ x ∈ xs0, S x) →
      (∀ x0 x1 same, S x0 → R x0 x1 →
        O.value_eq P0 n0 x0 v0 = .Ok same → ∃ n1, O.value_eq P1 n1 x1 v1 = .Ok same) →
      ∀ r, O.set_contains P0 n0 xs0 v0 = .Ok r → ∃ n1, O.set_contains P1 n1 xs1 v1 = .Ok r
  | [], [], _, _, .nil, _, _, _, r, h => by
    rw [hO.set_contains] at h; cases h; exact ⟨0, by rw [hO.set_contains]⟩
  | x0 :: xs0, x1 :: xs1, v0, v1, .cons hx hxs, hvrel, hS, hve, r, h => by
    rw [hO.set_contains] at h; dsimp only at h
    cases hv : O.value_eq P0 n0 x0 v0 with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h; dsimp only at h
      obtain ⟨n1a, h1a⟩ := hve x0 x1 same (hS x0 List.mem_cons_self) hx hv
      cases same
      · obtain ⟨n1b, h1b⟩ := set_contains_sim hO hxs hvrel
          (fun x hm => hS x (List.mem_cons_of_mem _ hm)) hve r h
        refine ⟨max n1a n1b, ?_⟩
        rw [hO.set_contains]; dsimp only
        rw [value_eq_mono hO (le_max_left n1a n1b) h1a]; dsimp only
        exact set_contains_mono hO (le_max_right n1a n1b) h1b
      · cases h
        exact ⟨n1a, by rw [hO.set_contains]; dsimp only; rw [h1a]; rfl⟩

lemma subset_sim {O : Oracle} (hO : O.Sound) {P0 P1 : Program}
    {R : Value → Value → Prop} {S T : Value → Prop} {n0 : Int} :
    ∀ {xs0 xs1 ys0 ys1 : List Value},
      List.Forall₂ R xs0 xs1 → List.Forall₂ R ys0 ys1 →
      (∀ x ∈ xs0, S x) → (∀ y ∈ ys0, T y) →
      (∀ x0 x1 y0 y1 same, T y0 → S x0 → R y0 y1 → R x0 x1 →
        O.value_eq P0 n0 y0 x0 = .Ok same → ∃ n1, O.value_eq P1 n1 y1 x1 = .Ok same) →
      ∀ r, O.subset P0 n0 xs0 ys0 = .Ok r → ∃ n1, O.subset P1 n1 xs1 ys1 = .Ok r
  | [], [], _, _, .nil, _, _, _, _, r, h => by
    rw [hO.subset] at h; cases h; exact ⟨0, by rw [hO.subset]⟩
  | x0 :: xs0, x1 :: xs1, ys0, ys1, .cons hx hxs, hys, hS, hT, hve, r, h => by
    rw [hO.subset] at h; dsimp only at h
    cases hc : O.set_contains P0 n0 ys0 x0 with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h; dsimp only at h
      have hxS : S x0 := hS x0 List.mem_cons_self
      obtain ⟨n1a, h1a⟩ := set_contains_sim hO hys hx hT
        (fun y0 y1 same hyT hyR => hve x0 x1 y0 y1 same hyT hxS hyR hx) in_ hc
      cases in_
      · cases h
        exact ⟨n1a, by rw [hO.subset]; dsimp only; rw [h1a]; rfl⟩
      · obtain ⟨n1b, h1b⟩ := subset_sim hO hxs hys
          (fun x hm => hS x (List.mem_cons_of_mem _ hm)) hT hve r h
        refine ⟨max n1a n1b, ?_⟩
        rw [hO.subset]; dsimp only
        rw [set_contains_mono hO (le_max_left n1a n1b) h1a]; dsimp only
        exact subset_mono hO (le_max_right n1a n1b) h1b

lemma distinct_values_sim {O : Oracle} (hO : O.Sound) {P0 P1 : Program}
    {R : Value → Value → Prop} {n0 : Int}
    (hve : ∀ a0 a1 b0 b1 same, R a0 a1 → R b0 b1 →
      O.value_eq P0 n0 a0 b0 = .Ok same → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok same) :
    ∀ {xs0 xs1 : List Value},
      List.Forall₂ R xs0 xs1 →
      ∀ r, distinct_values O P0 n0 xs0 = .Ok r → ∃ n1, distinct_values O P1 n1 xs1 = .Ok r
  | [], [], .nil, r, h => by
    simp only [distinct_values, Result.Ok.injEq] at h; subst r; exact ⟨0, rfl⟩
  | x0 :: xs0, x1 :: xs1, .cons hx hxs, r, h => by
    simp only [distinct_values] at h
    cases hc : O.set_contains P0 n0 xs0 x0 with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h; dsimp only at h
      obtain ⟨n1a, h1a⟩ := set_contains_sim hO (S := fun _ => True) hxs hx (fun _ _ => trivial)
        (fun a0 a1 same _ ha => hve a0 a1 x0 x1 same ha hx) in_ hc
      cases in_
      · obtain ⟨n1b, h1b⟩ := distinct_values_sim hO hve hxs r h
        refine ⟨max n1a n1b, ?_⟩
        simp only [distinct_values, set_contains_mono hO (le_max_left n1a n1b) h1a,
          Bool.false_eq_true, ↓reduceDIte]
        exact distinct_values_mono hO (le_max_right n1a n1b) h1b
      · cases h
        exact ⟨n1a, by simp [distinct_values, h1a]⟩

lemma set_insert_sim {O : Oracle} (hO : O.Sound) {P0 P1 : Program}
    {R : Value → Value → Prop} {n0 : Int}
    (hve : ∀ a0 a1 b0 b1 same, R a0 a1 → R b0 b1 →
      O.value_eq P0 n0 a0 b0 = .Ok same → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok same)
    (hclo : ∀ v0 v1, R v0 v1 → has_closure v0 = has_closure v1)
    {xs0 xs1 : List Value} {v0 v1 : Value}
    (hxs : List.Forall₂ R xs0 xs1) (hv : R v0 v1)
    {ys0 : List Value} (h : set_insert O P0 n0 xs0 v0 = .Ok ys0) :
    ∃ n1 ys1, set_insert O P1 n1 xs1 v1 = .Ok ys1 ∧ List.Forall₂ R ys0 ys1 := by
  simp only [set_insert] at h
  rw [hclo v0 v1 hv] at h
  by_cases hc : has_closure v1 = true
  · simp only [hc, ↓reduceDIte, Result.Ok.injEq] at h; subst ys0
    exact ⟨0, v1 :: xs1, by simp [set_insert, hc], .cons hv hxs⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceDIte] at h
    cases hs : O.set_contains P0 n0 xs0 v0 with
    | Stuck => rw [hs] at h; cases h
    | OutOfFuel => rw [hs] at h; cases h
    | Ok in_ =>
      rw [hs] at h; dsimp only at h
      obtain ⟨n1, h1⟩ := set_contains_sim hO (S := fun _ => True) hxs hv (fun _ _ => trivial)
        (fun a0 a1 same _ ha => hve a0 a1 v0 v1 same ha hv) in_ hs
      cases in_
      · cases h; exact ⟨n1, v1 :: xs1, by simp [set_insert, hc, h1], .cons hv hxs⟩
      · cases h; exact ⟨n1, xs1, by simp [set_insert, hc, h1], hxs⟩

lemma set_insert_all_sim {O : Oracle} (hO : O.Sound) {P0 P1 : Program}
    {R : Value → Value → Prop} {n0 : Int}
    (hve : ∀ a0 a1 b0 b1 same, R a0 a1 → R b0 b1 →
      O.value_eq P0 n0 a0 b0 = .Ok same → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok same)
    (hclo : ∀ v0 v1, R v0 v1 → has_closure v0 = has_closure v1) :
    ∀ {xs0 xs1 vs0 vs1 : List Value},
      List.Forall₂ R xs0 xs1 → List.Forall₂ R vs0 vs1 →
      ∀ {ys0 : List Value},
        set_insert_all O P0 n0 xs0 vs0 = .Ok ys0 →
        ∃ n1 ys1, set_insert_all O P1 n1 xs1 vs1 = .Ok ys1 ∧ List.Forall₂ R ys0 ys1
  | xs0, xs1, [], [], hxs, .nil, ys0, h => by
    simp only [set_insert_all, Result.Ok.injEq] at h; subst ys0; exact ⟨0, xs1, rfl, hxs⟩
  | xs0, xs1, v0 :: vs0, v1 :: vs1, hxs, .cons hv hvs, ys0, h => by
    simp only [set_insert_all] at h
    cases hi : set_insert O P0 n0 xs0 v0 with
    | Stuck => rw [hi] at h; cases h
    | OutOfFuel => rw [hi] at h; cases h
    | Ok zs0 =>
      rw [hi] at h
      obtain ⟨n1a, zs1, h1a, hzs⟩ := set_insert_sim hO hve hclo hxs hv hi
      obtain ⟨n1b, ys1, h1b, hys⟩ := set_insert_all_sim hO hve hclo hzs hvs h
      refine ⟨max n1a n1b, ys1, ?_, hys⟩
      simp only [set_insert_all, set_insert_mono hO (le_max_left n1a n1b) h1a]
      exact set_insert_all_mono hO (le_max_right n1a n1b) h1b

lemma set_filter_sim {O : Oracle} (hO : O.Sound) {P0 P1 : Program}
    {R : Value → Value → Prop} {n0 : Int}
    (hve : ∀ a0 a1 b0 b1 same, R a0 a1 → R b0 b1 →
      O.value_eq P0 n0 a0 b0 = .Ok same → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok same) :
    ∀ {xs0 xs1 ys0 ys1 : List Value} {keep : Bool},
      List.Forall₂ R xs0 xs1 → List.Forall₂ R ys0 ys1 →
      ∀ {zs0 : List Value},
        set_filter O P0 n0 xs0 ys0 keep = .Ok zs0 →
        ∃ n1 zs1, set_filter O P1 n1 xs1 ys1 keep = .Ok zs1 ∧ List.Forall₂ R zs0 zs1
  | [], [], _, _, _, .nil, _, zs0, h => by
    simp only [set_filter, Result.Ok.injEq] at h; subst zs0; exact ⟨0, [], rfl, .nil⟩
  | x0 :: xs0, x1 :: xs1, ys0, ys1, keep, .cons hx hxs, hys, zs0, h => by
    simp only [set_filter] at h
    cases hc : O.set_contains P0 n0 ys0 x0 with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h; dsimp only at h
      obtain ⟨n1a, h1a⟩ := set_contains_sim hO (S := fun _ => True) hys hx (fun _ _ => trivial)
        (fun a0 a1 same _ ha => hve a0 a1 x0 x1 same ha hx) in_ hc
      cases hf : set_filter O P0 n0 xs0 ys0 keep with
      | Stuck => rw [hf] at h; cases h
      | OutOfFuel => rw [hf] at h; cases h
      | Ok rest0 =>
        rw [hf] at h
        obtain ⟨n1b, rest1, h1b, hrest⟩ := set_filter_sim hO hve hxs hys hf
        refine ⟨max n1a n1b, if in_ = keep then x1 :: rest1 else rest1, ?_, ?_⟩
        · simp only [set_filter, set_contains_mono hO (le_max_left n1a n1b) h1a,
            set_filter_mono hO (le_max_right n1a n1b) h1b]
          by_cases hk : in_ = keep <;> simp [hk]
        · by_cases hk : in_ = keep
          · simp only [hk, ↓reduceDIte, Result.Ok.injEq] at h; subst zs0
            simp [hk, List.Forall₂.cons hx hrest]
          · simp only [hk, ↓reduceDIte, Result.Ok.injEq] at h; subst zs0
            simp [hk, hrest]

lemma map_get_sim {O : Oracle} (hO : O.Sound) {P0 P1 : Program}
    {RK RV : Value → Value → Prop} {SK SV : Value → Prop} {n0 : Int} :
    ∀ {xs0 xs1 : List MapEntry} {k0 k1 d0 d1 : Value},
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) xs0 xs1 →
      RK k0 k1 → RV d0 d1 →
      (∀ e ∈ xs0, SK (mapEntryK e) ∧ SV (mapEntryV e)) → SV d0 →
      (∀ x0 x1 same, SK x0 → RK x0 x1 →
        O.value_eq P0 n0 x0 k0 = .Ok same → ∃ n1, O.value_eq P1 n1 x1 k1 = .Ok same) →
      ∀ v0, O.map_get P0 n0 xs0 k0 d0 = .Ok v0 →
        ∃ n1 v1, O.map_get P1 n1 xs1 k1 d1 = .Ok v1 ∧ RV v0 v1 ∧ SV v0
  | [], [], _, _, d0, d1, .nil, _, hd, _, hdS, _, v0, h => by
    rw [hO.map_get] at h; cases h; exact ⟨0, d1, by rw [hO.map_get], hd, hdS⟩
  | .MapEntry x0 w0 :: xs0, .MapEntry x1 w1 :: xs1, k0, k1, d0, d1,
      .cons ⟨hx, hw⟩ hxs, hk, hd, hS, hdS, hve, v0, h => by
    rw [hO.map_get] at h; dsimp only at h
    cases hv : O.value_eq P0 n0 x0 k0 with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h; dsimp only at h
      have h0 := hS (.MapEntry x0 w0) List.mem_cons_self
      obtain ⟨n1a, h1a⟩ := hve x0 x1 same h0.1 hx hv
      cases same
      · obtain ⟨n1b, v1, h1b, hvrel, hvS⟩ := map_get_sim hO hxs hk hd
          (fun e hm => hS e (List.mem_cons_of_mem _ hm)) hdS hve v0 h
        refine ⟨max n1a n1b, v1, ?_, hvrel, hvS⟩
        rw [hO.map_get]; dsimp only
        rw [value_eq_mono hO (le_max_left n1a n1b) h1a]; dsimp only
        exact map_get_mono hO (le_max_right n1a n1b) h1b
      · cases h
        exact ⟨n1a, w1, by rw [hO.map_get]; dsimp only; rw [h1a]; rfl, hw, h0.2⟩

lemma map_remove_sim {O : Oracle} (hO : O.Sound) {P0 P1 : Program}
    {RK RV : Value → Value → Prop} {n0 : Int}
    (hve : ∀ a0 a1 b0 b1 same, RK a0 a1 → RK b0 b1 →
      O.value_eq P0 n0 a0 b0 = .Ok same → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok same) :
    ∀ {xs0 xs1 : List MapEntry} {k0 k1 : Value},
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) xs0 xs1 →
      RK k0 k1 →
      ∀ ys0, map_remove O P0 n0 xs0 k0 = .Ok ys0 →
        ∃ n1 ys1, map_remove O P1 n1 xs1 k1 = .Ok ys1 ∧
          List.Forall₂ (fun p q => match p, q with
            | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) ys0 ys1
  | [], [], _, _, .nil, _, ys0, h => by
    simp only [map_remove, Result.Ok.injEq] at h; subst ys0; exact ⟨0, [], rfl, .nil⟩
  | .MapEntry x0 w0 :: xs0, .MapEntry x1 w1 :: xs1, k0, k1,
      .cons ⟨hx, hw⟩ hxs, hk, ys0, h => by
    simp only [map_remove] at h
    cases hv : O.value_eq P0 n0 x0 k0 with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h; dsimp only at h
      obtain ⟨n1a, h1a⟩ := hve x0 x1 k0 k1 same hx hk hv
      cases same
      · simp only [Bool.false_eq_true, ↓reduceDIte] at h
        cases hr : map_remove O P0 n0 xs0 k0 with
        | Stuck => rw [hr] at h; cases h
        | OutOfFuel => rw [hr] at h; cases h
        | Ok rest0 =>
          rw [hr] at h; cases h
          obtain ⟨n1b, rest1, h1b, hrest⟩ := map_remove_sim hO hve hxs hk rest0 hr
          refine ⟨max n1a n1b, .MapEntry x1 w1 :: rest1, ?_, .cons ⟨hx, hw⟩ hrest⟩
          simp only [map_remove, value_eq_mono hO (le_max_left n1a n1b) h1a,
            Bool.false_eq_true, ↓reduceDIte, map_remove_mono hO (le_max_right n1a n1b) h1b]
      · cases h; exact ⟨n1a, xs1, by simp [map_remove, h1a], hxs⟩

lemma map_put_sim {O : Oracle} (hO : O.Sound) {P0 P1 : Program}
    {RK RV : Value → Value → Prop} {n0 : Int}
    (hve : ∀ a0 a1 b0 b1 same, RK a0 a1 → RK b0 b1 →
      O.value_eq P0 n0 a0 b0 = .Ok same → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok same)
    {xs0 xs1 : List MapEntry} {k0 k1 v0 v1 : Value}
    (hxs : List.Forall₂ (fun p q => match p, q with
      | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) xs0 xs1)
    (hk : RK k0 k1) (hv : RV v0 v1)
    {ys0 : List MapEntry} (h : map_put O P0 n0 xs0 k0 v0 = .Ok ys0) :
    ∃ n1 ys1, map_put O P1 n1 xs1 k1 v1 = .Ok ys1 ∧
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) ys0 ys1 := by
  simp only [map_put] at h
  cases hr : map_remove O P0 n0 xs0 k0 with
  | Stuck => rw [hr] at h; cases h
  | OutOfFuel => rw [hr] at h; cases h
  | Ok zs0 =>
    rw [hr] at h; cases h
    obtain ⟨n1, zs1, h1, hzs⟩ := map_remove_sim hO hve hxs hk zs0 hr
    exact ⟨n1, .MapEntry k1 v1 :: zs1, by simp [map_put, h1], .cons ⟨hk, hv⟩ hzs⟩

lemma map_without_sim {O : Oracle} (hO : O.Sound) {P0 P1 : Program}
    {RK RV : Value → Value → Prop} {n0 : Int}
    (hve : ∀ a0 a1 b0 b1 same, RK a0 a1 → RK b0 b1 →
      O.value_eq P0 n0 a0 b0 = .Ok same → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok same) :
    ∀ {xs0 xs1 : List MapEntry} {ks0 ks1 : List Value},
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) xs0 xs1 →
      List.Forall₂ RK ks0 ks1 →
      ∀ ys0, map_without O P0 n0 xs0 ks0 = .Ok ys0 →
        ∃ n1 ys1, map_without O P1 n1 xs1 ks1 = .Ok ys1 ∧
          List.Forall₂ (fun p q => match p, q with
            | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) ys0 ys1
  | [], [], _, _, .nil, _, ys0, h => by
    simp only [map_without, Result.Ok.injEq] at h; subst ys0; exact ⟨0, [], rfl, .nil⟩
  | .MapEntry k0 v0 :: xs0, .MapEntry k1 v1 :: xs1, ks0, ks1,
      .cons ⟨hk, hv⟩ hxs, hks, ys0, h => by
    simp only [map_without] at h
    cases hc : O.set_contains P0 n0 ks0 k0 with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h; dsimp only at h
      obtain ⟨n1a, h1a⟩ := set_contains_sim hO (S := fun _ => True) hks hk (fun _ _ => trivial)
        (fun a0 a1 same _ ha => hve a0 a1 k0 k1 same ha hk) in_ hc
      cases hw : map_without O P0 n0 xs0 ks0 with
      | Stuck => rw [hw] at h; cases h
      | OutOfFuel => rw [hw] at h; cases h
      | Ok rest0 =>
        rw [hw] at h
        obtain ⟨n1b, rest1, h1b, hrest⟩ := map_without_sim hO hve hxs hks rest0 hw
        cases in_
        · cases h
          refine ⟨max n1a n1b, .MapEntry k1 v1 :: rest1, ?_, .cons ⟨hk, hv⟩ hrest⟩
          simp only [map_without, set_contains_mono hO (le_max_left n1a n1b) h1a,
            map_without_mono hO (le_max_right n1a n1b) h1b, Bool.false_eq_true, ↓reduceDIte]
        · cases h
          refine ⟨max n1a n1b, rest1, ?_, hrest⟩
          simp only [map_without, set_contains_mono hO (le_max_left n1a n1b) h1a,
            map_without_mono hO (le_max_right n1a n1b) h1b, ↓reduceDIte]

lemma map_take_sim {O : Oracle} (hO : O.Sound) {P0 P1 : Program}
    {RK RV : Value → Value → Prop} {n0 : Int}
    (hve : ∀ a0 a1 b0 b1 same, RK a0 a1 → RK b0 b1 →
      O.value_eq P0 n0 a0 b0 = .Ok same → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok same) :
    ∀ {acc0 acc1 xs0 xs1 : List MapEntry} {ks0 ks1 : List Value} {d0 d1 : Value},
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) acc0 acc1 →
      List.Forall₂ RK ks0 ks1 →
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) xs0 xs1 →
      RV d0 d1 →
      ∀ ys0, map_take O P0 n0 acc0 ks0 xs0 d0 = .Ok ys0 →
        ∃ n1 ys1, map_take O P1 n1 acc1 ks1 xs1 d1 = .Ok ys1 ∧
          List.Forall₂ (fun p q => match p, q with
            | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) ys0 ys1
  | _, acc1, _, _, [], [], _, _, hacc, .nil, _, _, ys0, h => by
    simp only [map_take, Result.Ok.injEq] at h; subst ys0; exact ⟨0, acc1, rfl, hacc⟩
  | acc0, acc1, xs0, xs1, k0 :: ks0, k1 :: ks1, d0, d1,
      hacc, .cons hk hks, hxs, hd, ys0, h => by
    simp only [map_take] at h
    cases hg : O.map_get P0 n0 xs0 k0 d0 with
    | Stuck => rw [hg] at h; cases h
    | OutOfFuel => rw [hg] at h; cases h
    | Ok v0 =>
      rw [hg] at h; dsimp only at h
      obtain ⟨n1a, v1, h1a, hvrel, _⟩ := map_get_sim hO (SK := fun _ => True) (SV := fun _ => True)
        hxs hk hd (fun _ _ => ⟨trivial, trivial⟩) trivial
        (fun x0 x1 same _ hx => hve x0 x1 k0 k1 same hx hk) v0 hg
      cases hp : map_put O P0 n0 acc0 k0 v0 with
      | Stuck => rw [hp] at h; cases h
      | OutOfFuel => rw [hp] at h; cases h
      | Ok acc0' =>
        rw [hp] at h
        obtain ⟨n1b, acc1', h1b, hacc'⟩ := map_put_sim hO hve hacc hk hvrel hp
        obtain ⟨n1c, ys1, h1c, hys⟩ := map_take_sim hO hve hacc' hks hxs hd ys0 h
        refine ⟨max (max n1a n1b) n1c, ys1, ?_, hys⟩
        simp only [map_take,
          map_get_mono hO (le_trans (le_max_left _ _) (le_max_left _ _)) h1a,
          map_put_mono hO (le_trans (le_max_right _ _) (le_max_left _ _)) h1b]
        exact map_take_mono hO (le_max_right _ _) h1c

lemma same_entries_sim {O : Oracle} (hO : O.Sound) {P0 P1 : Program}
    {RK RV : Value → Value → Prop} {S : Value → Prop} {n0 : Int} :
    ∀ {ks0 ks1 xs0 xs1 ys0 ys1 : List MapEntry} {d0 d1 e0 e1 : Value},
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) ks0 ks1 →
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) xs0 xs1 →
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) ys0 ys1 →
      RV d0 d1 → RV e0 e1 →
      (∀ e ∈ ks0, S (mapEntryK e)) →
      (∀ e ∈ xs0, S (mapEntryK e) ∧ S (mapEntryV e)) →
      (∀ e ∈ ys0, S (mapEntryK e) ∧ S (mapEntryV e)) →
      S d0 → S e0 →
      (∀ a0 a1 b0 b1 same, S a0 → S b0 → RK a0 a1 → RK b0 b1 →
        O.value_eq P0 n0 a0 b0 = .Ok same → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok same) →
      (∀ a0 a1 b0 b1 same, S a0 → S b0 → RV a0 a1 → RV b0 b1 →
        O.value_eq P0 n0 a0 b0 = .Ok same → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok same) →
      ∀ r, O.same_entries P0 n0 ks0 xs0 d0 ys0 e0 = .Ok r →
        ∃ n1, O.same_entries P1 n1 ks1 xs1 d1 ys1 e1 = .Ok r
  | [], [], _, _, _, _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, r, h => by
    rw [hO.same_entries] at h; cases h; exact ⟨0, by rw [hO.same_entries]⟩
  | .MapEntry k0 _ :: ks0, .MapEntry k1 _ :: ks1, xs0, xs1, ys0, ys1, d0, d1, e0, e1,
      .cons ⟨hk, _⟩ hks, hxs, hys, hd, he, hKS, hXS, hYS, hdS, heS, hveK, hveV, r, h => by
    rw [hO.same_entries] at h; dsimp only at h
    have hkS : S k0 := hKS (.MapEntry k0 _) List.mem_cons_self
    cases ha : O.map_get P0 n0 xs0 k0 d0 with
    | Stuck => rw [ha] at h; cases h
    | OutOfFuel => rw [ha] at h; cases h
    | Ok a0 =>
      rw [ha] at h; dsimp only at h
      obtain ⟨n1a, a1, h1a, haR, haS⟩ := map_get_sim hO hxs hk hd hXS hdS
        (fun x0 x1 same hxS hxR => hveK x0 x1 k0 k1 same hxS hkS hxR hk) a0 ha
      cases hb : O.map_get P0 n0 ys0 k0 e0 with
      | Stuck => rw [hb] at h; cases h
      | OutOfFuel => rw [hb] at h; cases h
      | Ok b0 =>
        rw [hb] at h; dsimp only at h
        obtain ⟨n1b, b1, h1b, hbR, hbS⟩ := map_get_sim hO hys hk he hYS heS
          (fun x0 x1 same hxS hxR => hveK x0 x1 k0 k1 same hxS hkS hxR hk) b0 hb
        cases hv : O.value_eq P0 n0 a0 b0 with
        | Stuck => rw [hv] at h; cases h
        | OutOfFuel => rw [hv] at h; cases h
        | Ok same =>
          rw [hv] at h; dsimp only at h
          obtain ⟨n1c, h1c⟩ := hveV a0 a1 b0 b1 same haS hbS haR hbR hv
          cases same
          · cases h
            refine ⟨max (max n1a n1b) n1c, ?_⟩
            rw [hO.same_entries]; dsimp only
            rw [map_get_mono hO (le_trans (le_max_left _ _) (le_max_left _ _)) h1a]; dsimp only
            rw [map_get_mono hO (le_trans (le_max_right _ _) (le_max_left _ _)) h1b]; dsimp only
            rw [value_eq_mono hO (le_max_right _ _) h1c]; rfl
          · obtain ⟨n1d, h1d⟩ := same_entries_sim hO hks hxs hys hd he
              (fun e hm => hKS e (List.mem_cons_of_mem _ hm)) hXS hYS hdS heS hveK hveV r h
            refine ⟨max (max (max n1a n1b) n1c) n1d, ?_⟩
            rw [hO.same_entries]; dsimp only
            rw [map_get_mono hO (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) h1a]
            dsimp only
            rw [map_get_mono hO (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) h1b]
            dsimp only
            rw [value_eq_mono hO (le_trans (le_max_right _ _) (le_max_left _ _)) h1c]
            dsimp only
            exact same_entries_mono hO (le_max_right _ _) h1d

end CollectionSim

end GeneralStageB

end Inox.BagInput.General
