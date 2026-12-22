/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FMono
import Inox.Quotient.ValueEq

/-!
# The operators on scalars

The operators on numbers, Booleans, strings, bit-vectors and floating-point numbers read no graph,
no fuel and no environment besides their operands: with operands of the same values, they have the
same result in any two evaluations, of a kind that the kinds of the operands give (`op1_ok` to
`fma_ok`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The literals, with their kinds. -/
def litKind : Expr → Option Nat
  | .IntegerLiteral _ => some 0
  | .BooleanLiteral _ => some 1
  | .UnitLiteral => some 2
  | .CharLiteral _ => some 3
  | .FractionLiteral _ _ => some 4
  | .StringLiteral _ => some 5
  | .BVLiteral _ _ _ => some 6
  | .FPLiteral _ _ _ => some 7
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => some 8
  | _ => none

/-- The operators on one scalar, and the kind of their results for that of the operand. -/
inductive SOp1 : (Expr → Expr) → (Nat → Nat) → Prop where
  | not : SOp1 .Not fun _ => 1
  | neg : SOp1 .UMinus fun k => k
  | len : SOp1 .StringLength fun _ => 0
  | bvNot : SOp1 .BVNot fun _ => 6
  | narrow (w : Int) : SOp1 (.BVNarrowingCast · w) fun _ => 6
  | widen (w : Int) : SOp1 (.BVWideningCast · w) fun _ => 6
  | toSigned : SOp1 .BVUnsignedToSigned fun _ => 6
  | toUnsigned : SOp1 .BVSignedToUnsigned fun _ => 6
  | bvToInt : SOp1 .BVToInt fun _ => 0
  | intToBV (w : Int) (s : Bool) : SOp1 (.IntToBV w s) fun _ => 6
  | fpNeg : SOp1 .FPUMinus fun _ => 7
  | fpAbs : SOp1 .FPAbs fun _ => 7
  | fromBinary (e s : Int) : SOp1 (.FPFromBinary e s) fun _ => 7
  | fpToReal : SOp1 .FPToReal fun _ => 4
  | isZero : SOp1 .FPIsZero fun _ => 1
  | isInfinite : SOp1 .FPIsInfinite fun _ => 1
  | isNaN : SOp1 .FPIsNaN fun _ => 1
  | isNegative : SOp1 .FPIsNegative fun _ => 1
  | isPositive : SOp1 .FPIsPositive fun _ => 1
  | isNormal : SOp1 .FPIsNormal fun _ => 1
  | isSubnormal : SOp1 .FPIsSubnormal fun _ => 1

/-- The operators on two scalars. -/
inductive SOp2 : (Expr → Expr → Expr) → (Nat → Nat → Nat) → Prop where
  | plus : SOp2 .Plus fun k _ => k
  | minus : SOp2 .Minus fun k _ => k
  | times : SOp2 .Times fun k _ => k
  | div : SOp2 .Division fun k _ => k
  | rem : SOp2 .Remainder fun k _ => k
  | mod : SOp2 .Modulo fun k _ => k
  | lt : SOp2 .LessThan fun _ _ => 1
  | gt : SOp2 .GreaterThan fun _ _ => 1
  | le : SOp2 .LessEquals fun _ _ => 1
  | ge : SOp2 .GreaterEquals fun _ _ => 1
  | concat : SOp2 .StringConcat fun _ _ => 5
  | bvAnd : SOp2 .BVAnd fun _ _ => 6
  | bvOr : SOp2 .BVOr fun _ _ => 6
  | bvXor : SOp2 .BVXor fun _ _ => 6
  | shl : SOp2 .BVShiftLeft fun _ _ => 6
  | ashr : SOp2 .BVAShiftRight fun _ _ => 6
  | lshr : SOp2 .BVLShiftRight fun _ _ => 6
  | fpEq : SOp2 .FPEquals fun _ _ => 1
  | fpLt : SOp2 .FPLessThan fun _ _ => 1
  | fpGt : SOp2 .FPGreaterThan fun _ _ => 1
  | fpLe : SOp2 .FPLessEquals fun _ _ => 1
  | fpGe : SOp2 .FPGreaterEquals fun _ _ => 1
  | fpMax : SOp2 .FPMax fun _ _ => 7
  | fpMin : SOp2 .FPMin fun _ _ => 7
  | fpRound : SOp2 .FPRound fun _ _ => 7
  | sqrt : SOp2 .Sqrt fun _ _ => 7
  | fpCast (e s : Int) : SOp2 (.FPCast e s) fun _ _ => 7
  | fpToBV (w : Int) (s : Bool) : SOp2 (.FPToBV w s) fun _ _ => 6

/-- The operators on three scalars, with the kind of their results. -/
inductive SOp3 : (Expr → Expr → Expr → Expr) → Nat → Prop where
  | sub : SOp3 .SubString 5
  | fpAdd : SOp3 .FPAdd 7
  | fpSub : SOp3 .FPSub 7
  | fpMul : SOp3 .FPMul 7
  | fpDiv : SOp3 .FPDiv 7

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}

theorem lit_ok {e : Expr} {k : Nat} (h : litKind e = some k) {v : Value}
    (hv : fevalA A G O P n env e = .Ok v) : baseKind v = some k ∧
      ∀ A' G' m env', fevalA A' G' O P m env' e = .Ok v := by
  cases e <;> simp only [litKind, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    rw [fevalA] at hv <;>
    refine ⟨?_, fun A' G' m env' => by rw [fevalA]; exact hv⟩
  all_goals first
    | (cases hv; rfl)
    | (simp only [real] at hv; split at hv <;> cases hv; rfl)

theorem op1_ok {op : Expr → Expr} {f : Nat → Nat} (h : SOp1 op f) {a : Expr} {v : Value}
    (hv : fevalA A G O P n env (op a) = .Ok v) : ∃ x, fevalA A G O P n env a = .Ok x ∧
      ∀ k, baseKind x = some k → baseKind v = some (f k) ∧ ∀ A' G' m env' a',
        fevalA A' G' O P m env' a' = .Ok x → fevalA A' G' O P m env' (op a') = .Ok v := by
  cases hx : fevalA A G O P n env a with
  | Ok x =>
    refine ⟨x, rfl, fun k hk => ⟨?_, fun A' G' m env' a' h' => ?_⟩⟩
    · cases h <;>
        simp only [fevalA, feval_boolA, feval_intA, feval_stringA, hx] at hv <;>
        cases x <;> simp only [baseKind, reduceCtorEq, Option.some.injEq] at hk <;>
        (try simp only [arith_neg, fp_neg, fp_abs, fp_class, bv_cast, real, reduceCtorEq] at hv) <;>
        (repeat' split at hv) <;>
        first
          | (cases hv; first | rfl | exact congrArg some hk)
          | cases hv
    · cases h <;>
        simp only [fevalA, feval_boolA, feval_intA, feval_stringA, hx] at hv <;>
        simp only [fevalA, feval_boolA, feval_intA, feval_stringA, h'] <;> exact hv
  | Stuck =>
    exfalso
    cases h <;> simp only [fevalA, feval_boolA, feval_intA, feval_stringA, hx, reduceCtorEq] at hv
  | OutOfFuel =>
    exfalso
    cases h <;> simp only [fevalA, feval_boolA, feval_intA, feval_stringA, hx, reduceCtorEq] at hv

theorem real_kind {n d : Int} {v : Value} (h : real n d = .Ok v) : baseKind v = some 4 := by
  simp only [real] at h; split at h <;> cases h; rfl

/-- The arithmetic operators have results of the kind of their first operand. -/
theorem arith_kind {a b v : Value} (h : arith_plus a b = .Ok v ∨ arith_minus a b = .Ok v ∨
    arith_times a b = .Ok v ∨ arith_div a b = .Ok v ∨ arith_rem a b = .Ok v ∨
    arith_mod a b = .Ok v) : baseKind v = baseKind a := by
  rcases h with h | h | h | h | h | h <;>
    cases a <;> simp only [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
      reduceCtorEq] at h <;>
    cases b <;> simp only [reduceCtorEq] at h <;>
    (repeat' split at h) <;>
    first
      | exact real_kind h
      | (cases h; rfl)
      | cases h

theorem bv_kind {op : BitOp} {a b v : Value} (h : bv_binary op a b = .Ok v) :
    baseKind v = some 6 := by
  simp only [bv_binary] at h
  (repeat' split at h) <;> cases h
  cases op <;> rfl

theorem fp_kind {op : FPOp} {rm : RoundingMode} {a b v : Value}
    (h : fp_binary op rm a b = .Ok v) : baseKind v = some 7 := by
  simp only [fp_binary] at h
  (repeat' split at h) <;> cases h
  rfl

theorem rel_kind {op : FPRel} {a b v : Value} (h : fp_rel op a b = .Ok v) :
    baseKind v = some 1 := by
  simp only [fp_rel] at h
  (repeat' split at h) <;> cases h <;> rfl

theorem op2_ok {op : Expr → Expr → Expr} {f : Nat → Nat → Nat} (h : SOp2 op f) {a b : Expr}
    {v : Value} (hv : fevalA A G O P n env (op a b) = .Ok v) :
    ∃ x y, fevalA A G O P n env a = .Ok x ∧ fevalA A G O P n env b = .Ok y ∧
      ∀ k l, baseKind x = some k → baseKind y = some l → baseKind v = some (f k l) ∧
        ∀ A' G' m env' a' b', fevalA A' G' O P m env' a' = .Ok x →
          fevalA A' G' O P m env' b' = .Ok y → fevalA A' G' O P m env' (op a' b') = .Ok v := by
  cases hx : fevalA A G O P n env a with
  | Ok x =>
    cases hy : fevalA A G O P n env b with
    | Ok y =>
      refine ⟨x, y, rfl, rfl, fun k l hk hl => ⟨?_, fun A' G' m env' a' b' h' h'' => ?_⟩⟩
      · cases h <;>
          simp only [fevalA, feval_stringA, feval_rmA, hx, hy] at hv <;>
          first
            | exact (arith_kind (.inl hv)).trans hk
            | exact (arith_kind (.inr (.inl hv))).trans hk
            | exact (arith_kind (.inr (.inr (.inl hv)))).trans hk
            | exact (arith_kind (.inr (.inr (.inr (.inl hv))))).trans hk
            | exact (arith_kind (.inr (.inr (.inr (.inr (.inl hv)))))).trans hk
            | exact (arith_kind (.inr (.inr (.inr (.inr (.inr hv)))))).trans hk
            | exact bv_kind hv
            | exact fp_kind hv
            | exact rel_kind hv
            | ((repeat' split at hv) <;> cases hv <;> rfl)
      · cases h <;>
          simp only [fevalA, feval_stringA, feval_rmA, hx, hy] at hv <;>
          simp only [fevalA, feval_stringA, feval_rmA, h', h''] <;> exact hv
    | Stuck =>
      exfalso
      cases h <;> simp only [fevalA, feval_stringA, feval_rmA, hx, hy, reduceCtorEq] at hv <;>
        (repeat' split at hv) <;> cases hv
    | OutOfFuel =>
      exfalso
      cases h <;> simp only [fevalA, feval_stringA, feval_rmA, hx, hy, reduceCtorEq] at hv <;>
        (repeat' split at hv) <;> cases hv
  | Stuck =>
    exfalso
    cases h <;> simp only [fevalA, feval_stringA, feval_rmA, hx, reduceCtorEq] at hv
  | OutOfFuel =>
    exfalso
    cases h <;> simp only [fevalA, feval_stringA, feval_rmA, hx, reduceCtorEq] at hv

theorem op3_ok {op : Expr → Expr → Expr → Expr} {k : Nat} (h : SOp3 op k) {a b c : Expr}
    {v : Value} (hv : fevalA A G O P n env (op a b c) = .Ok v) :
    ∃ x y z, fevalA A G O P n env a = .Ok x ∧ fevalA A G O P n env b = .Ok y ∧
      fevalA A G O P n env c = .Ok z ∧ baseKind v = some k ∧
        ∀ A' G' m env' a' b' c', fevalA A' G' O P m env' a' = .Ok x →
          fevalA A' G' O P m env' b' = .Ok y → fevalA A' G' O P m env' c' = .Ok z →
            fevalA A' G' O P m env' (op a' b' c') = .Ok v := by
  cases hx : fevalA A G O P n env a with
  | Ok x =>
    cases hy : fevalA A G O P n env b with
    | Ok y =>
      cases hz : fevalA A G O P n env c with
      | Ok z =>
        refine ⟨x, y, z, rfl, rfl, rfl, ?_, fun A' G' m env' a' b' c' h' h'' h3 => ?_⟩
        · cases h <;>
            simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy, hz, fp_binary] at hv <;>
            (repeat' split at hv) <;> cases hv <;> rfl
        · cases h <;>
            simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy, hz] at hv <;>
            simp only [fevalA, feval_intA, feval_stringA, feval_rmA, h', h'', h3] <;> exact hv
      | Stuck =>
        exfalso
        cases h <;> simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy, hz] at hv <;>
          (repeat' split at hv) <;> cases hv
      | OutOfFuel =>
        exfalso
        cases h <;> simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy, hz] at hv <;>
          (repeat' split at hv) <;> cases hv
    | Stuck =>
      exfalso
      cases h <;> simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy] at hv <;> (repeat' split at hv) <;> cases hv
    | OutOfFuel =>
      exfalso
      cases h <;> simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy] at hv <;> (repeat' split at hv) <;> cases hv
  | Stuck =>
    exfalso
    cases h <;> simp only [fevalA, feval_stringA, feval_rmA, hx, reduceCtorEq] at hv
  | OutOfFuel =>
    exfalso
    cases h <;> simp only [fevalA, feval_stringA, feval_rmA, hx, reduceCtorEq] at hv

theorem fma_ok {r a b c : Expr} {v : Value}
    (hv : fevalA A G O P n env (.FPFMA r a b c) = .Ok v) :
    ∃ u x y z, fevalA A G O P n env r = .Ok u ∧ fevalA A G O P n env a = .Ok x ∧
      fevalA A G O P n env b = .Ok y ∧ fevalA A G O P n env c = .Ok z ∧ baseKind v = some 7 ∧
        ∀ A' G' m env' r' a' b' c', fevalA A' G' O P m env' r' = .Ok u →
          fevalA A' G' O P m env' a' = .Ok x → fevalA A' G' O P m env' b' = .Ok y →
            fevalA A' G' O P m env' c' = .Ok z →
              fevalA A' G' O P m env' (.FPFMA r' a' b' c') = .Ok v := by
  rw [fevalA] at hv
  cases hu : fevalA A G O P n env r <;> simp only [feval_rmA, hu, reduceCtorEq] at hv
  next u =>
  cases u <;> simp only [reduceCtorEq] at hv
  cases hx : fevalA A G O P n env a <;> simp only [hx, reduceCtorEq] at hv
  cases hy : fevalA A G O P n env b <;> simp only [hy, reduceCtorEq] at hv
  cases hz : fevalA A G O P n env c <;> simp only [hz, reduceCtorEq] at hv
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_, fun A' G' m env' r' a' b' c' h1 h2 h3 h4 => ?_⟩
  · simp only [fp_fma] at hv
    (repeat' split at hv) <;> cases hv <;> rfl
  · simp only [fevalA, feval_rmA, h1, h2, h3, h4]; exact hv

end

end Inox.Quotient
