/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FEval
import Inox.PrimValid

/-!
# Operators on primitive values

The operators whose operands and results are primitive values: integers, booleans, characters,
the unit, reals, bit-vectors, floating-point numbers and rounding modes. `PrimOp e e' es es' ks k`
says that `e` and `e'` are the same operator, on the operands `es` and `es'`, of the kinds `ks`,
with a result of the kind `k`. Such an operator is a function of the values of its operands
alone: where the operands of `e'` have the values of those of `e`, `e'` has the value of `e`,
whatever the program, the environment and the fuel (`primOp_cong`).
-/

namespace Inox.Prim

open Inox.Semantics

/-- The classes of the primitive values other than integers and booleans. Two values of the same
class can be compared, and the comparison of two of different classes is stuck. -/
inductive PrimC where
  | unit
  | char
  | real
  | string
  | bv
  | fp
  | rm
deriving DecidableEq

/-- Whether a value is a valid value of a class: a character of a code below 65536, a reduced
fraction, a string of valid characters, a bit vector whose bits are below its width, and, at widths
of at least one bit of exponent and two of significand, a floating-point value whose bits are below
its width and canonical. These are the values of the types of the class. -/
def PrimC.has : PrimC → Value → Bool
  | .unit, .UnitV | .rm, .RoundingModeV _ => true
  | .char, .CharV c => decide (0 ≤ c ∧ c < 65536)
  | .real, .RealV n d => decide (0 < d ∧ gcd (abs n) d = 1)
  | .string, .StringV cs => valid_chars cs
  | .bv, .BVV _ w x => decide (0 ≤ x ∧ x < pow2 w)
  | .fp, .FPV e s x => decide (1 ≤ e → 2 ≤ s → (0 ≤ x ∧ x < pow2 (e + s)) ∧ fp_canonical e s x = x)
  | _, _ => false

/-- The kinds of the operands and results of the operators on primitive values. -/
inductive PrimK where
  | int
  | bool
  | prim (c : PrimC)
deriving DecidableEq

/-- The values of a kind: an integer, a boolean, or a primitive value of a class. -/
def PrimK.Has : PrimK → Value → Prop
  | .int, v => ∃ n, v = .IntV n
  | .bool, v => ∃ b, v = .BoolV b
  | .prim c, v => c.has v = true

/-- The operators on primitive values that the encoders keep. -/
inductive PrimOp : Expr → Expr → List Expr → List Expr → List PrimK → PrimK → Prop where
  | char {c : Int} (h : 0 ≤ c ∧ c < 65536) : PrimOp (.CharLiteral c) (.CharLiteral c) [] [] [] (.prim .char)
  | unit : PrimOp .UnitLiteral .UnitLiteral [] [] [] (.prim .unit)
  | fpLit {e s b : Int} (h : 0 ≤ b ∧ b < pow2 (e + s)) :
      PrimOp (.FPLiteral e s b) (.FPLiteral e s b) [] [] [] (.prim .fp)
  | rne : PrimOp .RoundNearestTiesToEven .RoundNearestTiesToEven [] [] [] (.prim .rm)
  | rna : PrimOp .RoundNearestTiesToAway .RoundNearestTiesToAway [] [] [] (.prim .rm)
  | rtp : PrimOp .RoundTowardPositive .RoundTowardPositive [] [] [] (.prim .rm)
  | rtn : PrimOp .RoundTowardNegative .RoundTowardNegative [] [] [] (.prim .rm)
  | rtz : PrimOp .RoundTowardZero .RoundTowardZero [] [] [] (.prim .rm)
  | plus {c : PrimC} (a b a' b' : Expr) :
      PrimOp (.Plus a b) (.Plus a' b') [a, b] [a', b'] [.prim c, .prim c] (.prim c)
  | minus {c : PrimC} (a b a' b' : Expr) :
      PrimOp (.Minus a b) (.Minus a' b') [a, b] [a', b'] [.prim c, .prim c] (.prim c)
  | times {c : PrimC} (a b a' b' : Expr) :
      PrimOp (.Times a b) (.Times a' b') [a, b] [a', b'] [.prim c, .prim c] (.prim c)
  | rem {c : PrimC} (a b a' b' : Expr) :
      PrimOp (.Remainder a b) (.Remainder a' b') [a, b] [a', b'] [.prim c, .prim c] (.prim c)
  | mod {c : PrimC} (a b a' b' : Expr) :
      PrimOp (.Modulo a b) (.Modulo a' b') [a, b] [a', b'] [.prim c, .prim c] (.prim c)
  | uminus {c : PrimC} (a a' : Expr) : PrimOp (.UMinus a) (.UMinus a') [a] [a'] [.prim c] (.prim c)
  | lt {c : PrimC} (a b a' b' : Expr) :
      PrimOp (.LessThan a b) (.LessThan a' b') [a, b] [a', b'] [.prim c, .prim c] .bool
  | gt {c : PrimC} (a b a' b' : Expr) :
      PrimOp (.GreaterThan a b) (.GreaterThan a' b') [a, b] [a', b'] [.prim c, .prim c] .bool
  | le {c : PrimC} (a b a' b' : Expr) :
      PrimOp (.LessEquals a b) (.LessEquals a' b') [a, b] [a', b'] [.prim c, .prim c] .bool
  | ge {c : PrimC} (a b a' b' : Expr) :
      PrimOp (.GreaterEquals a b) (.GreaterEquals a' b') [a, b] [a', b'] [.prim c, .prim c] .bool
  | bvNot (a a' : Expr) : PrimOp (.BVNot a) (.BVNot a') [a] [a'] [.prim .bv] (.prim .bv)
  | bvAnd (a b a' b' : Expr) :
      PrimOp (.BVAnd a b) (.BVAnd a' b') [a, b] [a', b'] [.prim .bv, .prim .bv] (.prim .bv)
  | bvOr (a b a' b' : Expr) :
      PrimOp (.BVOr a b) (.BVOr a' b') [a, b] [a', b'] [.prim .bv, .prim .bv] (.prim .bv)
  | bvXor (a b a' b' : Expr) :
      PrimOp (.BVXor a b) (.BVXor a' b') [a, b] [a', b'] [.prim .bv, .prim .bv] (.prim .bv)
  | bvShl (a b a' b' : Expr) :
      PrimOp (.BVShiftLeft a b) (.BVShiftLeft a' b') [a, b] [a', b'] [.prim .bv, .prim .bv] (.prim .bv)
  | bvAShr (a b a' b' : Expr) :
      PrimOp (.BVAShiftRight a b) (.BVAShiftRight a' b') [a, b] [a', b'] [.prim .bv, .prim .bv] (.prim .bv)
  | bvLShr (a b a' b' : Expr) :
      PrimOp (.BVLShiftRight a b) (.BVLShiftRight a' b') [a, b] [a', b'] [.prim .bv, .prim .bv] (.prim .bv)
  | narrow (a a' : Expr) (w : Int) :
      PrimOp (.BVNarrowingCast a w) (.BVNarrowingCast a' w) [a] [a'] [.prim .bv] (.prim .bv)
  | widen (a a' : Expr) (w : Int) :
      PrimOp (.BVWideningCast a w) (.BVWideningCast a' w) [a] [a'] [.prim .bv] (.prim .bv)
  | bvToInt (a a' : Expr) : PrimOp (.BVToInt a) (.BVToInt a') [a] [a'] [.prim .bv] .int
  | intToBV (w : Int) (s : Bool) (a a' : Expr) :
      PrimOp (.IntToBV w s a) (.IntToBV w s a') [a] [a'] [.int] (.prim .bv)
  | fpEq (a b a' b' : Expr) :
      PrimOp (.FPEquals a b) (.FPEquals a' b') [a, b] [a', b'] [.prim .fp, .prim .fp] .bool
  | fpAdd (m a b m' a' b' : Expr) :
      PrimOp (.FPAdd m a b) (.FPAdd m' a' b') [m, a, b] [m', a', b'] [.prim .rm, .prim .fp, .prim .fp] (.prim .fp)
  | fpSub (m a b m' a' b' : Expr) :
      PrimOp (.FPSub m a b) (.FPSub m' a' b') [m, a, b] [m', a', b'] [.prim .rm, .prim .fp, .prim .fp] (.prim .fp)
  | fpMul (m a b m' a' b' : Expr) :
      PrimOp (.FPMul m a b) (.FPMul m' a' b') [m, a, b] [m', a', b'] [.prim .rm, .prim .fp, .prim .fp] (.prim .fp)
  | fpDiv (m a b m' a' b' : Expr) :
      PrimOp (.FPDiv m a b) (.FPDiv m' a' b') [m, a, b] [m', a', b'] [.prim .rm, .prim .fp, .prim .fp] (.prim .fp)
  | fpFMA (m a b c m' a' b' c' : Expr) :
      PrimOp (.FPFMA m a b c) (.FPFMA m' a' b' c') [m, a, b, c] [m', a', b', c']
        [.prim .rm, .prim .fp, .prim .fp, .prim .fp] (.prim .fp)
  | fpNeg (a a' : Expr) : PrimOp (.FPUMinus a) (.FPUMinus a') [a] [a'] [.prim .fp] (.prim .fp)
  | fpAbs (a a' : Expr) : PrimOp (.FPAbs a) (.FPAbs a') [a] [a'] [.prim .fp] (.prim .fp)
  | fpMax (a b a' b' : Expr) :
      PrimOp (.FPMax a b) (.FPMax a' b') [a, b] [a', b'] [.prim .fp, .prim .fp] (.prim .fp)
  | fpMin (a b a' b' : Expr) :
      PrimOp (.FPMin a b) (.FPMin a' b') [a, b] [a', b'] [.prim .fp, .prim .fp] (.prim .fp)
  | fpRound (m a m' a' : Expr) :
      PrimOp (.FPRound m a) (.FPRound m' a') [m, a] [m', a'] [.prim .rm, .prim .fp] (.prim .fp)
  | sqrt (m a m' a' : Expr) : PrimOp (.Sqrt m a) (.Sqrt m' a') [m, a] [m', a'] [.prim .rm, .prim .fp] (.prim .fp)
  | fpCast (e s : Int) (m a m' a' : Expr) :
      PrimOp (.FPCast e s m a) (.FPCast e s m' a') [m, a] [m', a'] [.prim .rm, .prim .fp] (.prim .fp)
  | fpFromBinary (e s : Int) (a a' : Expr) :
      PrimOp (.FPFromBinary e s a) (.FPFromBinary e s a') [a] [a'] [.prim .bv] (.prim .fp)
  | fpToBV (w : Int) (sg : Bool) (m a m' a' : Expr) :
      PrimOp (.FPToBV w sg m a) (.FPToBV w sg m' a') [m, a] [m', a'] [.prim .rm, .prim .fp] (.prim .bv)
  | fpToReal (a a' : Expr) : PrimOp (.FPToReal a) (.FPToReal a') [a] [a'] [.prim .fp] (.prim .real)
  | fpLt (a b a' b' : Expr) :
      PrimOp (.FPLessThan a b) (.FPLessThan a' b') [a, b] [a', b'] [.prim .fp, .prim .fp] .bool
  | fpGt (a b a' b' : Expr) :
      PrimOp (.FPGreaterThan a b) (.FPGreaterThan a' b') [a, b] [a', b'] [.prim .fp, .prim .fp] .bool
  | fpLe (a b a' b' : Expr) :
      PrimOp (.FPLessEquals a b) (.FPLessEquals a' b') [a, b] [a', b'] [.prim .fp, .prim .fp] .bool
  | fpGe (a b a' b' : Expr) :
      PrimOp (.FPGreaterEquals a b) (.FPGreaterEquals a' b') [a, b] [a', b'] [.prim .fp, .prim .fp] .bool
  | fpIsZero (a a' : Expr) : PrimOp (.FPIsZero a) (.FPIsZero a') [a] [a'] [.prim .fp] .bool
  | fpIsInfinite (a a' : Expr) : PrimOp (.FPIsInfinite a) (.FPIsInfinite a') [a] [a'] [.prim .fp] .bool
  | fpIsNaN (a a' : Expr) : PrimOp (.FPIsNaN a) (.FPIsNaN a') [a] [a'] [.prim .fp] .bool
  | fpIsNegative (a a' : Expr) : PrimOp (.FPIsNegative a) (.FPIsNegative a') [a] [a'] [.prim .fp] .bool
  | fpIsPositive (a a' : Expr) : PrimOp (.FPIsPositive a) (.FPIsPositive a') [a] [a'] [.prim .fp] .bool
  | fpIsNormal (a a' : Expr) : PrimOp (.FPIsNormal a) (.FPIsNormal a') [a] [a'] [.prim .fp] .bool
  | fpIsSubnormal (a a' : Expr) :
      PrimOp (.FPIsSubnormal a) (.FPIsSubnormal a') [a] [a'] [.prim .fp] .bool

section
variable {A A' : Asm} {G G' : Graph} {O O' : Oracle} {P P' : Program} {fuel fuel' : Int}
  {env env' : Env}

theorem rmA_ok {e : Expr} {m : RoundingMode} (h : feval_rmA A G O P fuel env e = .Ok m) :
    fevalA A G O P fuel env e = .Ok (.RoundingModeV m) := by
  simp only [feval_rmA] at h
  split at h
  · next w hw => split at h <;> simp_all
  · cases h
  · cases h

theorem intA_ok {e : Expr} {n : Int} (h : feval_intA A G O P fuel env e = .Ok n) :
    fevalA A G O P fuel env e = .Ok (.IntV n) := by
  simp only [feval_intA] at h
  split at h
  · next w hw => split at h <;> simp_all
  · cases h
  · cases h

/-- The operands of an operator that has a value have values. -/
theorem primOp_args {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK} {v : Value}
    (hp : PrimOp e e' es es' ks k) (he : fevalA A G O P fuel env e = .Ok v) :
    ∃ ws, feval_listA A G O P fuel env es = .Ok ws := by
  cases hp <;> simp only [fevalA] at he <;> simp only [feval_listA] <;>
    (repeat' split at he) <;>
    (try (cases he; done)) <;>
    simp_all [rmA_ok, intA_ok]


theorem listA_cons {e : Expr} {es : List Expr} {ws : List Value} :
    feval_listA A G O P fuel env (e :: es) = .Ok ws ↔
      ∃ w ws', fevalA A G O P fuel env e = .Ok w ∧ feval_listA A G O P fuel env es = .Ok ws' ∧
        ws = w :: ws' := by
  rw [feval_listA]
  constructor
  · intro h
    split at h
    · next w hw =>
      split at h
      · next ws' hws => cases h; exact ⟨w, ws', hw, hws, rfl⟩
      · cases h
      · cases h
    · cases h
    · cases h
  · rintro ⟨w, ws', hw, hws, rfl⟩
    simp only [hw, hws]

theorem listA_nil {ws : List Value} : feval_listA A G O P fuel env [] = .Ok ws ↔ ws = [] := by
  rw [feval_listA]
  constructor
  · intro h; cases h; rfl
  · rintro rfl; rfl

/-- An operator whose operands have the values of those of another has its value. -/
theorem primOp_cong {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK}
    {ws : List Value} {v : Value} (hp : PrimOp e e' es es' ks k)
    (h1 : feval_listA A G O P fuel env es = .Ok ws)
    (h2 : feval_listA A' G' O' P' fuel' env' es' = .Ok ws)
    (he : fevalA A G O P fuel env e = .Ok v) : fevalA A' G' O' P' fuel' env' e' = .Ok v := by
  cases hp
  all_goals
    simp only [listA_cons, listA_nil] at h1 h2
    (try casesm* ∃ _, _, _ ∧ _)
    subst_vars
    simp only [List.cons.injEq, and_true] at *
    (try casesm* _ ∧ _)
    subst_vars
    simp_all [fevalA, feval_rmA, feval_intA]

/-- The values are of the kinds. -/
def AllHas : List PrimK → List Value → Prop
  | [], [] => True
  | k :: ks, v :: vs => k.Has v ∧ AllHas ks vs
  | _, _ => False

/-- The operators that take reals and bit-vectors give values of the class of their operands. -/
theorem arith_class {c : PrimC} {a v : Value} (ha : c.has a = true)
    (h : (∃ b, arith_plus a b = .Ok v) ∨ (∃ b, arith_minus a b = .Ok v) ∨
      (∃ b, arith_times a b = .Ok v) ∨ (∃ b, arith_rem a b = .Ok v) ∨
      (∃ b, arith_mod a b = .Ok v) ∨ (∃ b, arith_div a b = .Ok v) ∨ arith_neg a = .Ok v) :
    c.has v = true := by
  cases a <;> cases c <;> simp only [PrimC.has, Bool.false_eq_true] at ha <;>
    rcases h with ⟨b, h⟩ | ⟨b, h⟩ | ⟨b, h⟩ | ⟨b, h⟩ | ⟨b, h⟩ | ⟨b, h⟩ | h <;>
    simp only [arith_plus, arith_minus, arith_times, arith_rem, arith_mod, arith_div,
      arith_neg] at h <;>
    (repeat' split at h) <;> (try (cases h; done)) <;>
    first
    | (obtain ⟨n', d', rfl, h1, h2⟩ := Valid.real_valid h; simp [PrimC.has, h1, h2])
    | (cases h
       first
       | exact ha
       | (simp only [PrimC.has, bv, decide_eq_true_eq]; exact Valid.bv_range _ _)
       | (simp only [PrimC.has, decide_eq_true_eq, Valid.abs_neg] at ha ⊢; exact ha))

/-- A floating-point value whose bits are in range and canonical at widths of at least one bit of
exponent and two of significand is valid. -/
theorem fp_has_of {e s r : Int}
    (h : 1 ≤ e → 2 ≤ s → Lowered.FpRange.InR e s r ∧ fp_canonical e s r = r) :
    PrimC.has .fp (.FPV e s r) = true := by
  simp only [PrimC.has, decide_eq_true_eq]; exact h

theorem fp_of_has {e s x : Int} (h : PrimC.has .fp (.FPV e s x) = true) (he : 1 ≤ e)
    (hs : 2 ≤ s) : Lowered.FpRange.InR e s x := by
  simp only [PrimC.has, decide_eq_true_eq] at h; exact (h he hs).1

theorem fp_den {v : Value} (h : PrimC.has .fp v = true ∨ PrimC.has .bv v = true ∨
    PrimC.has .real v = true) : ∀ n d, v = .RealV n d → 0 ≤ d := by
  rintro n d rfl
  simp only [PrimC.has, decide_eq_true_eq, Bool.false_eq_true, false_or] at h
  omega

set_option hygiene false in
/-- Splits the operands of an operator and the cases of its evaluation. -/
local macro "prim_pre" : tactic => `(tactic| (
  repeat (rw [listA_cons] at h1; obtain ⟨_, _, _, h1, rfl⟩ := h1)
  rw [listA_nil] at h1
  subst h1
  simp only [AllHas, PrimK.Has, and_true] at hw
  (try casesm* _ ∧ _)
  simp only [fevalA, arith_lt, arith_le, bv_binary, bv_cast, fp_binary, fp_rel, fp_class, *] at he
  (repeat' split at he) <;> (try (cases he; done))))

/-- The value of an operator is of the kind of its result, where those of its operands are of
theirs. -/
theorem primOp_has {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK}
    {ws : List Value} {v : Value} (hp : PrimOp e e' es es' ks k)
    (h1 : feval_listA A G O P fuel env es = .Ok ws) (hw : AllHas ks ws)
    (he : fevalA A G O P fuel env e = .Ok v) : k.Has v := by
  cases hp
  case plus | minus | times | rem | mod | uminus =>
    rw [listA_cons] at h1
    obtain ⟨w, ws', hw1, hr, rfl⟩ := h1
    refine arith_class hw.1 ?_
    simp only [fevalA, hw1] at he
    (try split at he) <;> first | cases he | exact .inl ⟨_, he⟩ |
      exact .inr (.inl ⟨_, he⟩) | exact .inr (.inr (.inl ⟨_, he⟩)) |
      exact .inr (.inr (.inr (.inl ⟨_, he⟩))) | exact .inr (.inr (.inr (.inr (.inl ⟨_, he⟩)))) |
      exact .inr (.inr (.inr (.inr (.inr (.inr he)))))
  case lt | gt | le | ge | fpEq | fpLt | fpGt | fpLe | fpGe | fpIsZero | fpIsInfinite | fpIsNaN
      | fpIsNegative | fpIsPositive | fpIsNormal | fpIsSubnormal | bvToInt =>
    prim_pre
    all_goals (cases he; exact ⟨_, rfl⟩)
  case char h => simp only [fevalA] at he; cases he; simpa [PrimK.Has, PrimC.has] using h
  case unit | rne | rna | rtp | rtn | rtz => simp only [fevalA] at he; cases he; rfl
  case fpLit h =>
    simp only [fevalA] at he; cases he
    exact fp_has_of fun a b => ⟨Lowered.FpRange.fp_canonical_range a b h,
      Lowered.FpCanon.canon_canonical⟩
  case fpToReal =>
    prim_pre
    obtain ⟨n', d', rfl, h1, h2⟩ := Valid.real_valid he
    simp [PrimK.Has, PrimC.has, h1, h2]
  case bvNot | bvAnd | bvOr | bvXor | bvShl | bvAShr | bvLShr | narrow | widen | intToBV
      | fpToBV =>
    prim_pre
    all_goals
      cases he
      simp only [PrimK.Has, PrimC.has, decide_eq_true_eq, bv, bit_op, same_bv,
        Bool.and_eq_true] at *
      (try casesm* _ ∧ _)
      subst_vars
    all_goals first
      | exact Valid.bv_range _ _
      | omega
      | exact Valid.bit_and_range ⟨by assumption, by assumption⟩
      | exact Valid.bit_or_range ⟨by assumption, by assumption⟩ ⟨by assumption, by assumption⟩
      | exact Valid.bit_xor_range ⟨by assumption, by assumption⟩ ⟨by assumption, by assumption⟩
      | exact ⟨Int.ediv_nonneg (by omega) (Int.le_of_lt (Valid.pow2_pos _)),
          Int.lt_of_le_of_lt (Int.ediv_le_self _ (by omega)) (by omega)⟩
  case fpAdd | fpSub | fpMul | fpDiv | fpMax | fpMin =>
    prim_pre
    cases he
    casesm* _ ∧ _
    subst_vars
    exact fp_has_of fun a b => ⟨Lowered.FpRange.fp_op_range a b (fp_of_has (by assumption) a b)
      (fp_of_has (by assumption) a b), Lowered.FpCanon.fp_op_canon a b⟩
  case fpFMA =>
    prim_pre
    cases he
    casesm* _ ∧ _
    subst_vars
    exact fp_has_of fun a b => ⟨Lowered.FpRange.fp_fma_range a b (fp_of_has (by assumption) a b),
      Lowered.FpCanon.fp_fma_canon a b⟩
  case fpNeg =>
    prim_pre
    cases he
    exact fp_has_of fun a b => ⟨Lowered.FpRange.fp_neg_range a b (fp_of_has (by assumption) a b),
      Lowered.FpCanon.fp_neg_canon a b⟩
  case fpAbs =>
    prim_pre
    cases he
    exact fp_has_of fun a b => ⟨Lowered.FpRange.fp_abs_range a b (fp_of_has (by assumption) a b),
      Lowered.FpCanon.fp_abs_canon a b⟩
  case fpRound =>
    prim_pre
    cases he
    exact fp_has_of fun a b => ⟨Lowered.FpRange.fp_round_integral_range a b
      (fp_of_has (by assumption) a b), Lowered.FpCanon.fp_round_integral_canon a b⟩
  case sqrt =>
    prim_pre
    cases he
    exact fp_has_of fun a b => ⟨Lowered.FpRange.fp_sqrt_range a b
      (fp_of_has (by assumption) a b), Lowered.FpCanon.fp_sqrt_canon a b⟩
  case fpCast =>
    prim_pre
    cases he
    exact fp_has_of fun a b => ⟨Lowered.FpRange.fp_cast_range a b
      (fp_den (.inl (by assumption))) (by assumption),
      Lowered.FpCanon.fp_cast_canon a b (fp_den (.inl (by assumption))) (by assumption)⟩
  case fpFromBinary =>
    prim_pre
    cases he
    subst_vars
    simp only [PrimC.has, decide_eq_true_eq] at *
    exact fp_has_of fun a b => ⟨Lowered.FpRange.fp_canonical_range a b (by assumption),
      Lowered.FpCanon.canon_canonical⟩
end

end Inox.Prim
