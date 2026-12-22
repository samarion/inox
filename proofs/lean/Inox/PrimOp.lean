/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FEval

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

/-- Whether a value is of a class. -/
def PrimC.has : PrimC → Value → Bool
  | .unit, .UnitV | .char, .CharV _ | .real, .RealV _ _ | .string, .StringV _ | .bv, .BVV _ _ _
  | .fp, .FPV _ _ _ | .rm, .RoundingModeV _ => true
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

/-- The operators on primitive values that the encoders keep. An operator that `type_of` accepts
on operands of any scalar type has its operands at any kind `k` of `PrimK`, and its result at the
kind of the type that `type_of` gives it: where the kinds of the values of its operands don't fit,
it is stuck in the input and in its encoding alike. -/
inductive PrimOp : Expr → Expr → List Expr → List Expr → List PrimK → PrimK → Prop where
  | char (c : Int) : PrimOp (.CharLiteral c) (.CharLiteral c) [] [] [] (.prim .char)
  | unit : PrimOp .UnitLiteral .UnitLiteral [] [] [] (.prim .unit)
  | fpLit (e s b : Int) : PrimOp (.FPLiteral e s b) (.FPLiteral e s b) [] [] [] (.prim .fp)
  | rne : PrimOp .RoundNearestTiesToEven .RoundNearestTiesToEven [] [] [] (.prim .rm)
  | rna : PrimOp .RoundNearestTiesToAway .RoundNearestTiesToAway [] [] [] (.prim .rm)
  | rtp : PrimOp .RoundTowardPositive .RoundTowardPositive [] [] [] (.prim .rm)
  | rtn : PrimOp .RoundTowardNegative .RoundTowardNegative [] [] [] (.prim .rm)
  | rtz : PrimOp .RoundTowardZero .RoundTowardZero [] [] [] (.prim .rm)
  | plus {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.Plus a b) (.Plus a' b') [a, b] [a', b'] [k, k] k
  | minus {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.Minus a b) (.Minus a' b') [a, b] [a', b'] [k, k] k
  | times {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.Times a b) (.Times a' b') [a, b] [a', b'] [k, k] k
  | div {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.Division a b) (.Division a' b') [a, b] [a', b'] [k, k] k
  | rem {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.Remainder a b) (.Remainder a' b') [a, b] [a', b'] [k, k] k
  | mod {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.Modulo a b) (.Modulo a' b') [a, b] [a', b'] [k, k] k
  | uminus {k : PrimK} (a a' : Expr) : PrimOp (.UMinus a) (.UMinus a') [a] [a'] [k] k
  | lt {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.LessThan a b) (.LessThan a' b') [a, b] [a', b'] [k, k] .bool
  | gt {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.GreaterThan a b) (.GreaterThan a' b') [a, b] [a', b'] [k, k] .bool
  | le {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.LessEquals a b) (.LessEquals a' b') [a, b] [a', b'] [k, k] .bool
  | ge {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.GreaterEquals a b) (.GreaterEquals a' b') [a, b] [a', b'] [k, k] .bool
  | bvNot {k : PrimK} (a a' : Expr) : PrimOp (.BVNot a) (.BVNot a') [a] [a'] [k] k
  | bvAnd {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.BVAnd a b) (.BVAnd a' b') [a, b] [a', b'] [k, k] k
  | bvOr {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.BVOr a b) (.BVOr a' b') [a, b] [a', b'] [k, k] k
  | bvXor {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.BVXor a b) (.BVXor a' b') [a, b] [a', b'] [k, k] k
  | bvShl {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.BVShiftLeft a b) (.BVShiftLeft a' b') [a, b] [a', b'] [k, k] k
  | bvAShr {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.BVAShiftRight a b) (.BVAShiftRight a' b') [a, b] [a', b'] [k, k] k
  | bvLShr {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.BVLShiftRight a b) (.BVLShiftRight a' b') [a, b] [a', b'] [k, k] k
  | narrow (a a' : Expr) (w : Int) :
      PrimOp (.BVNarrowingCast a w) (.BVNarrowingCast a' w) [a] [a'] [.prim .bv] (.prim .bv)
  | widen (a a' : Expr) (w : Int) :
      PrimOp (.BVWideningCast a w) (.BVWideningCast a' w) [a] [a'] [.prim .bv] (.prim .bv)
  | bvToInt (a a' : Expr) : PrimOp (.BVToInt a) (.BVToInt a') [a] [a'] [.prim .bv] .int
  | intToBV (w : Int) (s : Bool) (a a' : Expr) :
      PrimOp (.IntToBV w s a) (.IntToBV w s a') [a] [a'] [.int] (.prim .bv)
  | fpEq {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPEquals a b) (.FPEquals a' b') [a, b] [a', b'] [k, k] .bool
  | fpAdd {k : PrimK} (m a b m' a' b' : Expr) :
      PrimOp (.FPAdd m a b) (.FPAdd m' a' b') [m, a, b] [m', a', b'] [.prim .rm, k, k] k
  | fpSub {k : PrimK} (m a b m' a' b' : Expr) :
      PrimOp (.FPSub m a b) (.FPSub m' a' b') [m, a, b] [m', a', b'] [.prim .rm, k, k] k
  | fpMul {k : PrimK} (m a b m' a' b' : Expr) :
      PrimOp (.FPMul m a b) (.FPMul m' a' b') [m, a, b] [m', a', b'] [.prim .rm, k, k] k
  | fpDiv {k : PrimK} (m a b m' a' b' : Expr) :
      PrimOp (.FPDiv m a b) (.FPDiv m' a' b') [m, a, b] [m', a', b'] [.prim .rm, k, k] k
  | fpFMA {k : PrimK} (m a b c m' a' b' c' : Expr) :
      PrimOp (.FPFMA m a b c) (.FPFMA m' a' b' c') [m, a, b, c] [m', a', b', c']
        [.prim .rm, k, k, k] k
  | fpNeg {k : PrimK} (a a' : Expr) : PrimOp (.FPUMinus a) (.FPUMinus a') [a] [a'] [k] k
  | fpAbs {k : PrimK} (a a' : Expr) : PrimOp (.FPAbs a) (.FPAbs a') [a] [a'] [k] k
  | fpMax {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPMax a b) (.FPMax a' b') [a, b] [a', b'] [k, k] k
  | fpMin {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPMin a b) (.FPMin a' b') [a, b] [a', b'] [k, k] k
  | fpRound {k : PrimK} (m a m' a' : Expr) :
      PrimOp (.FPRound m a) (.FPRound m' a') [m, a] [m', a'] [.prim .rm, k] k
  | sqrt {k : PrimK} (m a m' a' : Expr) :
      PrimOp (.Sqrt m a) (.Sqrt m' a') [m, a] [m', a'] [.prim .rm, k] k
  | fpCast {k : PrimK} (e s : Int) (m a m' a' : Expr) :
      PrimOp (.FPCast e s m a) (.FPCast e s m' a') [m, a] [m', a'] [.prim .rm, k] (.prim .fp)
  | fpFromBinary {k : PrimK} (e s : Int) (a a' : Expr) :
      PrimOp (.FPFromBinary e s a) (.FPFromBinary e s a') [a] [a'] [k] (.prim .fp)
  | fpToBV {k : PrimK} (w : Int) (sg : Bool) (m a m' a' : Expr) :
      PrimOp (.FPToBV w sg m a) (.FPToBV w sg m' a') [m, a] [m', a'] [.prim .rm, k] (.prim .bv)
  | fpToReal {k : PrimK} (a a' : Expr) : PrimOp (.FPToReal a) (.FPToReal a') [a] [a'] [k] (.prim .real)
  | fpLt {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPLessThan a b) (.FPLessThan a' b') [a, b] [a', b'] [k, k] .bool
  | fpGt {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPGreaterThan a b) (.FPGreaterThan a' b') [a, b] [a', b'] [k, k] .bool
  | fpLe {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPLessEquals a b) (.FPLessEquals a' b') [a, b] [a', b'] [k, k] .bool
  | fpGe {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPGreaterEquals a b) (.FPGreaterEquals a' b') [a, b] [a', b'] [k, k] .bool
  | fpIsZero {k : PrimK} (a a' : Expr) : PrimOp (.FPIsZero a) (.FPIsZero a') [a] [a'] [k] .bool
  | fpIsInfinite {k : PrimK} (a a' : Expr) :
      PrimOp (.FPIsInfinite a) (.FPIsInfinite a') [a] [a'] [k] .bool
  | fpIsNaN {k : PrimK} (a a' : Expr) : PrimOp (.FPIsNaN a) (.FPIsNaN a') [a] [a'] [k] .bool
  | fpIsNegative {k : PrimK} (a a' : Expr) :
      PrimOp (.FPIsNegative a) (.FPIsNegative a') [a] [a'] [k] .bool
  | fpIsPositive {k : PrimK} (a a' : Expr) :
      PrimOp (.FPIsPositive a) (.FPIsPositive a') [a] [a'] [k] .bool
  | fpIsNormal {k : PrimK} (a a' : Expr) :
      PrimOp (.FPIsNormal a) (.FPIsNormal a') [a] [a'] [k] .bool
  | fpIsSubnormal {k : PrimK} (a a' : Expr) :
      PrimOp (.FPIsSubnormal a) (.FPIsSubnormal a') [a] [a'] [k] .bool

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
    simp only [arith_plus, arith_minus, arith_times, arith_rem, arith_mod, arith_div, arith_neg,
      real] at h <;>
    (repeat' split at h) <;> (try (cases h; done)) <;> cases h <;> rfl

/-- The kind of a value, where it is of one. -/
def classOf : Value → Option PrimK
  | .IntV _ => some .int
  | .BoolV _ => some .bool
  | .UnitV => some (.prim .unit)
  | .CharV _ => some (.prim .char)
  | .RealV _ _ => some (.prim .real)
  | .StringV _ => some (.prim .string)
  | .BVV _ _ _ => some (.prim .bv)
  | .FPV _ _ _ => some (.prim .fp)
  | .RoundingModeV _ => some (.prim .rm)
  | _ => none

theorem has_iff {k : PrimK} {v : Value} : k.Has v ↔ classOf v = some k := by
  cases k with
  | int => cases v <;> simp [PrimK.Has, classOf]
  | bool => cases v <;> simp [PrimK.Has, classOf]
  | prim c => cases c <;> cases v <;> simp [PrimK.Has, PrimC.has, classOf]

/-- The value of an operator is of the kind of its result, where those of its operands are of
theirs. -/
theorem primOp_has {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK}
    {ws : List Value} {v : Value} (hp : PrimOp e e' es es' ks k)
    (h1 : feval_listA A G O P fuel env es = .Ok ws) (hw : AllHas ks ws)
    (he : fevalA A G O P fuel env e = .Ok v) : k.Has v := by
  cases hp
  -- the operators whose result is of the kind of their operands
  case plus | minus | times | div | rem | mod | uminus | bvNot | bvAnd | bvOr | bvXor | bvShl
      | bvAShr | bvLShr | fpNeg | fpAbs | fpMax | fpMin =>
    rw [listA_cons] at h1
    obtain ⟨w, ws', hw1, hr, rfl⟩ := h1
    rw [has_iff, ← has_iff.1 hw.1]
    simp only [fevalA, hw1] at he
    repeat' (first | (cases he; done) | split at he | simp only [arith_plus, arith_minus,
      arith_times, arith_rem, arith_mod, arith_div, arith_neg, bv_binary, fp_binary, real] at he)
    all_goals cases he; simp [classOf, bv, bit_op]
  case fpAdd | fpSub | fpMul | fpDiv | fpFMA | fpRound | sqrt =>
    rw [listA_cons] at h1
    obtain ⟨wm, ws', hwm, hr, rfl⟩ := h1
    rw [listA_cons] at hr
    obtain ⟨w, ws'', hw1, hr, rfl⟩ := hr
    rw [has_iff, ← has_iff.1 hw.2.1]
    simp only [fevalA, hw1] at he
    repeat' (first | (cases he; done) | split at he | simp only [fp_binary] at he)
    cases he; simp_all [classOf]
  all_goals
    simp only [fevalA, arith_lt, arith_le, bv_cast, fp_rel, fp_class, fp_cast, real] at he
    (repeat' split at he) <;> (try (cases he; done)) <;> cases he <;>
      simp [PrimK.Has, PrimC.has, bv]

end

end Inox.Prim
