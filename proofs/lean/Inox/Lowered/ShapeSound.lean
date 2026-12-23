/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Eval
public import Inox.Lowered.FpRange
public import Inox.Lowered.Shape
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The values of expressions are of the kinds of their operations

The value of an expression, where it has one, is of the kind that `shapeK` gives its operation.
-/

namespace Inox.Lowered

open Inox.Semantics

theorem shapeK_cases {Γ : Id → Option (Expr × LK)} {e : Expr} {k : LK} (h : shapeK Γ e = some k) :
    k = .bool ∨ k = .str ∨ ∃ w, k = .bv false w := by
  unfold shapeK at h
  split at h
  case h_12 =>
    split at h
    · cases h; exact .inr (.inl rfl)
    · cases h
  case h_13 =>
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inr (.inr ⟨w, rfl⟩)
  all_goals cases h; exact .inl rfl

theorem fevalAnd_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value}, feval_andA A G O P fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [feval_andA] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, v, h => by
    rw [feval_andA] at h
    repeat' (first | exact fevalAnd_bool h | split at h | (cases h; exact ⟨_, rfl⟩) | cases h)

theorem fevalOr_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value}, feval_orA A G O P fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [feval_orA] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, v, h => by
    rw [feval_orA] at h
    repeat' (first | exact fevalOr_bool h | split at h | (cases h; exact ⟨_, rfl⟩) | cases h)

/-- The value `v` is an unsigned bit-vector of the width `w`. -/
def BvV (w : Int) (v : Value) : Prop :=
  ∃ x, v = .BVV false w x ∧ 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat

theorem bv_bvV {w : Int} (hw : 0 < w) (x : Int) : BvV w (bv false w x) := by
  have hp := FpRange.pow2_pos w
  refine ⟨_, rfl, hw, Int.emod_nonneg _ (by omega), ?_⟩
  rw [← FpRange.pow2_eq_pow w.toNat w rfl (by omega)]
  exact Int.emod_lt_of_pos _ hp

/-- The operations of the arithmetic keep the width. -/
theorem arith_bvV {w : Int} {a b v : Value} (ha : BvV w a)
    (h : arith_plus a b = .Ok v ∨ arith_minus a b = .Ok v ∨ arith_times a b = .Ok v ∨
      arith_div a b = .Ok v ∨ arith_rem a b = .Ok v ∨ arith_mod a b = .Ok v ∨
      arith_neg a = .Ok v) : BvV w v := by
  obtain ⟨x, rfl, hw, hx⟩ := ha
  rcases h with h | h | h | h | h | h | h <;>
    simp only [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod, arith_neg] at h <;>
    repeat' (first
      | (cases h; first | exact bv_bvV hw _ | exact ⟨x, rfl, hw, hx⟩)
      | cases h
      | split at h)

theorem bit_cases (a : Int) : bit a = 0 ∨ bit a = 1 := by unfold bit; omega

theorem bit_and_range : ∀ (k : Nat) (a b : Int), 0 ≤ a → 0 ≤ b → a < 2 ^ k → b < 2 ^ k →
    0 ≤ bit_and a b ∧ bit_and a b < 2 ^ k
  | 0, a, b, ha, hb, ha', hb' => by
    rw [bit_and]; simp at ha' hb'; split <;> omega
  | k + 1, a, b, ha, hb, ha', hb' => by
    rw [bit_and]; split
    · exact ⟨le_refl _, Int.pow_pos (by omega)⟩
    · have ih := bit_and_range k (a / 2) (b / 2) (by omega) (by omega)
        (by rw [Int.pow_succ] at ha'; omega) (by rw [Int.pow_succ] at hb'; omega)
      rw [Int.pow_succ]
      rcases bit_cases a with h | h <;> rcases bit_cases b with h' | h' <;> rw [h, h'] <;> omega

theorem bit_or_range : ∀ (k : Nat) (a b : Int), 0 ≤ a → 0 ≤ b → a < 2 ^ k → b < 2 ^ k →
    0 ≤ bit_or a b ∧ bit_or a b < 2 ^ k
  | 0, a, b, ha, hb, ha', hb' => by
    rw [bit_or]; simp at ha' hb'; split <;> omega
  | k + 1, a, b, ha, hb, ha', hb' => by
    rw [bit_or]; split
    · exact ⟨hb, hb'⟩
    · split
      · exact ⟨ha, ha'⟩
      · have ih := bit_or_range k (a / 2) (b / 2) (by omega) (by omega)
          (by rw [Int.pow_succ] at ha'; omega) (by rw [Int.pow_succ] at hb'; omega)
        rw [Int.pow_succ]
        rcases bit_cases a with h | h <;> rcases bit_cases b with h' | h' <;> rw [h, h'] <;> omega

theorem bit_xor_range : ∀ (k : Nat) (a b : Int), 0 ≤ a → 0 ≤ b → a < 2 ^ k → b < 2 ^ k →
    0 ≤ bit_xor a b ∧ bit_xor a b < 2 ^ k
  | 0, a, b, ha, hb, ha', hb' => by
    rw [bit_xor]; simp at ha' hb'; split <;> omega
  | k + 1, a, b, ha, hb, ha', hb' => by
    rw [bit_xor]; split
    · exact ⟨hb, hb'⟩
    · split
      · exact ⟨ha, ha'⟩
      · have ih := bit_xor_range k (a / 2) (b / 2) (by omega) (by omega)
          (by rw [Int.pow_succ] at ha'; omega) (by rw [Int.pow_succ] at hb'; omega)
        rw [Int.pow_succ]
        rcases bit_cases a with h | h <;> rcases bit_cases b with h' | h' <;> rw [h, h'] <;>
          simp <;> omega

/-- The operations on bits keep the width, those that take the bits of both operands where both are
of one width. -/
theorem bits_bvV {w : Int} {op : BitOp} {a b v : Value} (ha : BvV w a)
    (hb : BvV w b ∨ op = .ShiftLeftOp ∨ op = .AShiftRightOp ∨ op = .LShiftRightOp)
    (h : bv_binary op a b = .Ok v) : BvV w v := by
  obtain ⟨x, rfl, hw, hx0, hx⟩ := ha
  cases b <;> simp only [bv_binary, reduceCtorEq] at h
  rename_i t v' y
  split at h
  swap
  · cases h
  cases h
  rcases hb with ⟨y', he, -, hy0, hy⟩ | rfl | rfl | rfl
  · cases he
    cases op <;> simp only [bit_op]
    · exact ⟨_, rfl, hw, bit_and_range w.toNat x y hx0 hy0 hx hy⟩
    · exact ⟨_, rfl, hw, bit_or_range w.toNat x y hx0 hy0 hx hy⟩
    · exact ⟨_, rfl, hw, bit_xor_range w.toNat x y hx0 hy0 hx hy⟩
    · exact bv_bvV hw _
    · exact bv_bvV hw _
    · exact shr hw hx0 hx _
  · exact bv_bvV hw _
  · exact bv_bvV hw _
  · exact shr hw hx0 hx _
where
  shr {w x : Int} (hw : 0 < w) (hx0 : 0 ≤ x) (hx : x < 2 ^ w.toNat) (n : Int) :
      BvV w (.BVV false w (x / pow2 n)) := by
    have hp := FpRange.pow2_pos n
    exact ⟨_, rfl, hw, Int.ediv_nonneg hx0 (by omega), lt_of_le_of_lt (Int.ediv_le_self _ hx0) hx⟩

theorem not_bvV {w x : Int} (h : BvV w (.BVV false w x)) :
    BvV w (.BVV false w (pow2 w - 1 - x)) := by
  obtain ⟨y, he, hw, h0, h1⟩ := h
  cases he
  have := FpRange.pow2_eq_pow w.toNat w rfl (by omega)
  exact ⟨_, rfl, hw, by omega, by omega⟩

/-- The value of an expression of `bvShape` is an unsigned bit-vector of its width. -/
theorem bvShape_val {A : Asm} {G : Graph} {O : Oracle} {P : Program}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {fuel : Int} {env : Env}
    {Γ : Id → Option (Expr × LK)} (hΓ : ∀ x a k, Γ x = some (a, k) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ Has T Cd k v) (e : Expr) :
    ∀ {w : Int} {v : Value}, bvShape Γ e = some w → fevalA A G O P fuel env e = .Ok v →
      BvV w v := by
  have two : ∀ {a b : Expr} {w : Int}, (match bvShape Γ a, bvShape Γ b with
      | some w, some w' => if w = w' then some w else none
      | _, _ => none) = some w → bvShape Γ a = some w ∧ bvShape Γ b = some w := by
    intro a b w h
    split at h
    · split at h
      · next ha hb hw => cases h; exact ⟨ha, hw ▸ hb⟩
      · cases h
    · cases h
  have cast : ∀ {a v : Value} {w w' : Int}, BvV w' a → 0 < w → bv_cast a w = .Ok v → BvV w v := by
    rintro _ v w w' ⟨x, rfl, -⟩ hw h
    cases h; exact bv_bvV hw _
  induction e using bvShape.induct (Γ := Γ)
  case case34 => intro w v h; simp_all [bvShape]
  all_goals
    intro w v h hv
    simp only [bvShape] at h
    simp only [fevalA] at hv
  case case1 x a w' h' =>
    rw [h'] at h; cases h
    obtain ⟨v', h1, h2⟩ := hΓ _ _ _ h'
    rw [hv] at h1; cases h1
    cases h2 with
    | bv hb => exact ⟨_, rfl, hb⟩
  case case2 | case13 | case16 | case19 | case22 => cases h
  case case3 h' => rw [ite_eq_left h'] at h; cases h; cases hv; exact ⟨_, rfl, h'⟩
  case case5 h' =>
    rw [ite_eq_left h'] at h; cases h
    split at hv
    · cases hv; exact bv_bvV h' _
    all_goals cases hv
  case case7 h' ih | case9 h' ih =>
    rw [ite_eq_left h'] at h
    obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp h
    split at hv
    · next ha => exact cast (ih hw' ha) h' hv
    all_goals cases hv
  case case4 h' | case6 h' | case8 h' | case10 h' => rw [ite_eq_right h'] at h; cases h
  case case11 iha ihb | case12 iha ihb =>
    obtain ⟨h1, h2⟩ := two h
    split at hv
    · split at hv
      · exact iha h1 hv
      · exact ihb h2 hv
    all_goals cases hv
  case case14 iha ihb | case15 iha ihb | case17 iha ihb | case18 iha ihb |
      case20 iha ihb | case21 iha ihb =>
    obtain ⟨h1, h2⟩ := two h
    split at hv
    · next ha =>
      split at hv
      · next hb => exact bits_bvV (iha h1 ha) (.inl (ihb h2 hb)) hv
      all_goals cases hv
    all_goals cases hv
  case case23 ih | case24 ih | case25 ih | case26 ih | case27 ih | case28 ih =>
    split at hv
    · next ha =>
      split at hv
      · exact arith_bvV (ih h ha) (by tauto)
      all_goals cases hv
    all_goals cases hv
  case case29 ih =>
    split at hv
    · next ha => exact arith_bvV (b := .UnitV) (ih h ha) (by tauto)
    all_goals cases hv
  case case30 ih =>
    split at hv
    · next ha =>
      obtain ⟨x, rfl, hx⟩ := ih h ha
      cases hv; exact not_bvV ⟨x, rfl, hx⟩
    all_goals cases hv
  case case31 ih | case32 ih | case33 ih =>
    split at hv
    · next ha =>
      split at hv
      · exact bits_bvV (ih h ha) (.inr (by simp)) hv
      all_goals cases hv
    all_goals cases hv

/-- The value of an expression, where it has one, is of the kind that `shapeK` gives it. -/
theorem shapeK_has {A : Asm} {G : Graph} {O : Oracle} {P : Program}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {fuel : Int} {env : Env}
    {Γ : Id → Option (Expr × LK)} (hΓ : ∀ x a k, Γ x = some (a, k) →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ Has T Cd k v) {e : Expr} {k : LK} {v : Value}
    (h : shapeK Γ e = some k) (hv : fevalA A G O P fuel env e = .Ok v) : Has T Cd k v := by
  unfold shapeK at h
  split at h
  case h_13 =>
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x, rfl, hx⟩ := bvShape_val hΓ e hw hv
    exact .bv hx
  case h_12 =>
    split at h
    · next hc =>
      cases h
      simp only [fevalA] at hv
      cases hv
      exact .str (by simpa using hc)
    · cases h
  all_goals
    cases h
    simp only [fevalA] at hv
    suffices hb : ∃ b, v = .BoolV b by obtain ⟨b, rfl⟩ := hb; exact .bool b
    first
      | exact fevalAnd_bool hv
      | exact fevalOr_bool hv
      | repeat' (first | split at hv | (cases hv; exact ⟨_, rfl⟩) | cases hv)

end Inox.Lowered
