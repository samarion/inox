/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# The keys of a finite type are counted exactly

The semantics compares two maps of different defaults by counting their keys against the number
of values of the type of the keys (`count_upto`). For the types whose number of values does not
depend on the program (`finKey`: the Booleans, the unit, the characters, the rounding modes and
the bit vectors), the count is that number, `keyCard`, capped at the bound it is asked for
(`count_upto_finKey`), and no list of distinct values of the type is longer than it
(`length_le_keyCard`).
-/

namespace Inox.KeyCount
open Inox.Semantics

/-- The types whose values are counted without the program: the Booleans, the unit, the
characters, the rounding modes and the bit vectors. -/
def finKey : Ty → Bool
  | .BooleanType | .UnitType | .CharType | .RoundingModeType | .BVType _ _ => true
  | _ => false

/-- The number of values of a type of `finKey`. -/
def keyCard : Ty → Int
  | .BooleanType => 2
  | .UnitType => 1
  | .CharType => 65536
  | .RoundingModeType => 5
  | .BVType _ w => pow2 w
  | _ => 0

theorem pow2_pos : ∀ (w : Int), 0 < pow2 w := by
  intro w
  induction h : w.toNat generalizing w with
  | zero =>
    have hw : w ≤ 0 := by omega
    unfold pow2; simp [hw]
  | succ n ih =>
    have hw : ¬ w ≤ 0 := by omega
    have := ih (w - 1) (by omega)
    conv => rhs; unfold pow2
    simp only [hw, dite_false]; omega

theorem pow_upto_two : ∀ (e acc c : Int), 0 ≤ acc →
    pow_upto acc 2 e c = Semantics.min (acc * pow2 e) c := by
  intro e
  induction h : e.toNat generalizing e with
  | zero =>
    intro acc c ha
    have he : e ≤ 0 := by omega
    have p1 : pow2 e = 1 := by unfold pow2; simp [he]
    rw [pow_upto, p1, Int.mul_one]
    simp only [he, dite_true, Semantics.min]
    split <;> split <;> omega
  | succ n ih =>
    intro acc c ha
    have he : ¬ e ≤ 0 := by omega
    have hp := pow2_pos (e - 1)
    have p1 : pow2 e = 2 * pow2 (e - 1) := by
      conv => lhs; unfold pow2
      simp only [he, dite_false]
    have hm : acc ≤ acc * (2 * pow2 (e - 1)) := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * pow2 (e - 1) by omega) ha
      simpa using this
    rw [pow_upto, p1]
    simp only [he, dite_false, show ¬ (2 : Int) ≤ 1 by omega]
    split
    · simp only [Semantics.min]; split <;> omega
    · rw [ih (e - 1) (by omega) (acc * 2) c (by omega), Int.mul_assoc]

theorem keyCard_pos {t : Ty} (h : finKey t = true) : 0 < keyCard t := by
  cases t <;> simp [finKey, keyCard] at h ⊢
  exact pow2_pos _

/-- The count of the values of a type of `finKey`, capped at a positive `c`, is its number of
values capped at `c`, in every program. -/
theorem count_upto_finKey {ss : List ADTSort} {cs : List Constructor} {k c : Int} {t : Ty}
    (h : finKey t = true) (_hc : 0 < c) :
    count_upto ss cs k c t = some (Semantics.min (keyCard t) c) := by
  cases t <;> simp only [finKey, Bool.false_eq_true] at h <;> rw [count_upto] <;>
    simp only [keyCard]
  rw [pow_upto_two _ _ _ (by omega), Int.one_mul]

/-- The value as a number below `keyCard t`, where it is of type `t`. -/
def keyCode : Value → Int
  | .BoolV b => if b then 1 else 0
  | .CharV c => c
  | .RoundingModeV .RNE => 0
  | .RoundingModeV .RNA => 1
  | .RoundingModeV .RTP => 2
  | .RoundingModeV .RTN => 3
  | .RoundingModeV .RTZ => 4
  | .BVV _ _ x => x
  | _ => 0

theorem keyCode_lt {t : Ty} {v : Value} (h : prim_has_type v t = true) (ht : finKey t = true) :
    0 ≤ keyCode v ∧ keyCode v < keyCard t := by
  cases t <;> simp only [finKey, Bool.false_eq_true] at ht <;>
    cases v <;> simp [prim_has_type] at h <;> simp only [keyCode, keyCard]
  all_goals first
    | omega
    | (rename_i b; cases b <;> simp)
    | (rename_i m; cases m <;> simp)

theorem keyCode_inj {t : Ty} {v w : Value} (hv : prim_has_type v t = true)
    (hw : prim_has_type w t = true) (ht : finKey t = true) (h : keyCode v = keyCode w) : v = w := by
  cases t <;> simp only [finKey, Bool.false_eq_true] at ht <;>
    cases v <;> simp [prim_has_type] at hv <;> cases w <;> simp [prim_has_type] at hw <;>
    simp only [keyCode] at h
  all_goals first
    | rfl
    | (subst h; rfl)
    | (rename_i a b; cases a <;> cases b <;> simp_all)
    | (obtain ⟨⟨rfl, rfl⟩, -⟩ := hv; obtain ⟨⟨rfl, rfl⟩, -⟩ := hw; subst h; rfl)

/-- No list of pairwise distinct values of a type of `finKey` is longer than its number of
values. -/
theorem length_le_keyCard {t : Ty} (ht : finKey t = true) {L : List Value}
    (hd : L.Pairwise (· ≠ ·)) (hL : ∀ x ∈ L, prim_has_type x t = true) :
    (L.length : Int) ≤ keyCard t := by
  have hn : (L.map fun v => (keyCode v).toNat).Nodup := by
    refine List.Pairwise.map _ (R := fun a b => a ∈ L ∧ b ∈ L ∧ a ≠ b) (fun a b hab => ?_)
      (hd.imp_of_mem fun ha hb hne => ⟨ha, hb, hne⟩)
    obtain ⟨ha, hb, hne⟩ := hab
    intro he
    have c1 := keyCode_lt (hL a ha) ht
    have c2 := keyCode_lt (hL b hb) ht
    exact hne (keyCode_inj (hL a ha) (hL b hb) ht (by omega))
  have hs : (L.map fun v => (keyCode v).toNat) ⊆ List.range (keyCard t).toNat := by
    intro n hn'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hn'
    have := keyCode_lt (hL v hv) ht
    exact List.mem_range.2 (by omega)
  have := List.Nodup.length_le_of_subset hn hs
  simp only [List.length_map, List.length_range] at this
  have := keyCard_pos ht
  omega

end Inox.KeyCount
