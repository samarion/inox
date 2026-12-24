/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ValueEq
public import Inox.Quotient.MapCount
public import Inox.CountStable
public import Inox.KeyCount
import all Inox.Semantics

@[expose] public section


/-!
# The values of a type are no more than its count

`count_upto ss cs k c t` counts the values of `t`, capped at `c`. Where it gives a count, the values
of `t` (`Typed`: in the range of their primitive type, and built of such values) that are pairwise
not equal (`veq`) are no more than the count, whatever the cap (`typed_count`):

* the count is the number `n` of values of the type, capped at the bound it is asked for
  (`CountAt`), and
* the equality of the program is an equivalence on these values (`KeyEq`), and no list of pairwise
  distinct ones is longer than `n` (`Coded`, through `Coded.length_le`).

This holds of the Booleans, the unit, the characters, the rounding modes, the bit vectors, the
floating-point numbers of every format (with their canonical NaN), and of the tuples, sets and maps
of such types and of the datatypes whose sorts have no equality, at every depth up to that at which
`keys_cover` counts the keys of maps (`unfold_count ss + 1`). Above that depth it fails for maps:
with one sort `Option[T] = None | Some(T)`, `Map[Option[Option[Option[Unit]]], Bool]` counts 16
values at the depth 3, but `keys_cover` counts its keys at the depth 2, finds no count, and so
compares the defaults of every two maps: 32 maps are pairwise distinct.

The bound is proved by numbering the classes of values (`Coded`): a code for each value, equal
exactly where the values are, among a list of codes no longer than the count.
-/

namespace Inox.ValueCount
open Inox.Semantics Inox.Bags

/-! ## The values of a type -/

/-- The primitive types whose values `prim_has_type` describes and `count_upto` counts. -/
def primTy : Ty → Bool
  | .BooleanType | .UnitType | .CharType | .RoundingModeType | .BVType _ _ | .FPType _ _ => true
  | _ => false

mutual
/-- `v` is a value of the type `t` of the program of sorts `ss` and constructors `cs`: in the
range of its primitive type, a tuple, set or map of such values, or a value of a constructor of
a sort without equality, with fields of the types of the fields of the constructor. -/
inductive Typed (ss : List ADTSort) (cs : List Constructor) : Ty → Value → Prop
  | prim {t : Ty} {v : Value} : primTy t = true → prim_has_type v t = true → Typed ss cs t v
  | tuple {ts : List Ty} {vs : List Value} : TypedL ss cs ts vs →
      Typed ss cs (.TupleType ts) (.TupleV vs)
  | set {u st : Ty} {xs : List Value} : (∀ x ∈ xs, Typed ss cs u x) →
      Typed ss cs (.SetType u) (.SetV st xs)
  | map {u w kt wt : Ty} {xs : List MapEntry} {d : Value} : erase kt = u →
      (∀ x y, MapEntry.MapEntry x y ∈ xs → Typed ss cs u x) →
      (∀ x y, MapEntry.MapEntry x y ∈ xs → Typed ss cs w y) → Typed ss cs w d →
      Typed ss cs (.MapType u w) (.MapV kt wt xs d)
  | adt {s : Id} {tps : List Ty} {c c' : Id} {vtps : List Ty} {vs : List Value} {fs : List Param}
      {n : Id} {tparams : List Id} {inv : Option Id} :
      lookup_ctor cs c = .Ok (.Constructor c' s fs) →
      lookup_sort ss s = .Ok (.Sort n tparams inv none) →
      TypedL ss cs (erase_all (subst_types (zip_params tparams tps) (param_types fs))) vs →
      Typed ss cs (.ADTType s tps) (.ADTV c vtps vs)

/-- The values of the list are of the types of the list. -/
inductive TypedL (ss : List ADTSort) (cs : List Constructor) : List Ty → List Value → Prop
  | nil : TypedL ss cs [] []
  | cons {t : Ty} {ts : List Ty} {v : Value} {vs : List Value} : Typed ss cs t v →
      TypedL ss cs ts vs → TypedL ss cs (t :: ts) (v :: vs)
end

/-! ## Codes of the classes of values -/

/-- A code of a class of values. -/
inductive Code : Type where
  | leaf (n : Nat) : Code
  | node (cs : List Code) : Code

/-- The values of `K` are numbered by codes, among `n` of them at most, that are the same exactly
where the values are equal by `E`. -/
def Coded (K : Value → Prop) (E : Value → Value → Bool) (n : Int) : Prop :=
  ∃ (R : List Code) (g : Value → Code), (R.length : Int) ≤ n ∧ (∀ x, K x → g x ∈ R) ∧
    ∀ x y, K x → K y → (g x = g y ↔ E x y = true)

open Classical in
/-- No list of pairwise distinct values of `K` is longer than the number of codes. -/
theorem Coded.length_le {K : Value → Prop} {E : Value → Value → Bool} {n : Int} (h : Coded K E n)
    {L : List Value} (hL : ∀ x ∈ L, K x) (hp : L.Pairwise (fun a b => E a b = false)) :
    (L.length : Int) ≤ n := by
  obtain ⟨R, g, hR, hg, he⟩ := h
  have hn : (L.map g).Nodup := by
    refine List.Pairwise.map _ (R := fun a b => a ∈ L ∧ b ∈ L ∧ E a b = false) (fun a b hab => ?_)
      (hp.imp_of_mem fun ha hb h => ⟨ha, hb, h⟩)
    obtain ⟨ha, hb, hne⟩ := hab
    intro e
    rw [(he a b (hL a ha) (hL b hb)).1 e] at hne
    cases hne
  have hs : L.map g ⊆ R := fun c hc => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
    exact hg v (hL v hv)
  have := List.Nodup.length_le_of_subset hn hs
  simp only [List.length_map] at this
  omega

theorem Coded.mono {K : Value → Prop} {E : Value → Value → Bool} {n n' : Int} (h : Coded K E n)
    (hn : n ≤ n') : Coded K E n' :=
  let ⟨R, g, hR, hg, he⟩ := h
  ⟨R, g, Int.le_trans hR hn, hg, he⟩

/-- The lists of `k` codes of `R`. -/
def vecs (R : List Code) : Nat → List (List Code)
  | 0 => [[]]
  | k + 1 => R.flatMap fun a => (vecs R k).map (a :: ·)

theorem sum_const {α : Type} (m : Nat) : ∀ (l : List α), (l.map fun _ => m).sum = l.length * m
  | [] => by simp
  | _ :: l => by simp only [List.map_cons, List.sum_cons, sum_const m l, List.length_cons, Nat.succ_mul]; omega

theorem length_vecs (R : List Code) : ∀ k, (vecs R k).length = R.length ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [vecs, List.length_flatMap, List.length_map, length_vecs R k, sum_const,
      Nat.pow_succ, Nat.mul_comm]

theorem mem_vecs {R : List Code} : ∀ {k : Nat} {l : List Code}, l.length = k → (∀ a ∈ l, a ∈ R) →
    l ∈ vecs R k
  | 0, [], _, _ => by simp [vecs]
  | k + 1, a :: l, hl, h => by
    simp only [vecs, List.mem_flatMap, List.mem_map]
    exact ⟨a, h a List.mem_cons_self, l, mem_vecs (by simpa using hl)
      (fun b hb => h b (List.mem_cons_of_mem _ hb)), rfl⟩

/-! ## Arithmetic of the counts -/

theorem min_eq_left {a b : Int} (h : a ≤ b) : Semantics.min a b = a := by
  unfold Semantics.min; split <;> omega

theorem min_eq_right {a b : Int} (h : b ≤ a) : Semantics.min a b = b := by
  unfold Semantics.min; split <;> omega

theorem min_le_right (a b : Int) : Semantics.min a b ≤ b := by
  unfold Semantics.min; split <;> omega

theorem min_le_left (a b : Int) : Semantics.min a b ≤ a := by
  unfold Semantics.min; split <;> omega

theorem le_min {a b c : Int} (ha : c ≤ a) (hb : c ≤ b) : c ≤ Semantics.min a b := by
  unfold Semantics.min; split <;> omega

theorem le_mul_one {a b : Int} (ha : 0 ≤ a) (hb : 1 ≤ b) : a ≤ a * b := by
  have := Int.mul_le_mul_of_nonneg_left hb ha; simpa using this

theorem pow2_nonpos {w : Int} (h : w ≤ 0) : pow2 w = 1 := by unfold pow2; simp [h]

theorem pow2_succ {w : Int} (h : 0 < w) : pow2 w = 2 * pow2 (w - 1) := by
  conv => lhs; unfold pow2
  simp [show ¬ w ≤ 0 by omega]

theorem pow2_toNat (w : Int) : pow2 w = 2 ^ w.toNat := by
  induction h : w.toNat generalizing w with
  | zero => rw [pow2_nonpos (by omega)]; rfl
  | succ n ih => rw [pow2_succ (by omega), ih (w - 1) (by omega), Int.pow_succ, Int.mul_comm]

theorem pow2_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : pow2 (a + b) = pow2 a * pow2 b := by
  induction h : b.toNat generalizing b with
  | zero => rw [show b = 0 by omega, pow2_nonpos (Int.le_refl 0), Int.add_zero, Int.mul_one]
  | succ n ih =>
    rw [pow2_succ (by omega), pow2_succ (show 0 < b by omega), show a + b - 1 = a + (b - 1) by omega,
      ih (b := b - 1) (by omega) (by omega), ← Int.mul_assoc, Int.mul_comm 2, Int.mul_assoc]

theorem pow2_mono {a b : Int} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  by_cases ha : a ≤ 0
  · rw [pow2_nonpos ha]; exact KeyCount.pow2_pos b
  · rw [show b = a + (b - a) by omega, pow2_add (by omega) (by omega)]
    have := KeyCount.pow2_pos a
    have : 1 ≤ pow2 (b - a) := KeyCount.pow2_pos (b - a)
    exact le_mul_one (by omega) this

theorem le_pow2 (w : Int) : w < pow2 w := by
  induction h : w.toNat generalizing w with
  | zero => rw [pow2_nonpos (by omega)]; omega
  | succ n ih =>
    have := ih (w - 1) (by omega)
    rw [pow2_succ (by omega)]; omega

theorem one_le_pow {b : Int} (hb : 1 ≤ b) : ∀ n : Nat, 1 ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    have := one_le_pow hb n
    have := Int.mul_le_mul this hb (by omega) (by omega)
    simpa using this

theorem pow_upto_eq : ∀ (e : Int) (acc b c : Int), 0 ≤ acc → 1 ≤ b →
    pow_upto acc b e c = Semantics.min (acc * b ^ e.toNat) c := by
  intro e
  induction h : e.toNat generalizing e with
  | zero =>
    intro acc b c ha hb
    have he : e ≤ 0 := by omega
    rw [pow_upto]
    simp only [he, dite_true, Int.pow_zero, Int.mul_one]
    unfold Semantics.min; split <;> split <;> omega
  | succ n ih =>
    intro acc b c ha hb
    have he : ¬ e ≤ 0 := by omega
    rw [pow_upto]
    simp only [he, dite_false]
    by_cases hc : c ≤ acc
    · simp only [hc, dite_true]
      have : 1 ≤ b ^ (n + 1) := one_le_pow hb _
      have : acc ≤ acc * b ^ (n + 1) := le_mul_one ha this
      exact (min_eq_right (by omega)).symm
    · simp only [hc, dite_false]
      by_cases hb1 : b ≤ 1
      · simp only [hb1, dite_true]
        have : b = 1 := by omega
        subst this
        simp only [Int.one_pow, Int.mul_one]; exact (min_eq_left (by omega)).symm
      · simp only [hb1, dite_false]
        rw [ih (e - 1) (by omega) (acc * b) b c (Int.mul_nonneg ha (by omega)) hb, Int.pow_succ,
          Int.mul_assoc, Int.mul_comm b]

theorem min_mul_min {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    Semantics.min (Semantics.min a c * Semantics.min b c) c = Semantics.min (a * b) c := by
  by_cases hac : a ≤ c <;> by_cases hbc : b ≤ c
  · rw [min_eq_left hac, min_eq_left hbc]
  · rw [min_eq_left hac, min_eq_right (by omega : c ≤ b)]
    by_cases a0 : a = 0
    · subst a0; simp
    · have h1 : c ≤ a * c := by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (by omega : 0 ≤ c); simpa using this
      have h2 : a * c ≤ a * b := Int.mul_le_mul_of_nonneg_left (by omega) ha
      rw [min_eq_right h1, min_eq_right (by omega)]
  · rw [min_eq_right (by omega : c ≤ a), min_eq_left hbc]
    by_cases b0 : b = 0
    · subst b0; simp
    · have h1 : c ≤ c * b := by have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) (by omega : 0 ≤ c); simpa using this
      have h2 : c * b ≤ a * b := Int.mul_le_mul_of_nonneg_right (by omega) hb
      rw [min_eq_right h1, min_eq_right (by omega)]
  · rw [min_eq_right (by omega : c ≤ a), min_eq_right (by omega : c ≤ b)]
    have h1 : c ≤ c * c := by have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (by omega : 0 ≤ c); simpa using this
    have h2 : c * c ≤ a * b := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    rw [min_eq_right h1, min_eq_right (by omega)]

theorem min_add_min {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    Semantics.min (Semantics.min a c + Semantics.min b c) c = Semantics.min (a + b) c := by
  unfold Semantics.min; (repeat' split) <;> omega

/-! ## Programs whose sorts have constructors -/

/-- Each sort of the program has a constructor. Without it the bound fails: where `Empty` has no
constructor, `count_upto` counts `Map[Bool, Empty]` as 1 value at the cap 1 (`pow_upto` caps before
it multiplies by 0) and none above, so `keys_cover` never finds that the keys of two maps of type
`Map[Map[Bool, Empty], Bool]` cover their type, and the two maps without entries are not equal,
while `count_upto` counts one value. -/
def SortsInhabited (ss : List ADTSort) (cs : List Constructor) : Prop :=
  ∀ s n tps inv eq, lookup_sort ss s = .Ok (.Sort n tps inv eq) → ∃ c fs, Constructor.Constructor c s fs ∈ cs

/-- Whether each sort of the program has a constructor. -/
def sortsInhabitedB (ss : List ADTSort) (cs : List Constructor) : Bool :=
  ss.all fun
    | .Sort t _ _ _ => cs.any fun
      | .Constructor _ s _ => decide (s = t)

theorem lookup_sort_mem {s : Id} {x : ADTSort} : ∀ {ss : List ADTSort}, lookup_sort ss s = .Ok x →
    x ∈ ss ∧ ∃ n tps inv eq, x = .Sort n tps inv eq ∧ s = n
  | [], h => by simp [lookup_sort] at h
  | .Sort t tps inv eq :: rest, h => by
    by_cases e : s = t
    · simp only [lookup_sort, e, dite_true, Result.Ok.injEq] at h
      subst h; exact ⟨List.mem_cons_self, _, _, _, _, rfl, e⟩
    · simp only [lookup_sort, e, dite_false] at h
      obtain ⟨hm, hx⟩ := lookup_sort_mem h
      exact ⟨List.mem_cons_of_mem _ hm, hx⟩

theorem sortsInhabitedB_sound {ss : List ADTSort} {cs : List Constructor}
    (h : sortsInhabitedB ss cs = true) : SortsInhabited ss cs := by
  intro s n tps inv eq hl
  obtain ⟨hm, n', tps', inv', eq', e, rfl⟩ := lookup_sort_mem hl
  cases e
  have := List.all_eq_true.1 h _ hm
  simp only [List.any_eq_true, decide_eq_true_eq] at this
  obtain ⟨c, hc, hs⟩ := this
  cases c with
  | Constructor c s' fs =>
    simp only [] at hs
    subst hs
    exact ⟨c, fs, hc⟩

/-! ## Counts that only depend on their cap through it -/

/-- The count of `t` at the depth `k` is `n`, capped at the bound it is asked for. -/
def CountAt (ss : List ADTSort) (cs : List Constructor) (k : Int) (t : Ty) (n : Int) : Prop :=
  ∀ c, 0 < c → count_upto ss cs k c t = some (Semantics.min n c)

/-- What the count of a type gives: its number of values, capped at any bound, an equivalence of
its values, and the codes of its classes. -/
def Good (O : Oracle) (P : Program) (ss : List ADTSort) (cs : List Constructor) (k : Int) (t : Ty) :
    Prop :=
  ∃ n, 1 ≤ n ∧ CountAt ss cs k t n ∧ KeyEq O P (Typed ss cs t) (veq O P) ∧
    Coded (Typed ss cs t) (veq O P) n

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}

local notation "PP" => Program.Program fs cs ss is fe ft

/-! ## Primitive types -/

open Classical in
theorem prim_eq (hO : O.Sound) {t : Ty} (ht : primTy t = true) {a b : Value}
    (ha : prim_has_type a t = true) (hb : prim_has_type b t = true) (P : Program) (fuel : Int) :
    O.value_eq P fuel a b = .Ok (decide (a = b)) := by
  rw [hO.value_eq]
  cases t <;> simp only [primTy, Bool.false_eq_true] at ht <;> cases a <;>
    simp [prim_has_type] at ha <;> cases b <;> simp [prim_has_type] at hb <;> simp

theorem typed_prim {t : Ty} (ht : primTy t = true) {v : Value} (h : Typed ss cs t v) :
    prim_has_type v t = true := by
  cases h with
  | prim _ h => exact h
  | _ => simp [primTy] at ht

open Classical in
/-- The values of a primitive type are equal only to themselves. -/
theorem prim_keyEq (hO : O.Sound) {t : Ty} (ht : primTy t = true) :
    KeyEq O PP (Typed ss cs t) (veq O PP) ∧
      ∀ a b, Typed ss cs t a → Typed ss cs t b → veq O PP a b = decide (a = b) := by
  have h := fun fuel a b (ha : Typed ss cs t a) (hb : Typed ss cs t b) =>
    prim_eq hO ht (typed_prim ht ha) (typed_prim ht hb) PP fuel
  exact ⟨.ofFuel (· = ·) h (fun _ _ => rfl) (fun _ _ _ _ h => h.symm) fun _ _ _ _ _ _ h h' => h.trans h',
    fun a b ha hb => veq_of_ends (.const fun fuel => h fuel a b ha hb)⟩

open Classical in
theorem good_fin (hO : O.Sound) (k : Int) {t : Ty} (hf : KeyCount.finKey t = true) :
    Good O PP ss cs k t := by
  have hp : primTy t = true := by cases t <;> simp_all [KeyCount.finKey, primTy]
  obtain ⟨hE, hveq⟩ := prim_keyEq (ss := ss) (cs := cs) (fs := fs) (is := is) (fe := fe) (ft := ft) hO hp
  have hpos := KeyCount.keyCard_pos hf
  refine ⟨KeyCount.keyCard t, hpos, fun c hc => KeyCount.count_upto_finKey hf hc, hE,
    (List.range (KeyCount.keyCard t).toNat).map Code.leaf, fun v => .leaf (KeyCount.keyCode v).toNat,
    by simp; omega, fun x hx => ?_, fun x y hx hy => ?_⟩
  · have := KeyCount.keyCode_lt (typed_prim hp hx) hf
    simp only [List.mem_map, List.mem_range, Code.leaf.injEq]
    exact ⟨_, by omega, rfl⟩
  · have c1 := KeyCount.keyCode_lt (typed_prim hp hx) hf
    have c2 := KeyCount.keyCode_lt (typed_prim hp hy) hf
    rw [hveq x y hx hy, decide_eq_true_iff, Code.leaf.injEq]
    constructor
    · intro e
      exact KeyCount.keyCode_inj (typed_prim hp hx) (typed_prim hp hy) hf (by omega)
    · rintro rfl; rfl

/-! ## Floating-point numbers -/


/-- The code of a floating-point number of the format `e`, `s`: below `2 ^ e - 1` times `2 ^ s`,
the numbers that are not infinite nor NaN, then the two infinities and the NaN. -/
def fpCode (e s x : Int) : Int :=
  if s ≤ 0 then x else
  if x / pow2 (s - 1) % pow2 e ≠ pow2 e - 1 then
    (if x / pow2 (s - 1) < pow2 e then x / pow2 (s - 1) else x / pow2 (s - 1) - 1) * pow2 (s - 1) +
      x % pow2 (s - 1)
  else if x % pow2 (s - 1) = 0 then
    (2 * pow2 e - 2) * pow2 (s - 1) + (if x / pow2 (s - 1) < pow2 e then 0 else 1)
  else (2 * pow2 e - 2) * pow2 (s - 1) + 2

/-- The number of floating-point numbers of a format, bounded by its count. -/
def fpCard (e s : Int) : Int := (pow2 e - 1) * pow2 s + 3

theorem div_mod_unique {B q q' f f' : Int} (hB : 0 < B) (hf : 0 ≤ f) (hf' : f < B) (hg : 0 ≤ f')
    (hg' : f' < B) (h : q * B + f = q' * B + f') : q = q' ∧ f = f' := by
  have e1 : (f + q * B) / B = q := by
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hf hf', Int.zero_add]
  have e2 : (f' + q' * B) / B = q' := by
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hg hg', Int.zero_add]
  have : q = q' := by rw [← e1, ← e2, Int.add_comm f, Int.add_comm f', h]
  subst this
  exact ⟨rfl, by omega⟩

/-- The facts on the digits of a floating-point number of a format with `s ≥ 1`. -/
theorem fp_digits {e s x : Int} (hs : 0 < s) (hx : 0 ≤ x) (hx' : x < pow2 (e + s)) :
    0 < pow2 e ∧ 0 < pow2 (s - 1) ∧ 0 ≤ x / pow2 (s - 1) ∧ x / pow2 (s - 1) < 2 * pow2 e ∧
      0 ≤ x % pow2 (s - 1) ∧ x % pow2 (s - 1) < pow2 (s - 1) ∧
      x / pow2 (s - 1) * pow2 (s - 1) + x % pow2 (s - 1) = x ∧ pow2 s = 2 * pow2 (s - 1) := by
  have hA : 0 < pow2 e := KeyCount.pow2_pos e
  have hB : 0 < pow2 (s - 1) := KeyCount.pow2_pos (s - 1)
  have h2 : pow2 s = 2 * pow2 (s - 1) := pow2_succ hs
  have hlt : x < 2 * pow2 e * pow2 (s - 1) := by
    by_cases he : 0 ≤ e
    · rw [pow2_add he (by omega), h2] at hx'
      rw [Int.mul_comm 2 (pow2 e), Int.mul_assoc]; exact hx'
    · have : pow2 (e + s) ≤ pow2 s := pow2_mono (by omega)
      rw [pow2_nonpos (show e ≤ 0 by omega)]; omega
  refine ⟨hA, hB, Int.ediv_nonneg hx (by omega), Int.ediv_lt_of_lt_mul hB hlt,
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hB, Int.ediv_mul_add_emod x _, h2⟩

/-- The quotient by `A` of a number below `2 * A` that is `A - 1` modulo `A`. -/
theorem mod_top {A q : Int} (hA : 0 < A) (hq : 0 ≤ q) (hq' : q < 2 * A) :
    q % A = A - 1 ↔ q = A - 1 ∨ q = 2 * A - 1 := by
  have e := Int.mul_ediv_add_emod q A
  have h0 : 0 ≤ q / A := Int.ediv_nonneg hq (by omega)
  have h1 : q / A < 2 := Int.ediv_lt_of_lt_mul hA (by omega)
  have hr := Int.emod_nonneg q (by omega : A ≠ 0)
  have hr' := Int.emod_lt_of_pos q hA
  have : q / A = 0 ∨ q / A = 1 := by omega
  rcases this with h | h <;> rw [h] at e <;> simp at e <;> omega

theorem fpCode_lt {e s x : Int} (hx : 0 ≤ x) (hx' : x < pow2 (e + s)) :
    0 ≤ fpCode e s x ∧ fpCode e s x < fpCard e s := by
  unfold fpCode fpCard
  by_cases hs : s ≤ 0
  · simp only [hs, ite_true]
    have := pow2_mono (show e + s ≤ e by omega)
    rw [pow2_nonpos hs]; omega
  simp only [hs, ite_false]
  obtain ⟨hA, hB, hq, hq', hf, hf', _, h2⟩ := fp_digits (by omega : 0 < s) hx hx'
  generalize pow2 e = A at *
  generalize pow2 (s - 1) = B at *
  generalize x / B = q at *
  generalize x % B = f at *
  rw [h2]
  have top : (2 * A - 2) * B = (A - 1) * (2 * B) := by
    rw [show 2 * A - 2 = (A - 1) * 2 by omega, Int.mul_assoc]
  have hX : 0 ≤ (2 * A - 2) * B := by rw [top]; exact Int.mul_nonneg (by omega) (by omega)
  split
  · next hm =>
    have : q ≠ A - 1 ∧ q ≠ 2 * A - 1 := by
      constructor <;> intro h <;> exact hm ((mod_top hA hq hq').2 (by omega))
    generalize hq'' : (if q < A then q else q - 1) = r
    have hr : 0 ≤ r ∧ r ≤ 2 * A - 3 := by
      rw [← hq'']; split <;> omega
    have l1 : r * B + B ≤ (2 * A - 2) * B := by
      have := Int.mul_le_mul_of_nonneg_right (show r + 1 ≤ 2 * A - 2 by omega) (by omega : 0 ≤ B)
      rw [Int.add_mul, Int.one_mul] at this; exact this
    have l0 : 0 ≤ r * B := Int.mul_nonneg hr.1 (by omega)
    rw [← top]; omega
  · split
    · split <;> rw [← top] <;> omega
    · rw [← top]; omega

theorem fpCode_inj {e s x y : Int} (hx : 0 ≤ x) (hx' : x < pow2 (e + s)) (cx : x = fp_canonical e s x)
    (hy : 0 ≤ y) (hy' : y < pow2 (e + s)) (cy : y = fp_canonical e s y)
    (h : fpCode e s x = fpCode e s y) : x = y := by
  unfold fpCode at h
  by_cases hs : s ≤ 0
  · simpa [hs] using h
  simp only [hs, ite_false] at h
  have nanx : x / pow2 (s - 1) % pow2 e = pow2 e - 1 → x % pow2 (s - 1) ≠ 0 →
      x = fp_nan_bits e s := fun h1 h2 => by
    rw [cx]; unfold fp_canonical; simp [fp_nan, fp_exp, fp_max_exp, fp_frac, h1, h2]
  have nany : y / pow2 (s - 1) % pow2 e = pow2 e - 1 → y % pow2 (s - 1) ≠ 0 →
      y = fp_nan_bits e s := fun h1 h2 => by
    rw [cy]; unfold fp_canonical; simp [fp_nan, fp_exp, fp_max_exp, fp_frac, h1, h2]
  obtain ⟨hA, hB, hq, hq', hf, hf', ex, _⟩ := fp_digits (by omega : 0 < s) hx hx'
  obtain ⟨_, _, hr, hr', hg, hg', ey, _⟩ := fp_digits (by omega : 0 < s) hy hy'
  generalize fp_nan_bits e s = N at *
  generalize pow2 e = A at *
  generalize pow2 (s - 1) = B at *
  generalize x / B = q at *
  generalize x % B = f at *
  generalize y / B = q2 at *
  generalize y % B = f2 at *
  have hX : ∀ r, r ≤ 2 * A - 3 → r * B + B ≤ (2 * A - 2) * B := fun r hr => by
    have := Int.mul_le_mul_of_nonneg_right (show r + 1 ≤ 2 * A - 2 by omega) (by omega : 0 ≤ B)
    rw [Int.add_mul, Int.one_mul] at this; exact this
  have mt1 := mod_top hA hq hq'
  have mt2 := mod_top hA hr hr'
  -- the first category: neither infinite nor NaN
  have cat1 : ∀ {q f : Int}, 0 ≤ q → q < 2 * A → ¬ q % A = A - 1 →
      0 ≤ (if q < A then q else q - 1) ∧ (if q < A then q else q - 1) ≤ 2 * A - 3 := by
    intro q f h0 h1 hm
    have := mod_top (q := q) hA h0 h1
    split <;> refine ⟨by omega, Classical.byContradiction fun hc => hm (this.2 (by omega))⟩
  have l0 : ∀ r, 0 ≤ r → 0 ≤ r * B := fun r h => Int.mul_nonneg h (by omega)
  by_cases m1 : q % A = A - 1 <;> by_cases m2 : q2 % A = A - 1 <;>
    simp only [m1, m2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] at h
  · by_cases z1 : f = 0 <;> by_cases z2 : f2 = 0 <;> simp only [z1, z2, ite_true, ite_false] at h
    · subst z1; subst z2
      rcases mt1.1 m1 with e1 | e1 <;> rcases mt2.1 m2 with e2 | e2 <;> subst e1 <;> subst e2 <;>
        omega
    · split at h <;> omega
    · split at h <;> omega
    · rw [nanx m1 z1, nany m2 z2]
  · obtain ⟨c1, c2⟩ := cat1 (f := f2) hr hr' m2
    generalize (if q2 < A then q2 else q2 - 1) = r at h c1 c2
    have := hX _ c2; have := l0 _ c1
    split at h <;> (try split at h) <;> omega
  · obtain ⟨c1, c2⟩ := cat1 (f := f) hq hq' m1
    generalize (if q < A then q else q - 1) = r at h c1 c2
    have := hX _ c2; have := l0 _ c1
    split at h <;> (try split at h) <;> omega
  · obtain ⟨e1, e2⟩ := div_mod_unique hB hf hf' hg hg' h
    have hqq : q = q2 := by
      split at e1 <;> split at e1
      · exact e1
      · exact absurd (mt1.2 (by omega)) m1
      · exact absurd (mt2.2 (by omega)) m2
      · omega
    rw [← ex, ← ey, e2, hqq]

open Classical in
theorem good_fp (hO : O.Sound) (k e s : Int) : Good O PP ss cs k (.FPType e s) := by
  have hp : primTy (.FPType e s) = true := rfl
  obtain ⟨hE, hveq⟩ := prim_keyEq (ss := ss) (cs := cs) (fs := fs) (is := is) (fe := fe) (ft := ft) hO hp
  have hA := KeyCount.pow2_pos e
  have hS := KeyCount.pow2_pos s
  have hn : 1 ≤ fpCard e s := by unfold fpCard; have := Int.mul_nonneg (show 0 ≤ pow2 e - 1 by omega) (show 0 ≤ pow2 s by omega); omega
  have inv : ∀ v, Typed ss cs (.FPType e s) v → ∃ x, v = .FPV e s x ∧ 0 ≤ x ∧ x < pow2 (e + s) ∧
      x = fp_canonical e s x := fun v h => by
    have := typed_prim hp h
    cases v <;> simp only [prim_has_type, Bool.false_eq_true] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, h3⟩ := this
    exact ⟨_, rfl, h1, h2, h3⟩
  refine ⟨fpCard e s, hn, fun c hc => ?_, hE, (List.range (fpCard e s).toNat).map Code.leaf,
    fun v => match v with | .FPV _ _ x => .leaf (fpCode e s x).toNat | _ => .leaf 0,
    by simp; omega, fun v hv => ?_, fun v w hv hw => ?_⟩
  · rw [count_upto, pow_upto_eq e 1 2 c (by omega) (by omega), ← pow2_toNat, Int.one_mul]
    unfold fpCard
    have pe : ∀ a, 0 ≤ a → pow_upto a 2 s c = Semantics.min (a * pow2 s) c := fun a ha => by
      rw [pow_upto_eq s a 2 c ha (by omega), ← pow2_toNat]
    by_cases hc' : pow2 e ≤ c
    · rw [min_eq_left hc', pe _ (by omega)]
      generalize (pow2 e - 1) * pow2 s = X
      congr 1; simp only [Semantics.min]; (repeat' split) <;> omega
    · rw [min_eq_right (by omega : c ≤ pow2 e), pe _ (by omega)]
      have l1 : c - 1 ≤ (c - 1) * pow2 s := le_mul_one (by omega) (by omega)
      have l2 : pow2 e - 1 ≤ (pow2 e - 1) * pow2 s := le_mul_one (by omega) (by omega)
      congr 1
      rw [min_eq_right (show c ≤ (pow2 e - 1) * pow2 s + 3 by omega)]
      simp only [Semantics.min]; (repeat' split) <;> omega
  · obtain ⟨x, rfl, h1, h2, _⟩ := inv v hv
    have := fpCode_lt h1 h2
    simp only [List.mem_map, List.mem_range, Code.leaf.injEq]
    exact ⟨_, by omega, rfl⟩
  · obtain ⟨x, rfl, h1, h2, h3⟩ := inv v hv
    obtain ⟨y, rfl, g1, g2, g3⟩ := inv w hw
    have c1 := fpCode_lt h1 h2
    have c2 := fpCode_lt g1 g2
    rw [hveq _ _ hv hw, decide_eq_true_iff, Code.leaf.injEq, Value.FPV.injEq]
    constructor
    · intro h
      exact ⟨rfl, rfl, fpCode_inj h1 h2 h3 g1 g2 g3 (by omega)⟩
    · rintro ⟨-, -, rfl⟩; rfl

/-! ## Tuples -/

theorem count_tuple {k c : Int} {ts : List Ty} :
    count_upto ss cs k c (.TupleType ts) = count_product ss cs k c ts := by
  rw [count_upto]

open Classical in
theorem good_tuple_nil (hO : O.Sound) (k : Int) : Good O PP ss cs k (.TupleType []) := by
  have inv : ∀ v, Typed ss cs (.TupleType []) v → v = .TupleV [] := fun v h => by
    cases h with
    | tuple h => cases h; rfl
    | prim hp _ => simp [primTy] at hp
  have h : ∀ fuel a b, Typed ss cs (.TupleType []) a → Typed ss cs (.TupleType []) b →
      O.value_eq PP fuel a b = .Ok true := fun fuel a b ha hb => by
    rw [inv a ha, inv b hb, hO.value_eq]; simp only []; rw [hO.values_eq]
  refine ⟨1, Int.le_refl 1, fun c hc => by rw [count_tuple, count_product], .ofFuel (fun _ _ => True)
    (fun fuel a b ha hb => (h fuel a b ha hb).trans (by simp)) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial),
    [.leaf 0], fun _ => .leaf 0, by simp, fun _ _ => by simp, fun x y hx hy => ?_⟩
  simp only [true_iff]
  exact veq_of_ends (.const fun fuel => h fuel x y hx hy)

theorem typed_tuple_cons {t : Ty} {ts : List Ty} {v : Value} (h : Typed ss cs (.TupleType (t :: ts)) v) :
    ∃ w ws, v = .TupleV (w :: ws) ∧ Typed ss cs t w ∧ Typed ss cs (.TupleType ts) (.TupleV ws) := by
  cases h with
  | tuple h =>
    cases h with
    | cons h hr => exact ⟨_, _, rfl, h, .tuple hr⟩
  | prim hp _ => simp [primTy] at hp

open Classical in
theorem good_tuple_cons (hO : O.Sound) {k : Int} {t : Ty} {ts : List Ty}
    (h1 : Good O PP ss cs k t) (h2 : Good O PP ss cs k (.TupleType ts)) :
    Good O PP ss cs k (.TupleType (t :: ts)) := by
  obtain ⟨n1, p1, c1, hE, R1, g1, l1, m1, i1⟩ := h1
  obtain ⟨n2, p2, c2, hE', R2, g2, l2, m2, i2⟩ := h2
  let r : Value → Value → Prop := fun
    | .TupleV (v :: vs), .TupleV (w :: ws) =>
      veq O PP v w = true ∧ veq O PP (.TupleV vs) (.TupleV ws) = true
    | _, _ => False
  have ends : ∀ a b, Typed ss cs (.TupleType (t :: ts)) a → Typed ss cs (.TupleType (t :: ts)) b →
      Ends (fun fuel => O.value_eq PP fuel a b) (decide (r a b)) := by
    intro a b ha hb
    obtain ⟨v, vs, rfl, hv, hvs⟩ := typed_tuple_cons ha
    obtain ⟨w, ws, rfl, hw, hws⟩ := typed_tuple_cons hb
    have rest : Ends (fun fuel => O.values_eq PP fuel vs ws) (veq O PP (.TupleV vs) (.TupleV ws)) :=
      (hE'.eq _ _ hvs hws).congr fun fuel => by rw [hO.value_eq (a := .TupleV vs)]
    refine (Ends.bind (hE.eq _ _ hv hw) (g := fun c fuel =>
      if _h : c = true then O.values_eq PP fuel vs ws else .Ok false) ?_).congr fun fuel => by
        rw [hO.value_eq]; simp only []; rw [hO.values_eq PP fuel (v :: vs)]
        cases h : O.value_eq PP fuel v w <;> simp [h]
    by_cases c : veq O PP v w = true
    · exact (rest.congr fun fuel => by simp [c]).result (by simp [r, c])
    · rw [Bool.not_eq_true] at c
      exact .const fun _ => by simp [r, c]
  have hK : KeyEq O PP (Typed ss cs (.TupleType (t :: ts))) (veq O PP) := by
    refine .of r ends ?_ ?_ ?_
    · intro a ha
      obtain ⟨v, vs, rfl, hv, hvs⟩ := typed_tuple_cons ha
      exact ⟨hE.refl _ hv, hE'.refl _ hvs⟩
    · intro a b ha hb h
      obtain ⟨v, vs, rfl, hv, hvs⟩ := typed_tuple_cons ha
      obtain ⟨w, ws, rfl, hw, hws⟩ := typed_tuple_cons hb
      exact ⟨hE.symm _ _ hv hw h.1, hE'.symm _ _ hvs hws h.2⟩
    · intro a b c ha hb hc h h'
      obtain ⟨v, vs, rfl, hv, hvs⟩ := typed_tuple_cons ha
      obtain ⟨w, ws, rfl, hw, hws⟩ := typed_tuple_cons hb
      obtain ⟨u, us, rfl, hu, hus⟩ := typed_tuple_cons hc
      exact ⟨hE.trans _ _ _ hv hw hu h.1 h'.1, hE'.trans _ _ _ hvs hws hus h.2 h'.2⟩
  refine ⟨n1 * n2, by have := Int.mul_le_mul p1 p2 (by omega) (by omega); simpa using this,
    fun c hc => ?_, hK, R1.flatMap (fun a => R2.map fun b => .node [a, b]),
    fun | .TupleV (v :: vs) => .node [g1 v, g2 (.TupleV vs)] | _ => .leaf 0, ?_, ?_, ?_⟩
  · rw [count_tuple, count_product, c1 c hc, ← count_tuple, c2 c hc]
    simp only [min_mul_min (by omega : 0 ≤ n1) (by omega : 0 ≤ n2) hc]
  · simp only [List.length_flatMap, List.length_map, sum_const]
    have : ((R1.length * R2.length : Nat) : Int) ≤ n1 * n2 := by
      rw [Int.natCast_mul]; exact Int.mul_le_mul l1 l2 (by omega) (by omega)
    exact this
  · intro a ha
    obtain ⟨v, vs, rfl, hv, hvs⟩ := typed_tuple_cons ha
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨g1 v, m1 v hv, g2 (.TupleV vs), m2 _ hvs, rfl⟩
  · intro a b ha hb
    have e := veq_of_ends (ends a b ha hb)
    obtain ⟨v, vs, rfl, hv, hvs⟩ := typed_tuple_cons ha
    obtain ⟨w, ws, rfl, hw, hws⟩ := typed_tuple_cons hb
    rw [e]
    simp only [decide_eq_true_eq, Code.node.injEq, List.cons.injEq, and_true, r]
    rw [i1 v w hv hw, i2 _ _ hvs hws]

/-! ## Datatypes -/

/-- The datatypes whose sorts have no equality, given the counts of the types of the fields of
their constructors at the depth below. -/
theorem good_adt (hO : O.Sound) (hS : SortsInhabited ss cs) {k c0 m : Int} {s : Id} {tps : List Ty}
    (h : count_upto ss cs k c0 (.ADTType s tps) = some m)
    (IH : ∀ ts c m, count_product ss cs (k - 1) c ts = some m → Good O PP ss cs (k - 1) (.TupleType ts)) :
    Good O PP ss cs k (.ADTType s tps) := by
  sorry

end
end Inox.ValueCount
