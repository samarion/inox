/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FoEq
public import Inox.Joined.MapRel
import all Inox.Semantics

@[expose] public section

/-!
# All-types map-key equality for first-order values

This module generalizes the normal-form equality theory (`NormalEq`, `FoEq`, `MapRel`) from
`countless` / `keysInf` map keys to **all** first-order map key types — including finite scalars
(`Bool`, `Unit`, `Char`, `RoundingMode`, `BV` of any width, `FP`), finite and infinite ADTs (such as
`List`, `Option`, enumerations, and recursive sorts), tuples, sets, **nested** finite-key maps
(such as `Map[Map[Bool, Int], Int]`), refinements, and type parameters.

For nested finite-key maps, key distinctness in `distinct_keys` depends on semantic equality of
the keys rather than `canonD` (since two maps covering a finite key type may be equal with distinct
defaults). We therefore parameterize the map/set operations by an arbitrary relation `R` and define
the recursive fuel-free equality `valEqC P : Value → Value → Prop`.
- `value_eq_valEqC` proves `O.value_eq P n a b = .Ok (decide (valEqC P a b))` for **every**
  `FoTy P T`, with zero `countless`, `keysInf`, `finTy`, or `sortFreeTy` restrictions.
- `valEqC_iff_canonD_keysInf` proves that `valEqC P` agrees identically with `canonD = canonD`
  whenever `FoKeysInf P T` holds.
- `distinct_fo_valEqC` and `cls_of_distinct_valEqC` prove pairwise key distinctness modulo
  `valEqC P` for all `FoTy P` types.
-/

namespace Inox.Joined

open Inox.Semantics
open Classical

/-! ## Relation-parameterized collection operations -/

section ByOps

/-- Value returned by a lookup in `es` matching key `κ` under relation `R`, or default `δ`. -/
noncomputable def lookupBy (R : Value → Value → Prop) : List MapEntry → Value → Value → Value
  | [], _, δ => δ
  | .MapEntry k v :: es, κ, δ => if R k κ then v else lookupBy R es κ δ

theorem lookupBy_congr {R R' : Value → Value → Prop} {κ δ : Value} :
    ∀ {es : List MapEntry}, (∀ x ∈ es, R (entryKey x) κ ↔ R' (entryKey x) κ) →
      lookupBy R es κ δ = lookupBy R' es κ δ
  | [], _ => rfl
  | .MapEntry k v :: es, h => by
    have hk : R k κ ↔ R' k κ := h (.MapEntry k v) List.mem_cons_self
    simp only [lookupBy, hk,
      lookupBy_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem lookupBy_canonD (κ d : Value) : ∀ es : List MapEntry,
    canonD (lookupBy (fun a b => canonD a = canonD b) es κ d) =
      lookupC (canonDE es) (canonD κ) (canonD d)
  | [] => rfl
  | .MapEntry k v :: es => by
    simp only [lookupBy, canonDE, lookupC]
    by_cases h : canonD k = canonD κ
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, lookupBy_canonD κ d es]

theorem lookupBy_mem (R : Value → Value → Prop) (κ δ : Value) :
    ∀ es : List MapEntry,
      lookupBy R es κ δ = δ ∨ ∃ x ∈ es, lookupBy R es κ δ = entryVal x
  | [] => .inl rfl
  | .MapEntry k v :: es => by
    simp only [lookupBy]
    by_cases h : R k κ
    · simp only [h, ↓reduceIte]; exact .inr ⟨.MapEntry k v, List.mem_cons_self, rfl⟩
    · simp only [h, ↓reduceIte]
      rcases lookupBy_mem R κ δ es with he | ⟨x, hx, he⟩
      · exact .inl he
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, he⟩

/-- Number of new distinct keys added by `es` beyond `acc`, matching `distinct_keys` under `R`. -/
noncomputable def countNewBy (R : Value → Value → Prop) : List Value → List MapEntry → Nat
  | _, [] => 0
  | acc, .MapEntry k _ :: es =>
    if ∃ y ∈ acc, R y k then countNewBy R acc es
    else countNewBy R (k :: acc) es + 1

theorem countNewBy_congr {R R' : Value → Value → Prop} :
    ∀ {es : List MapEntry} {acc : List Value},
      (∀ x ∈ es, ∀ y ∈ acc, R y (entryKey x) ↔ R' y (entryKey x)) →
      (∀ x ∈ es, ∀ y ∈ es, R (entryKey y) (entryKey x) ↔ R' (entryKey y) (entryKey x)) →
      countNewBy R acc es = countNewBy R' acc es
  | [], _, _, _ => rfl
  | .MapEntry k v :: es, acc, hacc, hes => by
    have hcur : (∃ y ∈ acc, R y k) ↔ (∃ y ∈ acc, R' y k) :=
      exists_congr fun y => and_congr_right fun hy => hacc (.MapEntry k v) List.mem_cons_self y hy
    simp only [countNewBy, hcur]
    by_cases h : ∃ y ∈ acc, R' y k
    · simp only [h, ↓reduceIte]
      exact countNewBy_congr
        (fun x hx y hy => hacc x (List.mem_cons_of_mem _ hx) y hy)
        (fun x hx y hy => hes x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    · simp only [h, ↓reduceIte]
      have hsub := countNewBy_congr (es := es) (acc := k :: acc)
        (fun x hx y hy => (List.mem_cons.mp hy).elim
          (fun he => he ▸ hes x (List.mem_cons_of_mem _ hx) (.MapEntry k v) List.mem_cons_self)
          (hacc x (List.mem_cons_of_mem _ hx) y))
        (fun x hx y hy => hes x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      exact congrArg (· + 1) hsub

/-- Number of distinct keys in `xs ++ ys` modulo `R`, matching `distinct_keys O P n [] (append_entries xs ys)`. -/
noncomputable def distinctCountBy (R : Value → Value → Prop) (xs ys : List MapEntry) : Nat :=
  countNewBy R [] (xs ++ ys)

theorem distinctCountBy_congr {R R' : Value → Value → Prop} {xs ys : List MapEntry}
    (h : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, R (entryKey y) (entryKey x) ↔ R' (entryKey y) (entryKey x)) :
    distinctCountBy R xs ys = distinctCountBy R' xs ys :=
  countNewBy_congr (fun _ _ _ hy => by cases hy) h

theorem countNewBy_canonD : ∀ (es : List MapEntry) (acc : List Value),
    countNewBy (fun a b => canonD a = canonD b) acc es + (canonDs acc).dedup.length =
      (canonDs acc ++ (canonDE es).map entryKey).dedup.length
  | [], acc => by simp [countNewBy, canonDE]
  | .MapEntry k v :: es, acc => by
    simp only [countNewBy]
    by_cases hk : ∃ y ∈ acc, canonD y = canonD k
    · simp only [hk, ↓reduceIte]
      have hk' : canonD k ∈ canonDs acc := by
        rw [canonDs_eq_map]; obtain ⟨y, hy, hyk⟩ := hk; exact List.mem_map.mpr ⟨y, hy, hyk⟩
      rw [countNewBy_canonD es acc]
      refine dedup_length_eq_of_mem_iff fun a => ?_
      simp only [canonDE, List.map_cons, entryKey, List.mem_append, List.mem_cons]
      constructor
      · intro ha; rcases ha with ha | ha
        · exact .inl ha
        · exact .inr (.inr ha)
      · rintro (ha | rfl | ha)
        · exact .inl ha
        · exact .inl hk'
        · exact .inr ha
    · simp only [hk, ↓reduceIte]
      have hnk : canonD k ∉ canonDs acc := by
        rw [canonDs_eq_map]; intro hm
        obtain ⟨y, hy, hyk⟩ := List.mem_map.mp hm
        exact hk ⟨y, hy, hyk⟩
      have hih := countNewBy_canonD es (k :: acc)
      have hstep : (canonDs (k :: acc)).dedup.length = (canonDs acc).dedup.length + 1 := by
        simp only [canonDs]; exact dedup_length_cons_not_mem hnk
      have hperm : (canonDs (k :: acc) ++ (canonDE es).map entryKey).dedup.length =
          (canonDs acc ++ (canonDE (.MapEntry k v :: es)).map entryKey).dedup.length := by
        refine dedup_length_eq_of_mem_iff fun a => ?_
        simp only [canonDs, canonDE, List.map_cons, entryKey, List.cons_append,
          List.mem_append, List.mem_cons]
        constructor
        · rintro (rfl | ha | ha)
          · exact .inr (.inl rfl)
          · exact .inl ha
          · exact .inr (.inr ha)
        · rintro (ha | rfl | ha)
          · exact .inr (.inl ha)
          · exact .inl rfl
          · exact .inr (.inr ha)
      omega

theorem distinctCountBy_canonD (xs ys : List MapEntry) :
    distinctCountBy (fun a b => canonD a = canonD b) xs ys = distinctCountC xs ys := by
  have h := countNewBy_canonD (xs ++ ys) []
  simpa only [distinctCountBy, distinctCountC, canonDs, List.dedup_nil, List.length_nil,
    Nat.add_zero, List.nil_append] using h

/-- Whether the distinct keys of `xs ++ ys` modulo `R` cover `bounded_count` for key type `k`. -/
noncomputable def keysCoverBy (R : Value → Value → Prop) (P : Program) (k : Ty)
    (xs ys : List MapEntry) : Bool :=
  match P with
  | .Program _ cs ss _ _ _ =>
    match bounded_count ss cs 1 (erase k) with
    | none => false
    | some _ =>
      let m : Int := Int.ofNat (distinctCountBy R xs ys)
      match bounded_count ss cs (m + 1) (erase k) with
      | some c => decide (c ≤ m)
      | none => false

theorem keysCoverBy_congr {R R' : Value → Value → Prop} {P : Program} {k : Ty}
    {xs ys : List MapEntry}
    (h : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, R (entryKey y) (entryKey x) ↔ R' (entryKey y) (entryKey x)) :
    keysCoverBy R P k xs ys = keysCoverBy R' P k xs ys := by
  cases P; simp only [keysCoverBy, distinctCountBy_congr h]

theorem keysCoverBy_canonD (P : Program) (k : Ty) (xs ys : List MapEntry) :
    keysCoverBy (fun a b => canonD a = canonD b) P k xs ys = keysCoverC P k xs ys := by
  cases P; simp only [keysCoverBy, keysCoverC, distinctCountBy_canonD]

theorem keysCoverBy_keysInf (R : Value → Value → Prop) {P : Program} {k : Ty}
    (hk : keysInf P k = true) (xs ys : List MapEntry) :
    keysCoverBy R P k xs ys = false := by
  cases P
  simp only [keysInf, Option.isNone_iff_eq_none] at hk
  simp only [keysCoverBy, hk]

/-- Entry-by-entry lookup agreement on all keys occurring in `xs` or `ys`, parameterized by `R`. -/
def mapEntriesEqBy (R : Value → Value → Prop) (d e : Value) (xs ys : List MapEntry) : Prop :=
  (∀ x ∈ xs, R (lookupBy R xs (entryKey x) d) (lookupBy R ys (entryKey x) e)) ∧
  (∀ y ∈ ys, R (lookupBy R xs (entryKey y) d) (lookupBy R ys (entryKey y) e))

theorem mapEntriesEqBy_congr {R R' : Value → Value → Prop} {d e : Value} {xs ys : List MapEntry}
    (hk : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, R (entryKey x) (entryKey y) ↔ R' (entryKey x) (entryKey y))
    (hv : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      (R a b ↔ R' a b)) :
    mapEntriesEqBy R d e xs ys ↔ mapEntriesEqBy R' d e xs ys := by
  have hL : ∀ z ∈ xs ++ ys, lookupBy R xs (entryKey z) d = lookupBy R' xs (entryKey z) d :=
    fun z hz => lookupBy_congr fun x hx => hk x (List.mem_append_left _ hx) z hz
  have hR : ∀ z ∈ xs ++ ys, lookupBy R ys (entryKey z) e = lookupBy R' ys (entryKey z) e :=
    fun z hz => lookupBy_congr fun y hy => hk y (List.mem_append_right _ hy) z hz
  have hmemL : ∀ z, lookupBy R' xs z d = d ∨ ∃ x ∈ xs, lookupBy R' xs z d = entryVal x :=
    fun z => lookupBy_mem R' z d xs
  have hmemR : ∀ z, lookupBy R' ys z e = e ∨ ∃ y ∈ ys, lookupBy R' ys z e = entryVal y :=
    fun z => lookupBy_mem R' z e ys
  constructor <;> rintro ⟨h1, h2⟩
  · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have h := h1 x hx
      rw [hL x (List.mem_append_left _ hx), hR x (List.mem_append_left _ hx)] at h
      exact (hv _ _ (hmemL _) (hmemR _)).mp h
    · have h := h2 y hy
      rw [hL y (List.mem_append_right _ hy), hR y (List.mem_append_right _ hy)] at h
      exact (hv _ _ (hmemL _) (hmemR _)).mp h
  · refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rw [hL x (List.mem_append_left _ hx), hR x (List.mem_append_left _ hx)]
      exact (hv _ _ (hmemL _) (hmemR _)).mpr (h1 x hx)
    · rw [hL y (List.mem_append_right _ hy), hR y (List.mem_append_right _ hy)]
      exact (hv _ _ (hmemL _) (hmemR _)).mpr (h2 y hy)

/-- Exact map equality for any key type (finite or infinite), parameterized by relation `R`. -/
def mapEqBy (R : Value → Value → Prop) (P : Program) (k : Ty)
    (xs : List MapEntry) (d : Value) (ys : List MapEntry) (e : Value) : Prop :=
  (R d e ∨ keysCoverBy R P k xs ys = true) ∧ mapEntriesEqBy R d e xs ys

theorem mapEqBy_iff_of_keysInf (R : Value → Value → Prop) {P : Program} {k : Ty}
    (hk : keysInf P k = true) {xs ys : List MapEntry} {d e : Value} :
    mapEqBy R P k xs d ys e ↔ R d e ∧ mapEntriesEqBy R d e xs ys := by
  simp only [mapEqBy, keysCoverBy_keysInf R hk, Bool.false_eq_true, or_false]

theorem mapEqBy_canonD_iff_mapEqC (P : Program) (k : Ty)
    (xs : List MapEntry) (d : Value) (ys : List MapEntry) (e : Value) :
    mapEqBy (fun a b => canonD a = canonD b) P k xs d ys e ↔ mapEqC P k xs d ys e := by
  have h1 : ∀ z, (canonD (lookupBy (fun a b => canonD a = canonD b) xs z d) =
      canonD (lookupBy (fun a b => canonD a = canonD b) ys z e)) ↔
      lookupC (canonDE xs) (canonD z) (canonD d) = lookupC (canonDE ys) (canonD z) (canonD e) := by
    intro z; simp only [lookupBy_canonD]
  simp only [mapEqBy, mapEqC, keysCoverBy_canonD, mapEntriesEqBy, mapEntriesEqC, h1, eq_comm]

theorem mapEqBy_congr {R R' : Value → Value → Prop} {P : Program} {k : Ty}
    {xs ys : List MapEntry} {d e : Value}
    (hk : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, R (entryKey x) (entryKey y) ↔ R' (entryKey x) (entryKey y))
    (hv : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      (R a b ↔ R' a b)) :
    mapEqBy R P k xs d ys e ↔ mapEqBy R' P k xs d ys e := by
  have hcov : keysCoverBy R P k xs ys = keysCoverBy R' P k xs ys :=
    keysCoverBy_congr fun x hx y hy => hk y hy x hx
  simp only [mapEqBy, hv d e (.inl rfl) (.inl rfl), hcov, mapEntriesEqBy_congr hk hv]

end ByOps

/-! ## Oracle agreement with relation-parameterized operations -/

section ByOracle
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

theorem set_contains_by {R : Value → Value → Prop} {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, O.value_eq P n x v = .Ok (decide (R x v))) →
    O.set_contains P n xs v = .Ok (decide (∃ x ∈ xs, R x v))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: xs, h => by
    rw [hO.set_contains]; dsimp only
    rw [h x List.mem_cons_self]
    by_cases hx : R x v
    · simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      rw [set_contains_by fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp [hx]

theorem subset_by {R : Value → Value → Prop} {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (R y x))) →
    O.subset P n xs ys = .Ok (decide (∀ x ∈ xs, ∃ y ∈ ys, R y x))
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    rw [hO.subset]; dsimp only
    rw [set_contains_by hO (h x List.mem_cons_self)]
    by_cases hx : ∃ y ∈ ys, R y x
    · simp only [hx, decide_true, dite_true]
      rw [subset_by fun z hz => h z (List.mem_cons_of_mem _ hz)]
      simp [hx]
    · simp [hx]

theorem map_get_by {R : Value → Value → Prop} {k d : Value} : ∀ {es : List MapEntry},
    (∀ x ∈ es, O.value_eq P n (entryKey x) k = .Ok (decide (R (entryKey x) k))) →
    O.map_get P n es k d = .Ok (lookupBy R es k d)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry x v :: es, h => by
    have hx := h (.MapEntry x v) List.mem_cons_self
    simp only [entryKey] at hx
    rw [hO.map_get]; dsimp only; rw [hx]; dsimp only
    by_cases hk : R x k
    · simp [hk, lookupBy]
    · simp only [hk, decide_false, Bool.false_eq_true, dite_false, lookupBy]
      exact map_get_by fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem same_entries_by {R : Value → Value → Prop} {xs ys : List MapEntry} {d e : Value}
    (hv : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      O.value_eq P n a b = .Ok (decide (R a b))) : ∀ {ks : List MapEntry},
    (∀ k ∈ ks, (∀ x ∈ xs, O.value_eq P n (entryKey x) (entryKey k) =
        .Ok (decide (R (entryKey x) (entryKey k)))) ∧
      (∀ y ∈ ys, O.value_eq P n (entryKey y) (entryKey k) =
        .Ok (decide (R (entryKey y) (entryKey k))))) →
    O.same_entries P n ks xs d ys e = .Ok (decide (∀ k ∈ ks,
      R (lookupBy R xs (entryKey k) d) (lookupBy R ys (entryKey k) e)))
  | [], _ => by rw [hO.same_entries]; simp
  | .MapEntry k w :: ks, h => by
    obtain ⟨hx, hy⟩ := h (.MapEntry k w) List.mem_cons_self
    have ha := map_get_by hO (d := d) hx
    have hb := map_get_by hO (d := e) hy
    have hab := hv _ _ (lookupBy_mem R k d xs) (lookupBy_mem R k e ys)
    rw [hO.same_entries]; dsimp only
    simp only [entryKey] at ha hb
    rw [ha, hb]; dsimp only; rw [hab]; dsimp only
    rw [same_entries_by hv fun z hz => h z (List.mem_cons_of_mem _ hz)]; dsimp only
    congr 1
    simp only [List.forall_mem_cons, entryKey]
    exact (Bool.decide_and _ _).symm

theorem distinct_keys_by {R : Value → Value → Prop} : ∀ {es : List MapEntry} {acc : List Value},
    (∀ x ∈ es, ∀ y ∈ acc, O.value_eq P n y (entryKey x) = .Ok (decide (R y (entryKey x)))) →
    (∀ x ∈ es, ∀ y ∈ es, O.value_eq P n (entryKey y) (entryKey x) =
      .Ok (decide (R (entryKey y) (entryKey x)))) →
    distinct_keys O P n acc es = .Ok (Int.ofNat (countNewBy R acc es))
  | [], _, _, _ => by simp [distinct_keys, countNewBy]
  | .MapEntry k v :: es, acc, hacc, hes => by
    have hs := set_contains_by hO (xs := acc) (v := k) fun y hy =>
      hacc (.MapEntry k v) List.mem_cons_self y hy
    simp only [distinct_keys, countNewBy, hs]
    by_cases hk : ∃ y ∈ acc, R y k
    · simp only [hk, decide_true, dite_true, ↓reduceIte]
      exact distinct_keys_by
        (fun x hx y hy => hacc x (List.mem_cons_of_mem _ hx) y hy)
        (fun x hx y hy => hes x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    · simp only [hk, decide_false, Bool.false_eq_true, dite_false, ↓reduceIte]
      rw [distinct_keys_by (acc := k :: acc)
        (fun x hx y hy => (List.mem_cons.mp hy).elim
          (fun hy' => hy' ▸ hes x (List.mem_cons_of_mem _ hx) (.MapEntry k v) List.mem_cons_self)
          (hacc x (List.mem_cons_of_mem _ hx) y))
        (fun x hx y hy => hes x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]
      rfl

theorem keys_cover_by {R : Value → Value → Prop} {k : Ty} {xs ys : List MapEntry}
    (hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
      .Ok (decide (R (entryKey x) (entryKey y)))) :
    keys_cover O P n k xs ys = .Ok (keysCoverBy R P k xs ys) := by
  have hd : distinct_keys O P n [] (append_entries xs ys) =
      .Ok (Int.ofNat (distinctCountBy R xs ys)) := by
    rw [append_entries_eq]
    exact distinct_keys_by hO (fun _ _ _ hy => by cases hy) (fun x hx y hy => hks y hy x hx)
  cases P with
  | Program _ cs ss _ _ _ =>
    simp only [keys_cover, keysCoverBy]
    cases bounded_count ss cs 1 (erase k) with
    | none => rfl
    | some _ =>
      dsimp only; rw [hd]; dsimp only
      cases bounded_count ss cs (Int.ofNat (distinctCountBy R xs ys) + 1) (erase k) <;> rfl

theorem values_eq_by {R : Value → Value → Prop} : ∀ {xs ys : List Value},
    List.Forall₂ (fun x y => O.value_eq P n x y = .Ok (decide (R x y))) xs ys →
    O.values_eq P n xs ys = .Ok (decide (List.Forall₂ R xs ys))
  | [], [], .nil => by rw [hO.values_eq]; simp
  | x :: xs, y :: ys, .cons h t => by
    rw [hO.values_eq]; dsimp only; rw [h]
    by_cases hc : R x y
    · simp only [hc, decide_true, dite_true]; rw [values_eq_by t]; simp [hc]
    · simp [hc]

theorem value_eq_set_by {R : Value → Value → Prop} {t t' : Ty} {xs ys : List Value}
    (hc : ∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (R y x)) ∧
      O.value_eq P n x y = .Ok (decide (R x y))) :
    O.value_eq P n (.SetV t xs) (.SetV t' ys) =
      .Ok (decide ((∀ x ∈ xs, ∃ y ∈ ys, R y x) ∧ (∀ y ∈ ys, ∃ x ∈ xs, R x y))) := by
  rw [hO.value_eq]; dsimp only
  rw [subset_by hO fun x hx y hy => (hc x hx y hy).1]; dsimp only
  by_cases h1 : ∀ x ∈ xs, ∃ y ∈ ys, R y x
  · rw [dite_eq_left (decide_eq_true h1)]
    rw [subset_by hO fun y hy x hx => (hc x hx y hy).2]
    congr 1; rw [decide_eq_decide]
    exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
  · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h1)]
    congr 1; rw [eq_comm, decide_eq_false_iff_not]; simp [h1]

theorem value_eq_map_by {R : Value → Value → Prop} {k t k' t' : Ty}
    {xs ys : List MapEntry} {d e : Value}
    (hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
      .Ok (decide (R (entryKey x) (entryKey y))))
    (hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      O.value_eq P n a b = .Ok (decide (R a b))) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (mapEqBy R P k xs d ys e)) := by
  have hkk : ∀ ks : List MapEntry, (∀ z ∈ ks, z ∈ xs ++ ys) → ∀ z ∈ ks,
      (∀ x ∈ xs, O.value_eq P n (entryKey x) (entryKey z) =
        .Ok (decide (R (entryKey x) (entryKey z)))) ∧
      (∀ y ∈ ys, O.value_eq P n (entryKey y) (entryKey z) =
        .Ok (decide (R (entryKey y) (entryKey z)))) := fun ks hks' z hz =>
    ⟨fun x hx => hks x (List.mem_append_left _ hx) z (hks' z hz),
     fun y hy => hks y (List.mem_append_right _ hy) z (hks' z hz)⟩
  have hEntries : ∀ (hc : R d e ∨ keysCoverBy R P k xs ys = true),
      (match O.same_entries P n xs xs d ys e with
       | .Ok l => if _ : l = true then O.same_entries P n ys xs d ys e else .Ok false
       | .Stuck => .Stuck
       | .OutOfFuel => .OutOfFuel) =
        .Ok (decide (mapEqBy R P k xs d ys e)) := by
    intro hc
    rw [same_entries_by hO hvs (hkk xs fun z hz => List.mem_append_left _ hz)]; dsimp only
    by_cases h1 : ∀ x ∈ xs, R (lookupBy R xs (entryKey x) d) (lookupBy R ys (entryKey x) e)
    · rw [dite_eq_left (decide_eq_true h1)]
      rw [same_entries_by hO hvs (hkk ys fun z hz => List.mem_append_right _ hz)]
      congr 1; rw [decide_eq_decide]
      exact ⟨fun h2 => ⟨hc, h1, h2⟩, fun h => h.2.2⟩
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h1)]
      congr 1; rw [eq_comm, decide_eq_false_iff_not]
      exact fun h => h1 h.2.1
  rw [hO.value_eq]; dsimp only
  rw [hvs d e (.inl rfl) (.inl rfl)]; dsimp only
  by_cases hd : R d e
  · rw [dite_eq_left (decide_eq_true hd)]
    exact hEntries (.inl hd)
  · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd)]
    rw [keys_cover_by hO hks]; dsimp only
    by_cases hcov : keysCoverBy R P k xs ys = true
    · rw [dite_eq_left hcov]
      exact hEntries (.inr hcov)
    · rw [dite_eq_right hcov]
      congr 1; rw [eq_comm, decide_eq_false_iff_not]
      exact fun h => h.1.elim hd hcov

end ByOracle

/-! ## Recursive all-types semantic equality `valEqC` -/

/-- Fuel-indexed recursive semantic equality covering **all** first-order value types, including
finite-key maps and nested finite-key maps (`Map[Map[Bool, Int], Int]`). -/
def valEqCN (P : Program) : Nat → Value → Value → Prop
  | 0, _, _ => False
  | s + 1, .TupleV xs, .TupleV ys => List.Forall₂ (valEqCN P s) xs ys
  | s + 1, .ADTV c _ xs, .ADTV d _ ys => c = d ∧ List.Forall₂ (valEqCN P s) xs ys
  | s + 1, .SetV _ xs, .SetV _ ys =>
    (∀ x ∈ xs, ∃ y ∈ ys, valEqCN P s y x) ∧ (∀ y ∈ ys, ∃ x ∈ xs, valEqCN P s x y)
  | s + 1, .MapV k _ xs d, .MapV _ _ ys e =>
    mapEqBy (valEqCN P s) P k xs d ys e
  | _ + 1, a, b => a = b

/-- Exact fuel-free semantic equality across **all** first-order types (finite scalars, `Bool`,
`Unit`, `Char`, `RoundingMode`, `BV`, `FP`, finite and infinite ADTs, tuples, sets, nested maps,
and type parameters). -/
def valEqC (P : Program) (a b : Value) : Prop :=
  valEqCN P (max (sizeOf a) (sizeOf b) + 1) a b

theorem forall2_congr_mem {α β : Type} {R R' : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, ∀ y ∈ ys, R x y ↔ R' x y) →
      (List.Forall₂ R xs ys ↔ List.Forall₂ R' xs ys)
  | [], [], _ => ⟨fun _ => .nil, fun _ => .nil⟩
  | x :: xs, y :: ys, h => by
    constructor <;> intro hf <;> cases hf with
    | cons h1 hs =>
      exact .cons ((h x List.mem_cons_self y List.mem_cons_self).mp h1)
        ((forall2_congr_mem fun a ha b hb =>
          h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)).mp hs)
  | [], _ :: _, _ | _ :: _, [], _ => ⟨fun h => by cases h, fun h => by cases h⟩

private theorem valEqCN_size_indep (P : Program) :
    ∀ m a b s s', max (sizeOf a) (sizeOf b) < m →
      max (sizeOf a) (sizeOf b) < s → max (sizeOf a) (sizeOf b) < s' →
      (valEqCN P s a b ↔ valEqCN P s' a b)
  | 0, _, _, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, a, b, s, s', hm, hs, hs' => by
    cases s with
    | zero => exact absurd hs (Nat.not_lt_zero _)
    | succ s =>
    cases s' with
    | zero => exact absurd hs' (Nat.not_lt_zero _)
    | succ s' =>
    have ih : ∀ x y, max (sizeOf x) (sizeOf y) < m →
        max (sizeOf x) (sizeOf y) < s → max (sizeOf x) (sizeOf y) < s' →
        (valEqCN P s x y ↔ valEqCN P s' x y) :=
      fun x y h1 h2 h3 => valEqCN_size_indep P m x y s s' h1 h2 h3
    cases a <;> cases b <;> try exact Iff.rfl
    case TupleV.TupleV xs ys =>
      simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hm hs hs'
      exact forall2_congr_mem fun x hx y hy => by
        have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
        exact ih x y (by omega) (by omega) (by omega)
    case ADTV.ADTV c t xs d t' ys =>
      simp only [Value.ADTV.sizeOf_spec, max_lt_iff] at hm hs hs'
      exact and_congr_right fun _ => forall2_congr_mem fun x hx y hy => by
        have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
        exact ih x y (by omega) (by omega) (by omega)
    case SetV.SetV t xs t' ys =>
      simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hm hs hs'
      have hx : ∀ x ∈ xs, ∀ y ∈ ys,
          (valEqCN P s y x ↔ valEqCN P s' y x) ∧ (valEqCN P s x y ↔ valEqCN P s' x y) :=
        fun x hx y hy => by
          have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
          exact ⟨ih y x (by omega) (by omega) (by omega), ih x y (by omega) (by omega) (by omega)⟩
      exact and_congr
        (forall₂_congr_mem_set fun x hx' y hy' => (hx x hx' y hy').1)
        (forall₂_congr_mem_set fun y hy' x hx' => (hx x hx' y hy').2)
    case MapV.MapV k t xs d k' t' ys e =>
      simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hm hs hs'
      have hkeySz : ∀ z ∈ xs ++ ys, sizeOf (entryKey z) < m ∧
          sizeOf (entryKey z) < s ∧ sizeOf (entryKey z) < s' := fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · have := List.sizeOf_lt_of_mem hz; obtain ⟨z1, z2⟩ := z
          simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, by omega, by omega⟩
        · have := List.sizeOf_lt_of_mem hz; obtain ⟨z1, z2⟩ := z
          simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, by omega, by omega⟩
      have hk : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys,
          valEqCN P s (entryKey x) (entryKey y) ↔ valEqCN P s' (entryKey x) (entryKey y) :=
        fun x hx y hy =>
          ih _ _ (max_lt (hkeySz x hx).1 (hkeySz y hy).1)
            (max_lt (hkeySz x hx).2.1 (hkeySz y hy).2.1)
            (max_lt (hkeySz x hx).2.2 (hkeySz y hy).2.2)
      have hv : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) →
          (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
          (valEqCN P s a b ↔ valEqCN P s' a b) := fun a b ha hb => by
        have sa : sizeOf a < m ∧ sizeOf a < s ∧ sizeOf a < s' := by
          rcases ha with rfl | ⟨z, hz, rfl⟩
          · exact ⟨by omega, by omega, by omega⟩
          · have := List.sizeOf_lt_of_mem hz; obtain ⟨z1, z2⟩ := z
            simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
            exact ⟨by omega, by omega, by omega⟩
        have sb : sizeOf b < m ∧ sizeOf b < s ∧ sizeOf b < s' := by
          rcases hb with rfl | ⟨z, hz, rfl⟩
          · exact ⟨by omega, by omega, by omega⟩
          · have := List.sizeOf_lt_of_mem hz; obtain ⟨z1, z2⟩ := z
            simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
            exact ⟨by omega, by omega, by omega⟩
        exact ih a b (max_lt sa.1 sb.1) (max_lt sa.2.1 sb.2.1) (max_lt sa.2.2 sb.2.2)
      exact mapEqBy_congr hk hv
where
  forall₂_congr_mem_set {R R' : Value → Value → Prop} {xs ys : List Value}
      (h : ∀ x ∈ xs, ∀ y ∈ ys, R y x ↔ R' y x) :
      (∀ x ∈ xs, ∃ y ∈ ys, R y x) ↔ (∀ x ∈ xs, ∃ y ∈ ys, R' y x) :=
    forall_congr' fun x => imp_congr_right fun hx =>
      exists_congr fun y => and_congr_right fun hy => h x hx y hy

theorem valEqCN_iff_valEqC {P : Program} {s : Nat} {a b : Value}
    (hs : max (sizeOf a) (sizeOf b) < s) : valEqCN P s a b ↔ valEqC P a b :=
  valEqCN_size_indep P (max (sizeOf a) (sizeOf b) + 1) a b s (max (sizeOf a) (sizeOf b) + 1)
    (Nat.lt_succ_self _) hs (Nat.lt_succ_self _)

theorem valEqC_map_iff (P : Program) (k t k' t' : Ty)
    (xs ys : List MapEntry) (d e : Value) :
    valEqC P (.MapV k t xs d) (.MapV k' t' ys e) ↔
      mapEqBy (valEqC P) P k xs d ys e := by
  let s := max (sizeOf (Value.MapV k t xs d)) (sizeOf (Value.MapV k' t' ys e))
  change valEqCN P (s + 1) (.MapV k t xs d) (.MapV k' t' ys e) ↔ _
  simp only [valEqCN]
  have hs1 : sizeOf (Value.MapV k t xs d) ≤ s := Nat.le_max_left _ _
  have hs2 : sizeOf (Value.MapV k' t' ys e) ≤ s := Nat.le_max_right _ _
  simp only [Value.MapV.sizeOf_spec] at hs1 hs2
  have hs : sizeOf xs < s ∧ sizeOf d < s ∧ sizeOf ys < s ∧ sizeOf e < s :=
    ⟨by omega, by omega, by omega, by omega⟩
  refine mapEqBy_congr (fun x hx y hy => ?_) (fun a b ha hb => ?_)
  · have sz : ∀ z ∈ xs ++ ys, sizeOf (entryKey z) < s := fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · have := List.sizeOf_lt_of_mem hz; obtain ⟨z1, z2⟩ := z
        simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢; omega
      · have := List.sizeOf_lt_of_mem hz; obtain ⟨z1, z2⟩ := z
        simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢; omega
    exact valEqCN_iff_valEqC (max_lt (sz x hx) (sz y hy))
  · have sa : sizeOf a < s := by
      rcases ha with rfl | ⟨z, hz, rfl⟩
      · exact hs.2.1
      · have := List.sizeOf_lt_of_mem hz; obtain ⟨z1, z2⟩ := z
        simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢; omega
    have sb : sizeOf b < s := by
      rcases hb with rfl | ⟨z, hz, rfl⟩
      · exact hs.2.2.2
      · have := List.sizeOf_lt_of_mem hz; obtain ⟨z1, z2⟩ := z
        simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢; omega
    exact valEqCN_iff_valEqC (max_lt sa sb)

/-! ## `O.value_eq` agrees with `valEqC` at ALL first-order types -/

section MainAll
variable {O : Oracle} {P : Program} {n : Int}

private theorem forall2_of_valTys_all {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (valEqC P a b))) :
    ∀ {Ts : List Ty} {xs ys : List Value},
      foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
      valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
      (∀ x ∈ xs, sizeOf x < s) → (∀ y ∈ ys, sizeOf y < s) →
      List.Forall₂ (fun x y => O.value_eq P n x y = .Ok (decide (valEqC P x y))) xs ys
  | [], [], [], _, _, _, _, _ => .nil
  | T :: Ts, x :: xs, y :: ys, hT, hx, hy, hsx, hsy => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hx hy
    exact .cons (IH T x y (max_lt (hsx x List.mem_cons_self) (hsy y List.mem_cons_self))
        hT.1 hx.1 hy.1)
      (forall2_of_valTys_all IH hT.2 hx.2 hy.2
        (fun z hz => hsx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hsy z (List.mem_cons_of_mem _ hz)))
  | [], _ :: _, _, _, hx, _, _, _ | [], _, _ :: _, _, _, hy, _, _ => by simp [valTys] at *
  | _ :: _, [], _, _, hx, _, _, _ | _ :: _, _, [], _, _, hy, _, _ => by simp [valTys] at *

private theorem ve_step_all (hO : O.SoundRest) {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (valEqC P a b))) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (valEqC P a b))
  | .RefinementType _ U _, a, b, hs, hT, ha, hb => by
    simp only [foTy] at hT
    rw [valTy_refine] at ha hb
    exact ve_step_all hO IH U a b hs hT ha hb
  | .IntegerType, a, b, _, _, ha, hb | .BooleanType, a, b, _, _, ha, hb
  | .UnitType, a, b, _, _, ha, hb | .CharType, a, b, _, _, ha, hb
  | .RealType, a, b, _, _, ha, hb | .StringType, a, b, _, _, ha, hb
  | .BVType _ _, a, b, _, _, ha, hb | .FPType _ _, a, b, _, _, ha, hb
  | .RoundingModeType, a, b, _, _, ha, hb | .TypeParameter _, a, b, _, _, ha, hb => by
    cases a <;> simp [valTy, baseV] at ha
    cases b <;> simp [valTy, baseV] at hb
    rw [hO.value_eq]; simp [valEqC, valEqCN]
  | .TupleType Ts, a, b, hs, hT, ha, hb => by
    cases a <;> simp [valTy, baseV] at ha
    rename_i xs
    cases b <;> simp [valTy, baseV] at hb
    rename_i ys
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    rw [hO.value_eq]; dsimp only
    rw [values_eq_by hO (forall2_of_valTys_all IH hT ha hb
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
      (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega))]
    congr 1; rw [decide_eq_decide]
    change List.Forall₂ (valEqC P) xs ys ↔ List.Forall₂ (valEqCN P (max _ _)) xs ys
    exact forall2_congr_mem fun x hx y hy =>
      (valEqCN_iff_valEqC (by
        have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
        simp only [Value.TupleV.sizeOf_spec, max_lt_iff]; omega)).symm
  | .ADTType sn tps, a, b, hs, hT, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i c t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i d t' ys
    split at ha
    · rename_i Fs hF
      split at hb
      · rename_i Fs' hF'
        simp only [Value.ADTV.sizeOf_spec, max_lt_iff] at hs
        rw [hO.value_eq]; dsimp only
        rw [sort_equality_none_of_fo hF hT]; dsimp only
        by_cases hcd : c = d
        · subst hcd
          rw [dite_eq_left rfl]
          rw [hF] at hF'; cases hF'
          simp only [Bool.and_eq_true] at ha hb
          rw [values_eq_by hO (forall2_of_valTys_all IH (ctorTys_foTys hF hT) ha.2 hb.2
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
            (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega))]
          congr 1; rw [decide_eq_decide]
          change List.Forall₂ (valEqC P) xs ys ↔ c = c ∧ List.Forall₂ (valEqCN P (max _ _)) xs ys
          simp only [true_and]
          exact forall2_congr_mem fun x hx y hy =>
            (valEqCN_iff_valEqC (by
              have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
              simp only [Value.ADTV.sizeOf_spec, max_lt_iff]; omega)).symm
        · rw [dite_eq_right hcd]
          congr 1; rw [eq_comm, decide_eq_false_iff_not]
          exact fun h => hcd h.1
      · simp at hb
    · simp at ha
  | .SetType U, a, b, hs, hT, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i t' ys
    replace ha := ha.1; replace hb := hb.1
    simp only [foTy] at hT
    simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hs
    rw [valAll_iff] at ha hb
    rw [value_eq_set_by hO (R := valEqC P) fun x hx y hy => by
      have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
      exact ⟨IH U y x (by omega) hT (hb y hy) (ha x hx),
             IH U x y (by omega) hT (ha x hx) (hb y hy)⟩]
    congr 1; rw [decide_eq_decide]
    change _ ↔ (∀ x ∈ xs, ∃ y ∈ ys, valEqCN P (max _ _) y x) ∧
      (∀ y ∈ ys, ∃ x ∈ xs, valEqCN P (max _ _) x y)
    have hiff : ∀ x ∈ xs, ∀ y ∈ ys,
        (valEqC P y x ↔ valEqCN P (max (sizeOf (Value.SetV t xs)) (sizeOf (Value.SetV t' ys))) y x) ∧
        (valEqC P x y ↔ valEqCN P (max (sizeOf (Value.SetV t xs)) (sizeOf (Value.SetV t' ys))) x y) :=
      fun x hx y hy => by
        have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
        have sxy : max (sizeOf x) (sizeOf y) <
            max (sizeOf (Value.SetV t xs)) (sizeOf (Value.SetV t' ys)) := by
          simp only [Value.SetV.sizeOf_spec, max_lt_iff]; omega
        have syx : max (sizeOf y) (sizeOf x) <
            max (sizeOf (Value.SetV t xs)) (sizeOf (Value.SetV t' ys)) := by
          rwa [max_comm]
        exact ⟨(valEqCN_iff_valEqC syx).symm, (valEqCN_iff_valEqC sxy).symm⟩
    exact and_congr
      (forall_congr' fun x => imp_congr_right fun hx =>
        exists_congr fun y => and_congr_right fun hy => (hiff x hx y hy).1)
      (forall_congr' fun y => imp_congr_right fun hy =>
        exists_congr fun x => and_congr_right fun hx => (hiff x hx y hy).2)
  | .MapType K V, a, b, hs, hT, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i k t xs d
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i k' t' ys e
    replace ha := ha.1.1; replace hb := hb.1.1
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hs
    rw [valMap_iff] at ha hb
    have hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys,
        O.value_eq P n (entryKey x) (entryKey y) = .Ok (decide (valEqC P (entryKey x) (entryKey y))) :=
      fun x hx y hy => by
        have sz : ∀ z ∈ xs ++ ys, sizeOf (entryKey z) < s ∧
            valTy (pCs P) (pSs P) K (entryKey z) = true := fun z hz => by
          rcases List.mem_append.mp hz with hz | hz
          · have := List.sizeOf_lt_of_mem hz; obtain ⟨z1, z2⟩ := z
            simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
            exact ⟨by omega, (ha.1 _ hz).1⟩
          · have := List.sizeOf_lt_of_mem hz; obtain ⟨z1, z2⟩ := z
            simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
            exact ⟨by omega, (hb.1 _ hz).1⟩
        exact IH K _ _ (max_lt (sz x hx).1 (sz y hy).1) hT.1 (sz x hx).2 (sz y hy).2
    have hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) →
        (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
        O.value_eq P n a b = .Ok (decide (valEqC P a b)) := fun a b ha' hb' => by
      have sa : sizeOf a < s ∧ valTy (pCs P) (pSs P) V a = true := by
        rcases ha' with rfl | ⟨z, hz, rfl⟩
        · exact ⟨by omega, ha.2⟩
        · have := List.sizeOf_lt_of_mem hz; obtain ⟨z1, z2⟩ := z
          simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (ha.1 _ hz).2⟩
      have sb : sizeOf b < s ∧ valTy (pCs P) (pSs P) V b = true := by
        rcases hb' with rfl | ⟨z, hz, rfl⟩
        · exact ⟨by omega, hb.2⟩
        · have := List.sizeOf_lt_of_mem hz; obtain ⟨z1, z2⟩ := z
          simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (hb.1 _ hz).2⟩
      exact IH V a b (max_lt sa.1 sb.1) hT.2 sa.2 sb.2
    rw [value_eq_map_by hO hks hvs, decide_eq_decide.mpr (valEqC_map_iff P k t k' t' xs ys d e).symm]
  | .BagType _, _, _, _, hT, _, _ | .FunctionType _ _, _, _, _, hT, _, _
  | .PropType, _, _, _, hT, _, _ | .PiType _ _, _, _, _, hT, _, _
  | .SigmaType _ _, _, _, _, hT, _, _ => by simp [foTy] at hT

/-- **All-types first-order equality theorem**: at **every** first-order type `T` (finite or
infinite map keys, nested finite-key maps, ADTs, tuples, sets, scalars, `Bool`, `Char`, `Unit`,
`BV`, `FP`, `RoundingMode`, and type parameters), `O.value_eq` agrees with `valEqC P`. -/
theorem value_eq_valEqC (hO : O.SoundRest) {T : Ty} {a b : Value}
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true) :
    O.value_eq P n a b = .Ok (decide (valEqC P a b)) := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (valEqC P a b)) from
    h _ T a b (Nat.lt_succ_self _) hT ha hb
  intro s
  induction s with
  | zero => intro _ _ _ h; omega
  | succ s ih => exact ve_step_all hO ih

/-- On `FoKeysInf` types (all `countless` types and infinite ADTs such as `List` and
`Option Int`), `valEqC P` agrees identically with `canonD` equality. -/
theorem valEqC_iff_canonD_keysInf (hO : O.SoundRest) {T : Ty} {a b : Value}
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true) (hK : FoKeysInf P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true) :
    valEqC P a b ↔ canonD a = canonD b := by
  have h1 := value_eq_valEqC (O := O) (n := n) hO hT ha hb
  have h2 := value_eq_canonD_keysInf (O := O) (n := n) hO hT hK ha hb
  rw [h1] at h2
  exact decide_eq_decide.mp (Result.Ok.inj h2)

/-- For any first-order map type with `FoKeysInf` keys and values, `mapEqBy (valEqC P)` coincides
with `mapEqC`. -/
theorem mapEqBy_valEqC_iff_mapEqC_keysInf (hO : O.SoundRest) {K V k t k' t' : Ty}
    {xs ys : List MapEntry} {d e : Value}
    (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKk : FoKeysInf P K)
    (hV : foTy (pSs P) (foSorts (pCs P) (pSs P)) V = true) (hVk : FoKeysInf P V)
    (ha : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t xs d) = true)
    (hb : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k' t' ys e) = true) :
    mapEqBy (valEqC P) P k xs d ys e ↔ mapEqC P k xs d ys e := by
  simp only [valTy, Bool.and_eq_true] at ha hb
  replace ha := ha.1.1; replace hb := hb.1.1
  rw [valMap_iff] at ha hb
  rw [← mapEqBy_canonD_iff_mapEqC]
  refine mapEqBy_congr (fun x hx y hy => ?_) (fun a b ha' hb' => ?_)
  · have tk : ∀ z ∈ xs ++ ys, valTy (pCs P) (pSs P) K (entryKey z) = true := fun z hz =>
      (List.mem_append.mp hz).elim (fun hz => (ha.1 z hz).1) (fun hz => (hb.1 z hz).1)
    exact valEqC_iff_canonD_keysInf hO hK hKk (tk x hx) (tk y hy)
  · have ta : valTy (pCs P) (pSs P) V a = true :=
      ha'.elim (fun h => h ▸ ha.2) fun ⟨z, hz, h⟩ => h ▸ (ha.1 z hz).2
    have tb : valTy (pCs P) (pSs P) V b = true :=
      hb'.elim (fun h => h ▸ hb.2) fun ⟨z, hz, h⟩ => h ▸ (hb.1 z hz).2
    exact valEqC_iff_canonD_keysInf hO hV hVk ta tb

/-- For **every** first-order type `T` (finite or infinite map keys, nested maps included), the
elements of a set accepted by `distinct_values` are pairwise unequal under `valEqC P`. -/
theorem distinct_fo_valEqC (hO : O.SoundRest) {T : Ty} (hF : FoTy P T) :
    ∀ {xs : List Value}, (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) →
      distinct_values O P n xs = .Ok true → xs.Pairwise fun a b => ¬ valEqC P a b
  | [], _, _ => .nil
  | x :: xs, h, hd => by
    have hx := h x List.mem_cons_self
    have hs := set_contains_by hO (n := n) (R := valEqC P) fun y hy =>
      value_eq_valEqC hO hF (h y (List.mem_cons_of_mem _ hy)) hx
    simp only [distinct_values, without_functions_eq fun y hy =>
      fo_no_closure hF (h y (List.mem_cons_of_mem _ hy)),
      fo_no_closure hF hx, hs, Bool.false_eq_true, dite_false] at hd
    by_cases hm : ∃ y ∈ xs, valEqC P y x
    · simp [hm] at hd
    · simp only [hm, decide_false] at hd
      exact .cons (fun y hy he => hm ⟨y, hy, he⟩)
        (distinct_fo_valEqC hO hF (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by simpa using hd))

end MainAll

end Inox.Joined
