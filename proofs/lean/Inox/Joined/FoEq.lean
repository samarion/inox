import Inox.Joined.LamTR

/-!
# The equality of first-order values

At a first-order type (`foTy`), the semantics compares values without getting stuck, by their
normal forms (`value_eq_canonD`): sets by their elements and maps by the values that a lookup
finds, whatever order they list them in and however often. Related values have the same normal
form (`tr_fo`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Classical

/-! ## Sorting by codes -/

theorem code_antisymm {a b : Value}
    (h1 : Inox.Countable.valueCode a ≤ Inox.Countable.valueCode b)
    (h2 : Inox.Countable.valueCode b ≤ Inox.Countable.valueCode a) : a = b :=
  Inox.Countable.valueCode_inj (le_antisymm h1 h2)

theorem sortV_perm (xs : List Value) : (sortV xs).Perm xs := List.mergeSort_perm _ _

theorem sortV_pairwise (xs : List Value) :
    (sortV xs).Pairwise fun a b => Inox.Countable.valueCode a ≤ Inox.Countable.valueCode b := by
  have := List.pairwise_mergeSort
    (le := fun a b => decide (Inox.Countable.valueCode a ≤ Inox.Countable.valueCode b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) xs
  simpa [sortV] using this

/-- Lists with the same elements, as many times each, sort alike. -/
theorem sortV_eq_of_perm {xs ys : List Value} (h : xs.Perm ys) : sortV xs = sortV ys :=
  List.Perm.eq_of_pairwise (fun _a _b _ _ h1 h2 => code_antisymm h1 h2)
    (sortV_pairwise xs) (sortV_pairwise ys) (((sortV_perm xs).trans h).trans (sortV_perm ys).symm)

theorem mem_sortV {xs : List Value} {x : Value} : x ∈ sortV xs ↔ x ∈ xs := (sortV_perm xs).mem_iff

/-- Lists without repeats with the same elements sort alike. -/
theorem sortV_eq_of_mem_iff {xs ys : List Value} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : sortV xs = sortV ys :=
  sortV_eq_of_perm ((List.perm_ext_iff_of_nodup hx hy).mpr h)

theorem sortE_perm (es : List MapEntry) : (sortE es).Perm es := List.mergeSort_perm _ _

theorem sortE_pairwise (es : List MapEntry) :
    (sortE es).Pairwise fun a b =>
      Inox.Countable.valueCode (entryKey a) ≤ Inox.Countable.valueCode (entryKey b) := by
  have := List.pairwise_mergeSort
    (le := fun a b =>
      decide (Inox.Countable.valueCode (entryKey a) ≤ Inox.Countable.valueCode (entryKey b)))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) es
  simpa [sortE] using this

/-- Entries with different keys, the same in both lists, sort alike. -/
theorem sortE_eq_of_perm {es fs : List MapEntry} (hk : (es.map entryKey).Nodup) (h : es.Perm fs) :
    sortE es = sortE fs := by
  refine List.Perm.eq_of_pairwise (fun a b ha hb h1 h2 => ?_) (sortE_pairwise es)
    (sortE_pairwise fs) (((sortE_perm es).trans h).trans (sortE_perm fs).symm)
  have hka := code_antisymm h1 h2
  have ha' := (sortE_perm es).mem_iff.mp ha
  have hb' := h.mem_iff.mpr ((sortE_perm fs).mem_iff.mp hb)
  exact List.inj_on_of_nodup_map hk ha' hb' hka

/-- A constructor with a custom equality belongs to a sort with a custom equality. -/
theorem sortEq_of_ctorTys {P : Program} {s : Id} {tps : List Ty} {c f : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (hf : sort_equality P c = some f) :
    sortEq (pSs P) s = true := by
  cases P with
  | Program fs cs ss is eqs x =>
    simp only [pCs, pSs] at hF ⊢
    simp only [sort_equality] at hf
    match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
    | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
      simp only [ctorTys, hk, hsr] at hF
      split at hF
      · rename_i hss
        simp only [Bool.and_eq_true, beq_iff_eq] at hss
        replace hss := hss.1
        simp only [hk, hss, hsr] at hf
        simp [sortEq, hsr, hf]
      · cases hF
    | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
    | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

/-- A data value of a first-order type has no custom equality. -/
theorem sort_equality_none_of_fo {P : Program} {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps) = true) :
    sort_equality P c = none := by
  cases hf : sort_equality P c with
  | none => rfl
  | some f =>
    have := sortEq_of_ctorTys hF hf
    simp [foTy, this] at hT

/-! ## The collection operations at comparisons by normal forms -/

section Ops
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

/-- Where the equality compares an element and a value by their normal forms, so does
membership. -/
theorem set_contains_c {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, O.value_eq P n x v = .Ok (decide (canonD x = canonD v))) →
    O.set_contains P n xs v = .Ok (decide (∃ x ∈ xs, canonD x = canonD v))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: xs, h => by
    rw [hO.set_contains]; dsimp only
    rw [h x List.mem_cons_self]
    by_cases hx : canonD x = canonD v
    · simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      rw [set_contains_c fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp [hx]

theorem subset_c {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (canonD y = canonD x))) →
    O.subset P n xs ys = .Ok (decide (∀ x ∈ xs, ∃ y ∈ ys, canonD y = canonD x))
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    rw [hO.subset]; dsimp only
    rw [set_contains_c hO (h x List.mem_cons_self)]
    by_cases hx : ∃ y ∈ ys, canonD y = canonD x
    · simp only [hx, decide_true, dite_true]
      rw [subset_c fun z hz => h z (List.mem_cons_of_mem _ hz)]
      simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      simp [hx]

end Ops

/-! ## Maps as the values that a lookup finds -/

/-- The value that a lookup finds in the entries `es` at the key `κ`, or the default `δ`. -/
noncomputable def lookupC : List MapEntry → Value → Value → Value
  | [], _, δ => δ
  | .MapEntry k v :: es, κ, δ => if k = κ then v else lookupC es κ δ

theorem lookupC_not_mem {κ δ : Value} : ∀ {es : List MapEntry}, κ ∉ es.map entryKey →
    lookupC es κ δ = δ
  | [], _ => rfl
  | .MapEntry k v :: es, h => by
    simp only [List.map_cons, entryKey, List.mem_cons, not_or] at h
    simp only [lookupC, ite_eq_right (Ne.symm h.1)]
    exact lookupC_not_mem h.2

theorem firstKeys_nodup : ∀ es : List MapEntry, ((firstKeys es).map entryKey).Nodup
  | [] => List.nodup_nil
  | e :: es => by
    simp only [firstKeys, List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter,
      decide_eq_true_eq, not_exists, not_and]
    refine ⟨fun f hf => hf.2, ?_⟩
    exact (firstKeys_nodup es).sublist ((List.filter_sublist).map _)

theorem mem_firstKeys {δ : Value} : ∀ {es : List MapEntry} {κ w : Value},
    MapEntry.MapEntry κ w ∈ firstKeys es ↔ κ ∈ es.map entryKey ∧ lookupC es κ δ = w
  | [], _, _ => by simp [firstKeys]
  | .MapEntry k v :: es, κ, w => by
    simp only [firstKeys, List.mem_cons, List.mem_filter, entryKey,       List.map_cons, lookupC, MapEntry.MapEntry.injEq]
    by_cases hk : k = κ
    · subst hk; simp [eq_comm]
    · rw [mem_firstKeys (δ := δ)]; simp [hk, Ne.symm hk]

/-- Entries of normal forms that a lookup finds and that differ from the default. -/
noncomputable def mapNF (es : List MapEntry) (δ : Value) : List MapEntry :=
  (firstKeys es).filter fun e => entryVal e ≠ δ

theorem mem_mapNF {es : List MapEntry} {δ κ w : Value} :
    MapEntry.MapEntry κ w ∈ mapNF es δ ↔ lookupC es κ δ = w ∧ w ≠ δ := by
  simp only [mapNF, List.mem_filter, entryVal, mem_firstKeys (δ := δ)]
  constructor
  · rintro ⟨⟨-, h⟩, hw⟩; exact ⟨h, of_decide_eq_true hw⟩
  · rintro ⟨h, hw⟩
    refine ⟨⟨?_, h⟩, decide_eq_true hw⟩
    by_contra hk
    exact hw (h ▸ lookupC_not_mem hk)

theorem mapNF_nodup (es : List MapEntry) (δ : Value) : ((mapNF es δ).map entryKey).Nodup :=
  (firstKeys_nodup es).sublist ((List.filter_sublist).map _)

theorem nodup_of_map_nodup {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) :
    l.Nodup := List.Nodup.of_map f h

theorem mapEntry_eta (e : MapEntry) : e = .MapEntry (entryKey e) (entryVal e) := by
  cases e; rfl

/-- Two maps of normal forms with the same default have the same normal form where they look up
the same values. -/
theorem sortE_mapNF_eq {xs ys : List MapEntry} {δ : Value} :
    sortE (mapNF xs δ) = sortE (mapNF ys δ) ↔ ∀ κ, lookupC xs κ δ = lookupC ys κ δ := by
  constructor
  · intro h κ
    by_contra hne
    by_cases hx : lookupC xs κ δ = δ
    · have hm : MapEntry.MapEntry κ (lookupC ys κ δ) ∈ mapNF ys δ :=
        mem_mapNF.mpr ⟨rfl, fun h' => hne (hx.trans h'.symm)⟩
      rw [← (sortE_perm _).mem_iff, ← h, (sortE_perm _).mem_iff, mem_mapNF] at hm
      exact hne hm.1
    · have hm : MapEntry.MapEntry κ (lookupC xs κ δ) ∈ mapNF xs δ := mem_mapNF.mpr ⟨rfl, hx⟩
      rw [← (sortE_perm _).mem_iff, h, (sortE_perm _).mem_iff, mem_mapNF] at hm
      exact hne hm.1.symm
  · intro h
    refine sortE_eq_of_perm (mapNF_nodup xs δ) ?_
    refine (List.perm_ext_iff_of_nodup (nodup_of_map_nodup (mapNF_nodup xs δ))
      (nodup_of_map_nodup (mapNF_nodup ys δ))).mpr fun e => ?_
    rw [mapEntry_eta e, mem_mapNF, mem_mapNF, h]

section MapOps
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

/-- Where the equality compares the keys of the entries and the key looked up by their normal
forms, a lookup finds the value that `lookupC` finds in the normal forms. -/
theorem map_get_c {k d : Value} : ∀ {es : List MapEntry},
    (∀ x ∈ es, O.value_eq P n (entryKey x) k = .Ok (decide (canonD (entryKey x) = canonD k))) →
    ∃ r, O.map_get P n es k d = .Ok r ∧ canonD r = lookupC (canonDE es) (canonD k) (canonD d) ∧
      (r = d ∨ ∃ x ∈ es, r = entryVal x)
  | [], _ => ⟨d, by rw [hO.map_get], by simp [canonDE, lookupC], .inl rfl⟩
  | .MapEntry x v :: es, h => by
    have hx := h _ List.mem_cons_self
    simp only [entryKey] at hx
    by_cases hk : canonD x = canonD k
    · refine ⟨v, ?_, ?_, .inr ⟨_, List.mem_cons_self, rfl⟩⟩
      · rw [hO.map_get]; dsimp only; rw [hx]; simp [hk]
      · simp [canonDE, lookupC, hk]
    · obtain ⟨r, hr, hc, hm⟩ := map_get_c (k := k) (d := d) (es := es)
        (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine ⟨r, ?_, ?_, ?_⟩
      · rw [hO.map_get]; dsimp only; rw [hx]; simp [hk, hr]
      · simp [canonDE, lookupC, hk, hc]
      · rcases hm with hm | ⟨y, hy, rfl⟩
        · exact .inl hm
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

theorem same_entries_c {xs ys : List MapEntry} {d e : Value}
    (hv : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) : ∀ {ks : List MapEntry},
    (∀ k ∈ ks, (∀ x ∈ xs, O.value_eq P n (entryKey x) (entryKey k) =
        .Ok (decide (canonD (entryKey x) = canonD (entryKey k)))) ∧
      (∀ y ∈ ys, O.value_eq P n (entryKey y) (entryKey k) =
        .Ok (decide (canonD (entryKey y) = canonD (entryKey k))))) →
    O.same_entries P n ks xs d ys e = .Ok (decide (∀ k ∈ ks,
      lookupC (canonDE xs) (canonD (entryKey k)) (canonD d) =
        lookupC (canonDE ys) (canonD (entryKey k)) (canonD e)))
  | [], _ => by rw [hO.same_entries]; simp
  | .MapEntry k w :: ks, h => by
    obtain ⟨hx, hy⟩ := h _ List.mem_cons_self
    obtain ⟨a, ha, hca, hma⟩ := map_get_c hO (d := d) hx
    obtain ⟨b, hb, hcb, hmb⟩ := map_get_c hO (d := e) hy
    have hab := hv a b hma hmb
    rw [hO.same_entries]; dsimp only
    simp only [entryKey] at ha hb hca hcb
    rw [ha, hb]; dsimp only; rw [hab]; dsimp only
    rw [same_entries_c hv fun z hz => h z (List.mem_cons_of_mem _ hz)]; dsimp only
    rw [hca, hcb]
    congr 1
    simp only [List.forall_mem_cons, entryKey]
    exact (Bool.decide_and _ _).symm

end MapOps

/-! ## Normal forms of sets and maps -/

theorem canonDs_eq_map : ∀ xs : List Value, canonDs xs = xs.map canonD
  | [] => rfl
  | x :: xs => by simp [canonDs, canonDs_eq_map xs]

theorem canonDE_keys : ∀ es : List MapEntry,
    (canonDE es).map entryKey = (es.map entryKey).map canonD
  | [] => rfl
  | .MapEntry k v :: es => by simp [canonDE, entryKey, canonDE_keys es]

theorem sortV_dedup_eq_iff {L1 L2 : List Value} :
    sortV L1.dedup = sortV L2.dedup ↔ ∀ v, v ∈ L1 ↔ v ∈ L2 := by
  constructor
  · intro h v
    have h1 : v ∈ sortV L1.dedup ↔ v ∈ sortV L2.dedup := by rw [h]
    simpa [mem_sortV, List.mem_dedup] using h1
  · intro h
    exact sortV_eq_of_mem_iff (List.nodup_dedup _) (List.nodup_dedup _)
      (by simpa [List.mem_dedup] using h)

theorem canonD_set_eq {t t' : Ty} {xs ys : List Value} :
    canonD (.SetV t xs) = canonD (.SetV t' ys) ↔
      (∀ x ∈ xs, ∃ y ∈ ys, canonD y = canonD x) ∧ (∀ y ∈ ys, ∃ x ∈ xs, canonD x = canonD y) := by
  simp only [canonD, Value.SetV.injEq, true_and, sortV_dedup_eq_iff, canonDs_eq_map, List.mem_map]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, he⟩ := (h (canonD x)).mp ⟨x, hx, rfl⟩; exact ⟨y, hy, he⟩
    · obtain ⟨x, hx, he⟩ := (h (canonD y)).mpr ⟨y, hy, rfl⟩; exact ⟨x, hx, he⟩
  · rintro ⟨h1, h2⟩ v
    constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨y, hy, he⟩ := h1 x hx; exact ⟨y, hy, he⟩
    · rintro ⟨y, hy, rfl⟩; obtain ⟨x, hx, he⟩ := h2 y hy; exact ⟨x, hx, he⟩

theorem canonD_map_eq {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value} :
    canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e) ↔ canonD d = canonD e ∧
      (∀ x ∈ xs, lookupC (canonDE xs) (canonD (entryKey x)) (canonD d) =
        lookupC (canonDE ys) (canonD (entryKey x)) (canonD e)) ∧
      (∀ y ∈ ys, lookupC (canonDE ys) (canonD (entryKey y)) (canonD e) =
        lookupC (canonDE xs) (canonD (entryKey y)) (canonD d)) := by
  have hn : ∀ es δ, ((firstKeys (canonDE es)).filter fun e => entryVal e ≠ δ) =
      mapNF (canonDE es) δ := fun _ _ => rfl
  simp only [canonD, Value.MapV.injEq, true_and, hn]
  constructor
  · rintro ⟨hs, hd⟩
    rw [← hd] at hs ⊢
    have h := sortE_mapNF_eq.mp hs
    exact ⟨rfl, fun x _ => h _, fun y _ => (h _).symm⟩
  · rintro ⟨hd, h1, h2⟩
    refine ⟨?_, hd⟩
    rw [← hd] at h1 h2 ⊢
    refine sortE_mapNF_eq.mpr fun κ => ?_
    by_cases hx : κ ∈ (canonDE xs).map entryKey
    · rw [canonDE_keys] at hx
      obtain ⟨_, hk, rfl⟩ := List.mem_map.mp hx
      obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hk
      exact h1 x hx'
    · by_cases hy : κ ∈ (canonDE ys).map entryKey
      · rw [canonDE_keys] at hy
        obtain ⟨_, hk, rfl⟩ := List.mem_map.mp hy
        obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hk
        exact (h2 y hy').symm
      · rw [lookupC_not_mem hx, lookupC_not_mem hy]

theorem valAll_iff {cs : List Constructor} {ss : List ADTSort} {T : Ty} :
    ∀ {xs : List Value}, valAll cs ss T xs = true ↔ ∀ x ∈ xs, valTy cs ss T x = true
  | [] => by simp [valAll]
  | x :: xs => by simp [valAll, valAll_iff (xs := xs)]

theorem valMap_iff {cs : List Constructor} {ss : List ADTSort} {K V : Ty} :
    ∀ {es : List MapEntry}, valMap cs ss K V es = true ↔
      ∀ e ∈ es, valTy cs ss K (entryKey e) = true ∧ valTy cs ss V (entryVal e) = true
  | [] => by simp [valMap]
  | .MapEntry k v :: es => by simp [valMap, valMap_iff (es := es), entryKey, entryVal]

theorem values_eq_c {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} : ∀ {xs ys : List Value},
    List.Forall₂ (fun x y => O.value_eq P n x y = .Ok (decide (canonD x = canonD y))) xs ys →
    O.values_eq P n xs ys = .Ok (decide (canonDs xs = canonDs ys))
  | [], [], .nil => by rw [hO.values_eq]; simp [canonDs]
  | x :: xs, y :: ys, .cons h t => by
    rw [hO.values_eq]; dsimp only; rw [h]
    by_cases hc : canonD x = canonD y
    · simp only [hc, decide_true, dite_true]; rw [values_eq_c hO t]; simp [canonDs, hc]
    · simp [hc, canonDs]

/-! ## The equality at first-order types -/

section Main
variable {O : Oracle} {P : Program} {n : Int}

theorem valTy_refine {cs : List Constructor} {ss : List ADTSort} {x : Id} {T : Ty} {p : Expr}
    (v : Value) : valTy cs ss (.RefinementType x T p) v = valTy cs ss T v := by
  cases v <;> simp [valTy]

/-- Values related by `IH` at the types of `Ts`, position by position. -/
theorem forall2_of_valTys {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    ∀ {Ts : List Ty} {xs ys : List Value}, foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
      valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
      (∀ x ∈ xs, sizeOf x < s) → (∀ y ∈ ys, sizeOf y < s) →
      List.Forall₂ (fun x y => O.value_eq P n x y = .Ok (decide (canonD x = canonD y))) xs ys
  | [], [], [], _, _, _, _, _ => .nil
  | T :: Ts, x :: xs, y :: ys, hT, hx, hy, hsx, hsy => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hx hy
    exact .cons (IH T x y (max_lt (hsx x List.mem_cons_self) (hsy y List.mem_cons_self))
      hT.1 hx.1 hy.1) (forall2_of_valTys IH hT.2 hx.2 hy.2
        (fun z hz => hsx z (List.mem_cons_of_mem _ hz)) (fun z hz => hsy z (List.mem_cons_of_mem _ hz)))
  | [], _ :: _, _, _, hx, _, _, _ | [], _, _ :: _, _, _, hy, _, _ => by simp [valTys] at *
  | _ :: _, [], _, _, hx, _, _, _ | _ :: _, _, [], _, _, hy, _, _ => by simp [valTys] at *

theorem ve_step (hO : O.SoundRest) {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))
  | .RefinementType _ U _, a, b, hs, hT, ha, hb => by
    simp only [foTy] at hT
    rw [valTy_refine] at ha hb
    exact ve_step hO IH U a b hs hT ha hb
  | .IntegerType, a, b, _, _, ha, hb | .BooleanType, a, b, _, _, ha, hb
  | .UnitType, a, b, _, _, ha, hb | .CharType, a, b, _, _, ha, hb
  | .RealType, a, b, _, _, ha, hb | .StringType, a, b, _, _, ha, hb
  | .BVType _ _, a, b, _, _, ha, hb | .FPType _ _, a, b, _, _, ha, hb
  | .RoundingModeType, a, b, _, _, ha, hb | .TypeParameter _, a, b, _, _, ha, hb => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb;
      rw [hO.value_eq]; simp [canonD]
  | .TupleType Ts, a, b, hs, hT, ha, hb => by
    cases a <;> simp [valTy, baseV] at ha
    rename_i xs
    cases b <;> simp [valTy, baseV] at hb
    rename_i ys
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    rw [hO.value_eq]; dsimp only
    rw [values_eq_c hO (forall2_of_valTys IH hT ha hb
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
      (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega))]
    simp [canonD]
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
          rw [values_eq_c hO (forall2_of_valTys IH (ctorTys_foTys hF hT) ha.2 hb.2
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
            (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega))]
          simp [canonD]
        · rw [dite_eq_right hcd]; simp [canonD, hcd]
      · simp at hb
    · simp at ha
  | .SetType U, a, b, hs, hT, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i t' ys
    replace ha := ha.1
    replace hb := hb.1
    simp only [foTy] at hT
    simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hs
    rw [valAll_iff] at ha hb
    have hc : ∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (canonD y = canonD x)) ∧
        O.value_eq P n x y = .Ok (decide (canonD x = canonD y)) := fun x hx y hy => by
      have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
      exact ⟨IH U y x (by omega) hT (hb y hy) (ha x hx), IH U x y (by omega) hT (ha x hx) (hb y hy)⟩
    rw [hO.value_eq]; dsimp only
    rw [subset_c hO fun x hx y hy => (hc x hx y hy).1]
    dsimp only
    by_cases h1 : ∀ x ∈ xs, ∃ y ∈ ys, canonD y = canonD x
    · rw [dite_eq_left (decide_eq_true h1)]
      rw [subset_c hO fun y hy x hx => (hc x hx y hy).2]
      congr 1; rw [decide_eq_decide, canonD_set_eq]
      exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h1)]
      congr 1; rw [eq_comm, decide_eq_false_iff_not, canonD_set_eq]; simp [h1]
  | .MapType K V, a, b, hs, hT, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i k t xs d
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i k' t' ys e
    replace ha := ha.1.1
    replace hb := hb.1.1
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hs
    rw [valMap_iff] at ha hb
    have hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
        .Ok (decide (canonD (entryKey x) = canonD (entryKey y))) := fun x hx y hy => by
      have sz : ∀ z ∈ xs ++ ys, sizeOf (entryKey z) < s ∧
          valTy (pCs P) (pSs P) K (entryKey z) = true := fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (ha.1 _ hz).1⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (hb.1 _ hz).1⟩
      exact IH K _ _ (max_lt (sz x hx).1 (sz y hy).1) hT.1 (sz x hx).2 (sz y hy).2
    have hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
        O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) := fun a b ha' hb' => by
      have sa : sizeOf a < s ∧ valTy (pCs P) (pSs P) V a = true := by
        rcases ha' with rfl | ⟨z, hz, rfl⟩
        · exact ⟨by omega, ha.2⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (ha.1 _ hz).2⟩
      have sb : sizeOf b < s ∧ valTy (pCs P) (pSs P) V b = true := by
        rcases hb' with rfl | ⟨z, hz, rfl⟩
        · exact ⟨by omega, hb.2⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (hb.1 _ hz).2⟩
      exact IH V a b (max_lt sa.1 sb.1) hT.2 sa.2 sb.2
    have hkk : ∀ ks : List MapEntry, (∀ z ∈ ks, z ∈ xs ++ ys) → ∀ z ∈ ks,
        (∀ x ∈ xs, O.value_eq P n (entryKey x) (entryKey z) =
          .Ok (decide (canonD (entryKey x) = canonD (entryKey z)))) ∧
        (∀ y ∈ ys, O.value_eq P n (entryKey y) (entryKey z) =
          .Ok (decide (canonD (entryKey y) = canonD (entryKey z)))) := by
      intro ks hks' z hz
      exact ⟨fun x hx => hks x (List.mem_append_left _ hx) z (hks' z hz),
        fun y hy => hks y (List.mem_append_right _ hy) z (hks' z hz)⟩
    rw [hO.value_eq]; dsimp only
    rw [hvs d e (.inl rfl) (.inl rfl)]
    dsimp only
    by_cases hd : canonD d = canonD e
    · rw [dite_eq_left (decide_eq_true hd)]
      rw [same_entries_c hO hvs (hkk xs fun z hz => List.mem_append_left _ hz)]
      dsimp only
      by_cases h1 : ∀ k ∈ xs, lookupC (canonDE xs) (canonD (entryKey k)) (canonD d) =
          lookupC (canonDE ys) (canonD (entryKey k)) (canonD e)
      · rw [dite_eq_left (decide_eq_true h1)]
        rw [same_entries_c hO hvs (hkk ys fun z hz => List.mem_append_right _ hz)]
        congr 1; rw [decide_eq_decide, canonD_map_eq]
        constructor
        · intro h; exact ⟨hd, h1, fun y hy => (h y hy).symm⟩
        · intro h y hy; exact (h.2.2 y hy).symm
      · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h1)]
        congr 1; rw [eq_comm, decide_eq_false_iff_not, canonD_map_eq]
        exact fun h => h1 h.2.1
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd)]
      congr 1; rw [eq_comm, decide_eq_false_iff_not, canonD_map_eq]
      exact fun h => hd h.1
  | .BagType _, _, _, _, hT, _, _ | .FunctionType _ _, _, _, _, hT, _, _
  | .PropType, _, _, _, hT, _, _ | .PiType _ _, _, _, _, hT, _, _
  | .SigmaType _ _, _, _, _, hT, _, _ => by simp [foTy] at hT

/-- At a first-order type, the semantics compares values by their normal forms. -/
theorem value_eq_canonD (hO : O.SoundRest) {T : Ty} {a b : Value}
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true) :
    O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) from
    h _ T a b (Nat.lt_succ_self _) hT ha hb
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih => exact ve_step hO ih

end Main

/-! ## Classes of the equality -/

theorem eqKey_eq_iff {a b : Value} : eqKey a = eqKey b ↔ canonD a = canonD b :=
  ⟨fun h => Inox.Countable.valueCode_inj h, fun h => by simp [eqKey, h]⟩

/-- The value that a lookup finds in the class `κ` of keys. -/
noncomputable def lookupK (κ : Int) (xs : List MapEntry) (d : Value) : Value :=
  ((clsE κ xs).head?.map entryVal).getD d

theorem clsE_cons (κ : Int) (x : MapEntry) (es : List MapEntry) :
    clsE κ (x :: es) = if eqKey (entryKey x) = κ then x :: clsE κ es else clsE κ es := by
  simp only [clsE, List.filter_cons, decide_eq_true_eq]

theorem lookupK_cons (κ : Int) (x : MapEntry) (es : List MapEntry) (d : Value) :
    lookupK κ (x :: es) d = if eqKey (entryKey x) = κ then entryVal x else lookupK κ es d := by
  unfold lookupK; rw [clsE_cons]; split <;> rfl

/-- A lookup in normal forms finds the first entry of the key's class. -/
theorem lookupC_canonDE (κ d : Value) : ∀ es : List MapEntry,
    lookupC (canonDE es) (canonD κ) (canonD d) = canonD (lookupK (eqKey κ) es d)
  | [] => rfl
  | .MapEntry k v :: es => by
    rw [lookupK_cons]
    simp only [canonDE, lookupC, entryKey, entryVal, eqKey_eq_iff, lookupC_canonDE κ d es]
    split <;> rfl

theorem has_closure_canonD : ∀ v : Value, has_closure (canonD v) = has_closure v := by
  suffices h : ∀ s v, sizeOf v < s → has_closure (canonD v) = has_closure v from
    fun v => h _ v (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro v h; omega
  | succ s ih =>
    have hl : ∀ xs : List Value, (∀ x ∈ xs, sizeOf x < s) →
        any_has_closure (canonDs xs) = any_has_closure xs := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x xs ihs =>
        intro h
        simp only [canonDs, any_has_closure]
        rw [ih x (h x List.mem_cons_self), ihs fun z hz => h z (List.mem_cons_of_mem _ hz)]
    intro v hs
    cases v <;> simp only [canonD, has_closure]
    · rename_i xs
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact hl xs fun x hx => by have := List.sizeOf_lt_of_mem hx; omega
    · rename_i c t xs
      simp only [Value.ADTV.sizeOf_spec] at hs
      exact hl xs fun x hx => by have := List.sizeOf_lt_of_mem hx; omega

theorem has_closure_of_canonD {a b : Value} (h : canonD a = canonD b) :
    has_closure a = has_closure b := by
  rw [← has_closure_canonD a, h, has_closure_canonD]

section NoClosure
variable {cs : List Constructor} {ss : List ADTSort}

theorem any_no_closure {s : Nat}
    (IH : ∀ T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true →
      has_closure v = false) :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ x ∈ xs, sizeOf x < s) →
      foTys ss (foSorts cs ss) Ts = true → valTys cs ss Ts xs = true → any_has_closure xs = false
  | [], [], _, _, _ => rfl
  | U :: Us, x :: xs, hsz, hT, hv => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hv
    simp only [any_has_closure, Bool.or_eq_false_iff]
    exact ⟨IH U x (hsz x List.mem_cons_self) hT.1 hv.1,
      any_no_closure IH (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hT.2 hv.2⟩
  | [], _ :: _, _, _, hv | _ :: _, [], _, _, hv => by simp [valTys] at hv

theorem no_closure_step {s : Nat}
    (IH : ∀ T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true →
      has_closure v = false) :
    ∀ T v, sizeOf v < s + 1 → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true →
      has_closure v = false
  | .RefinementType _ U _, v, hs, hT, hv => by
    simp only [foTy] at hT; rw [valTy_refine] at hv
    exact no_closure_step IH U v hs hT hv
  | .TupleType Ts, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    rename_i xs
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec] at hs
    simp only [has_closure]
    exact any_no_closure IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT hv
  | .ADTType sn tps, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    rename_i c t xs
    split at hv
    · rename_i Fs hF
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [has_closure]
      simp only [Bool.and_eq_true] at hv
      exact any_no_closure IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (ctorTys_foTys hF hT) hv.2
    · simp at hv
  | .IntegerType, v, _, _, hv | .BooleanType, v, _, _, hv | .UnitType, v, _, _, hv
  | .CharType, v, _, _, hv | .RealType, v, _, _, hv | .StringType, v, _, _, hv
  | .BVType _ _, v, _, _, hv | .FPType _ _, v, _, _, hv | .RoundingModeType, v, _, _, hv
  | .TypeParameter _, v, _, _, hv | .SetType _, v, _, _, hv | .MapType _ _, v, _, _, hv => by
    cases v <;> simp_all [valTy, baseV, has_closure]
  | .BagType _, _, _, hT, _ | .FunctionType _ _, _, _, hT, _ | .PropType, _, _, hT, _
  | .PiType _ _, _, _, hT, _ | .SigmaType _ _, _, _, hT, _ => by simp [foTy] at hT

/-- Values of first-order types hold no closures. -/
theorem fo_no_closure {T : Ty} {v : Value} (hT : foTy ss (foSorts cs ss) T = true)
    (hv : valTy cs ss T v = true) : has_closure v = false := by
  suffices h : ∀ s T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true →
      valTy cs ss T v = true → has_closure v = false from h _ T v (Nat.lt_succ_self _) hT hv
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih => exact no_closure_step ih

end NoClosure

/-! ## Sets by the classes of their elements -/

/-- The elements of the class `κ` of the equality. -/
noncomputable def cls (κ : Int) (xs : List Value) : List Value :=
  xs.filter fun x => decide (eqKey x = κ)

/-- Lists with elements of the same classes of the equality. -/
def ClassEq (xs ys : List Value) : Prop := ∀ κ, cls κ xs = [] ↔ cls κ ys = []

theorem mem_cls {κ : Int} {xs : List Value} {x : Value} : x ∈ cls κ xs ↔ x ∈ xs ∧ eqKey x = κ := by
  simp [cls]

theorem cls_cons (κ : Int) (v : Value) (xs : List Value) :
    cls κ (v :: xs) = if eqKey v = κ then v :: cls κ xs else cls κ xs := by
  simp only [cls, List.filter_cons, decide_eq_true_eq]

theorem classEq_refl (xs : List Value) : ClassEq xs xs := fun _ => Iff.rfl

theorem classEq_symm {xs ys : List Value} (h : ClassEq xs ys) : ClassEq ys xs := fun κ => (h κ).symm

theorem exists_iff_cls {xs : List Value} {v : Value} :
    (∃ x ∈ xs, canonD x = canonD v) ↔ cls (eqKey v) xs ≠ [] := by
  simp only [cls, ne_eq, List.filter_eq_nil_iff, decide_eq_true_eq, not_forall, not_not,
    eqKey_eq_iff]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩

theorem classEq_exists {xs ys : List Value} {v v' : Value} (h : ClassEq xs ys)
    (hv : canonD v = canonD v') :
    (∃ x ∈ xs, canonD x = canonD v) ↔ (∃ y ∈ ys, canonD y = canonD v') := by
  rw [exists_iff_cls, exists_iff_cls, eqKey_eq_iff.mpr hv]; exact not_congr (h _)

theorem classEq_mem {xs ys : List Value} (h : ClassEq xs ys) {x : Value} (hx : x ∈ xs) :
    ∃ y ∈ ys, canonD y = canonD x := (classEq_exists h rfl).mp ⟨x, hx, rfl⟩

/-- Sets are the same for the equality if they have elements of the same classes. -/
theorem canonD_set_iff {t t' : Ty} {xs ys : List Value} :
    canonD (.SetV t xs) = canonD (.SetV t' ys) ↔ ClassEq xs ys := by
  rw [canonD_set_eq]
  constructor
  · rintro ⟨h1, h2⟩ κ
    simp only [List.eq_nil_iff_forall_not_mem, mem_cls]
    constructor
    · rintro h y ⟨hy, rfl⟩
      obtain ⟨x, hx, he⟩ := h2 y hy
      exact h x ⟨hx, eqKey_eq_iff.mpr he⟩
    · rintro h x ⟨hx, rfl⟩
      obtain ⟨y, hy, he⟩ := h1 x hx
      exact h y ⟨hy, eqKey_eq_iff.mpr he⟩
  · exact fun h => ⟨fun x hx => classEq_mem h hx, fun y hy => classEq_mem (classEq_symm h) hy⟩

theorem classEq_cons {xs ys : List Value} {v v' : Value} (h : ClassEq xs ys)
    (hv : canonD v = canonD v') : ClassEq (v :: xs) (v' :: ys) := fun κ => by
  rw [cls_cons, cls_cons, eqKey_eq_iff.mpr hv]
  split
  · simp
  · exact h κ

section FoSets
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} {T : Ty}
  (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
include hO hT

theorem set_contains_fo {xs : List Value} {v : Value}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) (hv : valTy (pCs P) (pSs P) T v = true) :
    O.set_contains P n xs v = .Ok (decide (∃ x ∈ xs, canonD x = canonD v)) :=
  set_contains_c hO fun x hx' => value_eq_canonD hO hT (hx x hx') hv

theorem subset_fo {xs ys : List Value}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true)
    (hy : ∀ y ∈ ys, valTy (pCs P) (pSs P) T y = true) :
    O.subset P n xs ys = .Ok (decide (∀ x ∈ xs, ∃ y ∈ ys, canonD y = canonD x)) :=
  subset_c hO fun x hx' y hy' => value_eq_canonD hO hT (hy y hy') (hx x hx')

theorem set_insert_fo {xs : List Value} {v : Value}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) (hv : valTy (pCs P) (pSs P) T v = true) :
    set_insert O P n xs v = .Ok (if ∃ x ∈ xs, canonD x = canonD v then xs else v :: xs) := by
  unfold set_insert
  rw [dite_eq_right (by rw [fo_no_closure hT hv]; simp), set_contains_fo hO hT hx hv]
  dsimp only
  by_cases h : ∃ x ∈ xs, canonD x = canonD v
  · rw [dite_eq_left (decide_eq_true h), ite_eq_left h]
  · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h), ite_eq_right h]

theorem set_insert_all_fo : ∀ {vs xs : List Value},
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) → (∀ v ∈ vs, valTy (pCs P) (pSs P) T v = true) →
    ∃ r, set_insert_all O P n xs vs = .Ok r ∧ (∀ z ∈ r, valTy (pCs P) (pSs P) T z = true) ∧
      ∀ κ, cls κ r = if cls κ xs = [] then (cls κ vs).take 1 else cls κ xs
  | [], xs, hx, _ => ⟨xs, by unfold set_insert_all; rfl, hx, fun κ => by
      by_cases h : cls κ xs = [] <;> simp [cls]⟩
  | v :: vs, xs, hx, hv => by
    have hv0 := hv v List.mem_cons_self
    have hx1 : ∀ z ∈ (if ∃ x ∈ xs, canonD x = canonD v then xs else v :: xs),
        valTy (pCs P) (pSs P) T z = true := by
      split
      · exact hx
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact hv0
        · exact hx z hz
    obtain ⟨r, hr, hrv, hrc⟩ := set_insert_all_fo (vs := vs) hx1
      (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    refine ⟨r, ?_, hrv, fun κ => ?_⟩
    · unfold set_insert_all; rw [set_insert_fo hO hT hx hv0]; exact hr
    · rw [hrc κ, cls_cons]
      by_cases he : ∃ x ∈ xs, canonD x = canonD v
      · rw [ite_eq_left he]
        by_cases hk : eqKey v = κ
        · subst hk
          have hne := exists_iff_cls.mp he
          simp [hne]
        · simp [hk]
      · rw [ite_eq_right he, cls_cons]
        by_cases hk : eqKey v = κ
        · subst hk
          have hn : cls (eqKey v) xs = [] := by simpa using (not_congr exists_iff_cls).mp he
          simp [hn]
        · simp [hk]

/-- The insertion of elements of first-order types doesn't depend on the fuel. -/
theorem set_insert_all_fuel {m : Int} : ∀ {vs xs : List Value},
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) → (∀ v ∈ vs, valTy (pCs P) (pSs P) T v = true) →
    set_insert_all O P m xs vs = set_insert_all O P n xs vs
  | [], xs, _, _ => by rw [set_insert_all, set_insert_all]
  | v :: vs, xs, hx, hv => by
    have hv0 := hv v List.mem_cons_self
    rw [set_insert_all, set_insert_all, set_insert_fo hO hT hx hv0, set_insert_fo hO hT hx hv0]
    dsimp only
    refine set_insert_all_fuel ?_ (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    split
    · exact hx
    · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
      · exact hv0
      · exact hx z hz

omit hO hT in
theorem classEq_insert_all {xs ys vs ws r r' : List Value} (hxy : ClassEq xs ys) (hvw : ClassEq vs ws)
    (hr : ∀ κ, cls κ r = if cls κ xs = [] then (cls κ vs).take 1 else cls κ xs)
    (hr' : ∀ κ, cls κ r' = if cls κ ys = [] then (cls κ ws).take 1 else cls κ ys) :
    ClassEq r r' := fun κ => by
  rw [hr κ, hr' κ]
  by_cases h : cls κ xs = []
  · rw [ite_eq_left h, ite_eq_left ((hxy κ).mp h)]
    simpa using hvw κ
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hxy κ).mpr h'))]
    exact hxy κ

theorem set_filter_fo {ys : List Value} (keep : Bool)
    (hy : ∀ y ∈ ys, valTy (pCs P) (pSs P) T y = true) : ∀ {xs : List Value},
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) →
    set_filter O P n xs ys keep =
      .Ok (xs.filter fun x => decide (∃ y ∈ ys, canonD y = canonD x) == keep)
  | [], _ => by unfold set_filter; rfl
  | x :: xs, hx => by
    unfold set_filter
    rw [set_contains_fo hO hT hy (hx x List.mem_cons_self)]
    dsimp only
    rw [set_filter_fo keep hy (fun z hz => hx z (List.mem_cons_of_mem _ hz))]
    dsimp only
    rw [List.filter_cons]
    by_cases h : decide (∃ y ∈ ys, canonD y = canonD x) = keep
    · rw [dite_eq_left h]; simp [h]
    · rw [dite_eq_right h]; simp [h]

end FoSets

theorem classEq_filter {xs xs' ys ys' : List Value} (keep : Bool) (hx : ClassEq xs xs')
    (hy : ClassEq ys ys') :
    ClassEq (xs.filter fun x => decide (∃ y ∈ ys, canonD y = canonD x) == keep)
      (xs'.filter fun x => decide (∃ y ∈ ys', canonD y = canonD x) == keep) := by
  have key : ∀ {xs xs' ys ys' : List Value}, ClassEq xs xs' → ClassEq ys ys' → ∀ κ,
      cls κ (xs.filter fun x => decide (∃ y ∈ ys, canonD y = canonD x) == keep) = [] →
      cls κ (xs'.filter fun x => decide (∃ y ∈ ys', canonD y = canonD x) == keep) = [] := by
    intro xs xs' ys ys' hx hy κ h
    simp only [List.eq_nil_iff_forall_not_mem, mem_cls, List.mem_filter] at h ⊢
    rintro b ⟨⟨hb, hk⟩, rfl⟩
    obtain ⟨a, ha, hab⟩ := classEq_mem (classEq_symm hx) hb
    refine h a ⟨⟨ha, ?_⟩, eqKey_eq_iff.mpr hab⟩
    rwa [decide_eq_decide.mpr (classEq_exists hy hab)]
  exact fun κ => ⟨key hx hy κ, key (classEq_symm hx) (classEq_symm hy) κ⟩

/-! ## Maps by the classes of their keys -/

/-- Maps whose lookups find the same values for the equality. -/
def MapClassEq (d e : Value) (es fs : List MapEntry) : Prop :=
  ∀ κ, canonD (lookupK κ es d) = canonD (lookupK κ fs e)

theorem lookupK_nil {κ : Int} {es : List MapEntry} (h : clsE κ es = []) (d : Value) :
    lookupK κ es d = d := by simp [lookupK, h]

theorem exists_of_clsE {κ : Int} {es : List MapEntry} (h : ¬clsE κ es = []) :
    ∃ e ∈ es, eqKey (entryKey e) = κ := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨e, by simpa [clsE] using he⟩

/-- Maps are the same for the equality if their lookups find the same values. -/
theorem canonD_map_iff {k t k' t' : Ty} {es fs : List MapEntry} {d e : Value} :
    canonD (.MapV k t es d) = canonD (.MapV k' t' fs e) ↔
      canonD d = canonD e ∧ MapClassEq d e es fs := by
  rw [canonD_map_eq]
  simp only [lookupC_canonDE]
  constructor
  · rintro ⟨hd, h1, h2⟩
    refine ⟨hd, fun κ => ?_⟩
    by_cases hx : clsE κ es = []
    · by_cases hy : clsE κ fs = []
      · rw [lookupK_nil hx, lookupK_nil hy, hd]
      · obtain ⟨y, hm, rfl⟩ := exists_of_clsE hy
        exact (h2 y hm).symm
    · obtain ⟨x, hm, rfl⟩ := exists_of_clsE hx
      exact h1 x hm
  · exact fun ⟨hd, h⟩ => ⟨hd, fun x _ => h _, fun y _ => (h _).symm⟩

section FoMaps
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} {K : Ty}
  (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
include hO hK

/-- A lookup finds the value of the first entry of the class of the key. -/
theorem map_get_fo {k d : Value} (hk : valTy (pCs P) (pSs P) K k = true) : ∀ {es : List MapEntry},
    (∀ x ∈ es, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    O.map_get P n es k d = .Ok (((clsE (eqKey k) es).head?.map entryVal).getD d)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    rw [hO.map_get]; dsimp only
    rw [value_eq_canonD hO hK hx0 hk, clsE_cons]
    dsimp only
    by_cases h : canonD x = canonD k
    · rw [dite_eq_left (decide_eq_true h),
        ite_eq_left (show eqKey (entryKey (MapEntry.MapEntry x v)) = eqKey k from eqKey_eq_iff.mpr h)]
      rfl
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h),
        ite_eq_right (show ¬eqKey (entryKey (MapEntry.MapEntry x v)) = eqKey k from
          fun h' => h (eqKey_eq_iff.mp h'))]
      exact map_get_fo hk fun z hz => hx z (List.mem_cons_of_mem _ hz)

/-- Removing a key of a first-order type doesn't depend on the fuel. -/
theorem map_remove_fuel {k : Value} {m : Int} (hk : valTy (pCs P) (pSs P) K k = true) :
    ∀ {es : List MapEntry}, (∀ x ∈ es, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    map_remove O P m es k = map_remove O P n es k
  | [], _ => by rw [map_remove, map_remove]
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    rw [map_remove, map_remove, value_eq_canonD hO hK hx0 hk, value_eq_canonD hO hK hx0 hk]
    dsimp only
    rw [map_remove_fuel hk fun z hz => hx z (List.mem_cons_of_mem _ hz)]

/-- Removing a key removes the first entry of its class. -/
theorem map_remove_fo {k : Value} (hk : valTy (pCs P) (pSs P) K k = true) : ∀ {es : List MapEntry},
    (∀ x ∈ es, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    ∃ r, map_remove O P n es k = .Ok r ∧ r.Sublist es ∧
      ∀ κ, clsE κ r = if κ = eqKey k then (clsE κ es).tail else clsE κ es
  | [], _ => ⟨[], by unfold map_remove; rfl, List.Sublist.slnil, fun κ => by
      split <;> rfl⟩
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    by_cases h : canonD x = canonD k
    · refine ⟨es, ?_, List.sublist_cons_self _ _, fun κ => ?_⟩
      · unfold map_remove; rw [value_eq_canonD hO hK hx0 hk]; dsimp only
        rw [dite_eq_left (decide_eq_true h)]
      · rw [clsE_cons]; simp only [entryKey]
        have hxk := eqKey_eq_iff.mpr h
        by_cases hκ : κ = eqKey k
        · subst hκ; simp [hxk]
        · simp [hκ, hxk, Ne.symm hκ]
    · obtain ⟨r, hr, hs, hc⟩ := map_remove_fo (es := es) hk fun z hz => hx z (List.mem_cons_of_mem _ hz)
      refine ⟨.MapEntry x v :: r, ?_, hs.cons_cons _, fun κ => ?_⟩
      · unfold map_remove; rw [value_eq_canonD hO hK hx0 hk]; dsimp only
        rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h), hr]
      · rw [clsE_cons, clsE_cons, hc κ]; simp only [entryKey]
        have hxk : eqKey x ≠ eqKey k := fun h' => h (eqKey_eq_iff.mp h')
        by_cases hκ : κ = eqKey k
        · subst hκ; simp [hxk]
        · by_cases hxκ : eqKey x = κ <;> simp [hκ, hxκ]

end FoMaps

theorem mapClassEq_put {d e : Value} {es fs r r' : List MapEntry} {x y : MapEntry}
    (h : MapClassEq d e es fs) (hk : canonD (entryKey x) = canonD (entryKey y))
    (hv : canonD (entryVal x) = canonD (entryVal y))
    (hr : ∀ κ, clsE κ r = if κ = eqKey (entryKey x) then (clsE κ es).tail else clsE κ es)
    (hr' : ∀ κ, clsE κ r' = if κ = eqKey (entryKey y) then (clsE κ fs).tail else clsE κ fs) :
    MapClassEq d e (x :: r) (y :: r') := fun κ => by
  rw [lookupK_cons, lookupK_cons, ← eqKey_eq_iff.mpr hk]
  split
  · exact hv
  · rename_i hκ
    have hκ' : κ ≠ eqKey (entryKey x) := fun h => hκ h.symm
    have := h κ
    unfold lookupK at this ⊢
    rwa [hr κ, hr' κ, ← eqKey_eq_iff.mpr hk, ite_eq_right hκ', ite_eq_right hκ']

/-! ## Merges of maps -/

/-- The entries whose keys are not in `ks`. -/
noncomputable def withoutC (ks : List Value) (es : List MapEntry) : List MapEntry :=
  es.filter fun e => !decide (∃ x ∈ ks, canonD x = canonD (entryKey e))

/-- The entries of the class `κ` after putting the keys `ks` of that class with their values in
`xs`, starting from the entries `A` of that class. -/
noncomputable def takeK (κ : Int) (xs : List MapEntry) (d : Value) : List MapEntry → List Value → List MapEntry
  | A, [] => A
  | A, k :: ks => takeK κ xs d (.MapEntry k (lookupK κ xs d) :: A.tail) ks

theorem clsE_without (κ : Int) (ks : List Value) (es : List MapEntry) :
    clsE κ (withoutC ks es) = if cls κ ks = [] then clsE κ es else [] := by
  have hf : clsE κ (withoutC ks es) =
      (clsE κ es).filter fun e => !decide (∃ x ∈ ks, canonD x = canonD (entryKey e)) := by
    simp only [clsE, withoutC, List.filter_filter, Bool.and_comm]
  rw [hf]
  have hp : ∀ e ∈ clsE κ es, (∃ x ∈ ks, canonD x = canonD (entryKey e)) ↔ cls κ ks ≠ [] := by
    intro e he
    have hk : eqKey (entryKey e) = κ := by simpa [clsE] using (List.mem_filter.mp he).2
    rw [exists_iff_cls, hk]
  split
  · rename_i h
    exact List.filter_eq_self.mpr fun e he => by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun h' => (hp e he).mp h' h
  · rename_i h
    exact List.filter_eq_nil_iff.mpr fun e he => by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      exact (hp e he).mpr h

/-- A lookup after putting keys of a class finds their value, if there are any. -/
theorem head_takeK (κ : Int) (xs : List MapEntry) (d : Value) : ∀ (ks : List Value) (A : List MapEntry),
    (takeK κ xs d A ks).head?.map entryVal =
      if ks = [] then A.head?.map entryVal else some (lookupK κ xs d)
  | [], _ => rfl
  | k :: ks, A => by
    simp only [takeK, reduceCtorEq, ite_false, head_takeK κ xs d ks]
    split <;> rfl

/-- The entries of a class after putting its keys in a map without them: one, if there are any. -/
theorem takeK_nil (κ : Int) (xs : List MapEntry) (d : Value) : ∀ (ks : List Value) (hk : ks ≠ [])
    (A : List MapEntry), takeK κ xs d A ks = .MapEntry (ks.getLast hk) (lookupK κ xs d) :: A.tail
  | [k], _, A => rfl
  | k :: k' :: ks, _, A => by
    rw [takeK, takeK_nil κ xs d (k' :: ks) (by simp)]; rfl

section FoMerge
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} {K : Ty}
  (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
include hO hK

theorem map_without_fo {ks : List Value} (hks : ∀ x ∈ ks, valTy (pCs P) (pSs P) K x = true) :
    ∀ {es : List MapEntry}, (∀ e ∈ es, valTy (pCs P) (pSs P) K (entryKey e) = true) →
    map_without O P n es ks = .Ok (withoutC ks es)
  | [], _ => by rw [map_without]; rfl
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    rw [map_without]
    rw [set_contains_fo hO hK hks hx0]; dsimp only
    rw [map_without_fo hks fun z hz => hx z (List.mem_cons_of_mem _ hz)]; dsimp only
    simp only [withoutC, List.filter_cons, entryKey]
    by_cases h : ∃ y ∈ ks, canonD y = canonD x
    · rw [dite_eq_left (decide_eq_true h)]; simp [h]
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h)]; simp [h]

/-- Putting the keys `ks` with their values in `xs` puts them class by class. -/
theorem map_take_fo {xs : List MapEntry} {d : Value}
    (hxs : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true) : ∀ {ks : List Value} {acc : List MapEntry},
    (∀ k ∈ ks, valTy (pCs P) (pSs P) K k = true) →
    (∀ e ∈ acc, valTy (pCs P) (pSs P) K (entryKey e) = true) →
    ∃ r, map_take O P n acc ks xs d = .Ok r ∧
      (∀ e ∈ r, e ∈ acc ∨ ∃ k ∈ ks, e = .MapEntry k (lookupK (eqKey k) xs d)) ∧
      ∀ κ, clsE κ r = takeK κ xs d (clsE κ acc) (cls κ ks)
  | [], acc, _, _ => ⟨acc, by rw [map_take], fun e he => .inl he, fun κ => by simp [cls, takeK]⟩
  | k :: ks, acc, hks, hacc => by
    have hk := hks k List.mem_cons_self
    obtain ⟨r0, hr0, hs0, hc0⟩ := map_remove_fo hO hK (n := n) hk hacc
    have hacc2 : ∀ e ∈ MapEntry.MapEntry k (lookupK (eqKey k) xs d) :: r0,
        valTy (pCs P) (pSs P) K (entryKey e) = true := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hk
      · exact hacc e (hs0.subset he)
    obtain ⟨r, hr, hm, hc⟩ := map_take_fo hxs (ks := ks) (fun z hz => hks z (List.mem_cons_of_mem _ hz)) hacc2
    refine ⟨r, ?_, fun e he => ?_, fun κ => ?_⟩
    · rw [map_take, map_get_fo hO hK hk hxs]; dsimp only
      rw [map_put, hr0]; dsimp only
      exact hr
    · rcases hm e he with he | ⟨k', hk', rfl⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact .inr ⟨k, List.mem_cons_self, rfl⟩
        · exact .inl (hs0.subset he)
      · exact .inr ⟨k', List.mem_cons_of_mem _ hk', rfl⟩
    · rw [hc κ, clsE_cons, hc0 κ, cls_cons]
      simp only [entryKey]
      by_cases hκ : eqKey k = κ
      · subst hκ; simp [takeK, lookupK]
      · simp [hκ, Ne.symm hκ]

theorem map_take_fuel {xs : List MapEntry} {d : Value} {m : Int}
    (hxs : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true) : ∀ {ks : List Value} {acc : List MapEntry},
    (∀ k ∈ ks, valTy (pCs P) (pSs P) K k = true) →
    (∀ e ∈ acc, valTy (pCs P) (pSs P) K (entryKey e) = true) →
    map_take O P m acc ks xs d = map_take O P n acc ks xs d
  | [], acc, _, _ => by rw [map_take, map_take]
  | k :: ks, acc, hks, hacc => by
    have hk := hks k List.mem_cons_self
    obtain ⟨r0, hr0, hs0, -⟩ := map_remove_fo hO hK (n := n) hk hacc
    rw [map_take, map_take, map_get_fo hO hK hk hxs, map_get_fo hO hK hk hxs]; dsimp only
    rw [map_put, map_put, map_remove_fuel hO hK (n := n) hk hacc, hr0]; dsimp only
    refine map_take_fuel hxs (fun z hz => hks z (List.mem_cons_of_mem _ hz)) ?_
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hk
    · exact hacc e (hs0.subset he)

end FoMerge

theorem mapClassEq_take {δ δ' : Value} {xs xs' ys ys' r r' : List MapEntry} {ks ks' : List Value}
    {d d' : Value} (hx : MapClassEq d d' xs xs') (hy : MapClassEq δ δ' ys ys') (hk : ClassEq ks ks')
    (hr : ∀ κ, clsE κ r = takeK κ xs d (clsE κ (withoutC ks ys)) (cls κ ks))
    (hr' : ∀ κ, clsE κ r' = takeK κ xs' d' (clsE κ (withoutC ks' ys')) (cls κ ks')) :
    MapClassEq δ δ' r r' := fun κ => by
  have hyκ := hy κ
  unfold lookupK at hyκ ⊢
  rw [hr κ, hr' κ, head_takeK, head_takeK, clsE_without, clsE_without]
  by_cases h : cls κ ks = []
  · simpa only [ite_eq_left h, ite_eq_left ((hk κ).mp h)] using hyκ
  · simpa only [ite_eq_right h, ite_eq_right (fun h' => h ((hk κ).mpr h')), Option.getD_some]
      using hx κ

/-- The value that a lookup finds in a class, in normal form. -/
theorem canonD_head (l : List MapEntry) (d : Value) :
    canonD ((l.head?.map entryVal).getD d) = ((canonDE l).head?.map entryVal).getD (canonD d) := by
  cases l with
  | nil => rfl
  | cons e l => cases e; rfl

/-! ## Related values of first-order types -/

section
variable {O : Oracle} {P : Program}

mutual
/-- At a first-order type, related values are the same for the equality. -/
theorem tr_fo : ∀ {T : Ty} {a b : Value}, TR O P T a b →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → canonD a = canonD b
  | _, _, _, .base _, _ => rfl
  | _, _, _, .tuple h, hT => by simp only [canonD]; rw [trl_fo h (by simpa only [foTy] using hT)]
  | _, _, _, .adt hF h _ _, hT => by simp only [canonD]; rw [trl_fo h (ctorTys_foTys hF hT)]
  | _, _, _, .set h _, hT => by simp only [canonD]; rw [tre_fo h (by simpa only [foTy] using hT)]
  | _, _, _, .map h hd _, hT => by
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [canonD]; rw [trm_fo h hT.1 hT.2, tr_fo hd hT.2]
  | _, _, _, .refine h, hT => tr_fo h (by simpa only [foTy] using hT)
  | _, _, _, .perm _ _ _ h, _ => h
  | _, _, _, .mapS _ h hd _, hT => by
    simp only [foTy, Bool.and_eq_true] at hT
    exact canonD_map_iff.mpr ⟨tr_fo hd hT.2, fun κ => by
      unfold lookupK
      rw [canonD_head, canonD_head, trm_fo (h κ) hT.1 hT.2, tr_fo hd hT.2]⟩
  | _, _, _, .bag _, hT | _, _, _, .fo .., hT | _, _, _, .clo .., hT | _, _, _, .prop .., hT => by
    simp [foTy] at hT

theorem trl_fo : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true → canonDs xs = canonDs ys
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hT => by
    simp only [foTys, Bool.and_eq_true] at hT
    simp only [canonDs]; rw [tr_fo h hT.1, trl_fo t hT.2]

theorem tre_fo : ∀ {T : Ty} {xs ys : List Value}, TRE O P T xs ys →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → canonDs xs = canonDs ys
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hT => by simp only [canonDs]; rw [tr_fo h hT, tre_fo t hT]

theorem trm_fo : ∀ {K V : Ty} {xs ys : List MapEntry}, TRM O P K V xs ys →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) V = true → canonDE xs = canonDE ys
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons h hv t, hK, hV => by
    simp only [canonDE]; rw [tr_fo h hK, tr_fo hv hV, trm_fo t hK hV]
end

end

end Inox.Joined
