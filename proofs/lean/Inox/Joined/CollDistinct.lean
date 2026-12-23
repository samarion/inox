/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LeafTcv
import Inox.Joined.TypedEval
import Inox.Intended

/-!
# Collections keep distinct elements

The elements of sets and bags and the keys of maps that evaluation makes are distinct, as
`value-checks` asks: inserting into a set asks whether it has the element, filters only drop
elements, and an entry of a bag or of a map replaces those of the keys that are equal to its own.
This needs no laws of the equality of values, which custom equalities may break. So what
`Ask.admitted` asks of collections holds of the results of the operations on them
(`collsOk_admitted`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

section
variable {O : Oracle} {P : Program}

theorem mem_without_functions {x : Value} : ∀ {xs : List Value},
    x ∈ without_functions xs ↔ x ∈ xs ∧ contains_function x = false
  | [] => by simp [without_functions]
  | y :: ys => by
    simp only [without_functions]
    split
    · rename_i h
      rw [mem_without_functions]
      exact ⟨fun h' => ⟨.tail _ h'.1, h'.2⟩, fun ⟨h1, h2⟩ => by
        rcases List.mem_cons.mp h1 with rfl | h1
        · rw [h] at h2; cases h2
        · exact ⟨h1, h2⟩⟩
    · rename_i h
      rw [List.mem_cons, mem_without_functions, List.mem_cons]
      constructor
      · rintro (rfl | h')
        · exact ⟨.inl rfl, by simpa using h⟩
        · exact ⟨.inr h'.1, h'.2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact .inl rfl
        · exact .inr ⟨h1, h2⟩

/-- A set that hasn't `v` has no element that is equal to it. -/
theorem set_contains_none (hO : O.SoundRest) {n : Int} {v : Value} : ∀ {xs : List Value},
    O.set_contains P n xs v = .Ok false → ∀ x ∈ xs, O.value_eq P n x v = .Ok false
  | [], _ => fun _ h => by simp at h
  | y :: ys, h => by
    rw [hO.set_contains] at h
    dsimp only at h
    split at h
    · rename_i b hb
      cases b with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact set_contains_none hO h x hx
    · cases h
    · cases h

/-- Elements that are not equal to `v`, each with enough fuel, are those of a set that hasn't `v`. -/
theorem set_contains_of_none (hO : O.Sound) {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∃ n, O.value_eq P n x v = .Ok false) → ∃ n, O.set_contains P n xs v = .Ok false
  | [], _ => ⟨0, by rw [hO.set_contains]⟩
  | x :: xs, h => by
    obtain ⟨n, hn⟩ := h x (.head _)
    obtain ⟨m, hm⟩ := set_contains_of_none hO fun y hy => h y (.tail _ hy)
    refine ⟨max n m, ?_⟩
    rw [hO.set_contains]
    simp only [(value_eq_mono_all hO (Int.le_max_left n m) x v).ok hn]
    simp only [Bool.false_eq_true, ↓reduceDIte]
    exact (le_set_contains' hO (value_eq_mono_all hO (Int.le_max_right n m))).ok hm

theorem le_distinct_values (hO : O.Sound) {n m : Int}
    (hve : ∀ a b, Le (O.value_eq P n a b) (O.value_eq P m a b)) : ∀ {xs : List Value},
      Le (distinct_values O P n xs) (distinct_values O P m xs)
  | [] => by simp only [distinct_values]; exact .inr rfl
  | x :: xs => by
    have ih := le_distinct_values hO hve (xs := xs)
    rw [distinct_values, distinct_values]
    split
    · exact ih
    · rcases le_set_contains' (P := P) (xs := without_functions xs) (v := x) hO hve with h | h
      · rw [h]; exact .inl rfl
      · rw [h]
        split
        · split
          · exact .inr rfl
          · exact ih
        · exact .inr rfl
        · exact .inr rfl

theorem dist_nil : Dist O P [] := ⟨0, by simp [distinct_values]⟩

/-- Values are distinct if the later ones are, and none of them without functions is equal to the
first one, if this has no functions. -/
theorem dist_cons (hO : O.Sound) {x : Value} {xs : List Value} : Dist O P (x :: xs) ↔
    (contains_function x = false → ∀ y ∈ xs, contains_function y = false →
      ∃ n, O.value_eq P n y x = .Ok false) ∧ Dist O P xs := by
  constructor
  · rintro ⟨n, h⟩
    rw [distinct_values] at h
    split at h
    · rename_i hx
      exact ⟨fun h' => absurd h' (by simp [hx]), n, h⟩
    · split at h
      · split at h
        · cases h
        · rename_i b hb hf
          cases b with
          | true => simp at hf
          | false =>
            exact ⟨fun _ y hy hyf => ⟨n, set_contains_none hO.toSoundRest hb y
              (mem_without_functions.mpr ⟨hy, hyf⟩)⟩, n, h⟩
      · cases h
      · cases h
  · rintro ⟨h1, n, h2⟩
    by_cases hx : contains_function x = true
    · exact ⟨n, by rw [distinct_values, dite_eq_left hx]; exact h2⟩
    · obtain ⟨m, hm⟩ := set_contains_of_none (xs := without_functions xs) hO fun y hy =>
        have ⟨hy, hf⟩ := mem_without_functions.mp hy
        h1 (by simpa using hx) y hy hf
      refine ⟨max m n, ?_⟩
      rw [distinct_values, dite_eq_right hx]
      simp only [(le_set_contains' hO (value_eq_mono_all hO (Int.le_max_left m n))).ok hm,
        Bool.false_eq_true, ↓reduceDIte]
      exact (le_distinct_values hO (value_eq_mono_all hO (Int.le_max_right m n))).ok h2

theorem dist_sublist (hO : O.Sound) {xs ys : List Value} (hs : xs.Sublist ys) :
    Dist O P ys → Dist O P xs := by
  induction hs with
  | slnil => exact id
  | cons _ _ ih => exact fun h => ih ((dist_cons hO).mp h).2
  | cons_cons _ hs ih =>
    intro h
    obtain ⟨h1, h2⟩ := (dist_cons hO).mp h
    exact (dist_cons hO).mpr ⟨fun hx y hy => h1 hx y (hs.subset hy), ih h2⟩

variable {O' : Oracle}

/-- The equality of values doesn't read the answers of the oracle. -/
theorem value_eq_sound (hO : O.SoundRest) (hO' : O'.SoundRest) (n : Int) (x y : Value) :
    O.value_eq P n x y = O'.value_eq P n x y := by
  rw [Intended.soundRest_value_eq hO _ _ rfl, Intended.soundRest_value_eq hO' _ _ rfl]

theorem set_filter_sublist {n : Int} {ws : List Value} {keep : Bool} : ∀ {xs ys : List Value},
    set_filter O P n xs ws keep = .Ok ys → ys.Sublist xs
  | [], _, h => by simp only [set_filter, Result.Ok.injEq] at h; subst h; exact .slnil
  | x :: xs, _, h => by
    rw [set_filter] at h
    repeat' split at h
    all_goals cases h
    · exact (set_filter_sublist ‹_›).cons_cons _
    · exact (set_filter_sublist ‹_›).cons _

theorem map_without_sublist {n : Int} {ks : List Value} : ∀ {xs ys : List MapEntry},
    map_without O P n xs ks = .Ok ys → (map_keys ys).Sublist (map_keys xs)
  | [], _, h => by simp only [map_without, Result.Ok.injEq] at h; subst h; exact .refl _
  | .MapEntry k v :: xs, _, h => by
    rw [map_without] at h
    repeat' split at h
    all_goals cases h
    · exact (map_without_sublist ‹_›).cons _
    · exact (map_without_sublist ‹_›).cons_cons _

/-- What removing the entries of a key leaves: some of the entries, of which none is equal to it. -/
theorem bag_remove_sublist {n : Int} {v : Value} : ∀ {xs ys : List BagEntry},
    bag_remove O P n xs v = .Ok ys →
      ys.Sublist xs ∧ ∀ y k, BagEntry.BagEntry y k ∈ ys → O.value_eq P n y v = .Ok false
  | [], _, h => by
    simp only [bag_remove, Result.Ok.injEq] at h; subst h
    exact ⟨.slnil, fun _ _ h => by simp at h⟩
  | .BagEntry x k :: xs, _, h => by
    rw [bag_remove] at h
    split at h
    · rename_i b hb
      split at h
      · exact (bag_remove_sublist h).imp_left (.cons _)
      · rename_i hf
        split at h <;> cases h
        rename_i hz
        obtain ⟨h1, h2⟩ := bag_remove_sublist hz
        refine ⟨h1.cons_cons _, fun y j hy => ?_⟩
        rcases List.mem_cons.mp hy with hy | hy
        · cases hy; rw [hb]; simpa using hf
        · exact h2 y j hy
    · cases h
    · cases h

/-- `bag_remove_sublist`, of maps. -/
theorem map_remove_sublist {n : Int} {v : Value} : ∀ {xs ys : List MapEntry},
    map_remove O P n xs v = .Ok ys →
      ys.Sublist xs ∧ ∀ y k, MapEntry.MapEntry y k ∈ ys → O.value_eq P n y v = .Ok false
  | [], _, h => by
    simp only [map_remove, Result.Ok.injEq] at h; subst h
    exact ⟨.slnil, fun _ _ h => by simp at h⟩
  | .MapEntry x k :: xs, _, h => by
    rw [map_remove] at h
    split at h
    · rename_i b hb
      split at h
      · exact (map_remove_sublist h).imp_left (.cons _)
      · rename_i hf
        split at h <;> cases h
        rename_i hz
        obtain ⟨h1, h2⟩ := map_remove_sublist hz
        refine ⟨h1.cons_cons _, fun y j hy => ?_⟩
        rcases List.mem_cons.mp hy with hy | hy
        · cases hy; rw [hb]; simpa using hf
        · exact h2 y j hy
    · cases h
    · cases h

theorem bag_elems_sublist {xs ys : List BagEntry} (h : xs.Sublist ys) :
    (bag_elems xs).Sublist (bag_elems ys) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => cases a; exact ih.cons _
  | cons_cons a _ ih => cases a; exact ih.cons_cons _

theorem map_keys_sublist {xs ys : List MapEntry} (h : xs.Sublist ys) :
    (map_keys xs).Sublist (map_keys ys) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => cases a; exact ih.cons _
  | cons_cons a _ ih => cases a; exact ih.cons_cons _

theorem mem_bag_elems {x : Value} : ∀ {xs : List BagEntry}, x ∈ bag_elems xs ↔ ∃ k, BagEntry.BagEntry x k ∈ xs
  | [] => by simp [bag_elems]
  | .BagEntry y k :: xs => by
    simp only [bag_elems, List.mem_cons, mem_bag_elems (xs := xs), BagEntry.BagEntry.injEq]
    constructor
    · rintro (rfl | ⟨j, h⟩)
      · exact ⟨k, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨j, .inr h⟩
    · rintro ⟨j, ⟨rfl, -⟩ | h⟩
      · exact .inl rfl
      · exact .inr ⟨j, h⟩

theorem mem_map_keys {x : Value} : ∀ {xs : List MapEntry}, x ∈ map_keys xs ↔ ∃ k, MapEntry.MapEntry x k ∈ xs
  | [] => by simp [map_keys]
  | .MapEntry y k :: xs => by
    simp only [map_keys, List.mem_cons, mem_map_keys (xs := xs), MapEntry.MapEntry.injEq]
    constructor
    · rintro (rfl | ⟨j, h⟩)
      · exact ⟨k, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨j, .inr h⟩
    · rintro ⟨j, ⟨rfl, -⟩ | h⟩
      · exact .inl rfl
      · exact .inr ⟨j, h⟩

/-- The results of the operations on collections, with the answers of `O'`, are what `Ask.admitted`
asks of collections, if those that they take are. -/
theorem collsOk_admitted (hO : O.Sound) (hO' : O'.SoundRest) :
    CollsOk (.admitted O P) O' P where
  adt _ _ _ := trivial
  setNil _ _ := dist_nil
  setInsert {T t n xs ys v} hx hd hv h := by
    change Dist O P xs at hd
    change Dist O P ys
    rw [set_insert] at h
    split at h
    · rename_i hf
      cases h
      exact (dist_cons hO).mpr ⟨fun h' => (by rw [hf] at h'; cases h'), hd⟩
    · rename_i hf
      split at h
      · rename_i b hb
        cases b with
        | true => cases h; exact hd
        | false =>
          cases h
          exact (dist_cons hO).mpr ⟨fun _ y hy hyf => ⟨n, (value_eq_sound hO.toSoundRest hO' n y v).trans
            (set_contains_none hO' hb y (mem_without_functions.mpr ⟨hy, hyf⟩))⟩, hd⟩
      · cases h
      · cases h
  setFilter _ hd h := dist_sublist hO (set_filter_sublist h) hd
  bagNil h := ⟨h, fun _ _ h => by simp at h, dist_nil⟩
  bagSet {T t n k xs ys v} hx hd hv h := by
    obtain ⟨h1, h2, h3⟩ := hd
    change Dist O P (bag_elems xs) at h3
    rw [bag_set] at h
    split at h
    · rename_i zs hz
      obtain ⟨hs, hn⟩ := bag_remove_sublist hz
      have hdv : Dist O P (v :: bag_elems zs) := (dist_cons hO).mpr ⟨fun _ y hy _ =>
        let ⟨k, hk⟩ := mem_bag_elems.mp hy
        ⟨n, (value_eq_sound hO.toSoundRest hO' n y v).trans (hn y k hk)⟩,
        dist_sublist hO (bag_elems_sublist hs) h3⟩
      split at h
      · rename_i hk
        cases h
        refine ⟨h1, fun x j hx' => ?_, hdv⟩
        rcases List.mem_cons.mp hx' with hx' | hx'
        · cases hx'; exact hk
        · exact h2 x j (hs.subset hx')
      · cases h
        exact ⟨h1, fun x j hx' => h2 x j (hs.subset hx'), ((dist_cons hO).mp hdv).2⟩
    · cases h
    · cases h
  mapNil _ _ _ _ _ := dist_nil
  mapPut {K V k t n xs ys d x w} hx hd hv _ h := by
    change Dist O P (map_keys xs) at hd
    rw [map_put] at h
    split at h
    · rename_i zs hz
      cases h
      obtain ⟨hs, hn⟩ := map_remove_sublist hz
      exact (dist_cons hO).mpr ⟨fun _ y hy _ =>
        let ⟨k, hk⟩ := mem_map_keys.mp hy
        ⟨n, (value_eq_sound hO.toSoundRest hO' n y x).trans (hn y k hk)⟩,
        dist_sublist hO (map_keys_sublist hs) hd⟩
    · cases h
    · cases h
  mapWithout _ hd h := dist_sublist hO (map_without_sublist h) hd

end

end Inox.Joined
