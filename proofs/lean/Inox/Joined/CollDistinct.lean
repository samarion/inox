/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.TypedEval

/-!
# Collections keep distinct elements

The elements of sets and bags and the keys of maps that evaluation makes are distinct, as
`value-checks` asks: inserting into a set asks whether it has the element, and filters only drop
elements. An entry of a bag or of a map replaces the one of an equal key, so these need that
equality is a congruence on the values without functions (`KeyLaws`), which custom equalities may
break. So what `Ask.admitted` asks of collections holds of the results of the operations on them
(`collsOk_admitted`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- What replacing the entries of bags and maps needs of the equality of values, which evaluation
decides with the answers of `O'` and `value-checks` with those of `O`: values without functions
compare alike with both, equality is a congruence on them, and holds of none and a value with
functions. -/
class KeyLaws (O O' : Oracle) (P : Program) : Prop where
  agree : ∀ {T : Ty} {n : Int} {x y : Value} {b : Bool}, TCV O P T x → TCV O P T y →
    contains_function x = false → contains_function y = false → O'.value_eq P n x y = .Ok b →
      ∃ m, O.value_eq P m x y = .Ok b
  congr : ∀ {T : Ty} {n m : Int} {x y v : Value}, TCV O P T x → TCV O P T y → TCV O P T v →
    contains_function x = false → contains_function y = false → contains_function v = false →
      O.value_eq P n x v = .Ok true → O.value_eq P m y x = .Ok false →
        ∃ k, O.value_eq P k y v = .Ok false
  fns : ∀ {T : Ty} {n : Int} {x v : Value}, TCV O P T x → TCV O P T v →
    O'.value_eq P n x v = .Ok true → contains_function v = false → contains_function x = false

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

/-- The values `xs` are distinct, with some fuel. -/
def Dist (O : Oracle) (P : Program) (xs : List Value) : Prop := ∃ n, distinct_values O P n xs = .Ok true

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

/-- What removing the entry of a key leaves: the other entries, of which none is equal to it. -/
theorem dist_replace (hO : O.Sound) [KeyLaws O O' P] {T : Ty} {n : Int} {v : Value} (hv : TCV O P T v) :
    ∀ {xs ys : List Value}, (∀ x ∈ xs, TCV O P T x) → Dist O P xs →
      ((∃ l x r, xs = l ++ x :: r ∧ ys = l ++ r ∧ (∀ y ∈ l, O'.value_eq P n y v = .Ok false) ∧
        O'.value_eq P n x v = .Ok true) ∨ ys = xs ∧ ∀ y ∈ xs, O'.value_eq P n y v = .Ok false) →
      Dist O P (v :: ys)
  | _, _, hx, hd, .inr ⟨rfl, h⟩ => (dist_cons hO).mpr ⟨fun hf y hy hyf =>
      KeyLaws.agree (O' := O') (hx y hy) hv hyf hf (h y hy), hd⟩
  | xs, ys, hx, hd, .inl h => by
    obtain ⟨l, x, r, rfl, rfl, hl, h⟩ := h
    cases l with
    | nil =>
      simp only [List.nil_append] at hx hd ⊢
      obtain ⟨h1, h2⟩ := (dist_cons hO).mp hd
      refine (dist_cons hO).mpr ⟨fun hf y hy hyf => ?_, h2⟩
      have hTx := hx x (.head _)
      have hxf := KeyLaws.fns (O := O) hTx hv h hf
      obtain ⟨m, hm⟩ := h1 hxf y hy hyf
      obtain ⟨k, hk⟩ := KeyLaws.agree (O' := O') hTx hv hxf hf h
      exact KeyLaws.congr (O' := O') hTx (hx y (.tail _ hy)) hv hxf hyf hf hk hm
    | cons z l =>
      simp only [List.cons_append] at hx hd ⊢
      obtain ⟨h1, h2⟩ := (dist_cons hO).mp hd
      have ih := dist_replace hO hv (xs := l ++ x :: r) (ys := l ++ r) (fun y hy => hx y (.tail _ hy)) h2
        (.inl ⟨l, x, r, rfl, rfl, fun y hy => hl y (.tail _ hy), h⟩)
      obtain ⟨h3, h4⟩ := (dist_cons hO).mp ih
      refine (dist_cons hO).mpr ⟨fun hf y hy hyf => ?_, (dist_cons hO).mpr ⟨fun hz y hy => h1 hz y ?_, h4⟩⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact KeyLaws.agree (O' := O') (hx y (.head _)) hv hyf hf (hl y (.head _))
        · exact h3 hf y hy hyf
      · rcases List.mem_append.mp hy with hy | hy
        · exact List.mem_append_left _ hy
        · exact List.mem_append_right _ (.tail _ hy)
termination_by xs => xs.length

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

theorem bag_remove_split {n : Int} {v : Value} : ∀ {xs ys : List BagEntry}, bag_remove O P n xs v = .Ok ys →
    (∃ l x k r, xs = l ++ .BagEntry x k :: r ∧ ys = l ++ r ∧
      (∀ y k, BagEntry.BagEntry y k ∈ l → O.value_eq P n y v = .Ok false) ∧ O.value_eq P n x v = .Ok true) ∨
    ys = xs ∧ ∀ y k, BagEntry.BagEntry y k ∈ xs → O.value_eq P n y v = .Ok false
  | [], _, h => by
    simp only [bag_remove, Result.Ok.injEq] at h; subst h
    exact .inr ⟨rfl, fun _ _ h => by simp at h⟩
  | .BagEntry x k :: xs, _, h => by
    rw [bag_remove] at h
    split at h
    · rename_i b hb
      cases b with
      | true =>
        simp only [↓reduceDIte, Result.Ok.injEq] at h
        subst h
        exact .inl ⟨[], x, k, xs, rfl, rfl, fun _ _ h => by simp at h, hb⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte] at h
        split at h
        · rename_i zs hz
          cases h
          have hh : ∀ {l : List BagEntry}, (∀ y k, BagEntry.BagEntry y k ∈ l → O.value_eq P n y v = .Ok false) →
              ∀ y j, BagEntry.BagEntry y j ∈ BagEntry.BagEntry x k :: l → O.value_eq P n y v = .Ok false := by
            intro l hl y j hy
            rcases List.mem_cons.mp hy with hy | hy
            · cases hy; exact hb
            · exact hl y j hy
          rcases bag_remove_split hz with ⟨l, x', k', r, rfl, rfl, h1, h2⟩ | ⟨rfl, h1⟩
          · exact .inl ⟨_ :: l, x', k', r, rfl, rfl, hh h1, h2⟩
          · exact .inr ⟨rfl, hh h1⟩
        · cases h
        · cases h
    · cases h
    · cases h

theorem map_remove_split {n : Int} {v : Value} : ∀ {xs ys : List MapEntry}, map_remove O P n xs v = .Ok ys →
    (∃ l x k r, xs = l ++ .MapEntry x k :: r ∧ ys = l ++ r ∧
      (∀ y k, MapEntry.MapEntry y k ∈ l → O.value_eq P n y v = .Ok false) ∧ O.value_eq P n x v = .Ok true) ∨
    ys = xs ∧ ∀ y k, MapEntry.MapEntry y k ∈ xs → O.value_eq P n y v = .Ok false
  | [], _, h => by
    simp only [map_remove, Result.Ok.injEq] at h; subst h
    exact .inr ⟨rfl, fun _ _ h => by simp at h⟩
  | .MapEntry x k :: xs, _, h => by
    rw [map_remove] at h
    split at h
    · rename_i b hb
      cases b with
      | true =>
        simp only [↓reduceDIte, Result.Ok.injEq] at h
        subst h
        exact .inl ⟨[], x, k, xs, rfl, rfl, fun _ _ h => by simp at h, hb⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte] at h
        split at h
        · rename_i zs hz
          cases h
          have hh : ∀ {l : List MapEntry}, (∀ y k, MapEntry.MapEntry y k ∈ l → O.value_eq P n y v = .Ok false) →
              ∀ y j, MapEntry.MapEntry y j ∈ MapEntry.MapEntry x k :: l → O.value_eq P n y v = .Ok false := by
            intro l hl y j hy
            rcases List.mem_cons.mp hy with hy | hy
            · cases hy; exact hb
            · exact hl y j hy
          rcases map_remove_split hz with ⟨l, x', k', r, rfl, rfl, h1, h2⟩ | ⟨rfl, h1⟩
          · exact .inl ⟨_ :: l, x', k', r, rfl, rfl, hh h1, h2⟩
          · exact .inr ⟨rfl, hh h1⟩
        · cases h
        · cases h
    · cases h
    · cases h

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

theorem bag_elems_append : ∀ xs ys : List BagEntry, bag_elems (xs ++ ys) = bag_elems xs ++ bag_elems ys
  | [], _ => rfl
  | .BagEntry x k :: xs, ys => by simp [bag_elems, bag_elems_append xs ys]

theorem map_keys_append : ∀ xs ys : List MapEntry, map_keys (xs ++ ys) = map_keys xs ++ map_keys ys
  | [], _ => rfl
  | .MapEntry x k :: xs, ys => by simp [map_keys, map_keys_append xs ys]

/-- The results of the operations on collections, with the answers of `O'`, are what `Ask.admitted`
asks of collections, if those that they take are. -/
theorem collsOk_admitted (hO : O.Sound) (hO' : O'.SoundRest) [KeyLaws O O' P] :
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
          exact (dist_cons hO).mpr ⟨fun hf y hy hyf => KeyLaws.agree (O' := O') (hx y hy) hv hyf hf
            (set_contains_none hO' hb y (mem_without_functions.mpr ⟨hy, hyf⟩)), hd⟩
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
      have hs := bag_remove_split hz
      have hsub : ∀ x k, BagEntry.BagEntry x k ∈ zs → BagEntry.BagEntry x k ∈ xs := by
        rcases hs with ⟨l, x, k, r, rfl, rfl, -⟩ | ⟨rfl, -⟩
        · intro y j hy
          rcases List.mem_append.mp hy with hy | hy
          · exact List.mem_append_left _ hy
          · exact List.mem_append_right _ (.tail _ hy)
        · exact fun _ _ h => h
      have hdv : Dist O P (v :: bag_elems zs) := by
        refine dist_replace (O' := O') (n := n) hO hv (fun x hx' => ?_) h3 ?_
        · obtain ⟨k, hk⟩ := mem_bag_elems.mp hx'; exact hx x k hk
        · rcases hs with ⟨l, x, k, r, rfl, rfl, h4, h5⟩ | ⟨rfl, h4⟩
          · exact .inl ⟨bag_elems l, x, bag_elems r, by simp [bag_elems_append, bag_elems],
              by simp [bag_elems_append], fun y hy => let ⟨k, hk⟩ := mem_bag_elems.mp hy; h4 y k hk, h5⟩
          · exact .inr ⟨rfl, fun y hy => let ⟨k, hk⟩ := mem_bag_elems.mp hy; h4 y k hk⟩
      split at h
      · rename_i hk
        cases h
        refine ⟨h1, fun x j hx' => ?_, hdv⟩
        rcases List.mem_cons.mp hx' with hx' | hx'
        · cases hx'; exact hk
        · exact h2 x j (hsub x j hx')
      · cases h
        exact ⟨h1, fun x j hx' => h2 x j (hsub x j hx'), ((dist_cons hO).mp hdv).2⟩
    · cases h
    · cases h
  mapNil _ _ _ _ _ := dist_nil
  mapPut {K V k t n xs ys d x w} hx hd hv _ h := by
    change Dist O P (map_keys xs) at hd
    rw [map_put] at h
    split at h
    · rename_i zs hz
      cases h
      refine dist_replace (O' := O') (n := n) hO hv (fun x hx' => ?_) hd ?_
      · obtain ⟨k, hk⟩ := mem_map_keys.mp hx'; exact (hx x k hk).1
      · rcases map_remove_split hz with ⟨l, x, k, r, rfl, rfl, h4, h5⟩ | ⟨rfl, h4⟩
        · exact .inl ⟨map_keys l, x, map_keys r, by simp [map_keys_append, map_keys],
            by simp [map_keys_append], fun y hy => let ⟨k, hk⟩ := mem_map_keys.mp hy; h4 y k hk, h5⟩
        · exact .inr ⟨rfl, fun y hy => let ⟨k, hk⟩ := mem_map_keys.mp hy; h4 y k hk⟩
    · cases h
    · cases h
  mapWithout _ hd h := dist_sublist hO (map_without_sublist h) hd

end

end Inox.Joined
