import Inox.Semantics

/-!
# Values that contain closures

`has_closure` says whether a value contains a closure, inside tuples, data values and collections;
these lemmas say so of the members of lists, and of the entries of bags and maps.
-/

namespace Inox
open Inox.Semantics

theorem any_has_closure_iff {xs : List Value} :
    any_has_closure xs = true ↔ ∃ x ∈ xs, has_closure x = true := by
  induction xs with
  | nil => simp [any_has_closure]
  | cons x xs ih => simp [any_has_closure, ih]

theorem any_no_closure_iff {xs : List Value} :
    any_has_closure xs = false ↔ ∀ x ∈ xs, has_closure x = false := by
  simp only [← Bool.not_eq_true, any_has_closure_iff, not_exists, not_and]

theorem any_has_closure_bag_iff {xs : List BagEntry} :
    any_has_closure_bag xs = true ↔ ∃ x k, .BagEntry x k ∈ xs ∧ has_closure x = true := by
  induction xs with
  | nil => simp [any_has_closure_bag]
  | cons e xs ih =>
    obtain ⟨y, j⟩ := e
    simp only [any_has_closure_bag, Bool.or_eq_true, ih, List.mem_cons, BagEntry.BagEntry.injEq]
    constructor
    · rintro (h | ⟨x, k, hm, h⟩)
      · exact ⟨y, j, .inl ⟨rfl, rfl⟩, h⟩
      · exact ⟨x, k, .inr hm, h⟩
    · rintro ⟨x, k, ⟨rfl, rfl⟩ | hm, h⟩
      · exact .inl h
      · exact .inr ⟨x, k, hm, h⟩

theorem any_no_closure_bag_iff {xs : List BagEntry} :
    any_has_closure_bag xs = false ↔ ∀ x k, .BagEntry x k ∈ xs → has_closure x = false := by
  simp only [← Bool.not_eq_true, any_has_closure_bag_iff, not_exists, not_and]

theorem any_has_closure_map_iff {xs : List MapEntry} :
    any_has_closure_map xs = true ↔
      ∃ k v, .MapEntry k v ∈ xs ∧ (has_closure k = true ∨ has_closure v = true) := by
  induction xs with
  | nil => simp [any_has_closure_map]
  | cons e xs ih =>
    obtain ⟨a, b⟩ := e
    simp only [any_has_closure_map, Bool.or_eq_true, ih, List.mem_cons, MapEntry.MapEntry.injEq]
    constructor
    · rintro (h | ⟨k, v, hm, h⟩)
      · exact ⟨a, b, .inl ⟨rfl, rfl⟩, h⟩
      · exact ⟨k, v, .inr hm, h⟩
    · rintro ⟨k, v, ⟨rfl, rfl⟩ | hm, h⟩
      · exact .inl h
      · exact .inr ⟨k, v, hm, h⟩

theorem any_no_closure_map_iff {xs : List MapEntry} :
    any_has_closure_map xs = false ↔
      ∀ k v, .MapEntry k v ∈ xs → has_closure k = false ∧ has_closure v = false := by
  simp only [← Bool.not_eq_true, any_has_closure_map_iff, not_exists, not_and, not_or]

theorem mem_without_closures {x : Value} {xs : List Value} :
    x ∈ without_closures xs ↔ x ∈ xs ∧ has_closure x = false := by
  induction xs with
  | nil => simp [without_closures]
  | cons y xs ih =>
    rw [without_closures]
    by_cases hc : has_closure y = true
    · rw [dite_eq_left hc, ih]
      constructor
      · exact fun h => ⟨.tail _ h.1, h.2⟩
      · rintro ⟨hm, h⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · rw [hc] at h; cases h
        · exact ⟨hm, h⟩
    · rw [dite_eq_right hc, List.mem_cons, ih]
      constructor
      · rintro (rfl | h)
        · exact ⟨.head _, by simpa using hc⟩
        · exact ⟨.tail _ h.1, h.2⟩
      · rintro ⟨hm, h⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · exact .inl rfl
        · exact .inr ⟨hm, h⟩

/-- The elements of a bag are those of its entries. -/
theorem mem_bag_elems {y : Value} : ∀ {xs : List BagEntry}, y ∈ bag_elems xs → ∃ m, .BagEntry y m ∈ xs
  | [], h => by simp [bag_elems] at h
  | .BagEntry x n :: xs, h => by
    simp only [bag_elems, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨n, .head _⟩
    · obtain ⟨m, hm⟩ := mem_bag_elems h; exact ⟨m, .tail _ hm⟩

/-- Values without closures are all kept. -/
theorem without_closures_eq : ∀ {xs : List Value}, (∀ x ∈ xs, has_closure x = false) →
    without_closures xs = xs
  | [], _ => by rw [without_closures]
  | x :: xs, h => by
    rw [without_closures, dite_eq_right (by simp [h x (.head _)]),
      without_closures_eq fun y hy => h y (.tail _ hy)]

end Inox
