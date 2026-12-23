/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LeafTcv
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

open Inox.Semantics Inox.Bridge Inox.Lowered
export Inox.Lowered (dist_nil dist_cons dist_sublist set_contains_none set_contains_of_none
  mem_map_keys_iff map_keys_app map_remove_split map_without_keys_sublist)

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

variable {O' : Oracle}

/-- What removing the entry of a key leaves: the other entries, of which none is equal to it. -/
theorem dist_replace (hO : O.Sound) [KeyLaws O O' P] {T : Ty} {n : Int} {v : Value} (hv : TCV O P T v) :
    ∀ {xs ys : List Value}, (∀ x ∈ xs, TCV O P T x) → Dist O P xs →
      ((∃ l x r, xs = l ++ x :: r ∧ ys = l ++ r ∧ (∀ y ∈ l, O'.value_eq P n y v = .Ok false) ∧
        O'.value_eq P n x v = .Ok true) ∨ ys = xs ∧ ∀ y ∈ xs, O'.value_eq P n y v = .Ok false) →
      Dist O P (v :: ys) :=
  dist_replace_of hO (Q := TCV O P T) (KeyLaws.agree (O' := O')) (KeyLaws.congr (O' := O'))
    (KeyLaws.fns (O := O)) hv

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

theorem bag_elems_append : ∀ xs ys : List BagEntry, bag_elems (xs ++ ys) = bag_elems xs ++ bag_elems ys
  | [], _ => rfl
  | .BagEntry x k :: xs, ys => by simp [bag_elems, bag_elems_append xs ys]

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
  setFilter _ hd h := dist_sublist hO (Inox.set_filter_sublist h) hd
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
      · obtain ⟨k, hk⟩ := mem_map_keys_iff.mp hx'; exact (hx x k hk).1
      · rcases map_remove_split hz with ⟨l, x, k, r, rfl, rfl, h4, h5⟩ | ⟨rfl, h4⟩
        · exact .inl ⟨map_keys l, x, map_keys r, by simp [map_keys_app, map_keys],
            by simp [map_keys_app], fun y hy => let ⟨k, hk⟩ := mem_map_keys_iff.mp hy; h4 y k hk, h5⟩
        · exact .inr ⟨rfl, fun y hy => let ⟨k, hk⟩ := mem_map_keys_iff.mp hy; h4 y k hk⟩
    · cases h
    · cases h
  mapWithout _ hd h := dist_sublist hO (map_without_keys_sublist h) hd

end

end Inox.Joined
