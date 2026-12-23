/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Kinds
import Inox.MonoAll
import Inox.PrimsDistinct

/-!
# Collections whose elements the semantics finds distinct

The semantics admits the sets whose elements, and the maps whose keys, it finds distinct
(`distinct_values`, which compares only the values without functions). `Dist O P xs` says so of the
list `xs`. The operations on sets keep it: inserting asks whether the set has the element, and
filters keep a sublist. Updating a map replaces the entry of an equal key, so it keeps it where
equality is a congruence on the keys (`dist_replace_of`).

The lists of the elements of sets and the keys of maps that the kinds describe are of `Cd.coll`;
`Cd.CollOk O P` says that it asks nothing of them, or that they are distinct, and the operations on
collections then keep `Cd.coll`.
-/

namespace Inox.Lowered

open Inox.Semantics Inox.Bridge
open Classical

section
variable {O : Oracle} {P : Program}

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

theorem distinct_values_le (hO : O.Sound) {n m : Int}
    (hve : ∀ a b, Le (O.value_eq P n a b) (O.value_eq P m a b)) : ∀ {xs : List Value},
      Le (distinct_values O P n xs) (distinct_values O P m xs)
  | [] => by simp only [distinct_values]; exact .inr rfl
  | x :: xs => by
    have ih := distinct_values_le hO hve (xs := xs)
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
      exact (distinct_values_le hO (value_eq_mono_all hO (Int.le_max_right m n))).ok h2

theorem dist_sublist (hO : O.Sound) {xs ys : List Value} (hs : xs.Sublist ys) :
    Dist O P ys → Dist O P xs := by
  induction hs with
  | slnil => exact id
  | cons _ _ ih => exact fun h => ih ((dist_cons hO).mp h).2
  | cons_cons _ hs ih =>
    intro h
    obtain ⟨h1, h2⟩ := (dist_cons hO).mp h
    exact (dist_cons hO).mpr ⟨fun hx y hy => h1 hx y (hs.subset hy), ih h2⟩

/-- Inserting into a set keeps its elements distinct. -/
theorem dist_insert (hO : O.Sound) {n : Int} {xs ys : List Value} {v : Value} (hd : Dist O P xs)
    (h : set_insert O P n xs v = .Ok ys) : Dist O P ys := by
  rw [set_insert] at h
  split at h
  · rename_i hf
    cases h
    exact (dist_cons hO).mpr ⟨fun h' => (by rw [hf] at h'; cases h'), hd⟩
  · split at h
    · rename_i b hb
      cases b with
      | true => cases h; exact hd
      | false =>
        cases h
        exact (dist_cons hO).mpr ⟨fun _ y hy hyf => ⟨n, set_contains_none hO.toSoundRest hb y
          (mem_without_functions.mpr ⟨hy, hyf⟩)⟩, hd⟩
    · cases h
    · cases h

theorem dist_insert_all (hO : O.Sound) {n : Int} : ∀ {xs vs ys : List Value}, Dist O P xs →
    set_insert_all O P n xs vs = .Ok ys → Dist O P ys
  | _, [], _, hd, h => by simp only [set_insert_all, Result.Ok.injEq] at h; subst h; exact hd
  | xs, v :: vs, _, hd, h => by
    rw [set_insert_all] at h
    split at h
    · exact dist_insert_all hO (dist_insert hO hd ‹_›) h
    · cases h
    · cases h

variable {O' : Oracle}

/-- What removing the entry of a key leaves, with the answers of `O'`, and adding it: values of `Q`
that are distinct, where values of `Q` without functions compare alike with `O` and `O'`
(`agree`), equality is a congruence on them (`congr`), and holds of none and a value with functions
(`fns`). -/
theorem dist_replace_of (hO : O.Sound) {Q : Value → Prop}
    (agree : ∀ {n : Int} {x y : Value} {b : Bool}, Q x → Q y → contains_function x = false →
      contains_function y = false → O'.value_eq P n x y = .Ok b → ∃ m, O.value_eq P m x y = .Ok b)
    (congr : ∀ {n m : Int} {x y v : Value}, Q x → Q y → Q v → contains_function x = false →
      contains_function y = false → contains_function v = false → O.value_eq P n x v = .Ok true →
        O.value_eq P m y x = .Ok false → ∃ k, O.value_eq P k y v = .Ok false)
    (fns : ∀ {n : Int} {x v : Value}, Q x → Q v → O'.value_eq P n x v = .Ok true →
      contains_function v = false → contains_function x = false)
    {n : Int} {v : Value} (hv : Q v) :
    ∀ {xs ys : List Value}, (∀ x ∈ xs, Q x) → Dist O P xs →
      ((∃ l x r, xs = l ++ x :: r ∧ ys = l ++ r ∧ (∀ y ∈ l, O'.value_eq P n y v = .Ok false) ∧
        O'.value_eq P n x v = .Ok true) ∨ ys = xs ∧ ∀ y ∈ xs, O'.value_eq P n y v = .Ok false) →
      Dist O P (v :: ys)
  | _, _, hx, hd, .inr ⟨rfl, h⟩ => (dist_cons hO).mpr ⟨fun hf y hy hyf =>
      agree (hx y hy) hv hyf hf (h y hy), hd⟩
  | xs, ys, hx, hd, .inl h => by
    obtain ⟨l, x, r, rfl, rfl, hl, h⟩ := h
    cases l with
    | nil =>
      simp only [List.nil_append] at hx hd ⊢
      obtain ⟨h1, h2⟩ := (dist_cons hO).mp hd
      refine (dist_cons hO).mpr ⟨fun hf y hy hyf => ?_, h2⟩
      have hTx := hx x (.head _)
      have hxf := fns hTx hv h hf
      obtain ⟨m, hm⟩ := h1 hxf y hy hyf
      obtain ⟨k, hk⟩ := agree hTx hv hxf hf h
      exact congr hTx (hx y (.tail _ hy)) hv hxf hyf hf hk hm
    | cons z l =>
      simp only [List.cons_append] at hx hd ⊢
      obtain ⟨h1, h2⟩ := (dist_cons hO).mp hd
      have ih := dist_replace_of hO agree congr fns hv (xs := l ++ x :: r) (ys := l ++ r)
        (fun y hy => hx y (.tail _ hy)) h2 (.inl ⟨l, x, r, rfl, rfl, fun y hy => hl y (.tail _ hy), h⟩)
      obtain ⟨h3, h4⟩ := (dist_cons hO).mp ih
      refine (dist_cons hO).mpr ⟨fun hf y hy hyf => ?_, (dist_cons hO).mpr ⟨fun hz y hy => h1 hz y ?_, h4⟩⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact agree (hx y (.head _)) hv hyf hf (hl y (.head _))
        · exact h3 hf y hy hyf
      · rcases List.mem_append.mp hy with hy | hy
        · exact List.mem_append_left _ hy
        · exact List.mem_append_right _ (.tail _ hy)
termination_by xs => xs.length

theorem map_without_keys_sublist {n : Int} {ks : List Value} : ∀ {xs ys : List MapEntry},
    map_without O P n xs ks = .Ok ys → (map_keys ys).Sublist (map_keys xs)
  | [], _, h => by simp only [map_without, Result.Ok.injEq] at h; subst h; exact .refl _
  | .MapEntry k v :: xs, _, h => by
    rw [map_without] at h
    repeat' split at h
    all_goals cases h
    · exact (map_without_keys_sublist ‹_›).cons _
    · exact (map_without_keys_sublist ‹_›).cons_cons _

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

theorem mem_map_keys_iff {x : Value} : ∀ {xs : List MapEntry}, x ∈ map_keys xs ↔ ∃ k, MapEntry.MapEntry x k ∈ xs
  | [] => by simp [map_keys]
  | .MapEntry y k :: xs => by
    simp only [map_keys, List.mem_cons, mem_map_keys_iff (xs := xs), MapEntry.MapEntry.injEq]
    constructor
    · rintro (rfl | ⟨j, h⟩)
      · exact ⟨k, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨j, .inr h⟩
    · rintro ⟨j, ⟨rfl, -⟩ | h⟩
      · exact .inl rfl
      · exact .inr ⟨j, h⟩

theorem map_keys_app : ∀ xs ys : List MapEntry, map_keys (xs ++ ys) = map_keys xs ++ map_keys ys
  | [], _ => rfl
  | .MapEntry x k :: xs, ys => by simp [map_keys, map_keys_app xs ys]

/-- Updating a map, with the answers of `O'`, keeps its keys distinct, under the laws of
`dist_replace_of`. -/
theorem dist_map_put_of (hO : O.Sound) {Q : Value → Prop}
    (agree : ∀ {n : Int} {x y : Value} {b : Bool}, Q x → Q y → contains_function x = false →
      contains_function y = false → O'.value_eq P n x y = .Ok b → ∃ m, O.value_eq P m x y = .Ok b)
    (congr : ∀ {n m : Int} {x y v : Value}, Q x → Q y → Q v → contains_function x = false →
      contains_function y = false → contains_function v = false → O.value_eq P n x v = .Ok true →
        O.value_eq P m y x = .Ok false → ∃ k, O.value_eq P k y v = .Ok false)
    (fns : ∀ {n : Int} {x v : Value}, Q x → Q v → O'.value_eq P n x v = .Ok true →
      contains_function v = false → contains_function x = false)
    {n : Int} {xs ys : List MapEntry} {k w : Value} (hk : Q k) (hx : ∀ a ∈ map_keys xs, Q a)
    (hd : Dist O P (map_keys xs)) (h : map_put O' P n xs k w = .Ok ys) : Dist O P (map_keys ys) := by
  rw [map_put] at h
  split at h
  · rename_i zs hz
    cases h
    refine dist_replace_of (O' := O') (n := n) hO agree congr fns hk hx hd ?_
    rcases map_remove_split hz with ⟨l, x, k, r, rfl, rfl, h4, h5⟩ | ⟨rfl, h4⟩
    · exact .inl ⟨map_keys l, x, map_keys r, by simp [map_keys_app, map_keys],
        by simp [map_keys_app], fun y hy => let ⟨k, hk⟩ := mem_map_keys_iff.mp hy; h4 y k hk, h5⟩
    · exact .inr ⟨rfl, fun y hy => let ⟨k, hk⟩ := mem_map_keys_iff.mp hy; h4 y k hk⟩
  · cases h
  · cases h

/-- The laws of `dist_replace_of`, with the answers of `O` alone, where the semantics compares
values of `Q`, which have no functions, by their images by `f`. -/
theorem dist_map_put_by (hO : O.Sound) {Q : Value → Prop} {f : Value → Value}
    (hQ : ∀ a b, Q a → Q b → ∀ n, O.value_eq P n a b = .Ok (decide (f a = f b)))
    (hf : ∀ a, Q a → contains_function a = false)
    {n : Int} {xs ys : List MapEntry} {k w : Value} (hk : Q k) (hx : ∀ a ∈ map_keys xs, Q a)
    (hd : Dist O P (map_keys xs)) (h : map_put O P n xs k w = .Ok ys) : Dist O P (map_keys ys) :=
  dist_map_put_of (O' := O) hO (fun _ _ _ _ h => ⟨_, h⟩)
    (fun {n m x y v} qx qy qv _ _ _ h1 h2 => by
      rw [hQ x v qx qv n, Result.Ok.injEq, decide_eq_true_eq] at h1
      rw [hQ y x qy qx m, Result.Ok.injEq, decide_eq_false_iff_not] at h2
      exact ⟨0, by rw [hQ y v qy qv 0, ← h1]; simpa using h2⟩)
    (fun qx _ _ _ => hf _ qx) hk hx hd h

theorem map_put_keys {n : Int} {xs ys : List MapEntry} {k w : Value}
    (h : map_put O P n xs k w = .Ok ys) : ∀ a ∈ map_keys ys, a = k ∨ a ∈ map_keys xs := by
  rw [map_put] at h
  split at h
  · rename_i zs hz
    cases h
    intro a ha
    simp only [map_keys, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact .inl rfl
    · refine .inr ?_
      rcases map_remove_split hz with ⟨l, x, j, r, rfl, rfl, -⟩ | ⟨rfl, -⟩
      · simp only [map_keys_app, map_keys, List.mem_append, List.mem_cons] at ha ⊢
        tauto
      · exact ha
  all_goals cases h

/-- Merging maps keeps keys distinct, where the semantics compares keys by their images by `f`. -/
theorem dist_map_take_by (hO : O.Sound) {Q : Value → Prop} {f : Value → Value}
    (hQ : ∀ a b, Q a → Q b → ∀ n, O.value_eq P n a b = .Ok (decide (f a = f b)))
    (hf : ∀ a, Q a → contains_function a = false) {n : Int} {xs : List MapEntry} {d : Value} :
    ∀ {acc : List MapEntry} {ks : List Value} {ys : List MapEntry}, (∀ a ∈ map_keys acc, Q a) →
      (∀ a ∈ ks, Q a) → Dist O P (map_keys acc) → map_take O P n acc ks xs d = .Ok ys →
        Dist O P (map_keys ys)
  | acc, [], ys, _, _, hd, h => by
    simp only [map_take, Result.Ok.injEq] at h; subst h; exact hd
  | acc, k :: ks, ys, ha, hk, hd, h => by
    rw [map_take] at h
    split at h
    · split at h
      · rename_i acc2 h2
        refine dist_map_take_by hO hQ hf (fun a ha' => ?_) (fun a h => hk a (.tail _ h))
          (dist_map_put_by hO hQ hf (hk k (.head _)) ha hd h2) h
        rcases map_put_keys h2 a ha' with rfl | h
        · exact hk a (.head _)
        · exact ha a h
      all_goals cases h
    all_goals cases h

end

/-! ## What `coll` asks of the collections -/

/-- The values of a kind, of the values that `Cd` has, are of it, of those that `Cd'` has, if `Cd'`
has more. -/
theorem has_vals_mono {T : Id → List Ty → Option (Id × List LK)} {Cd Cd' : Vals}
    (hcode : ∀ g v, Cd g v → Cd' g v) (hdata : ∀ v, Cd.data v → Cd'.data v)
    (hcoll : ∀ xs, Cd.coll xs → Cd'.coll xs) {k : LK} {v : Value} (h : Has T Cd k v) :
    Has T Cd' k v := by
  induction h with
  | int n => exact .int n
  | prim h => exact .prim h
  | any v => exact .any v
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | data hc _ hd ih => exact .data hc ih (hdata _ hd)
  | code h => exact .code (hcode _ _ h)
  | wrap i => exact .wrap i
  | bool b => exact .bool b
  | mset _ hA hn hc ih => exact .mset ih hA hn (hcoll _ hc)
  | mmap _ _ _ hA hB hn hc ihk ihw ihd => exact .mmap ihk ihw ihd hA hB hn (hcoll _ hc)
  | bv h => exact .bv h
  | char h => exact .char h
  | unit => exact .unit
  | real h => exact .real h
  | sbv h => exact .sbv h
  | fn h => exact .fn (hcode _ _ h)
  | fp h hc => exact .fp h hc
  | rm m => exact .rm m
  | str h => exact .str h
  | tupd _ ih => exact .tupd ih

/-- The values of a kind, whatever `Cd.coll` asks. -/
theorem has_coll_true {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {k : LK} {v : Value}
    (h : Has T Cd k v) : Has T { Cd with coll := fun _ => True } k v :=
  has_vals_mono (Cd := Cd) (Cd' := { Cd with coll := fun _ => True }) (fun _ _ h => h) (fun _ h => h)
    (fun _ _ => trivial) h

/-- What `Cd.coll` asks of the elements of sets and the keys of maps: nothing, or that the
semantics finds them distinct. -/
def Vals.CollOk (O : Oracle) (P : Program) (Cd : Vals) : Prop :=
  (∀ xs, Cd.coll xs) ∨ ∀ xs, Cd.coll xs ↔ Dist O P xs

/-- What `Cd.coll` asks of a value: of the elements of a set, and of the keys of a map. -/
def Vals.CollOf (Cd : Vals) : Value → Prop
  | .SetV _ xs => Cd.coll xs
  | .MapV _ _ es _ => Cd.coll (map_keys es)
  | _ => True

/-- `Cd.coll` holds of the lists that the semantics finds distinct. -/
def Vals.DistColl (O : Oracle) (P : Program) (Cd : Vals) : Prop := ∀ xs, Dist O P xs → Cd.coll xs

namespace Vals.CollOk
variable {O : Oracle} {P : Program} {Cd : Vals}

theorem distColl (hc : Cd.CollOk O P) : Cd.DistColl O P := by
  rcases hc with hc | hc
  · exact fun xs _ => hc xs
  · exact fun xs h => (hc xs).mpr h

theorem true_ok {Cd : Vals} (h : ∀ xs, Cd.coll xs) : Cd.CollOk O P := .inl h

theorem of_lift (hc : Cd.CollOk O P) {xs ys : List Value} (h : Dist O P xs → Dist O P ys) :
    Cd.coll xs → Cd.coll ys := by
  rcases hc with hc | hc
  · exact fun _ => hc ys
  · exact fun hx => (hc ys).mpr (h ((hc xs).mp hx))

theorem nil (hc : Cd.CollOk O P) : Cd.coll [] := by
  rcases hc with hc | hc
  · exact hc _
  · exact (hc _).mpr dist_nil

theorem sublist (hO : O.Sound) (hc : Cd.CollOk O P) {xs ys : List Value} (hs : xs.Sublist ys) :
    Cd.coll ys → Cd.coll xs :=
  hc.of_lift (dist_sublist hO hs)

theorem insert (hO : O.Sound) (hc : Cd.CollOk O P) {n : Int} {xs ys : List Value} {v : Value}
    (h : set_insert O P n xs v = .Ok ys) : Cd.coll xs → Cd.coll ys :=
  hc.of_lift fun hd => dist_insert hO hd h

theorem insert_all (hO : O.Sound) (hc : Cd.CollOk O P) {n : Int} {xs vs ys : List Value}
    (h : set_insert_all O P n xs vs = .Ok ys) : Cd.coll xs → Cd.coll ys :=
  hc.of_lift fun hd => dist_insert_all hO hd h

theorem filter (hO : O.Sound) (hc : Cd.CollOk O P) {n : Int} {xs ws ys : List Value} {keep : Bool}
    (h : set_filter O P n xs ws keep = .Ok ys) : Cd.coll xs → Cd.coll ys :=
  hc.sublist hO (Inox.set_filter_sublist h)

theorem map_without (hO : O.Sound) (hc : Cd.CollOk O P) {n : Int} {xs ys : List MapEntry}
    {ks : List Value} (h : Inox.Semantics.map_without O P n xs ks = .Ok ys) :
    Cd.coll (map_keys xs) → Cd.coll (map_keys ys) :=
  hc.sublist hO (map_without_keys_sublist h)

theorem map_put_by (hO : O.Sound) (hc : Cd.CollOk O P) {Q : Value → Prop} {f : Value → Value}
    (hQ : ∀ a b, Q a → Q b → ∀ n, O.value_eq P n a b = .Ok (decide (f a = f b)))
    (hf : ∀ a, Q a → contains_function a = false)
    {n : Int} {xs ys : List MapEntry} {k w : Value} (hk : Q k) (hx : ∀ a ∈ map_keys xs, Q a)
    (h : Inox.Semantics.map_put O P n xs k w = .Ok ys) : Cd.coll (map_keys xs) → Cd.coll (map_keys ys) :=
  hc.of_lift fun hd => dist_map_put_by hO hQ hf hk hx hd h

theorem map_take_by (hO : O.Sound) (hc : Cd.CollOk O P) {Q : Value → Prop} {f : Value → Value}
    (hQ : ∀ a b, Q a → Q b → ∀ n, O.value_eq P n a b = .Ok (decide (f a = f b)))
    (hf : ∀ a, Q a → contains_function a = false) {n : Int} {xs acc ys : List MapEntry}
    {ks : List Value} {d : Value} (ha : ∀ a ∈ map_keys acc, Q a) (hk : ∀ a ∈ ks, Q a)
    (h : Inox.Semantics.map_take O P n acc ks xs d = .Ok ys) :
    Cd.coll (map_keys acc) → Cd.coll (map_keys ys) :=
  hc.of_lift fun hd => dist_map_take_by hO hQ hf ha hk hd h

end Vals.CollOk

end Inox.Lowered
