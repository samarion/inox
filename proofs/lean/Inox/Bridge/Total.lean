/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bridge.NoStuck

/-!
# Operations that have a value on every value of their types

The operations on sets and maps compare elements and keys. At the types whose values the semantics
compares (`EqTy`) they always have a value, and so does the selection of a component of a tuple,
or of a field of the constructor that a value has.
-/

namespace Inox.Bridge
open Inox.Semantics Inox.FMono

theorem nth_ok : ∀ {vs : List Value} {i : Int}, 1 ≤ i → (i - 1).toNat < vs.length →
    ∃ v, nth vs i = .Ok v
  | [], _, _, h => by simp at h
  | v :: vs, i, h1, h2 => by
    rw [nth]
    by_cases hi : i = 1
    · exact ⟨v, by simp [hi]⟩
    · rw [dite_eq_right hi]
      apply nth_ok (by omega)
      simp only [List.length_cons] at h2
      omega

/-- The selection of the field of index `j` of a constructor that has it. -/
theorem select_field_ok : ∀ {fs : List (Id × Ty)} {vs : List Value} {j : Nat} {x : Id} {T : Ty},
    vs.length = fs.length → fs[j]? = some (x, T) →
    ∃ v, select_field (fs.map fun f => Param.Param f.1 f.2) vs x = .Ok v
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | (g, U) :: fs, v :: vs, j, x, T, hl, hj => by
    rw [List.map_cons, select_field]
    by_cases hg : g = x
    · exact ⟨v, by simp [hg]⟩
    · rw [dite_eq_right hg]
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        exact absurd hj.1 hg
      | succ j => exact select_field_ok (by simpa using hl) (by simpa using hj)

section Sets
variable [FunTyping] [FunCodes] {D : List Data} {O : Oracle} {fuel : Int}
  (hD : DataOk D) (hO : O.Sound) (P : Program) (hPD : ProgData D P) {A : Ty}
  (hE : EqTy D A)

include hD hO hPD hE

theorem set_contains_total {v : Value} (hv : HasV D v A) : ∀ xs : List Value,
    (∀ x ∈ xs, HasV D x A) → ∃ b, O.set_contains P fuel xs v = .Ok b
  | [], _ => by rw [hO.set_contains]; exact ⟨_, rfl⟩
  | x :: xs, h => by
    rw [hO.set_contains]
    dsimp only
    rw [value_eq_hasV hD hO P hPD hE (h x (.head _)) hv]
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · exact set_contains_total hv xs fun y hy => h y (.tail _ hy)

theorem subset_total {ys : List Value} (hys : ∀ y ∈ ys, HasV D y A) : ∀ xs : List Value,
    (∀ x ∈ xs, HasV D x A) → ∃ b, O.subset P fuel xs ys = .Ok b
  | [], _ => by rw [hO.subset]; exact ⟨_, rfl⟩
  | x :: xs, h => by
    obtain ⟨b, hb⟩ := set_contains_total (fuel := fuel) hD hO P hPD hE (h x (.head _)) ys hys
    obtain ⟨c, hc⟩ := subset_total hys xs fun y hy => h y (.tail _ hy)
    rw [hO.subset]
    dsimp only
    rw [hb]
    dsimp only
    split
    · exact ⟨c, hc⟩
    · exact ⟨_, rfl⟩

theorem set_insert_total {v : Value} (hv : HasV D v A) {xs : List Value}
    (h : ∀ x ∈ xs, HasV D x A) : ∃ ys, set_insert O P fuel xs v = .Ok ys := by
  obtain ⟨b, hb⟩ := set_contains_total (fuel := fuel) hD hO P hPD hE hv xs h
  rw [set_insert, hb]
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

theorem set_insert_all_total : ∀ (vs xs : List Value), (∀ v ∈ vs, HasV D v A) →
    (∀ x ∈ xs, HasV D x A) → ∃ ys, set_insert_all O P fuel xs vs = .Ok ys
  | [], _, _, _ => by rw [set_insert_all]; exact ⟨_, rfl⟩
  | v :: vs, xs, hv, h => by
    obtain ⟨ys, hys⟩ := set_insert_total (fuel := fuel) hD hO P hPD hE (hv v (.head _)) h
    rw [set_insert_all, hys]
    exact set_insert_all_total vs ys (fun w hw => hv w (.tail _ hw))
      (set_insert_hasV hO P (cmpV_of_eqTy hD hO P hPD hE) h (hv v (.head _)) hys).1

theorem set_filter_total {ys : List Value} (hys : ∀ y ∈ ys, HasV D y A) (keep : Bool) :
    ∀ xs : List Value, (∀ x ∈ xs, HasV D x A) → ∃ zs, set_filter O P fuel xs ys keep = .Ok zs
  | [], _ => by rw [set_filter]; exact ⟨_, rfl⟩
  | x :: xs, h => by
    obtain ⟨b, hb⟩ := set_contains_total (fuel := fuel) hD hO P hPD hE (h x (.head _)) ys hys
    obtain ⟨zs, hzs⟩ := set_filter_total hys keep xs fun y hy => h y (.tail _ hy)
    rw [set_filter, hb]
    dsimp only
    rw [hzs]
    dsimp only
    split <;> exact ⟨_, rfl⟩

theorem map_put_total {k v : Value} (hk : HasV D k A) {xs : List MapEntry}
    (h : ∀ e ∈ xs, HasV D (entKey e) A) : ∃ ys, map_put O P fuel xs k v = .Ok ys := by
  have hr : ∀ xs : List MapEntry, (∀ e ∈ xs, HasV D (entKey e) A) →
      ∃ ys, map_remove O P fuel xs k = .Ok ys := by
    intro xs
    induction xs with
    | nil => intro _; rw [map_remove]; exact ⟨_, rfl⟩
    | cons e xs ih =>
      intro h
      obtain ⟨x, w⟩ := e
      obtain ⟨ys, hys⟩ := ih fun e he => h e (.tail _ he)
      have hx : HasV D x A := h _ (.head _)
      rw [map_remove, value_eq_hasV hD hO P hPD hE hx hk]
      dsimp only
      split
      · exact ⟨_, rfl⟩
      · rw [hys]; exact ⟨_, rfl⟩
  obtain ⟨ys, hys⟩ := hr xs h
  rw [map_put, hys]
  exact ⟨_, rfl⟩

end Sets

end Inox.Bridge
