/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Pairs

/-!
# Equivalent values reach the same definitions

The variables that are free in one of two matching expressions are those that the match pairs with
a free variable of the other, and equivalent environments give these equivalent values, so
equivalent values only reach the same definitions (`RV_equiv`).
-/

namespace Inox.Unused
open Inox.Semantics Inox.Equivalent Inox.QEquiv

variable {C : Reach} {tys1 tys2 : List TypeBinding}

/-- The variables of a captured environment, by the pairs of a match of the expressions. -/
theorem Vars_pair {e f : Expr} {ps : List IdPair} {v1 v2 : List Binding}
    (h : pair_expr tys1 tys2 [] e f = some ps) (hc : equiv_captures ps v1 v2 = true)
    (hv : Vars C (fun x => occurs_free x e) v1)
    (ih : ∀ v w, (∃ x, lookup_var v1 x = .Ok v) → equiv_value v w = true → RV C v → RV C w) :
    Vars C (fun x => occurs_free x f) v2 := by
  intro y w hy hw
  obtain ⟨x, qs, hp, hq, hx⟩ := (cv_expr h).2 y hy
  rw [pair_var_nil hp] at hq
  have := (captures_iff _ _ _).1 hc x y (hq _ List.mem_cons_self)
  rw [lookup_eq, hw] at this
  cases hl : lookup_var v1 x with
  | Ok v => rw [hl] at this; exact ih v w ⟨x, hl⟩ this (hv x v hx hl)
  | Stuck => rw [hl] at this; simp [lk] at this
  | OutOfFuel => exact absurd hl (lookup_not_oof _ _)

theorem values_RV : ∀ {vs ws : List Value}, equiv_values vs ws = true →
    (∀ v ∈ vs, ∀ w, equiv_value v w = true → RV C v → RV C w) → (∀ v ∈ vs, RV C v) →
    ∀ w ∈ ws, RV C w
  | [], [], _, _, _ => by simp
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | v :: vs, w :: ws, h, ih, hr => by
    simp only [values_cons, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ih v List.mem_cons_self _ h.1 (hr v List.mem_cons_self)
    · exact values_RV h.2 (fun a ha => ih a (List.mem_cons_of_mem _ ha))
        (fun a ha => hr a (List.mem_cons_of_mem _ ha)) x hx

theorem bag_RV : ∀ {xs ys : List BagEntry}, equiv_bag xs ys = true →
    (∀ v n, BagEntry.BagEntry v n ∈ xs → ∀ w, equiv_value v w = true → RV C v → RV C w) →
    BagR C xs → BagR C ys
  | [], [], _, _, _ => fun _ _ h => nomatch h
  | [], _ :: _, h, _, _ => by simp at h
  | .BagEntry _ _ :: _, [], h, _, _ => by simp at h
  | .BagEntry v n :: xs, .BagEntry w m :: ys, h, ih, hr => by
    simp only [bag_cons, Bool.and_eq_true] at h
    exact (bag_RV h.2 (fun a n ha => ih a n (List.mem_cons_of_mem _ ha)) hr.tail).cons
      (ih v n List.mem_cons_self w h.1.2 (hr v n List.mem_cons_self))

theorem map_RV : ∀ {xs ys : List MapEntry}, equiv_map xs ys = true →
    (∀ k v, MapEntry.MapEntry k v ∈ xs → (∀ w, equiv_value k w = true → RV C k → RV C w) ∧
      ∀ w, equiv_value v w = true → RV C v → RV C w) → MapR C xs → MapR C ys
  | [], [], _, _, _ => fun _ _ h => nomatch h
  | [], _ :: _, h, _, _ => by simp at h
  | .MapEntry _ _ :: _, [], h, _, _ => by simp at h
  | .MapEntry k v :: xs, .MapEntry l w :: ys, h, ih, hr => by
    simp only [map_cons, Bool.and_eq_true] at h
    have h1 := ih k v List.mem_cons_self
    have h2 := hr k v List.mem_cons_self
    exact (map_RV h.2 (fun a b ha => ih a b (List.mem_cons_of_mem _ ha)) hr.tail).cons
      (h1.1 l h.1.1 h2.1) (h1.2 w h.1.2 h2.2)

theorem RV_equiv_k : ∀ (s : Nat) (v w : Value), sizeOf v < s → equiv_value v w = true →
    RV C v → RV C w := by
  intro s
  induction s with
  | zero => intro v w hs; omega
  | succ s ih =>
    intro v w hs h hr
    have hlk : ∀ {vars : List Binding} {v' w'}, sizeOf vars < s + 1 →
        (∃ x, lookup_var vars x = .Ok v') → equiv_value v' w' = true → RV C v' → RV C w' :=
      fun hs ⟨x, hx⟩ => ih _ _ (by have := Inox.Equivalent.lookup_size hx; omega)
    have hvs : ∀ {vs : List Value}, sizeOf vs < s + 1 → ∀ v ∈ vs, ∀ w, equiv_value v w = true →
        RV C v → RV C w := fun hs v hv w => ih v w (by have := List.sizeOf_lt_of_mem hv; omega)
    replace h := (eqv_iff v w).1 h
    cases v
    case ClosureV ps b env =>
      obtain ⟨tys, vars⟩ := env
      obtain ⟨qs, c, tys2, vars2, pairs, rfl, hj, hc⟩ := h
      simp at hs
      obtain ⟨h1, h2⟩ := RV_closure.1 hr
      have hl : pair_expr tys tys2 [] (.Lambda ps b) (.Lambda qs c) = some pairs := by
        rw [pair_expr]; exact hj
      exact RV_closure.2 ⟨RE_pair hl h1, Vars_pair hl hc h2 fun _ _ hx => hlk (by omega) hx⟩
    case PropV t env =>
      obtain ⟨tys, vars⟩ := env
      obtain ⟨u, tys2, vars2, pairs, rfl, hj, hc⟩ := h
      simp at hs
      obtain ⟨h1, h2⟩ := RV_prop.1 hr
      exact RV_prop.2 ⟨RE_pair hj h1, Vars_pair hj hc h2 fun _ _ hx => hlk (by omega) hx⟩
    case TupleV vs =>
      obtain ⟨ws, rfl, h⟩ := h
      simp at hs
      exact RV_tuple.2 (values_RV h (hvs (by omega)) (RV_tuple.1 hr))
    case SetV t xs =>
      obtain ⟨u, ys, rfl, -, h⟩ := h
      simp at hs
      exact RV_set.2 (values_RV h (hvs (by omega)) (RV_set.1 hr))
    case BagV t xs =>
      obtain ⟨u, ys, rfl, -, h⟩ := h
      simp at hs
      exact RV_bag.2 (bag_RV h (fun v n hv w => ih v w (by
        have := List.sizeOf_lt_of_mem hv; simp at this; omega)) (RV_bag.1 hr))
    case MapV k t xs d =>
      obtain ⟨k2, t2, ys, e, rfl, -, -, h, hd⟩ := h
      simp at hs
      obtain ⟨h1, h2⟩ := RV_map.1 hr
      refine RV_map.2 ⟨map_RV h (fun k v hv => ?_) h1, ih d e (by omega) hd h2⟩
      have := List.sizeOf_lt_of_mem hv
      simp at this
      exact ⟨fun w => ih k w (by omega), fun w => ih v w (by omega)⟩
    case ADTV c tps vs =>
      obtain ⟨ws, rfl, h⟩ := h
      simp at hs
      obtain ⟨h1, h2, h3⟩ := RV_adt.1 hr
      exact RV_adt.2 ⟨h1, h2, values_RV h (hvs (by omega)) h3⟩
    all_goals (simp only [Inox.Equivalent.Inv] at h; subst h; exact hr)

/-- **Equivalent values reach the same definitions.** -/
theorem RV_equiv {v w : Value} (h : equiv_value v w = true) (hr : RV C v) : RV C w :=
  RV_equiv_k _ v w (Nat.lt_succ_self _) h hr

end Inox.Unused
