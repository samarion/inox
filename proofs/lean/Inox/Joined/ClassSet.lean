import Inox.Joined.CollLow
import Inox.PrimsDistinct

/-!
# Sets of one class

Sets whose elements are matched, each with one of the other of the same class, are of one class
(`csame_set`), whatever functions the elements contain and in whatever order the sets list them.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Logos
open Inox.Equivalent (EV EVs)

variable {O : Oracle} {P : Program} {T : Ty}

/-- The elements `xs`, with one of the occurrences of each that equality compares as values. -/
def dedupPrims : List Value → List Value
  | [] => []
  | x :: xs => if eq_prim x && mem_value x xs then dedupPrims xs else x :: dedupPrims xs

theorem mem_dedupPrims {a : Value} : ∀ {xs : List Value}, a ∈ dedupPrims xs ↔ a ∈ xs
  | [] => Iff.rfl
  | x :: xs => by
    rw [dedupPrims]
    split
    · next h =>
      simp only [Bool.and_eq_true, mem_value_iff] at h
      rw [mem_dedupPrims, List.mem_cons]
      exact ⟨.inr, fun hm => hm.elim (fun e => e ▸ h.2) id⟩
    · rw [List.mem_cons, List.mem_cons, mem_dedupPrims]

theorem dedupPrims_distinct : ∀ xs : List Value, prims_distinct (dedupPrims xs) = true
  | [] => by simp [dedupPrims, prims_distinct]
  | x :: xs => by
    rw [dedupPrims]
    split
    · exact dedupPrims_distinct xs
    · next h =>
      simp only [Bool.and_eq_true, mem_value_iff, not_and] at h
      exact prims_distinct_cons (fun hp hm => h hp (mem_dedupPrims.mp hm)) (dedupPrims_distinct xs)

theorem storedOk_dedup (xs : List Value) : storedOk T T (dedupPrims xs) = true := by
  simp [storedOk, dedupPrims_distinct]

theorem tre_of_all {xs : List Value} (h : ∀ x ∈ xs, TR O P T x x) : TRE O P T xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem mem_zip_self {x : Value} : ∀ {xs : List Value}, x ∈ xs → (x, x) ∈ xs.zip xs
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (mem_zip_self h)

/-- Sets of the same elements are related. -/
theorem tr_set_mem (hT : CmpTy (pCs P) (pSs P) T) {t t' : Ty} {xs ys : List Value}
    (hx : ∀ x ∈ xs, TR O P T x x) (h : ∀ x, x ∈ xs ↔ x ∈ ys) (h1 : storedOk T t xs = true)
    (h2 : storedOk T t' ys = true) : TR O P (.SetType T) (.SetV t xs) (.SetV t' ys) :=
  .setS hT (valAll_iff.mpr fun x hm => tr_valTy (hx x hm))
    (valAll_iff.mpr fun y hm => tr_valTy (hx y ((h y).mpr hm))) (tre_of_all hx)
    ⟨fun x hm => ⟨x, (h x).mp hm, .inl (mem_zip_self hm)⟩,
      fun y hm => ⟨y, (h y).mpr hm, .inl (mem_zip_self ((h y).mpr hm))⟩⟩ ⟨h1, h2⟩

theorem cstep_set_mem (hT : CmpTy (pCs P) (pSs P) T) {t t' : Ty} {xs ys : List Value}
    (hx : ∀ x ∈ xs, TR O P T x x) (h : ∀ x, x ∈ xs ↔ x ∈ ys) (h1 : storedOk T t xs = true)
    (h2 : storedOk T t' ys = true) : CStep O P (.SetType T) (.SetV t xs) (.SetV t' ys) :=
  have hy : ∀ y ∈ ys, TR O P T y y := fun y hm => hx y ((h y).mpr hm)
  ⟨tr_set_mem hT hx (fun _ => Iff.rfl) h1 h1, tr_set_mem hT hy (fun _ => Iff.rfl) h2 h2,
    .inl ⟨tr_set_mem hT hx h h1 h2, tr_set_mem hT hy (fun x => (h x).symm) h2 h1⟩⟩

/-- One element of a set replaced by one related to it. -/
theorem tr_set_head (hT : CmpTy (pCs P) (pSs P) T) {a b : Value} {xs : List Value}
    (hx : ∀ x ∈ xs, TR O P T x x) (ha : TR O P T a a) (hb : TR O P T b b) (h : TR O P T a b) :
    TR O P (.SetType T) (.SetV T (dedupPrims (a :: xs))) (.SetV T (dedupPrims (b :: xs))) := by
  have hv : ∀ {c}, TR O P T c c → valAll (pCs P) (pSs P) T (dedupPrims (c :: xs)) = true :=
    fun hc => valAll_iff.mpr fun x hm => by
      rcases List.mem_cons.mp (mem_dedupPrims.mp hm) with rfl | hm
      · exact tr_valTy hc
      · exact tr_valTy (hx x hm)
  refine .setS hT (hv ha) (hv hb) (.cons h (tre_of_all hx)) ⟨fun x hm => ?_, fun y hm => ?_⟩
    ⟨storedOk_dedup _, storedOk_dedup _⟩
  · rcases List.mem_cons.mp (mem_dedupPrims.mp hm) with rfl | hm
    · exact ⟨b, mem_dedupPrims.mpr (by simp), .inl (by simp)⟩
    · exact ⟨x, mem_dedupPrims.mpr (by simp [hm]), .inl (by simp [mem_zip_self hm])⟩
  · rcases List.mem_cons.mp (mem_dedupPrims.mp hm) with rfl | hm
    · exact ⟨a, mem_dedupPrims.mpr (by simp), .inl (by simp)⟩
    · exact ⟨y, mem_dedupPrims.mpr (by simp [hm]), .inl (by simp [mem_zip_self hm])⟩

theorem evs_refl : ∀ xs : List Value, EVs xs xs
  | [] => by simp [EVs, equiv_values]
  | x :: xs => by
    have h := evs_refl xs
    simp only [EVs, equiv_values, Bool.and_eq_true] at h ⊢
    exact ⟨Inox.Equivalent.eqv_refl x, h⟩

theorem cstep_set_head (hT : CmpTy (pCs P) (pSs P) T) {a b : Value} {xs : List Value}
    (hx : ∀ x ∈ xs, TR O P T x x) (h : CStep O P T a b) :
    CStep O P (.SetType T) (.SetV T (dedupPrims (a :: xs))) (.SetV T (dedupPrims (b :: xs))) := by
  obtain ⟨ha, hb, h⟩ := h
  refine ⟨tr_set_head hT hx ha ha ha, tr_set_head hT hx hb hb hb, ?_⟩
  rcases h with ⟨h1, h2⟩ | h
  · exact .inl ⟨tr_set_head hT hx ha hb h1, tr_set_head hT hx hb ha h2⟩
  · refine .inr (Inox.Equivalent.ev_set ?_)
    have hp : eq_prim a = eq_prim b ∧ (eq_prim a = true → a = b) := by
      have := h
      rw [EV, Inox.Equivalent.eqv_iff] at this
      cases a <;> cases b <;> simp_all [Inox.Equivalent.Inv, eq_prim]
    rw [dedupPrims, dedupPrims, ← hp.1]
    cases he : eq_prim a with
    | true => cases hp.2 he; split <;> exact evs_refl _
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, if_false]
      have h0 := evs_refl (dedupPrims xs)
      simp only [EVs, equiv_values, Bool.and_eq_true] at h0 ⊢
      exact ⟨h, h0⟩

/-- Sets of pairwise elements of one class. -/
theorem csame_set_pairs (hT : CmpTy (pCs P) (pSs P) T) : ∀ (ps : List (Value × Value))
    (acc : List Value), (∀ p ∈ ps, CSame O P T p.1 p.2) → (∀ x ∈ acc, TR O P T x x) →
      CSame O P (.SetType T) (.SetV T (dedupPrims (ps.map (·.1) ++ acc)))
        (.SetV T (dedupPrims (ps.map (·.2) ++ acc)))
  | [], acc, _, ha => .step (cstep_set_mem hT (fun x hm => ha x (by simpa using mem_dedupPrims.mp hm))
      (fun _ => Iff.rfl) (storedOk_dedup _) (storedOk_dedup _))
  | (a, b) :: ps, acc, hp, ha => by
    have hab := hp (a, b) (by simp)
    have hr : ∀ p ∈ ps, CSame O P T p.1 p.2 := fun p hm => hp p (by simp [hm])
    have h1 : ∀ x ∈ ps.map (·.1) ++ acc, TR O P T x x := fun x hm => by
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hm; exact (csame_self (hr p hm)).1
      · exact ha x hm
    have hb : ∀ x ∈ b :: acc, TR O P T x x := fun x hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (csame_self hab).2
      · exact ha x hm
    have h2 : ∀ x ∈ b :: (ps.map (·.2) ++ acc), TR O P T x x := fun x hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (csame_self hab).2
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hm; exact (csame_self (hr p hm)).2
      · exact ha x hm
    have ih := csame_set_pairs hT ps (b :: acc) hr hb
    refine .trans (gen_map (fun x => Value.SetV T (dedupPrims (x :: (ps.map (·.1) ++ acc))))
      (fun _ _ h => cstep_set_head hT h1 h) hab) (.trans (.step (cstep_set_mem hT (fun x hm => ?_)
        (fun x => ?_) (storedOk_dedup _) (storedOk_dedup _))) (.trans ih (.step (cstep_set_mem hT
          (fun x hm => ?_) (fun x => ?_) (storedOk_dedup _) (storedOk_dedup _)))))
    · rcases List.mem_cons.mp (mem_dedupPrims.mp hm) with rfl | hm
      · exact (csame_self hab).2
      · exact h1 x hm
    · simp only [mem_dedupPrims, List.mem_cons, List.mem_append]; tauto
    · refine h2 x ?_
      simp only [mem_dedupPrims, List.mem_cons, List.mem_append] at hm ⊢; tauto
    · simp only [mem_dedupPrims, List.map_cons, List.cons_append, List.mem_cons, List.mem_append]
      tauto

/-- Sets whose elements are matched, each with one of the other of the same class, are of one
class. -/
theorem csame_set (hT : CmpTy (pCs P) (pSs P) T) {t t' : Ty} {xs ys : List Value}
    (h1 : ∀ x ∈ xs, ∃ y ∈ ys, CSame O P T x y) (h2 : ∀ y ∈ ys, ∃ x ∈ xs, CSame O P T x y)
    (hx : storedOk T t xs = true) (hy : storedOk T t' ys = true) :
    CSame O P (.SetType T) (.SetV t xs) (.SetV t' ys) := by
  classical
  -- the pairs of elements of one class
  let ps := (xs.flatMap fun x => ys.map fun y => (x, y)).filter fun p => CSame O P T p.1 p.2
  have hp : ∀ {x y}, (x, y) ∈ ps ↔ (x ∈ xs ∧ y ∈ ys) ∧ CSame O P T x y := by
    intro x y; simp [ps]
  have m1 : ∀ x, x ∈ xs ↔ x ∈ dedupPrims (ps.map (·.1) ++ []) := fun x => by
    simp only [mem_dedupPrims, List.append_nil, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, hp]
    exact ⟨fun hm => let ⟨y, hy, h⟩ := h1 x hm; ⟨y, ⟨hm, hy⟩, h⟩, fun ⟨_, h, _⟩ => h.1⟩
  have m2 : ∀ y, y ∈ dedupPrims (ps.map (·.2) ++ []) ↔ y ∈ ys := fun y => by
    simp only [mem_dedupPrims, List.append_nil, List.mem_map, Prod.exists, exists_eq_right, hp]
    exact ⟨fun ⟨_, h, _⟩ => h.2, fun hm => let ⟨x, hx, h⟩ := h2 y hm; ⟨x, ⟨hx, hm⟩, h⟩⟩
  have r1 : ∀ x ∈ xs, TR O P T x x := fun x hm => let ⟨_, _, h⟩ := h1 x hm; (csame_self h).1
  have r2 : ∀ y ∈ ys, TR O P T y y := fun y hm => let ⟨_, _, h⟩ := h2 y hm; (csame_self h).2
  exact .trans (.step (cstep_set_mem hT r1 m1 hx (storedOk_dedup _)))
    (.trans (csame_set_pairs hT ps [] (fun p hm => (hp.mp hm).2) (by simp))
      (.step (cstep_set_mem hT (fun y hm => r2 y ((m2 y).mp hm)) m2 (storedOk_dedup _) hy)))

end Inox.Joined
