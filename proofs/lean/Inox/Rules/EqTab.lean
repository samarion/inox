/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.CycleBlock
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The terms that equalities make the same, by numbers

`eqCloseLoop` follows the equalities among some literals from a term, and compares the terms of all of these
with those that it has reached, at each step. `EqTab.same` does so with a number for each term.
-/

namespace Inox.Rules

open Eo SmtEval Smtm

section
variable {α β : Type} [BEq α] [BEq β]

/-- `eqStepTerms` for any type. -/
def eqStepG (pairs : List (α × α)) (acc : List α) : List α :=
  (acc ++ pairs.flatMap fun p =>
    if acc.contains p.1 then [p.2] else if acc.contains p.2 then [p.1] else []).eraseDups

/-- `eqCloseLoop` for any type. -/
def eqCloseG (pairs : List (α × α)) : Nat → List α → List α
  | 0, acc => acc
  | n + 1, acc =>
    let next := eqStepG pairs acc
    if next.length == acc.length then acc else eqCloseG pairs n next

variable [LawfulBEq α] [LawfulBEq β]

theorem contains_map_of {f : α → β} {l : List α} {x : α} (h : ∀ y ∈ l, f y = f x → y = x) :
    (l.map f).contains (f x) = l.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨y, hy, he⟩ => h y hy he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem eraseDups_map {f : α → β} : ∀ (n : Nat) (l : List α), l.length ≤ n →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).eraseDups = l.eraseDups.map f
  | _, [], _, _ => rfl
  | n + 1, a :: l, hn, h => by
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons, List.filter_map]
    have hp : l.filter ((fun b => !b == f a) ∘ f) = l.filter fun b => !b == a := by
      refine List.filter_congr fun x hx => ?_
      simp only [Function.comp_apply]
      congr 1
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨h x (List.mem_cons_of_mem _ hx) a List.mem_cons_self, fun e => e ▸ rfl⟩
    rw [hp, eraseDups_map n _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hn))
      fun x hx y hy => h x (List.mem_cons_of_mem _ (List.mem_of_mem_filter hx)) y
        (List.mem_cons_of_mem _ (List.mem_of_mem_filter hy))]

theorem mem_eqStepG {pairs : List (α × α)} {acc : List α} {x : α} (h : x ∈ eqStepG pairs acc) :
    x ∈ acc ∨ ∃ p ∈ pairs, x = p.1 ∨ x = p.2 := by
  rcases List.mem_append.mp (List.mem_eraseDups.mp h) with h | h
  · exact .inl h
  · obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
    split at h
    · exact .inr ⟨p, hp, .inr (List.mem_singleton.mp h)⟩
    · split at h
      · exact .inr ⟨p, hp, .inl (List.mem_singleton.mp h)⟩
      · cases h

/-- Numbering the terms by `f`, which `g` undoes on those of `P`, doesn't change what is reached. -/
theorem eqCloseG_map {f : α → β} {g : β → α} {P : α → Prop} (hg : ∀ x, P x → g (f x) = x)
    {pairs : List (α × α)} (hp : ∀ p ∈ pairs, P p.1 ∧ P p.2) : ∀ (n : Nat) {acc : List α}, (∀ x ∈ acc, P x) →
      (eqCloseG (pairs.map fun p => (f p.1, f p.2)) n (acc.map f)).map g = eqCloseG pairs n acc
  | 0, acc, ha => by
    simp only [eqCloseG, List.map_map]
    exact (List.map_congr_left fun x hx => hg x (ha x hx)).trans (List.map_id _)
  | n + 1, acc, ha => by
    have inj : ∀ {x y}, P x → P y → f x = f y → x = y := fun hx hy e => by rw [← hg _ hx, e, hg _ hy]
    have hs : eqStepG (pairs.map fun p => (f p.1, f p.2)) (acc.map f) = (eqStepG pairs acc).map f := by
      unfold eqStepG
      rw [← eraseDups_map _ _ (Nat.le_refl _) ?_]
      · rw [List.map_append, List.flatMap_map, List.map_flatMap]
        refine congrArg _ (congrArg _ (List.flatMap_congr fun p hpm => ?_))
        simp only [contains_map_of fun y hy => inj (ha y hy) (hp p hpm).1,
          contains_map_of fun y hy => inj (ha y hy) (hp p hpm).2]
        split
        · rfl
        · split <;> rfl
      · have hm : ∀ x ∈ acc ++ pairs.flatMap (fun p => if acc.contains p.1 then [p.2] else
            if acc.contains p.2 then [p.1] else []), P x := fun x hx => by
          rcases mem_eqStepG (List.mem_eraseDups.mpr hx) with h | ⟨p, hpm, rfl | rfl⟩
          · exact ha x h
          · exact (hp p hpm).1
          · exact (hp p hpm).2
        exact fun x hx y hy => inj (hm x hx) (hm y hy)
    unfold eqCloseG
    simp only [hs, List.length_map]
    split
    · rw [List.map_map]
      exact (List.map_congr_left fun x hx => hg x (ha x hx)).trans (List.map_id _)
    · refine eqCloseG_map hg hp n fun x hx => ?_
      rcases mem_eqStepG hx with h | ⟨p, hpm, rfl | rfl⟩
      · exact ha x h
      · exact (hp p hpm).1
      · exact (hp p hpm).2

end

theorem eqCloseLoop_eq_G (pairs : List (SmtTerm × SmtTerm)) : ∀ n acc,
    eqCloseLoop pairs n acc = eqCloseG pairs n acc
  | 0, _ => rfl
  | n + 1, acc => by
    simp only [eqCloseLoop, eqCloseG, eqCloseLoop_eq_G pairs n]
    rfl

/-- Some pairs of terms, by numbers for the terms. -/
structure EqTab where
  terms : Array SmtTerm
  num : @Std.HashMap SmtTerm Nat smtBEq _
  pairs : List (Nat × Nat)
  /-- whether each term of the pairs has the number of its place in `terms` -/
  ok : Bool

/-- The number of `t`, or one that no term has. -/
def EqTab.at (T : EqTab) (t : SmtTerm) : Nat := T.num.getD t T.terms.size

/-- The term of a number. -/
def EqTab.term (T : EqTab) (i : Nat) : SmtTerm := T.terms.getD i .None

/-- Whether `t` has the number of its place in `terms`. -/
def EqTab.has (T : EqTab) (t : SmtTerm) : Bool :=
  let i := T.at t
  decide (i < T.terms.size) && decide (T.term i = t)

/-- The table of the pairs `ps`. -/
def eqTab (ps : List (SmtTerm × SmtTerm)) : EqTab :=
  let add := fun (q : Array SmtTerm × @Std.HashMap SmtTerm Nat smtBEq _) t =>
    if q.2.contains t then q else (q.1.push t, q.2.insert t q.1.size)
  let q := ps.foldl (fun q p => add (add q p.1) p.2) (#[], ∅)
  let T : EqTab := ⟨q.1, q.2, [], false⟩
  { T with
    pairs := ps.map fun p => (T.at p.1, T.at p.2)
    ok := ps.all fun p => T.has p.1 && T.has p.2 }

/-- `eqCloseLoop` from the term `t`, by the table of the pairs `ps`. -/
def EqTab.same (T : EqTab) (ps : List (SmtTerm × SmtTerm)) (n : Nat) (t : SmtTerm) : List SmtTerm :=
  let i := T.at t
  if T.ok then if T.term i = t then (eqCloseG T.pairs n [i]).map T.term else [t]
  else eqCloseLoop ps n [t]

/-- A term that is in none of the pairs is only the same as itself. -/
theorem eqCloseG_none {α : Type} [BEq α] [LawfulBEq α] {pairs : List (α × α)} {t : α}
    (h : ∀ p ∈ pairs, p.1 ≠ t ∧ p.2 ≠ t) : ∀ n, eqCloseG pairs n [t] = [t]
  | 0 => rfl
  | n + 1 => by
    have hs : eqStepG pairs [t] = [t] := by
      unfold eqStepG
      rw [List.flatMap_eq_nil_iff.mpr fun p hp => ?_]
      · simp [List.eraseDups_cons]
      · have h1 : [t].contains p.1 = false := by simpa using (h p hp).1
        have h2 : [t].contains p.2 = false := by simpa using (h p hp).2
        simp only [h1, h2, Bool.false_eq_true, ite_false]
    simp only [eqCloseG, hs, List.length_singleton, BEq.rfl, ite_true]

theorem eqTab_same (ps : List (SmtTerm × SmtTerm)) (n : Nat) (t : SmtTerm) :
    (eqTab ps).same ps n t = eqCloseLoop ps n [t] := by
  unfold EqTab.same
  dsimp only
  split
  · next hok =>
    have hp : ∀ p ∈ ps, (eqTab ps).term ((eqTab ps).at p.1) = p.1 ∧ (eqTab ps).term ((eqTab ps).at p.2) = p.2 :=
      fun p hp => by
        have := List.all_eq_true.mp hok p hp
        simp only [EqTab.has, Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨this.1.2, this.2.2⟩
    rw [eqCloseLoop_eq_G]
    split
    · next ht =>
      exact eqCloseG_map (f := (eqTab ps).at) (g := (eqTab ps).term)
        (P := fun x => (eqTab ps).term ((eqTab ps).at x) = x) (fun _ h => h) hp n
        (acc := [t]) fun x hx => by rw [List.mem_singleton.mp hx]; exact ht
    · next ht =>
      exact (eqCloseG_none (fun p hpm => ⟨fun e => by subst e; exact ht (hp p hpm).1,
        fun e => by subst e; exact ht (hp p hpm).2⟩) n).symm
  · rfl

/-! ## More pairs -/

/-- The table of the pairs of `base`, with others before and after them. -/
structure EqTabX where
  base : EqTab
  top : EqTab
  pairs : List (Nat × Nat)
  /-- whether each term of the pairs has a number -/
  ok : Bool

/-- The number of `t`: that in `base`, or after those the one in `top`. -/
def EqTabX.at (T : EqTabX) (t : SmtTerm) : Nat :=
  let i := T.base.at t
  if decide (i < T.base.terms.size) && decide (T.base.term i = t) then i
  else T.base.terms.size + T.top.at t

/-- The term of a number. -/
def EqTabX.term (T : EqTabX) (i : Nat) : SmtTerm :=
  if i < T.base.terms.size then T.base.term i else T.top.term (i - T.base.terms.size)

/-- The table of the pairs of `B`, with `as` before them and `bs` after them. -/
def eqTabX (B : EqTab) (as bs : List (SmtTerm × SmtTerm)) : EqTabX :=
  let T : EqTabX := ⟨B, eqTab (as ++ bs), [], false⟩
  let ns := fun (l : List (SmtTerm × SmtTerm)) => l.map fun p => (T.at p.1, T.at p.2)
  { T with
    pairs := ns as ++ (B.pairs ++ ns bs)
    ok := B.ok && (as ++ bs).all fun p => decide (T.term (T.at p.1) = p.1) && decide (T.term (T.at p.2) = p.2) }

/-- `eqCloseLoop` from the term `t`, by the table of the pairs `ps`. -/
def EqTabX.same (T : EqTabX) (ps : Unit → List (SmtTerm × SmtTerm)) (n : Nat) (t : SmtTerm) : List SmtTerm :=
  let i := T.at t
  if T.ok then if T.term i = t then (eqCloseG T.pairs n [i]).map T.term else [t]
  else eqCloseLoop (ps ()) n [t]

theorem EqTabX.at_of_has {T : EqTabX} {t : SmtTerm} (h : T.base.has t = true) :
    T.at t = T.base.at t ∧ T.term (T.at t) = t := by
  simp only [EqTab.has, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha : T.at t = T.base.at t := by
    unfold EqTabX.at
    simp [h.1, h.2]
  rw [ha, EqTabX.term, ite_eq_left h.1]
  exact ⟨rfl, h.2⟩

theorem eqTabX_same (cs as bs : List (SmtTerm × SmtTerm)) (n : Nat) (t : SmtTerm) :
    (eqTabX (eqTab cs) as bs).same (fun _ => as ++ (cs ++ bs)) n t = eqCloseLoop (as ++ (cs ++ bs)) n [t] := by
  unfold EqTabX.same
  dsimp only
  split
  · next hok =>
    generalize hT : eqTabX (eqTab cs) as bs = T at hok ⊢
    have hb : T.base = eqTab cs := by rw [← hT]; rfl
    have hat : ∀ u, T.at u = EqTabX.at ⟨eqTab cs, eqTab (as ++ bs), [], false⟩ u := by rw [← hT]; exact fun _ => rfl
    have hterm : ∀ i, T.term i = EqTabX.term ⟨eqTab cs, eqTab (as ++ bs), [], false⟩ i := by
      rw [← hT]; exact fun _ => rfl
    have hk : (eqTab cs).ok = true ∧ ∀ p ∈ as ++ bs, T.term (T.at p.1) = p.1 ∧ T.term (T.at p.2) = p.2 := by
      rw [← hT] at hok
      simp only [eqTabX, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
      simp only [hat, hterm]
      exact hok
    have hc : ∀ p ∈ cs, (eqTab cs).has p.1 = true ∧ (eqTab cs).has p.2 = true := fun p hp => by
      have := List.all_eq_true.mp hk.1 p hp
      simp only [Bool.and_eq_true] at this
      exact this
    have hp : ∀ p ∈ as ++ (cs ++ bs), T.term (T.at p.1) = p.1 ∧ T.term (T.at p.2) = p.2 := fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · exact hk.2 p (List.mem_append_left _ hp)
      rcases List.mem_append.mp hp with hp | hp
      · exact ⟨(T.at_of_has (hb ▸ (hc p hp).1)).2, (T.at_of_has (hb ▸ (hc p hp).2)).2⟩
      · exact hk.2 p (List.mem_append_right _ hp)
    have hps : T.pairs = (as ++ (cs ++ bs)).map fun p => (T.at p.1, T.at p.2) := by
      have h : T.pairs = (as.map fun p => (T.at p.1, T.at p.2)) ++
          ((eqTab cs).pairs ++ bs.map fun p => (T.at p.1, T.at p.2)) := by
        simp only [hat]
        rw [← hT]
        rfl
      rw [h, List.map_append, List.map_append]
      refine congrArg _ (congrArg (· ++ _) ?_)
      exact List.map_congr_left fun p hp => by
        rw [(T.at_of_has (hb ▸ (hc p hp).1)).1, (T.at_of_has (hb ▸ (hc p hp).2)).1, hb]
        rfl
    rw [eqCloseLoop_eq_G, hps]
    split
    · next ht =>
      exact eqCloseG_map (f := T.at) (g := T.term) (P := fun x => T.term (T.at x) = x) (fun _ h => h) hp n
        (acc := [t]) fun x hx => by rw [List.mem_singleton.mp hx]; exact ht
    · next ht =>
      exact (eqCloseG_none (fun p hpm => ⟨fun e => by subst e; exact ht (hp p hpm).1,
        fun e => by subst e; exact ht (hp p hpm).2⟩) n).symm
  · rfl

end Inox.Rules
