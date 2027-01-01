/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorMerge

@[expose] public section

/-!
# The rank of the state after a merged call

After the block of a merged call, the state that the loop stands for has the clauses of the branches with
the call replaced by its symbol `w`, and the clauses of the block after them. Its rank puts the symbols that
the block may read (`L`) first, as they were, then the symbols of the block, by the rank of the block, then
the other symbols of the branches, as they were, above all of the block.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

variable {X : Ctx}

/-! ## The clauses of the branches, with the call replaced -/

/-- The clause `y` is the clause `x` with a call replaced by the symbol `w`: the same guard, tag and head,
and it mentions only what `x` does and `w`; a clause of a symbol of `L` that is its step stays as it was. -/
structure Repl (X : Ctx) (L : native_String → Prop) (P : List (SmtTerm × SmtTerm × Tag)) (pn : List native_String)
    (w : native_String) (x y : SmtTerm × SmtTerm × Tag) : Prop where
  guard : y.1 = x.1
  tag : y.2.2 = x.2.2
  head : defName y.2.1 = defName x.2.1
  occurs : ∀ d, Occurs d y.2.1 → Occurs d x.2.1 ∨ d = w
  keep : ∀ c, defName x.2.1 = some c → L c → X.made c = true → clausesOf P c = [] → c ∉ pn → y = x

theorem forall₂_clausesOf {R : SmtTerm × SmtTerm × Tag → SmtTerm × SmtTerm × Tag → Prop}
    (hR : ∀ x y, R x y → defName y.2.1 = defName x.2.1) {c : native_String} :
    ∀ {TE TE' : List (SmtTerm × SmtTerm × Tag)}, List.Forall₂ R TE TE' →
      List.Forall₂ R (clausesOf TE c) (clausesOf TE' c)
  | [], [], .nil => .nil
  | x :: TE, y :: TE', .cons h hs => by
    have ih := forall₂_clausesOf hR (c := c) hs
    have he := hR x y h
    simp only [clausesOf, List.filter_cons, he] at ih ⊢
    split
    · exact .cons h ih
    · exact ih

theorem stepTerm_ne_eq (x : SmtTerm × SmtTerm × Tag) (a b : SmtTerm) : stepTerm x ≠ .eq a b := by
  unfold stepTerm; exact fun h => by cases h

theorem guardedSteps_imp {mk : native_String → Bool} {gs : List (SmtTerm × SmtTerm × Tag)}
    {st : native_String × SmtTerm} (h : st ∈ guardedSteps mk gs) : ∀ a b, st.2 ≠ .eq a b := by
  obtain ⟨-, x, -, hx⟩ := (mem_guardedSteps_iff _ st).mp h
  rw [hx]; exact stepTerm_ne_eq x

theorem defSteps_eq {mk : native_String → Bool} {ds : List (SmtTerm × Tag)} {st : native_String × SmtTerm}
    (h : st ∈ defSteps mk ds) : ∃ c T rhs, st.2 = .eq (.UConst c T) rhs ∧ st.1 = c := by
  obtain ⟨x, -, c, T, rhs, hxe, -, rfl⟩ := mem_defSteps h
  exact ⟨c, T, rhs, hxe, rfl⟩

section block
variable {L : native_String → Prop} {TE : List (SmtTerm × SmtTerm × Tag)} {v : St}

/-- The steps of the state of the loop, in the context of the block, of symbols that the branches don't
define, are steps of the whole state. -/
theorem steps_sub_virt {k0 : Nat} {s : St} {st : native_String × SmtTerm}
    (h : st ∈ s.clauses.steps (X.block L TE v).made) (hn : ¬ HeadOf TE st.1 ∨ ∀ a b, st.2 ≠ .imp a b) :
    st ∈ (virt k0 TE s).clauses.steps X.made := by
  rcases Clauses.mem_steps.mp h with h | ⟨h, hk⟩ | ⟨h, hk⟩
  · exact Clauses.mem_steps.mpr (.inl h)
  · obtain ⟨hm, x, hx, hst2⟩ := (mem_guardedSteps_iff _ st).mp h
    have hnh : ¬ HeadOf TE st.1 := hn.resolve_right fun h' => h' _ _ (by rw [hst2]; rfl)
    refine Clauses.mem_steps.mpr (.inr (.inl ⟨(mem_guardedSteps_iff _ st).mpr ⟨block_made_le hm, x, ?_, hst2⟩, hk⟩))
    rw [clausesOf_virt_of hnh]; exact hx
  · exact Clauses.mem_steps.mpr (.inr (.inr ⟨defSteps_mono (fun _ => block_made_le) h, hk⟩))

theorem pathSteps_eq {ps : List (SmtTerm × SmtTerm × SmtTerm × Tag)} {st : native_String × SmtTerm}
    (h : st ∈ pathSteps ps) : ∀ a b, st.2 ≠ .imp a b := by
  unfold pathSteps at h
  obtain ⟨q, -, hq⟩ := List.mem_filterMap.mp h
  cases e : nameOf q.1 with
  | none => rw [e] at hq; cases hq
  | some d => rw [e] at hq; cases hq; exact fun _ _ h => by cases h

theorem defSteps_of {mk : native_String → Bool} {ds : List (SmtTerm × Tag)} {st : native_String × SmtTerm}
    (h : st ∈ defSteps mk ds) {mk' : native_String → Bool} (hm : mk' st.1 = true) : st ∈ defSteps mk' ds := by
  obtain ⟨x, hx, c, T, rhs, hxe, -, rfl⟩ := mem_defSteps h
  unfold defSteps
  refine List.mem_filterMap.mpr ⟨x, hx, ?_⟩
  rw [hxe]; simp only at hm; simp [hm]

theorem take_of_prefix {α : Type} {l l' : List α} (h : l <+: l') {k : Nat} (hk : k ≤ l.length) :
    l'.take k = l.take k := by
  obtain ⟨t, rfl⟩ := h; exact List.take_append_of_le_length hk

/-- **The steps of the state after a block**: steps of the state before, new steps of the block, or steps
of clauses of the branches, of symbols out of `L`, whose call is replaced. -/
theorem steps_virt' {k0 : Nat} {TE' : List (SmtTerm × SmtTerm × Tag)} {w : native_String} {s s' : St}
    (hk0 : k0 ≤ s.clauses.guarded.length) (hg : s.clauses.guarded <+: s'.clauses.guarded)
    (hpn : ∀ d ∈ s.clauses.pathNames, d ∈ s'.clauses.pathNames)
    (hLc : ∀ d, L d → d ∈ s.clauses.closed)
    (hTE : List.Forall₂ (Repl X L (s.clauses.guarded.take k0) s'.clauses.pathNames w) TE TE')
    (hdn : ∀ st ∈ defSteps X.made s'.clauses.defs, st ∉ defSteps X.made s.clauses.defs → st.1 ∉ s.clauses.closed)
    {st : native_String × SmtTerm} (h : st ∈ (virt k0 TE' s').clauses.steps X.made) :
    st ∈ (virt k0 TE s).clauses.steps X.made ∨
      (st ∈ s'.clauses.steps (X.block L TE v).made ∧ st ∉ s.clauses.steps (X.block L TE v).made) ∨
      (¬ L st.1 ∧ ∃ x y, Repl X L (s.clauses.guarded.take k0) s'.clauses.pathNames w x y ∧
        (st.1, stepTerm x) ∈ (virt k0 TE s).clauses.steps X.made ∧ st.2 = stepTerm y) := by
  have hkeep : ∀ st : native_String × SmtTerm, (virt k0 TE' s').clauses.keeps st = true →
      (virt k0 TE s).clauses.keeps st = true := fun st h => Clauses.keeps_of_sub hpn h
  have hnew : st ∈ s'.clauses.steps (X.block L TE v).made → (∀ a b, st.2 ≠ .imp a b) ∨ ¬ HeadOf TE st.1 →
      st ∈ (virt k0 TE s).clauses.steps X.made ∨
      (st ∈ s'.clauses.steps (X.block L TE v).made ∧ st ∉ s.clauses.steps (X.block L TE v).made) := by
    intro h1 h2
    by_cases h3 : st ∈ s.clauses.steps (X.block L TE v).made
    · exact .inl (steps_sub_virt h3 h2.symm)
    · exact .inr ⟨h1, h3⟩
  rcases Clauses.mem_steps.mp h with h | ⟨h, hk⟩ | ⟨h, hk⟩
  · exact (hnew (Clauses.mem_steps.mpr (.inl h)) (.inl (pathSteps_eq h))).imp_right .inl
  · obtain ⟨hm, y, hy, hst2⟩ := (mem_guardedSteps_iff _ st).mp h
    have hP : s'.clauses.guarded.take k0 = s.clauses.guarded.take k0 := take_of_prefix hg hk0
    rw [clausesOf_virt, hP] at hy
    have hf := forall₂_clausesOf (fun x y h => h.head) (c := st.1) hTE
    generalize hx : clausesOf TE st.1 = lx at hf
    cases hp : clausesOf (s.clauses.guarded.take k0) st.1 with
    | cons x xs =>
      rw [hp] at hy; simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hy; subst hy
      refine .inl (Clauses.mem_steps.mpr (.inr (.inl ⟨(mem_guardedSteps_iff _ st).mpr ⟨hm, x, ?_, hst2⟩, hkeep st hk⟩)))
      rw [clausesOf_virt, hp]; rfl
    | nil =>
      rw [hp, List.nil_append] at hy
      cases hq : clausesOf TE' st.1 with
      | cons y' ys =>
        rw [hq] at hy hf; simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hy; subst hy
        cases hf with
        | @cons x _ xs _ hxy _ =>
          have hV : (st.1, stepTerm x) ∈ (virt k0 TE s).clauses.steps X.made := by
            refine Clauses.mem_steps.mpr (.inr (.inl ⟨(mem_guardedSteps_iff _ _).mpr ⟨hm, x, ?_, rfl⟩, hkeep _ hk⟩))
            rw [clausesOf_virt, hp, hx]; rfl
          by_cases hL : L st.1
          · have hdx : defName x.2.1 = some st.1 := by
              have : x ∈ clausesOf TE st.1 := by rw [hx]; exact List.mem_cons_self
              simpa using (List.mem_filter.mp this).2
            have hpn' : st.1 ∉ s'.clauses.pathNames := by simpa [Clauses.keeps, virt, Clauses.pathNames] using hk
            have := hxy.keep st.1 hdx hL hm hp hpn'
            subst this
            exact .inl (by rw [show st = (st.1, stepTerm y') from Prod.ext rfl hst2]; exact hV)
          · exact .inr (.inr ⟨hL, x, y', hxy, hV, hst2⟩)
      | nil =>
        rw [hq] at hy hf
        have hnh : ¬ HeadOf TE st.1 := by cases hf; exact fun h => h hx
        rw [List.nil_append] at hy
        refine (hnew (Clauses.mem_steps.mpr (.inr (.inl ⟨(mem_guardedSteps_iff _ st).mpr
          ⟨block_made.mpr ⟨hm, fun h => hnh h.2⟩, y, ?_, hst2⟩, hk⟩))) (.inr hnh)).imp_right .inl
        rw [← List.take_append_drop k0 s'.clauses.guarded, clausesOf_append, hP, hp, List.nil_append]; exact hy
  · by_cases hd : st ∈ defSteps X.made s.clauses.defs
    · exact .inl (Clauses.mem_steps.mpr (.inr (.inr ⟨hd, hkeep st hk⟩)))
    · have hc := hdn st h hd
      have hm' : (X.block L TE v).made st.1 = true := by
        obtain ⟨x, -, c, T, rhs, -, hmc, rfl⟩ := mem_defSteps h
        exact block_made.mpr ⟨hmc, fun h => hc (hLc _ h.1)⟩
      refine (hnew (Clauses.mem_steps.mpr (.inr (.inr ⟨defSteps_of h hm', hk⟩))) (.inl fun a b e => ?_)).imp_right .inl
      obtain ⟨c, T, rhs, he, -⟩ := defSteps_eq h
      rw [he] at e; cases e

end block

end Inox.Rules.Coverage.Gen
