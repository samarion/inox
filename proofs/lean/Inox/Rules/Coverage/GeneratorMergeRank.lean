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

/-- **A new step is of a symbol of no stored meaning.** -/
theorem Grows.new_step_head {k : Nat} {s s' : St} (g : Grows X k s s') {st : native_String × SmtTerm}
    (h : st ∈ s'.clauses.steps X.made) (hn : st ∉ s.clauses.steps X.made) : st.1 ∉ s.clauses.closed := by
  have hkeep : ∀ st : native_String × SmtTerm, s'.clauses.keeps st = true → s.clauses.keeps st = true :=
    fun st h => Clauses.keeps_of_sub g.paths h
  rcases Clauses.mem_steps.mp h with h | ⟨h, hk⟩ | ⟨h, hk⟩
  · unfold pathSteps at h
    obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.mp h
    cases e : nameOf q.1 with
    | none => rw [e] at hqe; cases hqe
    | some d =>
      rw [e] at hqe; cases hqe
      refine g.news.paths q hq (fun hq' => hn (Clauses.mem_steps.mpr (.inl ?_))) d e
      unfold pathSteps; exact List.mem_filterMap.mpr ⟨q, hq', by rw [e]; rfl⟩
  · intro hc
    have hl : st.1 ∈ s'.clauses.lhs X.made := List.mem_map_of_mem h
    have hpn : st.1 ∉ s'.clauses.pathNames := by simpa [Clauses.keeps] using hk
    obtain ⟨-, hne⟩ := mem_lhs_iff.mp (g.lhsClosed _ hl hc hpn)
    obtain ⟨hm, x, hx, hst2⟩ := (mem_guardedSteps_iff _ st).mp h
    obtain ⟨t, ht⟩ := g.guarded
    rw [← ht, clausesOf_append] at hx
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
    rw [hy] at hx; simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx; subst hx
    exact hn (Clauses.mem_steps.mpr (.inr (.inl ⟨(mem_guardedSteps_iff _ st).mpr ⟨hm, y, by rw [hy]; rfl, hst2⟩,
      hkeep st hk⟩)))
  · exact g.news.defs st h fun h' => hn (Clauses.mem_steps.mpr (.inr (.inr ⟨h', hkeep st hk⟩)))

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

theorem occurs_stepTerm_repl {P : List (SmtTerm × SmtTerm × Tag)} {pn : List native_String} {w : native_String}
    {x y : SmtTerm × SmtTerm × Tag} (h : Repl X L P pn w x y) {d : native_String} (ho : Occurs d (stepTerm y)) :
    Occurs d (stepTerm x) ∨ d = w := by
  unfold stepTerm at ho ⊢
  rw [h.guard, h.tag] at ho
  rcases occurs_imp ho with ho | ho
  · exact .inl (by simp only [Occurs, mentionsName, Bool.or_eq_true] at ho ⊢; exact .inl ho)
  · rcases h.occurs d ho with ho | ho
    · exact .inl (by simp only [Occurs, mentionsName, Bool.or_eq_true] at ho ⊢; exact .inr ho)
    · exact .inr ho

theorem closed_prefix {c c' : Clauses} (h : c.meanings <+: c'.meanings) {d : native_String} (hd : d ∈ c.closed) :
    d ∈ c'.closed := by
  obtain ⟨t, ht⟩ := h
  simp only [Clauses.closed, ← ht, List.filterMap_append, List.mem_append]; exact .inl hd

theorem closedTake_prefix {c c' : Clauses} (h : c.meanings <+: c'.meanings) {i : Nat} (hi : i ≤ c.meanings.length) :
    closedTake c' i = closedTake c i := by
  obtain ⟨t, ht⟩ := h
  simp only [closedTake, ← ht, List.take_append_of_le_length hi]

theorem closed_sub_closedTake {c c' : Clauses} (h : c.meanings <+: c'.meanings) {i : Nat} (hi : c.meanings.length ≤ i)
    {d : native_String} (hd : d ∈ c.closed) : d ∈ closedTake c' i := by
  obtain ⟨t, ht⟩ := h
  simp only [closedTake, ← ht, List.take_append, List.filterMap_append, List.mem_append]
  left; rw [List.take_of_length_le hi]; exact hd

open Classical in
/-- The rank of the state after a block: the symbols of `L` first, as they were; those of the block, by the
rank `ρk` of the block, above `B`; the other symbols of the state before the block above the block, as they
were; the rest on top. -/
noncomputable def spliceRank (X : Ctx) (L : native_String → Prop) (s s' : St) (ρ ρk : native_String → Nat)
    (B Bk : Nat) (d : native_String) : Nat :=
  if L d then ρ d
  else if d ∈ s.clauses.closed ∧ X.hid d = false then B + Bk + ρ d
  else if d ∈ s'.clauses.closed ∧ X.hid d = false then B + ρk d
  else 2 * B + Bk

set_option maxHeartbeats 800000 in
/-- **The rank of the state after a block**: the state that the loop stands for after the block of a
merged call is ranked by `spliceRank`. -/
theorem rankOk_splice {k0 : Nat} {TE' : List (SmtTerm × SmtTerm × Tag)} {w : native_String} {s s' : St}
    {ρ ρk : native_String → Nat} {B Bk : Nat}
    (hk0 : k0 ≤ s.clauses.guarded.length) (hg : s.clauses.guarded <+: s'.clauses.guarded)
    (hpn : ∀ d ∈ s.clauses.pathNames, d ∈ s'.clauses.pathNames)
    (hTE : List.Forall₂ (Repl X L (s.clauses.guarded.take k0) s'.clauses.pathNames w) TE TE')
    (hdn : ∀ st ∈ defSteps X.made s'.clauses.defs, st ∉ defSteps X.made s.clauses.defs → st.1 ∉ s.clauses.closed)
    (hV : Inv2 X (virt k0 TE s)) (hρ : RankOk X.made X.hid (virt k0 TE s).clauses ρ B)
    (hF : Frozen X L (virt k0 TE s))
    (hk : RankOk (X.block L TE (virt k0 TE s)).made (X.block L TE (virt k0 TE s)).hid s'.clauses ρk Bk)
    (hm : s.clauses.meanings <+: s'.clauses.meanings)
    (hnewc : ∀ d ∈ s'.clauses.closed, d ∉ s.clauses.closed → ∃ n, X.idx d = some n ∧ s.next ≤ n)
    (hsupp : ∀ st ∈ s'.clauses.steps (X.block L TE (virt k0 TE s)).made,
      st ∉ s.clauses.steps (X.block L TE (virt k0 TE s)).made → ∀ d, (X.block L TE (virt k0 TE s)).made d = true →
        d ≠ st.1 → Occurs d st.2 → d ∈ s'.clauses.closed ∧ (X.block L TE (virt k0 TE s)).hid d = false)
    (hheads : ∀ st ∈ s'.clauses.steps (X.block L TE (virt k0 TE s)).made,
      st ∉ s.clauses.steps (X.block L TE (virt k0 TE s)).made → st.1 ∉ s.clauses.closed)
    (hw : w ∈ s'.clauses.closed) (hwn : w ∉ s.clauses.closed) (hwh : X.hid w = false) :
    RankOk X.made X.hid (virt k0 TE' s').clauses (spliceRank X L s s' ρ ρk B Bk) (2 * B + Bk) := by
  set X' := X.block L TE (virt k0 TE s) with hX'
  set ρ' := spliceRank X L s s' ρ ρk B Bk with hρ'
  have hLc : ∀ d, L d → d ∈ s.clauses.closed ∧ X.hid d = false := hF.closed
  have hss : ∀ d ∈ s.clauses.closed, d ∈ s'.clauses.closed := fun d h => closed_prefix hm h
  have hcl' : (virt k0 TE' s').clauses.closed = s'.clauses.closed := rfl
  -- the values of the rank
  have vL : ∀ d, L d → ρ' d = ρ d := fun d h => by simp [hρ', spliceRank, h]
  have v2 : ∀ d, ¬ L d → d ∈ s.clauses.closed → X.hid d = false → ρ' d = B + Bk + ρ d := fun d h1 h2 h3 => by
    simp [hρ', spliceRank, h1, h2, h3]
  have v3 : ∀ d, d ∉ s.clauses.closed → d ∈ s'.clauses.closed → X.hid d = false → ρ' d = B + ρk d := fun d h1 h2 h3 => by
    have : ¬ L d := fun h => h1 (hLc d h).1
    simp [hρ', spliceRank, this, h1, h2, h3]
  have v4 : ∀ d, d ∉ s'.clauses.closed ∨ X.hid d = true → ρ' d = 2 * B + Bk := fun d h => by
    have h1 : ¬ L d := fun hL => by
      rcases h with h | h
      · exact h (hss d (hLc d hL).1)
      · rw [(hLc d hL).2] at h; cases h
    have h2 : ¬ (d ∈ s.clauses.closed ∧ X.hid d = false) := fun ⟨a, b⟩ => by
      rcases h with h | h
      · exact h (hss d a)
      · rw [b] at h; cases h
    have h3 : ¬ (d ∈ s'.clauses.closed ∧ X.hid d = false) := fun ⟨a, b⟩ => by
      rcases h with h | h
      · exact h a
      · rw [b] at h; cases h
    simp only [hρ', spliceRank, h1, h2, h3, ↓reduceIte]
  -- the fresh symbols of the block aren't hidden in the block
  have hfresh : ∀ d ∈ s'.clauses.closed, d ∉ s.clauses.closed → X.hid d = false → X'.hid d = false := by
    intro d hd hn hh
    obtain ⟨n, hi, hle⟩ := hnewc d hd hn
    cases e : X'.hid d
    · rfl
    · rcases block_hid.mp e with e | ⟨-, e | e⟩
      · rw [hh] at e; cases e
      · exact absurd e hn
      · have := e n hi; have : (virt k0 TE s).next = s.next := rfl; omega
  have hkb : ∀ d ∈ s'.clauses.closed, d ∉ s.clauses.closed → X.hid d = false → ρk d < Bk :=
    fun d hd hn hh => hk.bound d hd (hfresh d hd hn hh)
  have hbound : ∀ d ∈ s'.clauses.closed, X.hid d = false → ρ' d < 2 * B + Bk := by
    intro d hd hh
    by_cases hL : L d
    · rw [vL d hL]; have := hρ.bound d (hLc d hL).1 (hLc d hL).2; omega
    by_cases hc : d ∈ s.clauses.closed
    · rw [v2 d hL hc hh]; have := hρ.bound d hc hh; omega
    · rw [v3 d hc hd hh]; have := hkb d hd hc hh; omega
  -- a step of the state before has a head made before, so that one of no stored meaning stays so
  have hold : ∀ st ∈ (virt k0 TE s).clauses.steps X.made, st.1 ∉ s.clauses.closed → st.1 ∉ s'.clauses.closed := by
    intro st hst hn hc
    obtain ⟨n, hi, hle⟩ := hnewc _ hc hn
    have := hV.step_idx hst hi; have : (virt k0 TE s).next = s.next := rfl; omega
  -- what reads a step of the state before, of a symbol out of `L`
  have hstep1 : ∀ c, ¬ L c → X.hid c = false → (∃ t, (c, t) ∈ (virt k0 TE s).clauses.steps X.made) →
      B + Bk ≤ ρ' c := by
    intro c hL hh ⟨t, ht⟩
    by_cases hc : c ∈ s.clauses.closed
    · rw [v2 c hL hc hh]; omega
    · rw [v4 c (.inl (hold _ ht hc))]; omega
  have hstep2 : ∀ c, ¬ L c → X.hid c = false → (∃ t, (c, t) ∈ (virt k0 TE s).clauses.steps X.made) →
      ∀ d, ρ d < ρ c → ρ' d < ρ' c := by
    intro c hL hh ⟨t, ht⟩ d hd
    by_cases hc : c ∈ s.clauses.closed
    · have hb := hρ.bound c hc hh
      obtain ⟨hdc, hdh⟩ := hρ.closed_of_lt (Nat.lt_of_lt_of_le hd (Nat.le_of_lt hb))
      rw [v2 c hL hc hh]
      by_cases hLd : L d
      · rw [vL d hLd]; omega
      · rw [v2 d hLd hdc hdh]; omega
    · have hc' := hold _ ht hc
      rw [v4 c (.inl hc')]
      have hρc : ρ c = B := hρ.top c (.inl hc)
      obtain ⟨hdc, hdh⟩ := hρ.closed_of_lt (by rw [← hρc]; exact hd)
      exact hbound d (hss d hdc) hdh
  refine ⟨hbound, v4, fun st hst hh d hd hne ho => ?_, fun i hi s0 hs0 hn hh d hd hne ho => ?_⟩
  · rcases steps_virt' (v := virt k0 TE s) hk0 hg hpn (fun d h => (hLc d h).1) hTE hdn hst with
      hst' | ⟨hst', hnew⟩ | ⟨hL, x, y, hxy, hx, hy⟩
    · have hlt := hρ.steps st hst' hh d hd hne ho
      by_cases hL : L st.1
      · rw [vL _ hL, vL d (hF.steps st hst' hL d hd hne ho)]; exact hlt
      · exact hstep2 st.1 hL hh ⟨_, hst'⟩ d hlt
    · have hc := hheads st hst' hnew
      have hLs : ¬ L st.1 := fun h => hc (hLc _ h).1
      have hge : B ≤ ρ' st.1 := by
        by_cases hc' : st.1 ∈ s'.clauses.closed
        · rw [v3 _ hc hc' hh]; omega
        · rw [v4 _ (.inl hc')]; omega
      by_cases hdm : X'.made d = true
      · by_cases hh' : X'.hid st.1 = false
        · have hlt := hk.steps st hst' hh' d hdm hne ho
          by_cases hLd : L d
          · rw [vL d hLd]; have := hρ.bound d (hLc d hLd).1 (hLc d hLd).2; omega
          · have hlt' : ρk d < Bk := Nat.lt_of_lt_of_le hlt (hk.le _)
            obtain ⟨hdc, hdh⟩ := hk.closed_of_lt hlt'
            have hdn : d ∉ s.clauses.closed := fun h => by
              have := (block_hid_false hdh).2
              rcases this with h' | ⟨h', -⟩
              · exact hLd h'
              · exact h' h
            rw [v3 d hdn hdc (block_hid_false hdh).1]
            by_cases hc' : st.1 ∈ s'.clauses.closed
            · rw [v3 _ hc hc' hh]; omega
            · rw [v4 _ (.inl hc')]; omega
        · -- a hidden symbol of the block, made before: its meaning isn't stored after either
          have hh1 : X'.hid st.1 = true := by cases e : X'.hid st.1 <;> simp_all
          have hi : ∀ n, X.idx st.1 = some n → n < s.next := by
            rcases block_hid.mp hh1 with e | ⟨-, e | e⟩
            · rw [hh] at e; cases e
            · exact absurd e hc
            · exact e
          have hc' : st.1 ∉ s'.clauses.closed := fun h' => by
            obtain ⟨n, hn, hle⟩ := hnewc _ h' hc
            have := hi n hn; omega
          rw [v4 _ (.inl hc')]
          obtain ⟨hdc, hdh⟩ := hsupp st hst' hnew d hdm hne ho
          exact hbound d hdc (block_hid_false hdh).1
      · have hLd : L d := by
          by_contra hLd
          exact hdm (block_made.mpr ⟨hd, fun h => hLd h.1⟩)
        rw [vL d hLd]; have := hρ.bound d (hLc d hLd).1 (hLc d hLd).2; omega
    · rw [hy] at ho
      rcases occurs_stepTerm_repl hxy ho with ho | rfl
      · exact hstep2 st.1 hL hh ⟨_, hx⟩ d (hρ.steps _ hx hh d hd hne ho)
      · have h1 := hstep1 st.1 hL hh ⟨_, hx⟩
        rw [v3 d hwn hw hwh]; have := hkb d hw hwn hwh; omega
  · have hi' : i < s'.clauses.meanings.length := hi
    by_cases hlt : i < s.clauses.meanings.length
    · have he : s'.clauses.meanings[i] = s.clauses.meanings[i] := (hm.getElem hlt).symm
      have hs0' : nameOf (virt k0 TE s).clauses.meanings[i].1 = some s0 := by
        show nameOf s.clauses.meanings[i].1 = some s0; rw [← he]; exact hs0
      have hn' : s0 ∉ closedTake (virt k0 TE s).clauses i := by
        show s0 ∉ closedTake s.clauses i; rw [← closedTake_prefix hm (Nat.le_of_lt hlt)]; exact hn
      have ho' : Occurs d (virt k0 TE s).clauses.meanings[i].2 := by
        show Occurs d s.clauses.meanings[i].2; rw [← he]; exact ho
      have hlt' := hρ.firsts i hlt s0 hs0' hn' hh d hd hne ho'
      have hc : s0 ∈ s.clauses.closed := mem_closed_of_nameOf (c := (virt k0 TE s).clauses) hlt hs0'
      by_cases hL : L s0
      · rw [vL _ hL, vL d (hF.firsts i hlt s0 hs0' hn' hL d hd hne ho')]; exact hlt'
      · have hb := hρ.bound s0 hc hh
        obtain ⟨hdc, hdh⟩ := hρ.closed_of_lt (Nat.lt_of_lt_of_le hlt' (Nat.le_of_lt hb))
        rw [v2 s0 hL hc hh]
        by_cases hLd : L d
        · rw [vL d hLd]; omega
        · rw [v2 d hLd hdc hdh]; omega
    · have hc : s0 ∉ s.clauses.closed := fun h => hn (closed_sub_closedTake hm (by omega) h)
      have hc' : s0 ∈ s'.clauses.closed := mem_closed_of_nameOf (c := s'.clauses) hi' hs0
      have hh' := hfresh s0 hc' hc hh
      rw [v3 s0 hc hc' hh]
      by_cases hdm : X'.made d = true
      · have hlt' := hk.firsts i hi' s0 hs0 hn hh' d hdm hne ho
        by_cases hLd : L d
        · rw [vL d hLd]; have := hρ.bound d (hLc d hLd).1 (hLc d hLd).2; omega
        · have hlt'' : ρk d < Bk := Nat.lt_of_lt_of_le hlt' (hk.le _)
          obtain ⟨hdc, hdh⟩ := hk.closed_of_lt hlt''
          have hdn : d ∉ s.clauses.closed := fun h => by
            rcases (block_hid_false hdh).2 with h' | ⟨h', -⟩
            · exact hLd h'
            · exact h' h
          rw [v3 d hdn hdc (block_hid_false hdh).1]; omega
      · have hLd : L d := by
          by_contra hLd
          exact hdm (block_made.mpr ⟨hd, fun h => hLd h.1⟩)
        rw [vL d hLd]; have := hρ.bound d (hLc d hLd).1 (hLc d hLd).2; omega

end block

end Inox.Rules.Coverage.Gen
