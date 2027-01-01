/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorMergePairs

@[expose] public section

/-!
# One merged pair keeps the invariant of the merge loop

- After the block of a merged pair, the symbols frozen before, and those whose meaning the block stores,
  are frozen (`frozen_virt'`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

variable {X : Ctx} {L : native_String → Prop} {TE : List (SmtTerm × SmtTerm × Tag)}

/-- What a new step of the block, or a new meaning, reads, in the context of the block, is frozen or closed in
the block. -/
theorem block_read {v s' : St} {d : native_String} (hm : X.made d = true)
    (h : (X.block L TE v).made d = true → d ∈ s'.clauses.closed ∧ (X.block L TE v).hid d = false) :
    L d ∨ (d ∈ s'.clauses.closed ∧ d ∉ v.clauses.closed ∧ X.hid d = false) := by
  by_cases hL : L d
  · exact .inl hL
  have hm' : (X.block L TE v).made d = true := block_made.mpr ⟨hm, fun h => hL h.1⟩
  obtain ⟨hc, hh⟩ := h hm'
  obtain ⟨hh, hL'⟩ := block_hid_false hh
  rcases hL' with hL' | ⟨hn, -⟩
  · exact absurd hL' hL
  · exact .inr ⟨hc, hn, hh⟩

/-- **After the block of a merged pair, the symbols frozen before and those closed in the block are
frozen.** -/
theorem frozen_virt' {k0 : Nat} {TE' : List (SmtTerm × SmtTerm × Tag)} {w : native_String} {s s' : St}
    (hk0 : k0 ≤ s.clauses.guarded.length)
    (hV : Inv2 X (virt k0 TE s)) (hF : Frozen X L (virt k0 TE s))
    (hg : Grows (X.block L TE (virt k0 TE s)) s.next s s')
    (hm : s.clauses.meanings <+: s'.clauses.meanings)
    (hnewc : ∀ d ∈ s'.clauses.closed, d ∉ s.clauses.closed → ∃ n, X.idx d = some n ∧ s.next ≤ n)
    (hdn : ∀ st ∈ defSteps X.made s'.clauses.defs, st ∉ defSteps X.made s.clauses.defs → st.1 ∉ s.clauses.closed)
    (hTE : List.Forall₂ (Repl X L (s.clauses.guarded.take k0) TE s'.clauses.pathNames w) TE TE') :
    Frozen X (fun d => L d ∨ (d ∈ s'.clauses.closed ∧ d ∉ s.clauses.closed ∧ X.hid d = false))
      (virt k0 TE' s') := by
  have hLc : ∀ d, L d → d ∈ s.clauses.closed := fun d h => (hF.closed d h).1
  have hnew : ∀ {d}, d ∉ s.clauses.closed → ∀ {st : native_String × SmtTerm},
      st ∈ (virt k0 TE s).clauses.steps X.made → st.1 = d → d ∈ s'.clauses.closed → False := by
    intro d hd st hst he hc
    obtain ⟨n, hi, hn⟩ := hnewc d hc hd
    have := hV.step_idx hst (he ▸ hi)
    have : (virt k0 TE s).next = s.next := rfl
    omega
  refine ⟨fun d h => ?_, fun st hst hL d hd hne ho => ?_, fun i hi s0 hs0 hn hL d hd hne ho => ?_⟩
  · rcases h with h | ⟨h1, _, h3⟩
    · have := hF.closed d h
      exact ⟨closed_prefix hm this.1, this.2⟩
    · exact ⟨h1, h3⟩
  · rcases steps_virt' hk0 hg.guarded hg.paths hLc hTE hdn hst with h | ⟨h, hn⟩ | ⟨hnL, x, y, -, hx, -⟩
    · rcases hL with hL | ⟨hc, hn, -⟩
      · exact .inl (hF.steps st h hL d hd hne ho)
      · exact (hnew hn h rfl hc).elim
    · exact block_read hd fun hm' => hg.news.support st h hn d hm' hne ho
    · rcases hL with hL | ⟨hc, hn, -⟩
      · exact absurd hL hnL
      · exact (hnew hn hx rfl hc).elim
  · have hi' : i < s'.clauses.meanings.length := hi
    by_cases hlt : i < s.clauses.meanings.length
    · have he : s'.clauses.meanings[i] = s.clauses.meanings[i] := (hm.getElem hlt).symm
      have hs0' : nameOf s.clauses.meanings[i].1 = some s0 := by rw [← he]; exact hs0
      have hsc : s0 ∈ s.clauses.closed := mem_closed_of_nameOf hlt hs0'
      rcases hL with hL | ⟨-, hn', -⟩
      · have hn2 : s0 ∉ closedTake (virt k0 TE s).clauses i := by
          have := closedTake_prefix (c := s.clauses) (c' := s'.clauses) hm (Nat.le_of_lt hlt)
          intro h; exact hn (by show s0 ∈ closedTake s'.clauses i; rw [this]; exact h)
        exact .inl (hF.firsts i hlt s0 hs0' hn2 hL d hd hne (by show Occurs d s.clauses.meanings[i].2; rw [← he]; exact ho))
      · exact absurd hsc hn'
    · have hnm : s'.clauses.meanings[i] ∉ s.clauses.meanings := by
        intro hmem
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmem
        have hsc : s0 ∈ s.clauses.closed := List.mem_filterMap.mpr ⟨_, hmem, hs0⟩
        exact hn (closed_sub_closedTake (c := s.clauses) (c' := s'.clauses) hm (by omega) hsc)
      exact block_read hd fun hm' => hg.news.msupport _ (List.getElem_mem hi') hnm d hm'
        (by show nameOf s'.clauses.meanings[i].1 ≠ some d; rw [show nameOf s'.clauses.meanings[i].1 = some s0 from hs0]
            exact fun h => hne (Option.some.inj h).symm) ho

/-! ## Replaced terms -/

theorem withArgsOf_args' (t : SmtTerm) : withArgsOf t (argsOf t) = t := by
  cases t <;> rfl

/-- What a term with an occurrence of `a` mentions, `a` does. -/
theorem occurs_of_occursT {a : SmtTerm} {d : native_String} :
    ∀ {n : Nat} {t : SmtTerm}, occursT a n t = true → Occurs d a → Occurs d t
  | 0, _, h, _ => by simp [occursT] at h
  | n + 1, t, h, ho => by
    rw [occursT_succ] at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [eq_of_beq h]; exact ho
    · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp h
      exact mentionsName_of_arg hs (occurs_of_occursT h ho)

/-- A term in which something was replaced by `w` mentions `w`. -/
theorem occurs_replaceT_ne {a : SmtTerm} {w : native_String} {T : SmtType} :
    ∀ {n : Nat} {t : SmtTerm}, replaceT a (.UConst w T) n t ≠ t → Occurs w (replaceT a (.UConst w T) n t)
  | 0, _, h => absurd rfl h
  | n + 1, t, h => by
    rw [replaceT_succ] at h ⊢
    by_cases hta : t = a
    · simp only [hta, ↓reduceIte]; simp [Occurs, mentionsName]
    · simp only [hta, ↓reduceIte] at h ⊢
      have hl : ((argsOf t).map (replaceT a (.UConst w T) n)).length = (argsOf t).length := by simp
      by_cases h0 : argsOf t = []
      · rw [withArgsOf_of_nil _ _ h0] at h; exact absurd rfl h
      have hne : ∃ s ∈ argsOf t, replaceT a (.UConst w T) n s ≠ s := by
        by_contra hc
        simp only [not_exists, not_and, Decidable.not_not] at hc
        apply h
        rw [List.map_congr_left hc, List.map_id', withArgsOf_args']
      obtain ⟨s, hs, hsn⟩ := hne
      have h0' : argsOf (withArgsOf t ((argsOf t).map (replaceT a (.UConst w T) n))) ≠ [] := by
        rw [argsOf_withArgsOf _ _ hl]; simpa using h0
      unfold Occurs
      rw [mentionsName_eq_any h0', argsOf_withArgsOf _ _ hl, List.any_map]
      exact List.any_eq_true.mpr ⟨s, hs, occurs_replaceT_ne hsn⟩

/-- A pending call with something replaced by `w` doesn't occur in a term that doesn't mention `w`, where the
call didn't. -/
theorem occursT_replaced {a b t : SmtTerm} {w : native_String} {T : SmtType} {n m : Nat} (hb : occursT b n t = false)
    (hw : ¬ Occurs w t) : occursT (replaceT a (.UConst w T) m b) n t = false := by
  by_cases he : replaceT a (.UConst w T) m b = b
  · rw [he]; exact hb
  · cases e : occursT (replaceT a (.UConst w T) m b) n t
    · rfl
    · exact absurd (occurs_of_occursT e (occurs_replaceT_ne he)) hw

/-- The function of a replaced term is that of the term, or the symbol it is replaced by. -/
theorem occurs_spineOf_replaceT {a : SmtTerm} {w : native_String} {T : SmtType} {d : native_String} :
    ∀ {n : Nat} {t : SmtTerm}, Occurs d (spineOf (replaceT a (.UConst w T) n t)).1 → Occurs d (spineOf t).1 ∨ d = w
  | 0, _, h => .inl h
  | n + 1, t, h => by
    rw [replaceT_succ] at h
    by_cases hta : t = a
    · simp only [hta, ↓reduceIte] at h
      exact .inr (occurs_uconst h)
    · simp only [hta, ↓reduceIte] at h
      by_cases happ : ∃ f x, t = .Apply f x
      · obtain ⟨f, x, rfl⟩ := happ
        exact occurs_spineOf_replaceT (n := n) (t := f) h
      · have hna : ∀ f x, t ≠ .Apply f x := fun f x e => happ ⟨f, x, e⟩
        rw [spineOf_of_not_apply (withArgsOf_not_apply _ hna)] at h
        rw [spineOf_of_not_apply hna]
        exact occurs_replaceT (a := a) (n := n + 1) (by rw [replaceT_succ]; simp only [hta, ↓reduceIte]; exact h)

/-- The symbols of the guarded clauses before and after a block, with the clauses of the branches replaced. -/
theorem lhs_virt' {R : SmtTerm × SmtTerm × Tag → SmtTerm × SmtTerm × Tag → Prop}
    (hR : ∀ x y, R x y → defName y.2.1 = defName x.2.1) {mk : native_String → Bool} {k0 : Nat}
    {TE' : List (SmtTerm × SmtTerm × Tag)} {s s' : St} (hk0 : k0 ≤ s.clauses.guarded.length)
    (hg : s.clauses.guarded <+: s'.clauses.guarded) (h : List.Forall₂ R TE TE') {d : native_String}
    (hd : d ∈ (virt k0 TE s).clauses.lhs mk) : d ∈ (virt k0 TE' s').clauses.lhs mk := by
  rw [mem_lhs_iff, clausesOf_virt] at hd ⊢
  refine ⟨hd.1, fun he => hd.2 ?_⟩
  have hP : s'.clauses.guarded.take k0 = s.clauses.guarded.take k0 := take_of_prefix hg hk0
  have hl := (forall₂_clausesOf hR (c := d) h).length_eq
  obtain ⟨t, ht⟩ := hg
  have hD : s'.clauses.guarded.drop k0 = s.clauses.guarded.drop k0 ++ t := by
    rw [← ht, List.drop_append_of_le_length hk0]
  rw [hP, hD, clausesOf_append] at he
  simp only [List.append_eq_nil_iff] at he ⊢
  exact ⟨⟨he.1.1, List.eq_nil_of_length_eq_zero (by rw [hl, he.1.2]; rfl)⟩, he.2.1⟩

/-! ## The invariant of the merge loop -/

/-- **The invariant of the merge loop**, from the state `s6` before the branches, whose guarded clauses are
`s6.clauses.guarded` (before the branches: `P`), and `s10` after them, at the state `s` of the loop, whose
guarded clauses are `P` and the blocks of the merged pairs so far, with the clauses `T` and `E` of the
branches so far, the pairs `rest` still to merge, and the merged blockers `mb`. The state that the loop
stands for is `virt k0 (T ++ E) s`: its guarded clauses are `P`, the branches, then the blocks. `Fz` are the
frozen symbols: those before the branches, those closed in the blocks, and those that the blocks read. -/
structure LoopInv (X : Ctx) (kk : Nat) (s6 s10 : St) (PT PE : SmtTerm → Prop) (Fz : native_String → Prop)
    (rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))) (mb : List (List SmtTerm × SmtTerm))
    (T E : List (SmtTerm × SmtTerm × Tag)) (s : St) : Prop where
  take : s.clauses.guarded.take s6.clauses.guarded.length = s6.clauses.guarded
  inv : Inv2 X (virt s6.clauses.guarded.length (T ++ E) s)
  grows : Grows X kk s6 (virt s6.clauses.guarded.length (T ++ E) s)
  next : s10.next ≤ s.next
  mono : s10.clauses.meanings <+: s.clauses.meanings
  pathsMono : ∀ d ∈ s10.clauses.pathNames, d ∈ s.clauses.pathNames
  lhsMono : ∀ d ∈ s10.clauses.lhs X.made, d ∈ (virt s6.clauses.guarded.length (T ++ E) s).clauses.lhs X.made
  frozen : Frozen X Fz (virt s6.clauses.guarded.length (T ++ E) s)
  pre : ∀ d ∈ s6.clauses.closed, X.hid d = false → Fz d
  blocks : ∀ d ∈ s.clauses.closed, d ∉ s10.clauses.closed → X.hid d = false → Fz d
  fresh : ∀ d ∈ s.clauses.closed, d ∉ s6.clauses.closed → ∀ n, X.idx d = some n → s6.next ≤ n
  builds : ∀ x ∈ s.builds, Free (Outside X Fz) x.2
  reads : ∀ x ∈ s.reads, Free (Outside X Fz) x.2
  calls : ∀ x ∈ s.clauses.guarded, hiddenTag x.2.2 = false → ∀ u, SubT u x.2.1 → X.isCall u = true →
    Free (Outside X Fz) u
  guards : ∀ x ∈ s.clauses.guarded, Free (Outside X Fz) x.1
  /-- the step of a frozen symbol of the branches has none of the calls still to merge -/
  pend : ∀ c, Fz c → c ∉ s6.clauses.closed → X.made c = true → clausesOf s6.clauses.guarded c = [] →
    c ∉ s.clauses.pathNames → ∀ x, (clausesOf (T ++ E) c).head? = some x → hiddenTag x.2.2 = false →
    ∀ y ∈ rest, occursT y.1.1 1000 x.2.1 = false ∧ occursT y.2.1 1000 x.2.1 = false
  /-- a clause of the branches of a symbol before them is not its step -/
  preHeads : ∀ x ∈ T ++ E, ∀ c, defName x.2.1 = some c → X.made c = true → c ∈ s6.clauses.closed →
    clausesOf s6.clauses.guarded c ≠ [] ∨ c ∈ s10.clauses.pathNames
  teHeads : ∀ x ∈ T ++ E, HeadsOk X s10 x.2.1
  hidTE : ∀ x ∈ T ++ E, hiddenTag x.2.2 = true → ∀ c U rhs, x.2.1 = .eq (.UConst c U) rhs →
    (SmtTerm.UConst c U, rhs) ∈ s10.clauses.meanings ∨ rhs = .UConst c U
  lhsBlk : ∀ c, X.made c = true → c ∈ s.clauses.closed → X.hid c = false → ¬ Fz c → c ∉ s.clauses.pathNames →
    clausesOf (s.clauses.guarded.drop s6.clauses.guarded.length) c ≠ [] →
    clausesOf s6.clauses.guarded c ≠ [] ∨ HeadOf (T ++ E) c
  defsC : ∀ st ∈ defSteps X.made s.clauses.defs, st.1 ∈ s.clauses.closed → X.hid st.1 = false → Fz st.1
  pairs : PairsOk PT PE rest
  known : ∀ y ∈ rest, Known X (virt s6.clauses.guarded.length (T ++ E) s) y.1.1 ∧
    Known X (virt s6.clauses.guarded.length (T ++ E) s) y.2.1
  heads : ∀ y ∈ rest, ∀ d, X.made d = true → (Occurs d (spineOf y.1.1).1 ∨ Occurs d (spineOf y.2.1).1) → Fz d
  blockers : ∀ y ∈ rest, ∀ b ∈ y.1.2 ++ y.2.2, Free (Unclosed X (virt s6.clauses.guarded.length (T ++ E) s)) b
  mbs : ∀ e ∈ mb, Free (Unclosed X (virt s6.clauses.guarded.length (T ++ E) s)) e.2 ∧ Free (Outside X Fz) e.2

end Inox.Rules.Coverage.Gen
