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

/-! ## Mentions in the context of a block -/

theorem of_outside {L : native_String → Prop} {t : SmtTerm} (h : Free (Outside X L) t) {d : native_String}
    (hm : X.made d = true) (ho : Occurs d t) : L d := by
  by_contra hn
  exact not_occurs_of_free (Free.mono (fun u hu => ⟨hu.1, d, hu.2.2, hm, hn⟩) h) ho

/-- What a term of no symbol of no stored meaning mentions has a stored meaning and isn't hidden. -/
theorem closed_of_free {s : St} {t : SmtTerm} (h : Free (Unclosed X s) t) {d : native_String}
    (hm : X.made d = true) (ho : Occurs d t) : d ∈ s.clauses.closed ∧ X.hid d = false :=
  of_outside (L := fun d => d ∈ s.clauses.closed ∧ X.hid d = false) (Free.outside h fun _ _ _ h1 h2 => ⟨h1, h2⟩) hm ho

theorem free_unclosed_mono {s s' : St} (h : ∀ d ∈ s.clauses.closed, d ∈ s'.clauses.closed) {t : SmtTerm}
    (ht : Free (Unclosed X s) t) : Free (Unclosed X s') t :=
  Free.mono (fun _ ⟨h0, hb, d, hmd, hm, hc⟩ => ⟨h0, hb, d, hmd, hm, hc.imp (fun h' hd => h' (h d hd)) id⟩) ht

variable {k0 : Nat}

/-- A term of the state that the loop stands for that mentions only symbols of `L` is of the state of
the loop in the context of the block. -/
theorem unclosed_to_block {s : St} {t : SmtTerm} (h : Free (Unclosed X (virt k0 TE s)) t)
    (hL : ∀ d, X.made d = true → Occurs d t → d ∈ s.clauses.closed → X.hid d = false → L d) :
    Free (Unclosed (X.block L TE (virt k0 TE s)) s) t :=
  Free.mono (fun _ hu => unclosed_block rfl hu) (Free.or h (Free.outside h hL))

theorem known_to_block {s : St} {t : SmtTerm} (h : Known X (virt k0 TE s) t)
    (hL : ∀ d, X.made d = true → Occurs d t → d ∈ s.clauses.closed → X.hid d = false → L d) :
    Known (X.block L TE (virt k0 TE s)) s t :=
  Known.to_block h (Free.outside h.unclosed hL)

/-- What a term of the state after the block, in its context, mentions is frozen or closed in the block. -/
theorem outside_of_block {v s' : St} {t : SmtTerm} (h : Free (Unclosed (X.block L TE v) s') t) :
    Free (Outside X (fun d => L d ∨ (d ∈ s'.clauses.closed ∧ d ∉ v.clauses.closed ∧ X.hid d = false))) t := by
  refine Free.mono (fun u ⟨h0, d, hmd, hm, hn⟩ => ?_) h
  have hnb : ∀ b, u ≠ .Boolean b := fun b e => by subst e; simp [mentionsName] at hmd
  refine ⟨h0, hnb, d, hmd, ?_, ?_⟩
  · exact block_made.mpr ⟨hm, fun h' => hn (.inl h'.1)⟩
  · by_cases hc : d ∈ s'.clauses.closed
    · right
      cases e : (X.block L TE v).hid d
      · exfalso
        exact hn (block_read hm fun _ => ⟨hc, e⟩)
      · rfl
    · exact .inl hc

/-- A term of the state after the block, in its context, is of the state after the block. -/
theorem unclosed_of_block' {v s' : St} {t : SmtTerm} (hv : ∀ d, L d → d ∈ s'.clauses.closed ∧ X.hid d = false)
    (h : Free (Unclosed (X.block L TE v) s') t) : Free (Unclosed X s') t := by
  refine Free.mono (fun u ⟨h0, hb, d, hmd, hm, hn⟩ => ⟨h0, hb, d, hmd, ?_, ?_⟩) h
  · by_cases hL : L d
    · exfalso
      obtain ⟨hc, hh⟩ := hv d hL
      rcases hn with hn | hn
      · exact hn hc
      · rw [hh] at hn; cases hn
    · exact block_made.mpr ⟨hm, fun h' => hL h'.1⟩
  · rcases hn with hn | hn
    · exact .inl hn
    · exact .inr (by simp [Ctx.block, hn])

theorem defName_some {t : SmtTerm} {c : native_String} (h : defName t = some c) :
    ∃ T rhs, t = .eq (.UConst c T) rhs := by
  unfold defName at h
  split at h
  · next c' T rhs => cases h; exact ⟨T, rhs, rfl⟩
  · cases h

theorem replaceT_ne_eq {a b : SmtTerm} (hb : ∀ x y, b ≠ .eq x y) :
    ∀ (n : Nat) {t : SmtTerm}, (∀ x y, t ≠ .eq x y) → ∀ x y, replaceT a b n t ≠ .eq x y
  | 0, _, ht => ht
  | n + 1, t, ht => by
    intro x y e
    rw [replaceT_succ] at e
    by_cases hta : t = a
    · simp only [hta, ↓reduceIte] at e; exact hb x y e
    · simp only [hta, ↓reduceIte] at e
      cases t <;> simp only [withArgsOf, reduceCtorEq] at e
      exact ht _ _ rfl

/-! ## The block of a pair keeps the state -/

/-- **The block of a merged pair keeps the state**, where its blockers, the blockers merged before, the
conditionals of its arguments and the function of its call are known: its call is a fresh symbol whose
meaning it stores. -/
theorem okAt_pairBlock {o : Ops} (hG : Good2 o X) {r : SmtTerm → SmtTerm → G SmtTerm} (hr : RecOk X r)
    {s : St} (hs : Inv2 X s) {cond tc ec : SmtTerm} {mb : List (List SmtTerm × SmtTerm)} {bl : List SmtTerm}
    (hbl : Free (Unclosed X s) (orC bl)) (hne : ∀ c T, orC bl ≠ .UConst c T)
    (hmb : ∀ e ∈ mb, Free (Unclosed X s) e.2)
    (hargs : ∀ p ∈ (spineOf tc).2.zip (spineOf ec).2, Known X s (ifC cond p.1 p.2))
    (hhead : Known X s (spineOf tc).1) :
    OkAt X s.next s (G.pairBlock o r cond mb tc ec bl) (fun s' p => ∃ w U, FreshAt X s p.1 w U ∧
      p.1 = o.fresh s.next "call" U ∧ Known X s' p.1 ∧ w ∈ s'.clauses.closed ∧
      ∀ e ∈ p.2, e ∈ mb ∨ Free (Unclosed X s') e.2) := by
  unfold G.pairBlock
  refine okAt_bind (okAt_fresh hG hs "call" (o.sortOf tc)) fun s1 v hs1 g1 ⟨w, f, n1, c1, fe⟩ => ?_
  have hk1 : s.next ≤ s1.next := g1.next
  refine okAt_bind' (okAt_mergedBlocker (k := s1.next) hG hs1 (Nat.le_refl _) (free_unclosed_grows g1 hbl) hne
    (fun e he => free_unclosed_grows g1 (hmb e he))) hk1 fun s2 bp hs2 g2 ⟨hbm, hmb'⟩ => ?_
  obtain ⟨bm, mb'⟩ := bp
  have g12 := (g1.weaken (Nat.le_refl _)).trans (g2.weaken hk1)
  refine okAt_bind' (okAt_mergedArgs (k := s1.next) hG hr _ hs2 g2.next hbm
    (fun p hp => (hargs p hp).grows g12)) hk1 fun s3 args hs3 g3 hargs3 => ?_
  have g23 := g2.trans g3
  have g13 := g12.trans (g3.weaken hk1)
  have hnc : w ∉ s3.clauses.closed := by
    intro h
    obtain ⟨l, hl, hl'⟩ := g23.closed
    rw [hl] at h
    rcases List.mem_append.mp h with h | h
    · exact f.notClosed (by rw [← c1]; exact h)
    · have := hl' w h f.made _ f.idx
      omega
  have hcall : Known X s3 (args.foldl .Apply (spineOf tc).1) :=
    free_foldl_apply (bad_leaf hG s3) (hhead.grows g13) hargs3
  refine okAt_mergedCall_then hG hs3 f fe (by have := g23.next; omega) (Nat.le_refl _) hnc
    (free_unclosed_grows g3 hbm) hcall fun s4 hs4 g4 hv4 hc4 => okAt_pure hs4 ⟨w, _, f, fe, hv4, ?_, fun e he => ?_⟩
  · rw [hc4]; exact List.mem_append_right _ (List.mem_singleton_self _)
  · rcases hmb' e he with h | h
    · exact .inl h
    · exact .inr (by rw [h]; exact free_unclosed_grows ((g3.weaken hk1).trans g4) hbm)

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
  shape : ∀ y ∈ rest, (∀ a b, y.1.1 ≠ .eq a b) ∧ ∀ a b, y.2.1 ≠ .eq a b

/-- The invariant without the pair that the loop keeps as it is. -/
theorem LoopInv.tail {kk : Nat} {s6 s10 s : St} {PT PE : SmtTerm → Prop} {Fz : native_String → Prop}
    {y : (SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)} {rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))}
    {mb : List (List SmtTerm × SmtTerm)} {T E : List (SmtTerm × SmtTerm × Tag)}
    (h : LoopInv X kk s6 s10 PT PE Fz (y :: rest) mb T E s) : LoopInv X kk s6 s10 PT PE Fz rest mb T E s :=
  { h with
    pend := fun c h1 h2 h3 h4 h5 x h6 h7 y' hy => h.pend c h1 h2 h3 h4 h5 x h6 h7 y' (List.mem_cons_of_mem _ hy)
    pairs := fun y' hy => h.pairs y' (List.mem_cons_of_mem _ hy)
    known := fun y' hy => h.known y' (List.mem_cons_of_mem _ hy)
    heads := fun y' hy => h.heads y' (List.mem_cons_of_mem _ hy)
    blockers := fun y' hy => h.blockers y' (List.mem_cons_of_mem _ hy)
    shape := fun y' hy => h.shape y' (List.mem_cons_of_mem _ hy) }

end Inox.Rules.Coverage.Gen
