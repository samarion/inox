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

end Inox.Rules.Coverage.Gen
