/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorBridge

@[expose] public section

/-!
# No failure literal is reached from what its meaning mentions

`instance_cutRanked` orders the printed steps of an instance where no failure literal is reached from what its
meaning mentions (`FailsAcyclic`). This file reduces that to facts of the model's clauses that the walk keeps:

- the meanings are ranked (`MRanked`) and the steps of the symbols of no meaning mention symbols of one;
- what the meaning of a failure literal mentions is no failure literal, and is either **clean**, of a first meaning
  that reaches no failure literal (`Clean`), or of a first meaning stored before the failure literal is first
  mentioned (`failuresOk`).

The rank is explicit (`failRank`): a symbol is placed at its first meaning, a failure literal just before the first
meaning that mentions it (Inox mentions the failure literal of a polarized assumption in the definitions of the
blockers of its branches, and stores its meaning after the condition's clauses). Every printed step goes down that rank
but those of the failure literals to the clean symbols of their meanings, and no failure literal is reached from a
clean symbol (`failsAcyclic_of_rank`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

variable {mk fl : native_String → Bool} {c : Clauses}

/-- **A clean symbol**: its first meaning, of a symbol that is no failure literal, mentions only clean symbols (of the
view's, `mk` or `fl`). -/
inductive Clean (mk fl : native_String → Bool) (c : Clauses) : native_String → Prop
  | intro {x : native_String} {i : Nat} (hi : i < c.meanings.length) (hx : nameOf c.meanings[i].1 = some x)
      (hfirst : ∀ j (hj : j < c.meanings.length), j < i → nameOf c.meanings[j].1 ≠ some x) (hf : fl x = false)
      (hd : ∀ d, (mk d || fl d) = true → d ≠ x → Occurs d c.meanings[i].2 → Clean mk fl c d) : Clean mk fl c x

/-- **No failure literal is reached from a clean symbol.** -/
theorem Clean.noFail {x : native_String} (h : Clean mk fl c x) : ∀ f, fl f = true → ¬ MReach mk fl c x f := by
  intro f hf hr
  induction hr with
  | refl s => cases h with | intro _ _ _ hfx _ => rw [hfx] at hf; cases hf
  | @step s d e he _ ih =>
    cases h with
    | intro hi hx hfirst hfx hd =>
      obtain ⟨hmd, hne, hk⟩ := he
      rcases hk with ⟨p, _, rfl, hpc, _, _⟩ | ⟨i', hi', hs', hu, ho⟩
      · exact hpc (name_mem_closed hi hx)
      · have := hu _ hi hx
        subst this
        exact ih (hd d hmd hne ho) hf

/-- **A clean symbol stays clean** as meanings are stored after. -/
theorem Clean.mono {c c' : Clauses} (hp : c.meanings <+: c'.meanings) {x : native_String} (h : Clean mk fl c x) :
    Clean mk fl c' x := by
  induction h with
  | @intro x i hi hx hfirst hf hd ih =>
    obtain ⟨t, ht⟩ := hp
    have hi' : i < c'.meanings.length := by rw [← ht, List.length_append]; omega
    have e : ∀ j (hj : j < c.meanings.length), c'.meanings[j]'(by rw [← ht, List.length_append]; omega) = c.meanings[j] :=
      fun j hj => by simp only [← ht, List.getElem_append_left hj]
    refine .intro hi' (by rw [e i hi]; exact hx) (fun j hj hji => ?_) hf (fun d hd' hne ho => ih d hd' hne (by rw [← e i hi]; exact ho))
    rw [e j (by omega)]; exact hfirst j (by omega) hji

/-- Where the first mention of a failure literal is: the first meaning that mentions it, or its own. -/
def firstMention (c : Clauses) (f : native_String) : Nat :=
  c.meanings.findIdx fun m => nameOf m.1 == some f || mentionsName f m.2

theorem firstMention_le_length (c : Clauses) (f : native_String) : firstMention c f ≤ c.meanings.length :=
  List.findIdx_le_length

theorem firstMention_le_of_occurs {f : native_String} {i : Nat} (hi : i < c.meanings.length)
    (ho : Occurs f c.meanings[i].2) : firstMention c f ≤ i :=
  findIdx_le_of hi (by simp only [Bool.or_eq_true]; exact .inr ho)

/-- **The rank of the failure literals**: a symbol at its first meaning, a failure literal just before its first
mention. -/
def failRank (fl : native_String → Bool) (c : Clauses) (s : native_String) : Nat :=
  if fl s = true then 2 * firstMention c s + 1 else 2 * firstMeaning c s + 2

/-- What the meanings of the failure literals mention: no failure literal, and clean symbols or symbols of a first
meaning stored before the first mention of the failure literal. -/
def FailuresOk (mk fl : native_String → Bool) (c : Clauses) : Prop :=
  ∀ f, fl f = true → ∀ j (hj : j < c.meanings.length), nameOf c.meanings[j].1 = some f →
    ∀ d, (mk d || fl d) = true → d ≠ f → Occurs d c.meanings[j].2 →
      fl d = false ∧ (Clean mk fl c d ∨ firstMeaning c d < firstMention c f)

theorem firstMeaning_lt_length_of {i : Nat} (hi : i < c.meanings.length) {s : native_String}
    (hs : nameOf c.meanings[i].1 = some s) : firstMeaning c s < c.meanings.length :=
  Nat.lt_of_le_of_lt (findIdx_le_of hi (by simp [hs])) hi

theorem firstMeaning_eq_of_unique {i : Nat} (hi : i < c.meanings.length) {s : native_String}
    (hs : nameOf c.meanings[i].1 = some s) (hu : ∀ j (hj : j < c.meanings.length), nameOf c.meanings[j].1 = some s → j = i) :
    firstMeaning c s = i := by
  unfold firstMeaning
  have hle := findIdx_le_of (xs := c.meanings) (p := fun m => nameOf m.1 == some s) hi (by simp [hs])
  have hlt : c.meanings.findIdx (fun m => nameOf m.1 == some s) < c.meanings.length := by omega
  have hp := List.findIdx_getElem (w := hlt)
  exact hu _ hlt (by simpa using hp)

/-- **The printed steps go down the rank of the failure literals**, but those of a failure literal to the clean
symbols of its meaning. -/
theorem failRank_lt (hm : MRanked mk c) (hdis : ∀ d, mk d = true → fl d = false)
    (hst : ∀ p ∈ c.steps mk, p.1 ∉ c.closed → ∀ d, mk d = true → d ≠ p.1 → Occurs d p.2 → d ∈ c.closed)
    (hF : FailuresOk mk fl c) {s d : native_String} (h : MEdge mk fl c s d) :
    failRank fl c d < failRank fl c s ∨ (fl s = true ∧ Clean mk fl c d) := by
  obtain ⟨hmd, hne, hk⟩ := h
  rcases hk with ⟨p, hp, rfl, hpc, hmk, ho⟩ | ⟨i, hi, hs, hu, ho⟩
  · -- the step of a symbol of no meaning, placed after all the meanings
    left
    have hfs : fl p.1 = false := hdis _ hmk
    have hlen : firstMeaning c p.1 = c.meanings.length := by
      unfold firstMeaning
      refine List.findIdx_eq_length.mpr fun m hm' => ?_
      simpa using fun e => hpc (List.mem_filterMap.mpr ⟨m, hm', e⟩)
    unfold failRank
    simp only [hfs, Bool.false_eq_true, ↓reduceIte, hlen]
    by_cases hfd : fl d = true
    · simp only [hfd, ↓reduceIte]; have := firstMention_le_length c d; omega
    · have hmkd : mk d = true := by simpa [hfd] using hmd
      have hcl := hst p hp hpc d hmkd hne ho
      obtain ⟨m, hm', hn⟩ := List.mem_filterMap.mp hcl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm'
      have := firstMeaning_lt_length_of hj hn
      simp only [hfd, Bool.false_eq_true, ↓reduceIte]; omega
  · have hfirst := firstMeaning_eq_of_unique hi hs hu
    by_cases hfs : fl s = true
    · -- the meaning of a failure literal
      obtain ⟨hfd, hcl | hlt⟩ := hF s hfs i hi hs d hmd hne ho
      · exact .inr ⟨hfs, hcl⟩
      · left
        unfold failRank
        simp only [hfs, hfd, Bool.false_eq_true, ↓reduceIte]; omega
    · left
      have hfs' : fl s = false := by simpa using hfs
      unfold failRank
      simp only [hfs', Bool.false_eq_true, ↓reduceIte, hfirst]
      by_cases hfd : fl d = true
      · simp only [hfd, ↓reduceIte]; have := firstMention_le_of_occurs hi ho; omega
      · have hmkd : mk d = true := by simpa [hfd] using hmd
        have := hm.lt hi hs hu hmkd hne ho
        rw [hfirst] at this
        simp only [hfd, Bool.false_eq_true, ↓reduceIte]; omega

/-- What the printed steps reach of a failure literal is placed at it or below. -/
theorem failRank_le_of_reach (hm : MRanked mk c) (hdis : ∀ d, mk d = true → fl d = false)
    (hst : ∀ p ∈ c.steps mk, p.1 ∉ c.closed → ∀ d, mk d = true → d ≠ p.1 → Occurs d p.2 → d ∈ c.closed)
    (hF : FailuresOk mk fl c) {x f : native_String} (hf : fl f = true) (h : MReach mk fl c x f) :
    failRank fl c f ≤ failRank fl c x := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step s d e he hr ih =>
    rcases failRank_lt hm hdis hst hF he with hlt | ⟨_, hcl⟩
    · exact Nat.le_trans (ih hf) (Nat.le_of_lt hlt)
    · exact absurd hr (hcl.noFail e hf)

/-- **No failure literal is reached from what its meaning mentions**, where the meanings are ranked, the steps of the
symbols of no meaning mention symbols of one, and the meanings of the failure literals are as `FailuresOk` says. -/
theorem failsAcyclic_of_rank (hm : MRanked mk c) (hdis : ∀ d, mk d = true → fl d = false)
    (hst : ∀ p ∈ c.steps mk, p.1 ∉ c.closed → ∀ d, mk d = true → d ≠ p.1 → Occurs d p.2 → d ∈ c.closed)
    (hF : FailuresOk mk fl c) : FailsAcyclic mk fl c := by
  intro f hf d he hr
  rcases failRank_lt hm hdis hst hF he with hlt | ⟨_, hcl⟩
  · have := failRank_le_of_reach hm hdis hst hF hf hr
    omega
  · exact hcl.noFail f hf hr

end Inox.Rules.Coverage.Gen
