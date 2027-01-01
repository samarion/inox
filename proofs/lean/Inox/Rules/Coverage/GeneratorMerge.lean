/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorInv
public import Inox.Rules.Coverage.GeneratorCone

@[expose] public section

/-!
# The merge of calls keeps the steps ranked

`mergeCalls` (the end of the `ite` case of `rec`) replaces the calls of a function in both branches by
one call, whose arguments and blocker it defines after the clauses of the branches.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

variable {X : Ctx}

/-! ## Replacing a call by a fresh symbol keeps the calls known -/

theorem SubT.cases' {u t : SmtTerm} (h : SubT u t) : u = t ∨ ∃ a ∈ argsOf t, SubT u a := by
  cases h with
  | refl => exact .inl rfl
  | arg ha h => exact .inr ⟨_, ha, h⟩

theorem spineOf_apply (f x : SmtTerm) : spineOf (.Apply f x) = ((spineOf f).1, (spineOf f).2 ++ [x]) := rfl

theorem spineOf_of_not_apply {t : SmtTerm} (h : ∀ f x, t ≠ .Apply f x) : spineOf t = (t, []) := by
  cases t <;> first | rfl | exact absurd rfl (h _ _)

theorem withArgsOf_not_apply {t : SmtTerm} (as : List SmtTerm) (h : ∀ f x, t ≠ .Apply f x) :
    ∀ f x, withArgsOf t as ≠ .Apply f x := by
  intro f x e
  cases t <;> simp only [withArgsOf, reduceCtorEq] at e
  exact h _ _ rfl

/-- **The function of a replaced term**: where it is a constant, it is that of the term, with as many
arguments, or the replacing symbol. -/
theorem spineOf_replaceT {a b : SmtTerm} (hb : ∀ f x, b ≠ .Apply f x) :
    ∀ (n : Nat) (t : SmtTerm) (f : native_String) (T : SmtType), (spineOf (replaceT a b n t)).1 = .UConst f T →
      ((spineOf t).1 = .UConst f T ∧ (spineOf (replaceT a b n t)).2.length = (spineOf t).2.length) ∨
        b = .UConst f T
  | 0, t, f, T, h => .inl ⟨h, rfl⟩
  | n + 1, t, f, T, h => by
    rw [replaceT_succ] at h ⊢
    by_cases hta : t = a
    · simp only [hta, ↓reduceIte] at h ⊢
      rw [spineOf_of_not_apply hb] at h
      exact .inr h
    · simp only [hta, ↓reduceIte] at h ⊢
      by_cases hap : ∃ g x, t = .Apply g x
      · obtain ⟨g, x, rfl⟩ := hap
        simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero,
          List.getD_cons_succ, spineOf_apply] at h ⊢
        rcases spineOf_replaceT hb n g f T h with ⟨h1, h2⟩ | h1
        · exact .inl ⟨h1, by simp [h2]⟩
        · exact .inr h1
      · have hn : ∀ g x, t ≠ .Apply g x := fun g x e => hap ⟨g, x, e⟩
        rw [spineOf_of_not_apply (withArgsOf_not_apply _ hn)] at h ⊢
        rw [spineOf_of_not_apply hn]
        have := withArgsOf_uconst _ _ h
        subst this
        exact .inl ⟨rfl, by simp⟩

/-- **A replaced term is a call only where the term is**, when the replacing symbol is fresh. -/
theorem isCall_replaceT {o : Ops} (hG : Good2 o X) {a : SmtTerm} {k : Nat} {pfx : String} {U : SmtType}
    (n : Nat) (t : SmtTerm) (h : X.isCall (replaceT a (o.fresh k pfx U) n t) = true) : X.isCall t = true := by
  obtain ⟨f, T, hf, hnf⟩ := hG.callHead _ h
  obtain ⟨v, hv, -⟩ := hG.fresh k pfx U
  rcases spineOf_replaceT (by rw [hv]; exact fun _ _ e => by cases e) n t f T hf with ⟨h1, h2⟩ | h1
  · rw [← h, hG.callSpine t (replaceT a (o.fresh k pfx U) n t) (by rw [h1, hf]) h2.symm]
  · exact absurd h1 (hnf k pfx U)

/-- **Replacing a call by a fresh symbol keeps the calls known**, where the symbol is known. -/
theorem CallsKnown.replaceT {o : Ops} (hG : Good2 o X) {s : St} {a : SmtTerm} {k : Nat} {pfx : String} {U : SmtType}
    (hb : Known X s (o.fresh k pfx U)) :
    ∀ (n : Nat) {t : SmtTerm}, CallsKnown X s t → CallsKnown X s (replaceT a (o.fresh k pfx U) n t)
  | 0, _, h => h
  | n + 1, t, h => by
    intro u hu hc
    obtain ⟨v, hv, -⟩ := hG.fresh k pfx U
    rw [replaceT_succ] at hu
    by_cases hta : t = a
    · simp only [hta, ↓reduceIte] at hu
      rw [hv] at hu
      rcases hu.cases' with rfl | ⟨a', ha', _⟩
      · simp [Ctx.isCall] at hc
      · simp [argsOf] at ha'
    · simp only [hta, ↓reduceIte] at hu
      rcases hu.cases' with rfl | ⟨a', ha', hu'⟩
      · have hct : X.isCall t = true := by
          refine isCall_replaceT hG (a := a) (k := k) (pfx := pfx) (U := U) (n + 1) t ?_
          rw [replaceT_succ]; simp only [hta, ↓reduceIte]; exact hc
        have := free_replaceT (bad_leaf hG s) (a := a) hb (n + 1) (h t .refl hct)
        rw [replaceT_succ] at this; simp only [hta, ↓reduceIte] at this; exact this
      · have hl : ((argsOf t).map (Gen.replaceT a (o.fresh k pfx U) n)).length = (argsOf t).length := by simp
        rw [argsOf_withArgsOf _ _ hl, List.mem_map] at ha'
        obtain ⟨y, hy, rfl⟩ := ha'
        exact CallsKnown.replaceT hG hb n (fun u' hu' hc' => h u' (.arg hy hu') hc') u hu' hc

end Inox.Rules.Coverage.Gen
