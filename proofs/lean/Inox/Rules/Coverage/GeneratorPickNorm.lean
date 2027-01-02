/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorPicks

@[expose] public section

/-!
# The normal forms that the check of merged calls computes

`pickNorm` puts the definitions in place up to a fuel (`normT`). Where the iteration reaches a term that the
definitions no longer change, more fuel gives the same term (`normT_mono`), and so does one step of the definitions
first (`normT_subst`): the normal form of a term is that of the term with its definitions in place, the fact that
the picks of a merged site (`Picks.mean`) need of the check.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

variable {σ : List (native_String × SmtType × SmtTerm)}

/-- A term that the definitions don't change is its own normal form. -/
theorem normT_of_fixed {t : SmtTerm} (h : substSmt σ t = t) : ∀ n, normT σ n t = t
  | 0 => rfl
  | _ + 1 => by
    unfold normT
    split
    · simp [h]
    · rfl

/-- **More fuel gives the same normal form**, once the iteration has reached a term that the definitions don't
change. -/
theorem normT_mono : ∀ {n m : Nat} {t : SmtTerm}, n ≤ m → substSmt σ (normT σ n t) = normT σ n t →
    normT σ m t = normT σ n t
  | 0, m, t, _, h => by
    simp only [normT] at h ⊢
    exact normT_of_fixed h m
  | n + 1, m, t, hnm, h => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    unfold normT at h ⊢
    by_cases hb : noBinder t = true
    · simp only [hb, ite_true] at h ⊢
      by_cases he : substSmt σ t = t
      · simp [he]
      · simp only [he, ite_false] at h ⊢
        exact normT_mono (by omega) h
    · simp only [hb] at h ⊢
      rfl

/-- **The normal form of a term is that of the term with the definitions in place**, where the iteration reaches
one that they don't change, of a term without binders. -/
theorem normT_subst {n : Nat} {t : SmtTerm} (hb : noBinder t = true)
    (h : substSmt σ (normT σ n t) = normT σ n t) : normT σ n (substSmt σ t) = normT σ n t := by
  by_cases he : substSmt σ t = t
  · rw [he]
  cases n with
  | zero => simp only [normT] at h; exact absurd h he
  | succ n =>
    have h1 : normT σ (n + 1) t = normT σ n (substSmt σ t) := by
      conv_lhs => unfold normT
      simp [hb, he]
    rw [h1] at h ⊢
    exact normT_mono (Nat.le_succ n) h

end Sites

end Inox.Rules.Coverage.Gen
