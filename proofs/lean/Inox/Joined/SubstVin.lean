/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BuiltsTrivial
public import Inox.Quotient.InferSubst
import all Inox.Semantics

@[expose] public section

/-!
# Substitutions that change nothing

A substitution of `z` by an expression other than `z` itself that gives back the expression it
substitutes in (`Simplified.substW false`) finds no occurrence of `z` there as an expression
(`vin_of_substW_self`), and the same holds of each step of a chain of substitutions
(`Quotient.substChain`) that changes nothing (`vin_of_substChain_self`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Simplified

section
variable {z : Id} {r : Expr}

set_option linter.unusedSimpArgs false

/-- `vinL`, from `vin` on each expression of a list. -/
theorem vinL_of_mapM_self {n : Nat}
    (ih : ∀ e, substW false z r n e = some e → vin z e = false) :
    ∀ es : List Expr, es.mapM (substW false z r n) = some es → vinL z es = false
  | [], _ => rfl
  | a :: as, h => by
    obtain ⟨b, bs, hb, hbs, he⟩ := mapM_cons_some h
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [vinL, ih _ hb, vinL_of_mapM_self ih _ hbs, Bool.or_false]

/-- `vinP`, from `vin` on each expression of a list of pairs. -/
theorem vinP_of_mapM_self {n : Nat}
    (ih : ∀ e, substW false z r n e = some e → vin z e = false) :
    ∀ ps : List ExprPair, ps.mapM (substPair (substW false z r n)) = some ps → vinP z ps = false
  | [], _ => rfl
  | .ExprPair a b :: ps, h => by
    obtain ⟨q, qs, hq, hqs, he⟩ := mapM_cons_some h
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [substPair] at hq
    split at hq
    · next a' b' ha hb =>
      simp only [Option.some.injEq, ExprPair.ExprPair.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      simp only [vinP, ih _ ha, ih _ hb, vinP_of_mapM_self ih _ hqs, Bool.or_false]
    · cases hq

/-- A substitution of `z` by an expression other than `z` that gives back the expression finds no
occurrence of `z` in it as an expression. -/
theorem vin_of_substW_self (hr : r ≠ .Variable z) :
    ∀ n (e : Expr), substW false z r n e = some e → vin z e = false
  | 0, _, h => by simp [substW] at h
  | n + 1, e, h => by
    have ih := vin_of_substW_self hr n
    have ihL := vinL_of_mapM_self ih
    have ihP := vinP_of_mapM_self ih
    cases e <;> simp only [substW, Option.map_eq_some_iff, Bool.false_and,
      Bool.false_eq_true, ite_false, reduceCtorEq] at h
    case Variable y =>
      simp only [Option.some.injEq] at h
      split at h
      · next hy => subst hy; exact absurd h hr
      · simp only [vin, decide_eq_false_iff_not]; intro hy; exact absurd hy ‹_›
    all_goals
      repeat (first
        | (obtain ⟨_, _, h⟩ := h; injection h; subst_vars)
        | (split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; injection h; subst_vars))
    all_goals simp (disch := assumption) only [vin, ih, ihL, ihP, Bool.or_false]

/-- `vin_of_substW_self`, for the substitutions of the steps of `Quotient.substChain`. -/
theorem vin_of_subst_self {e : Expr} (hr : r ≠ .Variable z) (h : subst z r 1000 e = some e) :
    vin z e = false :=
  vin_of_substW_self hr 1000 e h

end

/-- The first step of a chain of substitutions, and the rest. -/
theorem substChain_cons_iff {z : Id} {t e e' : Expr} {rs : List (Id × Expr)} :
    Quotient.substChain ((z, t) :: rs) e = some e' ↔
      ∃ e1, subst z t 1000 e = some e1 ∧ Quotient.substChain rs e1 = some e' := by
  simp only [Quotient.substChain, Option.bind_eq_some_iff]

/-- In a chain of substitutions, a step that changes nothing substitutes a variable that doesn't
occur as an expression, unless it substitutes it by itself. -/
theorem vin_of_substChain_self {z : Id} {t e e' : Expr} {rs : List (Id × Expr)}
    (h : Quotient.substChain ((z, t) :: rs) e = some e') (ht : t ≠ .Variable z)
    (hs : subst z t 1000 e = some e) : vin z e = false ∧ Quotient.substChain rs e = some e' := by
  obtain ⟨e1, h1, h2⟩ := substChain_cons_iff.1 h
  rw [hs] at h1
  cases h1
  exact ⟨vin_of_subst_self ht hs, h2⟩

end Inox.Joined
