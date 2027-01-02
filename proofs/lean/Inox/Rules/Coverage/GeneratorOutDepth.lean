/- Copyright 2009-2026 EPFL, Lausanne -/
module
public import Inox.Rules.Coverage.GeneratorCost

@[expose] public section

/-!
# The depth of the conditions of what the generator makes

`Deep` is not kept by `rec`: of a simple group `(and a b)` it gives back `andC`, that is `(and a (and b true))`, one
level deeper, and of a simple implication `impliesC`, which reads `l1 => (l2 => r)` as `(and l1 l2) => r`, with the
parts of `l2` after all those of `l1`, so deeper by as many as `l1` has. What bounds the depth is the cost
(`outCost`), which the generator doesn't raise (`Sites.Out.outCost_le`): the depth of a term without a connective of
a literal that `condDepth` reads as too deep (`BadLit`) is at most its cost (`condDepth_le_outCost`), so what the
generator makes of a term whose cost is under 999 is `Deep`, where it has no such connective (`Sites.Out.deep`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Sites

/-- A connective of a literal that `condDepth` reads as too deep: a conjunction with `false`, a disjunction with
`true`, or an implication of `true`. -/
def BadLit (s : SmtTerm) : Prop :=
  ∃ a, s = .and a (.Boolean false) ∨ s = .and (.Boolean false) a ∨ s = .or a (.Boolean true) ∨
    s = .or (.Boolean true) a ∨ s = .imp a (.Boolean true)

section
variable {o : Ops} {C : SmtTerm → Nat → Nat}

/-- **The depth of the conditions of a term is at most its cost**, where it has no connective of a literal that
`condDepth` reads as too deep. -/
theorem condDepth_le_outCost : ∀ (t : SmtTerm), (∀ s, SubIn t s → ¬ BadLit s) → condDepth t ≤ outCost o C t
  | t, h => by
    have ih : ∀ a ∈ argsOf t, condDepth a ≤ outCost o C a := fun a ha =>
      have : sizeOf a < sizeOf t := argsOf_lt ha
      condDepth_le_outCost a fun s hs => h s (.arg ha hs)
    have hb := h t .refl
    rw [outCost_eq]
    unfold condDepth
    split
    · rename_i a b
      have ia := ih a (by simp [argsOf]); have ib := ih b (by simp [argsOf])
      have h1 : (a == SmtTerm.Boolean false) = false := by
        cases e : a == SmtTerm.Boolean false
        · rfl
        · exact (hb ⟨b, .inr (.inl (by rw [beq_iff_eq.mp e]))⟩).elim
      have h2 : (b == SmtTerm.Boolean false) = false := by
        cases e : b == SmtTerm.Boolean false
        · rfl
        · exact (hb ⟨a, .inl (by rw [beq_iff_eq.mp e])⟩).elim
      simp only [h1, h2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, argsOf, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      have := glueW_pos (.and a b); omega
    · rename_i a b
      have ia := ih a (by simp [argsOf]); have ib := ih b (by simp [argsOf])
      have h1 : (a == SmtTerm.Boolean true) = false := by
        cases e : a == SmtTerm.Boolean true
        · rfl
        · exact (hb ⟨b, .inr (.inr (.inr (.inl (by rw [beq_iff_eq.mp e]))))⟩).elim
      have h2 : (b == SmtTerm.Boolean true) = false := by
        cases e : b == SmtTerm.Boolean true
        · rfl
        · exact (hb ⟨a, .inr (.inr (.inl (by rw [beq_iff_eq.mp e])))⟩).elim
      simp only [h1, h2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, argsOf, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      have := glueW_pos (.or a b); omega
    · rename_i a
      have ia := ih a (by simp [argsOf])
      simp only [argsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have := glueW_pos (.not a); omega
    · rename_i a b
      have ia := ih a (by simp [argsOf]); have ib := ih b (by simp [argsOf])
      have h2 : (b == SmtTerm.Boolean true) = false := by
        cases e : b == SmtTerm.Boolean true
        · rfl
        · exact (hb ⟨a, .inr (.inr (.inr (.inr (by rw [beq_iff_eq.mp e]))))⟩).elim
      simp only [h2, Bool.false_eq_true, ↓reduceIte, argsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have := glueW_pos (.imp a b); omega
    · exact Nat.zero_le _
termination_by t => sizeOf t

variable (hO : Hyp o) (hC : ∀ F m m', m ≤ m' → C F m ≤ C F m')
include hO hC

/-- **What the generator makes of a term whose cost is under 999 is `Deep`**, where it has no connective of a
literal that `condDepth` reads as too deep. -/
theorem Sites.Out.deep {a c : SmtTerm} (hl : LetsOk o a) (h : Out o a c) (hlit : ∀ s, SubIn c s → ¬ BadLit s)
    (hM : outCost o C a < 999) : Deep c := fun s hs =>
  lt_of_le_of_lt (condDepth_le_outCost (o := o) (C := C) s fun u hu => hlit u (LetsPaths.subIn_trans hs hu))
    (lt_of_le_of_lt ((outCost_sub o C hs).trans (Sites.Out.outCost_le hO hC hl h)) hM)

/-- The bound itself: every condition in what the generator makes is no deeper than the cost of its source. -/
theorem Sites.Out.condDepth_le {a c : SmtTerm} (hl : LetsOk o a) (h : Out o a c) {s : SmtTerm} (hs : SubIn c s)
    (hlit : ∀ u, SubIn s u → ¬ BadLit u) : condDepth s ≤ outCost o C a :=
  (condDepth_le_outCost s hlit).trans ((outCost_sub o C hs).trans (Sites.Out.outCost_le hO hC hl h))

end

end Inox.Rules.Coverage.Gen
