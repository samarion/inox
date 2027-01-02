/- Copyright 2009-2026 EPFL, Lausanne -/
module
public import Inox.Rules.Coverage.GeneratorReach
import all Inox.Semantics
import all Cpc.SmtEval

@[expose] public section

/-!
# The cost of a term, which pays for the walks of the refinements of its calls

`costW o C t`: one for each node of `t` outside of binders (as `termSize`), and for each call, `C` of its
function at the cost of its arguments: what the walk of the refinement of the call costs. With `C f m` the cost of
the template of `f` where its parameters cost `m`, by recursion on the declaration order, a refinement costs less
than its call (`costW_subst`), so the budget `β := costW` pays for the walks (`Budget`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh

/-- The cost of `t`, where a call of `f` whose arguments cost `s` costs `C f s` more. -/
def costW (o : Ops) (C : SmtTerm → Nat → Nat) (t : SmtTerm) : Nat :=
  let s := ((argsOf t).attach.map fun ⟨a, _⟩ => costW o C a).sum
  1 + s + (if o.call t then C (spine t).1 s else 0)
termination_by sizeOf t
decreasing_by exact argsOf_lt ‹_›

theorem costW_eq (o : Ops) (C : SmtTerm → Nat → Nat) (t : SmtTerm) :
    costW o C t = 1 + ((argsOf t).map (costW o C)).sum +
      (if o.call t then C (spine t).1 ((argsOf t).map (costW o C)).sum else 0) := by
  rw [costW]; simp

theorem termSize_le_costW (o : Ops) (C : SmtTerm → Nat → Nat) (t : SmtTerm) : termSize t ≤ costW o C t := by
  rw [Sites.termSize_eq, costW_eq]
  have : ((argsOf t).map termSize).sum ≤ ((argsOf t).map (costW o C)).sum :=
    Sites.LetsTame.sum_map_le fun a _ => termSize_le_costW o C a
  split <;> omega
termination_by sizeOf t
decreasing_by exact argsOf_lt ‹_›

theorem costW_arg (o : Ops) (C : SmtTerm → Nat → Nat) {t a : SmtTerm} (h : a ∈ argsOf t) :
    costW o C a < costW o C t := by
  rw [costW_eq o C t]
  have := Sites.le_sum_of_mem (List.mem_map_of_mem (f := costW o C) h)
  split <;> omega

/-- The cost of `t` where the constants that `σ` binds (its parameters) cost `m`. -/
def costS (o : Ops) (C : SmtTerm → Nat → Nat) (σ : List (native_String × SmtType × SmtTerm)) (m : Nat) :
    SmtTerm → Nat
  | .UConst s T => if (σ.find? (fun e => e.1 == s && e.2.1 == T)).isSome then m else costW o C (.UConst s T)
  | t => 1 + ((argsOf t).attach.map fun ⟨a, _⟩ => costS o C σ m a).sum +
      (if o.call t then C (spine t).1 ((argsOf t).attach.map fun ⟨a, _⟩ => costS o C σ m a).sum else 0)
termination_by t => sizeOf t
decreasing_by all_goals exact argsOf_lt ‹_›

theorem costS_eq (o : Ops) (C : SmtTerm → Nat → Nat) (σ : List (native_String × SmtType × SmtTerm)) (m : Nat)
    (t : SmtTerm) (hu : ∀ s T, t ≠ .UConst s T) :
    costS o C σ m t = 1 + ((argsOf t).map (costS o C σ m)).sum +
      (if o.call t then C (spine t).1 ((argsOf t).map (costS o C σ m)).sum else 0) := by
  cases t <;> first | exact absurd rfl (hu _ _) | (rw [costS] <;> simp)

/-- The functions of the applications in `t` are kept by the substitution `σ`: no parameter is applied. -/
def HeadsFixed (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm) : Prop :=
  ∀ u, SubIn t u → ∀ f a, u = SmtTerm.Apply f a → substSmt σ (spine f).1 = (spine f).1

theorem spine_substSmt_aux (σ : List (native_String × SmtType × SmtTerm)) :
    ∀ n (f : SmtTerm), sizeOf f < n → substSmt σ (spine f).1 = (spine f).1 → spine (substSmt σ f) = spine f
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, f, hn, h => by
    cases f
    case Apply g b =>
      simp only [spine] at h
      show spine (.Apply (substSmt σ g) (substSmt σ b)) = _
      have : sizeOf g < n := by simp at hn; omega
      simp only [spine, spine_substSmt_aux σ n g this h]
    all_goals (simp only [spine] at h; rw [h])

theorem spine_substSmt (σ : List (native_String × SmtType × SmtTerm)) (f : SmtTerm)
    (h : substSmt σ (spine f).1 = (spine f).1) : spine (substSmt σ f) = spine f :=
  spine_substSmt_aux σ _ f (Nat.lt_succ_self _) h

section
variable {o : Ops} (hO : Hyp o) {C : SmtTerm → Nat → Nat} (hC : ∀ f m m', m ≤ m' → C f m ≤ C f m')
include hO hC

/-- **A substituted term costs no more than the term where its parameters cost `m`**, where each term that `σ`
substitutes costs at most `m` and no parameter is applied: repeated parameters and the calls in the terms
substituted are paid for by `m`. -/
theorem costW_subst {σ : List (native_String × SmtType × SmtTerm)} {m : Nat}
    (hσ : ∀ e ∈ σ, costW o C e.2.2 ≤ m) : ∀ t, HeadsFixed σ t → costW o C (substSmt σ t) ≤ costS o C σ m t
  | t, hH => by
    by_cases hu : ∃ s T, t = .UConst s T
    · obtain ⟨s, T, rfl⟩ := hu
      simp only [substSmt, substConst, costS]
      cases hf : σ.find? (fun e => e.1 == s && e.2.1 == T) with
      | none => simp
      | some e => simpa using hσ e (List.mem_of_find?_eq_some hf)
    have hu' : ∀ s T, t ≠ .UConst s T := fun s T h => hu ⟨s, T, h⟩
    rw [costS_eq o C σ m t hu', costW_eq, Inox.Bridge.argsOf_substSmt σ t hu', List.map_map]
    have hsum : ((argsOf t).map (costW o C ∘ substSmt σ)).sum ≤ ((argsOf t).map (costS o C σ m)).sum :=
      Sites.LetsTame.sum_map_le fun a ha => costW_subst hσ a fun u hu => hH u (.arg ha hu)
    have hcall : o.call (substSmt σ t) = o.call t ∧ (o.call t = true → (spine (substSmt σ t)).1 = (spine t).1) := by
      by_cases hA : ∃ f a, t = .Apply f a
      · obtain ⟨f, a, rfl⟩ := hA
        have hs := spine_substSmt σ f (hH _ .refl f a rfl)
        simp only [substSmt, spine, hs]
        exact ⟨hO.callHead _ _ _ _ hs, by simp⟩
      · have h1 : o.call t = false := by
          cases hc : o.call t
          · rfl
          · obtain ⟨f, a, h, -⟩ := hO.callApp t hc; exact absurd ⟨f, a, h⟩ hA
        have h2 : o.call (substSmt σ t) = false := by
          cases hc : o.call (substSmt σ t)
          · rfl
          · obtain ⟨f, a, h, -⟩ := hO.callApp _ hc
            cases t <;> simp [substSmt] at h
            all_goals first | exact absurd ⟨_, _, rfl⟩ hA | exact absurd ⟨_, _, rfl⟩ hu
        exact ⟨h2.trans h1.symm, fun h => by rw [h1] at h; cases h⟩
    rw [hcall.1]
    split
    · next hc => rw [hcall.2 hc]; have := hC (spine t).1 _ _ hsum; omega
    · omega
termination_by t => sizeOf t
decreasing_by exact argsOf_lt ‹_›

end

end Inox.Rules.Coverage.Gen
