/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorOutCost
public import Inox.Rules.Coverage.GeneratorInoxOps

@[expose] public section

/-!
# The renaming of binders costs nothing

`freshenL` (Inox's `freshenLocals`) keeps every node of a term and renames only variables and binders, so it keeps
`outCost` for operations whose calls, and the functions of their calls, don't see those names (`outCost_freshenL`), as
Inox's operations are (`inoxOps_outCost_freshenL`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh InoxOps

theorem glueW_freshenL (ρ : native_String → native_String) (env : List ((native_String × SmtType) × native_String))
    (t : SmtTerm) : glueW (freshenL ρ env t) = glueW t := by
  cases t
  case or a b =>
    cases b
    case Boolean c => cases c <;> rfl
    all_goals rfl
  case and a b =>
    cases b
    case Boolean c => cases c <;> rfl
    all_goals rfl
  all_goals rfl

theorem bodiesOf_freshenL_eq (ρ : native_String → native_String) (env : List ((native_String × SmtType) × native_String))
    (t : SmtTerm) : ∃ env', bodiesOf (freshenL ρ env t) = (bodiesOf t).map (freshenL ρ env') := by
  cases t <;> simp [freshenL, bodiesOf]
  exact ⟨_, rfl⟩

/-- **The renaming keeps the cost**, for operations whose calls and whose functions of calls don't see the names of
variables and binders. -/
theorem outCost_freshenL (o : Ops) (C : SmtTerm → Nat → Nat) (ρ : native_String → native_String)
    (hcall : ∀ env t, o.call (freshenL ρ env t) = o.call t)
    (hhead : ∀ env t, o.call t = true → (spine (freshenL ρ env t)).1 = (spine t).1) :
    ∀ env t, outCost o C (freshenL ρ env t) = outCost o C t
  | env, t => by
    have ha : ((argsOf t).map fun a => outCost o C (freshenL ρ env a)) = (argsOf t).map (outCost o C) :=
      List.map_congr_left fun a h => by
        have := argsOf_lt h
        exact outCost_freshenL o C ρ hcall hhead env a
    obtain ⟨env', hb⟩ := bodiesOf_freshenL_eq ρ env t
    have hb' : ((bodiesOf t).map fun b => (outCost o C (freshenL ρ env' b) + 1) * (2 * outCost o C (freshenL ρ env' b) + 8)) =
        (bodiesOf t).map fun b => (outCost o C b + 1) * (2 * outCost o C b + 8) :=
      List.map_congr_left fun b h => by
        have := bodiesOf_lt_oc h
        rw [outCost_freshenL o C ρ hcall hhead env' b]
    rw [outCost_eq, outCost_eq o C t, glueW_freshenL, argsOf_freshenL, hb, List.map_map, List.map_map, hcall]
    simp only [Function.comp_def, ha, hb']
    split
    · next hc => rw [hhead env t hc]
    · rfl
termination_by _ t => sizeOf t

theorem spine_freshenL (ρ : native_String → native_String) (env : List ((native_String × SmtType) × native_String))
    (f : SmtTerm) : spine (freshenL ρ env f) = (freshenL ρ env (spine f).1, (spine f).2) := by
  fun_induction spine f with
  | case1 f a ih => simp only [freshenL, spine, ih]
  | case2 t ht => cases t <;> simp_all [freshenL, spine]

/-- Whether a chain of applications ends at a function of `heads`, as Inox's operations tell their calls. -/
def inoxHeadCall (heads : List (native_String × Nat)) : SmtTerm × Nat → Bool
  | (.UConst s _, k) => heads.contains (s, k + 1) && !isFreshName s
  | _ => false

theorem inoxHeadCall_freshenL (heads : List (native_String × Nat)) (ρ : native_String → native_String)
    (env : List ((native_String × SmtType) × native_String)) (hd : SmtTerm) (k : Nat) :
    inoxHeadCall heads (freshenL ρ env hd, k) = inoxHeadCall heads (hd, k) := by
  cases hd <;> simp [freshenL, inoxHeadCall]

theorem inoxOps_call_eq (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders) (t : SmtTerm) :
    (inoxOps heads refs bnd).call t = match t with
      | .Apply f _ => inoxHeadCall heads (spine f)
      | _ => false := by
  cases t <;> rfl

/-- **The renaming of binders doesn't change the cost of a term for Inox's operations.** -/
theorem inoxOps_outCost_freshenL (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders)
    (C : SmtTerm → Nat → Nat) (ρ : native_String → native_String) (env : List ((native_String × SmtType) × native_String))
    (t : SmtTerm) : outCost (inoxOps heads refs bnd) C (freshenL ρ env t) = outCost (inoxOps heads refs bnd) C t := by
  refine outCost_freshenL _ C ρ (fun env t => ?_) (fun env t hc => ?_) env t
  · rw [inoxOps_call_eq, inoxOps_call_eq]
    cases t <;> first | rfl | (simp only [freshenL]; rw [spine_freshenL, inoxHeadCall_freshenL])
  · rw [inoxOps_call_eq] at hc
    cases t <;> simp only at hc <;> try cases hc
    rename_i f a
    simp only [freshenL, spine, spine_freshenL]
    generalize spine f = sp at hc
    rcases sp with ⟨hd, k⟩
    cases hd <;> simp [inoxHeadCall] at hc
    simp [freshenL]

end Inox.Rules.Coverage.Gen
