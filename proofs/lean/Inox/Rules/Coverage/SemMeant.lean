import Inox.Rules.Coverage.BlocksMeant
import Inox.Rules.BlockerConsts

/-!
# The targets that mean their calls, in steps that have an order

Where the steps have an order, each block is one step, and no target means its calls
(`semTargetsP_ordered`): it means its blockers, which are of the steps before it. So `EnablesMeant` of
steps that are apart in turn follows from their shape (`enablesMeant_of_ordered`): that each target has
blockers (`Read.blockers`) and that the constants of the blockers come before them.
-/

namespace Inox.Rules.Coverage.SemMeant

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Introduced
  Inox.Rules.Coverage.Loops Inox.Rules.Coverage.MeantBlocks

/-- **No target means its calls where each block is one step**: its blockers are then of the steps before it. -/
theorem semTargetsP_ordered (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) :
    ∀ (l : List Step) (cyc : List SmtTerm) (done : List Step) (assums : List Term),
      semTargetsP s p0 cands cyc done assums (l.map ([·])) = cyc
  | [], _, _, _ => rfl
  | st :: l, cyc, done, assums => by
    rw [List.map_cons, semTargetsP]
    simp only [startsOfBlock, semOfBlock, List.filter_nil, beq_self_eq_true, ite_true, List.map_nil, List.append_nil]
    exact semTargetsP_ordered s p0 cands l cyc _ _

/-- **`EnablesMeant` of steps in order, from their shape**: steps that are apart in turn, of
which each `Enables` step introduces its target and has blockers, and each constant of its blockers is mentioned by the base clauses or is the constant of one of the
steps whose clauses mention it. -/
theorem enablesMeant_of_ordered {r : TermSteps} (ho : r.fresh.Pairwise Apart)
    (h : ∀ pre c bs post, r.fresh = pre ++ Step.enables c bs :: post → bs ≠ [] ∧ Introduces (Step.enables c bs) ∧
      ∀ b ∈ bs, ∀ p ∈ addConsts [] (__eo_to_smt b), (∃ a ∈ modelBase r, mentions p.1 p.2 (__eo_to_smt a) = true) ∨
        ∃ st' ∈ r.fresh, SelfClause st' ∧ __eo_to_smt st'.const = .UConst p.1 p.2) :
    EnablesMeant r := by
  rw [LoopCut.enablesMeant_iff]
  intro pre c bs post he
  obtain ⟨h1, hi, hcl⟩ := h pre c bs post he
  refine ⟨h1, fun hc => ?_, fun _ => ?_⟩
  · unfold semTargets at hc
    rw [blocksOf_ordered ho, semTargetsP_ordered] at hc
    cases hc
  · unfold termsBefore
    rw [List.all_eq_true]
    exact fun b hb => (constsBefore_of_apart (he ▸ ho) hi (he ▸ hcl) b hb).mentioned

/-- **`EnablesMeant` of the steps that the rules give, in order**: steps that `Read` has, apart in
turn and each introducing its constant, where each constant of the blockers of a target is mentioned
by the base clauses or is the constant of one of the steps whose clauses mention it. -/
theorem enablesMeant_of_read {apps : List App} {r : TermSteps} (hr : Read apps r.fresh)
    (ho : r.fresh.Pairwise Apart) (hi : ∀ st ∈ r.fresh, Introduces st)
    (hcl : ∀ c bs, Step.enables c bs ∈ r.fresh → ∀ b ∈ bs, ∀ p ∈ addConsts [] (__eo_to_smt b),
      (∃ a ∈ modelBase r, mentions p.1 p.2 (__eo_to_smt a) = true) ∨
        ∃ st' ∈ r.fresh, SelfClause st' ∧ __eo_to_smt st'.const = .UConst p.1 p.2) :
    EnablesMeant r :=
  enablesMeant_of_ordered ho fun _ c bs _ he =>
    have hm : Step.enables c bs ∈ r.fresh := he ▸ List.mem_append_right _ List.mem_cons_self
    ⟨hr.blockers c bs hm, hi _ hm, hcl c bs hm⟩

/-- The steps that the rule reader gives have clauses that mention their constants, but for the
`outside` steps, whose sets may be none. -/
theorem _root_.Inox.Rules.Coverage.Introduced.Read.selfClause {apps : List App} {sts : List Step} (hr : Read apps sts) {st : Step}
    (hst : st ∈ sts) (ho : ∀ c g sets, st ≠ .outside c g sets) : SelfClause st := by
  have h1 := hr.notFact st hst
  have h2 := (hr.notSkolem st hst).1
  cases st with
  | fact => cases h1
  | skolem c q ψ => exact absurd rfl (h2 c q ψ)
  | outside c g sets => exact absurd rfl (ho c g sets)
  | enables c bs => exact hr.blockers c bs hst
  | _ => trivial

/-- **`EnablesMeant` of the steps that the rules give, in order**, where each constant of a blocker
is mentioned by the base clauses of the model or is the constant of a step that isn't an `outside`
step. -/
theorem enablesMeant_of_read' {apps : List App} {r : TermSteps} (hr : Read apps r.fresh)
    (ho : r.fresh.Pairwise Apart) (hi : ∀ st ∈ r.fresh, Introduces st)
    (hcl : ∀ c bs, Step.enables c bs ∈ r.fresh → ∀ b ∈ bs, ∀ p ∈ addConsts [] (__eo_to_smt b),
      (∃ a ∈ modelBase r, mentions p.1 p.2 (__eo_to_smt a) = true) ∨
        ∃ st' ∈ r.fresh, (∀ c g sets, st' ≠ .outside c g sets) ∧ __eo_to_smt st'.const = .UConst p.1 p.2) :
    EnablesMeant r :=
  enablesMeant_of_read hr ho hi fun c bs hm b hb p hp =>
    (hcl c bs hm b hb p hp).imp_right fun ⟨st', hst', hno, he⟩ => ⟨st', hst', hr.selfClause hst' hno, he⟩

theorem blockerConstsB_spec {r : TermSteps} (h : blockerConstsB r = true) :
    ∀ c bs, Step.enables c bs ∈ r.fresh → ∀ b ∈ bs, ∀ p ∈ addConsts [] (__eo_to_smt b),
      (∃ a ∈ modelBase r, mentions p.1 p.2 (__eo_to_smt a) = true) ∨
        ∃ st' ∈ r.fresh, (∀ c g sets, st' ≠ .outside c g sets) ∧ __eo_to_smt st'.const = .UConst p.1 p.2 := by
  intro c bs hm b hb p hp
  have h1 := List.all_eq_true.mp h _ hm
  simp only [List.all_eq_true] at h1
  have h2 := h1 b hb p hp
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  refine h2.imp id fun ⟨st', hst', hno, he⟩ => ⟨st', hst', fun c g sets hc => ?_, he⟩
  subst hc
  cases hno

/-- **`EnablesMeant` of the steps that the rules give, in order, by the check of the constants of
their blockers** (`blockerConstsB`). -/
theorem enablesMeant_of_check {apps : List App} {r : TermSteps} (hr : Read apps r.fresh)
    (ho : r.fresh.Pairwise Apart) (hi : ∀ st ∈ r.fresh, Introduces st) (hb : blockerConstsB r = true) :
    EnablesMeant r :=
  enablesMeant_of_read' hr ho hi (blockerConstsB_spec hb)

end Inox.Rules.Coverage.SemMeant
