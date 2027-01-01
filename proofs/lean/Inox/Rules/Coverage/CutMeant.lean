import Inox.Rules.Coverage.LoopCut
import Inox.Rules.Coverage.SemMeant

/-!
# What the `Enables` steps mean once the loops are cut

`intendedCheck_cut` takes as its premise that the steps with their loops cut mean what the check of the intended model
asks (`EnablesMeant`), such as that the blockers that the cut leaves reach the calls of their target. This holds by
the choice of the targets that mean their calls (`semTargets`), which the checker makes after the cut: a target
whose blockers don't reach its calls any more is not one of them, and means that one of its blockers holds.
So only the shape of the steps is left (`enablesMeant_cut`): that each target has blockers, and that the constants of
these blockers, and of the definitions that the cut puts in their place, are those of steps or of base clauses
(`ConstsGiven`).
-/

namespace Inox.Rules.Coverage.CutMeant

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Introduced Inox.Rules.Coverage.Loops
  Inox.Rules.Coverage.LoopCut Inox.Rules.Coverage.MeantBlocks Inox.Rules.Coverage.SemMeant

/-- The constant `s` of sort `T` is one that a base clause mentions, or that of a step of `sts` whose clauses mention it. -/
def Given (base : List Term) (sts : List Step) (s : native_String) (T : SmtType) : Prop :=
  (∃ a ∈ base, mentions s T (__eo_to_smt a) = true) ∨ ∃ st ∈ sts, SelfClause st ∧ __eo_to_smt st.const = .UConst s T

/-- The constants of the blockers of the steps `sts`, and of the right-hand sides of their definitions, are given. -/
def ConstsGiven (base : List Term) (sts : List Step) : Prop :=
  (∀ c bs, Step.enables c bs ∈ sts → ∀ b ∈ bs, ∀ s T, mentions s T (__eo_to_smt b) = true → Given base sts s T) ∧
    ∀ c rhs, Step.define c rhs ∈ sts → ∀ s T, mentions s T (__eo_to_smt rhs) = true → Given base sts s T

theorem andParts_mentions : ∀ (n : Nat) (t x : Term), x ∈ andParts n t → ∀ s T,
    mentions s T (__eo_to_smt x) = true → mentions s T (__eo_to_smt t) = true := by
  intro n t x h s T hm
  fun_induction andParts n t with
  | case1 n a b iha ihb =>
    have hb : mentions s T (__eo_to_smt (.Apply (.Apply (.UOp .and) a) b)) =
        (mentions s T (__eo_to_smt a) || mentions s T (__eo_to_smt b)) := rfl
    rw [hb, Bool.or_eq_true]
    exact (List.mem_append.mp h).imp iha ihb
  | case2 => cases h
  | case3 => cases List.mem_singleton.mp h; exact hm

/-- The constants of what the cut leaves of a blocker are given where those of the blocker are. -/
theorem given_outsideOf {base : List Term} {sts : List Step} {names : List native_String} {b : Term}
    (hg : ConstsGiven base sts) (hb : ∀ s T, mentions s T (__eo_to_smt b) = true → Given base sts s T) :
    ∀ s T, mentions s T (__eo_to_smt (outsideOf sts names b)) = true → Given base sts s T := by
  refine outsideOf_spec (P := fun t => ∀ s T, mentions s T (__eo_to_smt t) = true → Given base sts s T)
    (fun _ _ h => by cases h) (fun a b ha hb s T h => ?_)
    (fun x hx _ s T h => hb s T (andParts_mentions _ _ _ hx s T h))
    fun c rhs hst _ x hx _ s T h => hg.2 c rhs hst s T (andParts_mentions _ _ _ hx s T h)
  have h' : (mentions s T (__eo_to_smt a) || mentions s T (__eo_to_smt b)) = true := h
  exact (Bool.or_eq_true_iff.mp h').elim (ha s T) (hb s T)

theorem selfClause_cutStep {calls : Term → Bool} {sts : List Step} {st : Step} (h : SelfClause st) :
    SelfClause (cutStep calls sts st) := by
  cases st with
  | enables c bs =>
    have he : ∃ bs', cutStep calls sts (.enables c bs) = .enables c bs' := by
      unfold cutStep
      dsimp only
      split <;> exact ⟨_, rfl⟩
    obtain ⟨bs', he⟩ := he
    rw [he]
    exact cutStep_blockers he h
  | _ => exact h

/-- **The steps with their loops cut mean what the check of the intended model asks**, given only the shape of the
steps before the cut: each target has blockers, and the constants of these and of the definitions are given. -/
theorem enablesMeant_cut {r : TermSteps} {q : List Step × List Term} (hi : ∀ st ∈ q.1, Introduces st)
    (hd : q.1.Pairwise fun a b => symName a ≠ symName b) (hl : LoopsCut (startsCall r) q.1)
    (hne : ∀ c bs, Step.enables c bs ∈ q.1 → bs ≠ [])
    (hg : ConstsGiven (modelBase (withSteps r (cutArranged r q))) q.1) :
    EnablesMeant (withSteps r (cutArranged r q)) := by
  have hi' := introduces_cutLoops (calls := startsCall r) hd hi
  have ha := acyclic_cutLoops hd hi hl
  have hfr : (withSteps r (cutArranged r q)).fresh = orderSteps (cutLoops (startsCall r) q.1).1 :=
    orderCycles_acyclic ha fun st h => (hi' st h).name
  obtain ⟨hp, ho⟩ := orderSteps_spec (cutLoops (startsCall r) q.1).1
  have hm : ∀ st, st ∈ (withSteps r (cutArranged r q)).fresh ↔ ∃ st' ∈ q.1, cutStep (startsCall r) q.1 st' = st := by
    intro st
    rw [hfr, hp.mem_iff, cutLoops_eq, List.mem_map]
  have key : ∀ s T, Given (modelBase (withSteps r (cutArranged r q))) q.1 s T →
      Given (modelBase (withSteps r (cutArranged r q))) (withSteps r (cutArranged r q)).fresh s T :=
    fun s T h => h.imp_right fun ⟨st, hst, hs, hc⟩ =>
      ⟨_, (hm _).2 ⟨st, hst, rfl⟩, selfClause_cutStep hs, by rw [cutStep_const]; exact hc⟩
  refine enablesMeant_of_ordered (by rw [hfr]; exact ho ha (fun st h => (hi' st h).name) (symName_ne_cutLoops hd))
    fun pre c bs post he => ?_
  have hmem : Step.enables c bs ∈ (withSteps r (cutArranged r q)).fresh := he ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨st, hst, hcut⟩ := (hm _).1 hmem
  have hint : Introduces (Step.enables c bs) := hi' _ (by rw [cutLoops_eq]; exact hcut ▸ List.mem_map_of_mem hst)
  cases st with
  | enables c0 bs0 =>
    have hn := hne _ _ hst
    have hc0 : c0 = c := by
      have := cutStep_const (startsCall r) q.1 (.enables c0 bs0)
      rw [hcut] at this
      exact this.symm
    subst hc0
    refine ⟨cutStep_blockers hcut hn, hint, fun b hb p hp' => key _ _ ?_⟩
    let _ : FunCodes := ⟨fun _ => 0, fun _ => rfl⟩
    have hmb := ((mem_addConsts [] p.1 p.2 _).1 hp').resolve_left List.not_mem_nil
    unfold cutStep at hcut
    dsimp only at hcut
    split at hcut
    · injection hcut with _ h
      subst h
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hb)
      exact given_outsideOf hg (hg.1 _ _ hst _ hb0) _ _ hmb
    · injection hcut with _ h
      subst h
      exact hg.1 _ _ hst _ hb _ _ hmb
  | _ => cases hcut

/-- **The check of the intended model accepts the steps with their loops cut**, where what the blockers of the calls
mention is all that keeps them from an order, by the shape of the steps alone. -/
theorem intendedCheck_cut_of_shape {r : TermSteps} {q : List Step × List Term} (hi : ∀ st ∈ q.1, Introduces st)
    (hb : ∀ st ∈ q.1, ∀ s, symName st = some s →
      (addClauseNames {} (modelBase (withSteps r (cutArranged r q)))).contains s = false)
    (hd : q.1.Pairwise fun a b => symName a ≠ symName b) (hl : LoopsCut (startsCall r) q.1)
    (hne : ∀ c bs, Step.enables c bs ∈ q.1 → bs ≠ [])
    (hg : ConstsGiven (modelBase (withSteps r (cutArranged r q))) q.1) :
    intendedCheck (withSteps r (cutArranged r q)) = true :=
  intendedCheck_cut hi hb hd hl (enablesMeant_cut hi hd hl hne hg)

/-- **The steps as the checker arranges them have an intended model, where it cuts them**, by their shape:
each target has blockers, and the constants are given. -/
theorem intendedCheck_arranged_of_shape {r : TermSteps} (hi : ∀ st ∈ (firstArranged r).1, Introduces st)
    (hb : ∀ st ∈ (firstArranged r).1, ∀ s, symName st = some s →
      (addClauseNames {} (modelBase (withSteps r (cutArranged r (firstArranged r))))).contains s = false)
    (hd : (firstArranged r).1.Pairwise fun a b => symName a ≠ symName b)
    (hl : LoopsCut (startsCall r) (firstArranged r).1)
    (hc : loopTargets (startsCall r) (firstArranged r).1 ≠ [])
    (hne : ∀ c bs, Step.enables c bs ∈ (firstArranged r).1 → bs ≠ [])
    (hg : ConstsGiven (modelBase (withSteps r (cutArranged r (firstArranged r)))) (firstArranged r).1) :
    intendedCheck (arranged r) = true :=
  intendedCheck_arranged hi hb hd hl hc (enablesMeant_cut hi hd hl hne hg)

end Inox.Rules.Coverage.CutMeant
