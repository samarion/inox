import Inox.Rules.Coverage.LoopCut

/-!
# The check of the intended model, block by block

`intendedCheck_of_ordered` covers steps that have an order, so that each block is one step. Where
the targets that don't mean their calls have later blockers too, as `arrangement` gives them, the
steps of a target and of its blockers depend on each other and make blocks of several steps, which
the check reads in their least fixed point (`extend_sat_block`) where they are monotone in the
block's constants (`blockMonoB`).

`BlocksMeant r` says what the check asks of each block of `r`, in the order of `blocksOf`: a block of
one step is fresh after the blocks before it and its `Enables` step means what the check asks
(as `EnablesMeant` says of a step), and a block of several steps is fresh together (`BlockFresh`,
`blockMonoB` included) and each of its `Enables` steps means what the check asks, with the block
done. `intendedCheck_of_blocks` proves that the check accepts it, given distinct targets.
`BlocksMeant` is then the premise on what the rules make of their blocks, and `RuleChecker` counts
the blocks of the rules that aren't monotone (`MONO` lines of the chains report).
-/

namespace Inox.Rules.Coverage.MeantBlocks

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Rules.Coverage.Loops

/-- What the check asks of the block `b` after the steps `done` and the clauses `assums`, of which
`names` are the names. -/
def BlockMeant (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm)
    (names : Std.HashSet native_String) (done : List Step) (assums : List Term) (b : List Step) : Prop :=
  (∃ st, b = [st] ∧ freshB st names = true ∧ enablesOkB s p0 cands cyc done assums st = true ∧
      blockersBefore cyc assums st = true) ∨
    (blockFreshB (isCyc cyc) b names = true ∧ ∀ st ∈ b, enablesOkB s p0 cands cyc (done ++ b) assums st = true)

theorem blocksOkB_of {s : CondSrc} {p0 : Paths} {cands : List (SmtTerm × SmtTerm)} {cyc : List SmtTerm} :
    ∀ (blocks : List (List Step)) (names : Std.HashSet native_String) (done : List Step) (assums : List Term),
      (∀ pre b post, blocks = pre ++ b :: post →
        BlockMeant s p0 cands cyc (addClauseNames names (pre.flatten.flatMap Step.clauses)) (done ++ pre.flatten)
          (assums ++ pre.flatten.flatMap Step.clauses) b) →
      blocksOkB s p0 cands cyc names done assums blocks = true
  | [], _, _, _, _ => rfl
  | b :: bs, names, done, assums, h => by
    have hb := h [] b bs rfl
    simp only [List.flatten_nil, List.flatMap_nil, List.append_nil] at hb
    have hn : addClauseNames names [] = names := rfl
    rw [hn] at hb
    unfold blocksOkB
    rw [Bool.and_eq_true]
    refine ⟨?_, blocksOkB_of bs _ _ _ fun pre b' post he => ?_⟩
    · rcases hb with ⟨st, rfl, h1, h2, h3⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, h3, Bool.and_self, Bool.true_or]
      · rw [Bool.or_eq_true]
        exact .inr (by rw [Bool.and_eq_true, List.all_eq_true]; exact ⟨h1, h2⟩)
    · have := h (b :: pre) b' post (by rw [he]; rfl)
      simpa only [List.flatten_cons, List.flatMap_append, addClauseNames, List.foldl_append,
        List.append_assoc] using this

/-- What the check asks of each block of `r`. -/
def BlocksMeant (r : TermSteps) : Prop :=
  ∀ pre b post, blocksOf r.fresh = pre ++ b :: post →
    BlockMeant (condSrcOf r) (pathsOf r) (startCands r) (semTargets r)
      (addClauseNames (addClauseNames {} r.base) (pre.flatten.flatMap Step.clauses)) pre.flatten
      (r.base ++ pre.flatten.flatMap Step.clauses) b

/-- **The check of the intended model accepts steps block by block**, where each block is fresh
after those before it, monotone in its constants if it has several steps, and its `Enables` steps
mean what the check asks. -/
theorem intendedCheck_of_blocks {r : TermSteps} (hd : r.fresh.Pairwise fun a b => symName a ≠ symName b)
    (hm : BlocksMeant r) : intendedCheck r = true := by
  unfold intendedCheck
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨targets_nodup hd, blocksOkB_of _ _ [] r.base fun pre b post he => by
    simpa only [List.nil_append] using hm pre b post he⟩

end Inox.Rules.Coverage.MeantBlocks
