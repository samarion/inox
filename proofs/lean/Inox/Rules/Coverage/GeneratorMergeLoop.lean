/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorMergeGrows
public import Inox.Rules.Coverage.GeneratorMergeArgs

@[expose] public section

/-!
# The merge loop keeps the steps ranked

Each merged pair of calls runs a block (`pairBlock`: the symbol of the merged call, its blocker, its
arguments, its clause and meaning) on the state of the loop, in the context of the block; the state that the
loop stands for then keeps the invariant and grows the state before the branches.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

variable {X : Ctx}

namespace G

/-- The block of a merged pair of calls `tc`, `ec` on the paths `bl`: the symbol `v` of the merged call,
the blocker of the merged calls, the merged arguments, the clause and the meaning of `v`. -/
def pairBlock (o : Ops) (r : SmtTerm → SmtTerm → G SmtTerm) (cond : SmtTerm) (mb : List (List SmtTerm × SmtTerm))
    (tc ec : SmtTerm) (bl : List SmtTerm) : G (SmtTerm × List (List SmtTerm × SmtTerm)) := do
  let v ← fresh o "call" (o.sortOf tc)
  let (bm, mb') ← mergedBlocker o mb bl
  let args ← ((spineOf tc).2.zip (spineOf ec).2).mapM fun (ta, ea) => mergedArg o r cond bm ta ea
  let call := args.foldl .Apply (spineOf tc).1
  guarded bm (.eq v call) ("merge-calls", "definition")
  meaning v call
  pure (v, mb')

theorem mergeLoop_succ (o : Ops) (r : SmtTerm → SmtTerm → G SmtTerm) (cond : SmtTerm) (ms : List (SmtTerm × SmtTerm))
    (k : Nat) (tc ec : SmtTerm) (tb eb : List SmtTerm) (rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)))
    (mb : List (List SmtTerm × SmtTerm)) (T E : List (SmtTerm × SmtTerm × Tag)) :
    mergeLoop o r cond ms (k + 1) (((tc, tb), (ec, eb)) :: rest) mb T E = get >>= fun c =>
      if (!coneOk ((T ++ E).filter (!hiddenTag ·.2.2)) c.clauses.paths ms
          (tc :: ec :: rest.flatMap fun ((a, _), (c, _)) => [a, c])
          ((spineOf tc).2 ++ (spineOf ec).2 ++ tb ++ eb)) = true then mergeLoop o r cond ms k rest mb T E
      else pairBlock o r cond mb tc ec (tb ++ eb).eraseDups >>= fun p =>
        mergeLoop o r cond ms k (rest.map fun ((a, ab), (c, cb)) => ((replaceT tc p.1 1000 a, ab), (replaceT ec p.1 1000 c, cb)))
          p.2 (replaceCall tc p.1 T) (replaceCall ec p.1 E) := by
  rw [mergeLoop]
  simp only [pairBlock, bind_assoc, pure_bind]

end G

end Inox.Rules.Coverage.Gen
