# Plan, status and next steps

The state of the work on the Lean proofs. This page changes with every merge into this branch; the last
section lists the changes. [What is not proved](not-proved.md) says in detail what the theorems leave out.

Last update: December 24, 2026, 21:55 (Zurich).

## The goal

1. **Soundness.** If the checker accepts a certificate, the original Inox query has no solution, for
   inputs over every type.
2. **The converse.** The checker accepts every certificate that Inox can produce.

Both are meant for all types at once: a definition or lemma takes a type or a kind as a parameter, and a
case for integers alone counts as a gap. The regression certificates measure progress; they are not the goal.

## The design

The proof has one statement and one pipeline.

1. **Read.** `readInput` gives the problem: the program, the variables and the constraints. The kinds, the
   simplification steps and the names in a certificate are hints that nothing trusts.
2. **Simplify and encode.** Each step maps a solution to a solution. Bags are such a step.
3. **Link.** One relation between the values of the input and those of the query, by recursion on the type,
   gives a model of the query from a solution.
4. **Cover.** Each fact of the script holds in this model by a rule, or follows from facts before it.
5. **Conclude.** Logos shows that the query has no model, so the problem has no solution.

## The pull requests

| Pull request | Content | Status |
|---|---|---|
| 1 | An accepted certificate rules out every solution of the original query | Merged upstream (#813, #814) |
| 2 | Quotients: sorts compared by an equivalence that the program gives, in the lowering, the link and the rules | On this branch; the remaining gates are to be settled |
| 3 | One semantics of admissible function values (maps with function keys, sets of functions), and the converse | The semantics is on this branch; the converse is in progress |

## Status

| Piece | What it adds | Status |
|---|---|---|
| Merge of the lines of work | One tree with quotients, joined semantics, bags and polymorphic functions | Done, and kept up to date in batches |
| Joined semantics | One semantics of admissible function values | On this branch |
| Typed values, quantifiers | Quantifiers in connectives and over refined types | On this branch |
| Collections in function values | Sets and maps of any type inside lambdas | On this branch |
| Lambdas under partial functions | Function values that may not terminate | On this branch; the last part waits for the full build |
| Quotients | Quotient sorts in the link and the lowering | On this branch; functions and datatypes next to quotients continue |
| Bags | Functions, contracts, datatypes and polymorphism next to bags, bags of quotient values | Partly on this branch; the rest is on `proof-lines-encoder` and `quotient-bags-certify` |
| Maps with finitely many keys | A corrected comparison of maps in the semantics | On `proof-lines-encoder`, which still has an open case |
| Converse: reading | Every printed input is read back | On this branch |
| Converse: well-typed inputs | A checker that names why an input isn't well typed for the lowering | On this branch, proved sound |
| Converse: steps and rules | Every simplification step and every clause that Inox records is accepted | In progress |
| Clean-up | Input page, coverage page, stale names, dead code | Not started |

### Checks

| Commit | Full build | Regression certificates proved |
|---|---|---|
| `1f0d6f607` | Passes, 6,013 modules, no `sorry` | 399 of 444 (27 refused, 18 in files that take over 200 seconds) |
| `3faa6377c` | Passes, 6,023 modules, no `sorry` | 399 of 444 |
| `823e319e7` (`proof-lines-merged`) | Passes, 6,057 modules, no `sorry` | 402 of 444 (29 refused, 13 in files that take over 200 seconds) |

`certify_sound_closed`, the theorem without assumptions on Logos, passes at `82a8bcbb8` and `1f0d6f607`. Its
check takes over three hours on GitHub, almost all of it for the proofs of Logos themselves. It is run again before a pull
request, and when the version of Logos or the statement of the theorem changes, not at every merge.

## Next steps

1. Finish the full build of the batch that was just merged, and measure it: sets and maps of any elements as
   arguments of witnesses, function values that need not terminate at types of any order, lambdas that call
   uninterpreted or recursive functions, and faster proofs of the lowering.
   Then take the rest of `merged-function-values`: datatypes that hold functions as arguments of witnesses.
2. Accept quantifiers over any type in the bodies of functions (in progress in its own branch).
3. Merge `proof-lines-encoder` once its last case is closed, then `quotient-bags-certify`, which builds on it.
4. Settle what is left for the quotients pull request, and prepare it.
5. Finish the converse: the steps of the simplification, then the rules.
6. Take up the certificates that are still refused, and the clean-up.

## Changes

- **December 24, 21:55.** The check of the closed theorem no longer runs at every merge.
- **December 24, 21:30.** The files that the new batch touches check one by one up to the rules; the full build is
  running.
- **December 24, 21:05.** The full build of `823e319e7` passes: `proof-lines-merged` moves to it. Three more
  certificates are proved, none is lost, and measuring all of them takes less than half the time. The next batch is merged and under
  repair.
- **December 24, 20:20.** Page added. Since `3faa6377c`, the branch has gained lambdas as arguments, lambdas under
  partial functions, comparisons of functions by their results, and collections in function values.
