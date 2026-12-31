# Programs in which no recursion reaches an assumption

The theorems of the certificates take `AssumptionsAlike` as a premise in every program whose functions
assume something about function values: what is assumed holds alike of function values with equal results.
`assumptionsAlike_of_founded` derives it from `FoundedAsms`, which nothing decides yet. This page states what
a check can give, what is proved of it, and what is left.

## The check

`rankedBy S r sr P` (`Inox/Joined/AsmRanked.lean`), with the safe names `S := safeFns P`, ranks `r` of the
functions and levels `sr` of the sorts. `ranked P` computes the ranks: it raises that of each function whose body
doesn't pass, until all do, or as often as the ranks could need.

- A function calls none of a higher rank. In its lambdas, and in the propositions that it assumes, it
  calls only ones of lower ranks.
- An assumed proposition quantifies over closed types whose values hold no functions, without refinements.
- Functions that come to no assumption, and whose arguments and results hold no functions, are free.
- The values of each sort have a fixed number of levels of functions, `sr s` (`lvlTy`): its fields have no more.

Why each condition is there:

| Without it | Program whose assumption depends on itself |
|---|---|
| Lower ranks in assumptions | `f(g) = assume(forall x. g(x) > f(g)) 0` |
| Lower ranks in lambdas | `h(k) = assume(forall x. k(x) > 0) 0`, `g(x) = h(y => g(y))` |
| No quantifier over functions | `h() = assume(forall k: Int => Int. k(0) = k(0)) 0`, at `k = (x => h())` |
| Closed quantified types | the same with `forall k: T`, at `T = Int => Int` |
| Levels of the sorts | `D(k: D => Int)`, whose values can be applied to themselves |

The ordinary use passes: `h(f) = assume(forall x: Int. f(x) > 0) f(0)`, called with any lambda, and
functions such as `map` that recurse outside of lambdas and assumptions. A function that assumes its own
postcondition at a recursive call doesn't, although its recursion may decrease: it keeps the premise. So
does a quantifier over a type parameter, and so does every program with a sort of functions that give values of the
sort, such as a stream `S(next: Int => S)`.

The check misses four conditions that the proof needs, and has to be corrected:

- A constructor whose sort has an invariant counts as a call of the invariant.
- A proposition is a value only in an assumption: `x => forall y. ...` is rejected.
- The fields of the sorts are of declared types, which hold no propositions but in function values.
- `progPartial P = false`: with a partial function, a quantifier holds also only where its body ends, so that the truth
  of a proposition asks for more than the truths of its operands.

## What is proved

    theorem asmsAlike_of_plan (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hpp : progPartial P = false)
        (hC : FieldLvls C P) (hQ : AsmPlan O P Good Q G) : AsmsAlike O P

(`Inox/Joined/AsmSelf.lean`), for typed terms and values of every type. `AsmPlan` says that the expressions have ranks:

- `Q k` are the parts (`Parts`) of the expressions of the rank `k`. They call functions whose bodies are of `Q j` for a
  `j ≤ k`, or that ask for no assumption (`SilentCall`). The bodies of their lambdas, and the operands of
  what they assume, are of `Q j` for a `j < k`.
- What they assume, and what type-checked closures assume, is a proposition that type checks (`PropR`), and that quantifies over closed
  types without functions (`QuantOk`).
- The bodies of the closures that the semantics admits are of some rank, and their variables of types of `G`, whose values hold
  propositions only in function values.

It gives `AsmsAlike` and not `FoundedAsms`, which is false of many programs that pass: `PropOk` and
`Oracle.EndsFor` ask that the operands of an assumption have evaluations that end. In a program with
`loop(x) = loop(x)`, the closure `x => loop(x)` is a value of `Int => Int`, and `f(x) > 0` doesn't end at it,
although nothing is undetermined. So `FoundedAsms` stays, for recursion that decreases.

The proof:

1. `funRel` relates two function values if the results of the first with any consistent answers
   (`Oracle.ConsistentC`) are results of the second where only the assumptions that are determined to hold do (`detAns`). It is
   defined by recursion on the levels of the types (`atLvl_eq`, `funRel_iff`, in `AsmLevels.lean`).
2. The definition of a proposition reads the truths of its operands only positively (`prop_rhs`, in `AsmTruth.lean`).
3. Evaluation at the rank `k` keeps the relation (`eval_ranked`, in `AsmEval.lean`), by induction on `k`, then on the
   fuel. A lambda needs its body at all fuels, and an assumption its operands, which are of lower ranks.
   An operand that holds with some consistent answers is determined to hold (`oper_ranked`): if its definition held with
   none, it would be determined not to hold. So an assumption that holds with some is determined to (`asm_ranked`).
4. The values that the semantics admits are related to themselves (`self_rel`, in `AsmSelf.lean`).
5. Now `AsmsAlike`, whose environments are related by another leaf relation, with one oracle. An assumption that holds in
   the first is determined to, by 3 and 4. By induction on determination, what is determined to be true in the first
   environment is in the second (`ask_alike`): the answers that say only what a step of determination needs make the
   operands true in the first, so the oracle's answers do in the second, where 3 and 4 make that determined.

## What is left

1. The corrections of the check above.
2. `AsmPlan` from the check: a rank `r` of a function gives the level `D * r + D - 1`, where `D` is more than the
   depth of lambdas and propositions in any body, so that each lambda and each assumption is a level below what it is in.
3. Every assumption of a program type checks at the instances that its functions are typed at. `tcE` asks this only of
   those that have function values among their variables (`assumedAt`), so it is to be checked of the others.
4. The lambdas that the oracle lists are those of the program (`Oracle.listing`), so the check reads their bodies with the program.
5. Recursion that reaches no assumption (`silentFn`) needs no rank, as such an evaluation reads no answers
   (`NoAsmEval.lean`).
6. The use of `ranked` in the checker next to `asmsFixed`, and in the theorem of the certificates.

**The interpretations.** `AssumptionsAlike` ranges over all programs that `InputProgram` gives, with any
interpretations of the uninterpreted functions, and one of them may be `u(x) = h(y => u(y))`. So the check has
to read the interpretations as well (`rankedBy` does), and the theorem of the certificates would ask it of the
interpretations that a user gives: a condition that is decidable, in place of one that isn't. That changes what
the final theorem says, and is to be decided before it is used there. In an input without uninterpreted
functions, no premise is left.
