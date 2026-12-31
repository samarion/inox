# Programs in which no recursion reaches an assumption

The theorems of the certificates take `AssumptionsAlike` as a premise in every program whose functions
assume something about function values: what is assumed holds alike of function values with equal results.
`assumptionsAlike_of_founded` derives it from `FoundedAsms`, which nothing decides yet. This page states what
a check can give, and plans the proof. Nothing on it is proved except where a name of a theorem is given.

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

## The statement

    theorem asmsAlike_of_ranked (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hP : closedTC P = true)
        (h : ranked P = true) : AsmsAlike O P

for typed terms and values of every type. It gives `AsmsAlike` and not `FoundedAsms`, which is false of many
programs that pass: `PropOk` and `Oracle.EndsFor` ask that the operands of an assumption have evaluations
that end (`Oracle.EndsLow`). In a program with `loop(x) = loop(x)`, the closure `x => loop(x)` is a value of
`Int => Int`, and `f(x) > 0` doesn't end at it, although its evaluation asks no assumption, so that nothing is
undetermined. It isn't enough to ask instead that these evaluations ask only for determined assumptions:
`bool_alike` relates runs in all answers that are consistent, and which assumptions a run asks isn't something
that the relation of two runs says. So `FoundedAsms` stays, for recursion that decreases, and the check has a
proof of its own.

**The interpretations.** `AssumptionsAlike` ranges over all programs that `InputProgram` gives, with any
interpretations of the uninterpreted functions, and one of them may be `u(x) = h(y => u(y))`. So the check has
to read the interpretations as well (`rankedBy` does), and the theorem of the certificates would ask it of the
interpretations that a user gives: a condition that is decidable, in place of one that isn't. That changes what
the final theorem says, and is to be decided before it is used there. In an input without uninterpreted
functions, no premise is left.

## The proof

Consistent answers (`Oracle.ConsistentC`) agree on the determined questions and are free on the others. Take a set
`V` of pairs of consistent answers, which holds `(q', q)` with `(q, q')`. Two closures of a type are *alike* for `V` if,
on arguments of the type that are alike, their results with `q` and `q'` are alike for each `(q, q')` of `V`, and
one gets stuck or has no value where the other does. At the other types, values are alike as the typed relation `TRq`
says. So this is `TRq` with a leaf relation `L` that alone relates closures (`¬L.syn`, `TRi.sem`), and `L` is defined by
recursion on the levels of the types (`lvlTy`): at a type of the level `d`, it asks for `TRq` with the `L` of the
levels below `d`, which is the same at each level above that of the type.

1. The relation, and that the `L` of all levels from that of a type on give the same `TRq` at the type.
2. `StepOk`, from which `tr_step_s` proves that evaluation keeps `TRq`, takes any answers on both sides and any condition
   on the parts of the expression (`Parts`). It has to take assumptions where `¬L.syn`: `Parts.prop` allows
   propositions as values and assumptions at once, so `Parts` needs a field for the assumptions alone; and `StepOk.mono`
   asks that what holds with the first answers holds with the second, which is only needed of what the expression assumes.
3. **Main lemma**: a typed expression whose calls outside lambdas and propositions are of ranks up to `k`,
   and the others of ranks below `k`, gives results that are alike in environments that are. By induction on `k`,
   then on the fuel of one side: `StepOk` holds, as a call of the rank `k` takes the fuel, and a lambda and
   the parts of an assumption, which need all fuels, have only calls of lower ranks. An application follows from the relation.
4. An assumption in such an expression is determined, and alike in both environments: by 3 at the lower ranks with all pairs
   of consistent answers, its operands give the same Booleans, and end alike, with the quantified values alike as they hold no
   functions. So its definition gives the same with all consistent answers, which is a step of determination
   (`Oracle.DetC.closed`). The typings that it asks are determined, as the quantified types have no refinement and the
   invariants of the sorts come to no assumption (`NoAsmTypesDet.lean`).
5. A closure that type checks is alike to itself, by 3 at all ranks: it is a typed expression in an environment
   of smaller values. What it assumes, if the oracle lists it, is what a function of the program assumes (`AsmOk`).
6. `AsmsAlike` is about environments that `TRq` relates with another leaf relation `L'`, which keeps the evaluations
   with one oracle, of the consistent answers `q`. These are alike for the pair `(q, q)` alone: closures of one body by 3, and those
   that `L'` relates by 5 for one of them, as their results on the same arguments are related. With 3 for
   this pair, the parts of an assumption give the same in both environments with `q`, and by 4 it is determined in each.
7. The use of `ranked` in the checker next to `asmsFixed`, and in the theorem of the certificates.

Recursion that reaches no assumption (`silentFn`) needs no rank, as such an evaluation reads no answers (`NoAsmEval.lean`).
