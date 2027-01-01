# Programs in which no recursion reaches an assumption

The theorems of the certificates take `AssumptionsAlike` as a premise in every program whose functions
assume something about function values: what is assumed holds alike of function values with equal results.
`assumptionsAlike_of_founded` derives it from `FoundedAsms`, which nothing decides yet. This page states what
a check can give, what is proved of it, and what is left.

## What the premise asks

`AsmsAlike` (`Inox/Joined/TypedClosures.lean`) asks that an assumption that holds in an environment holds in a related
one. It asks this of the assumptions that evaluation can come to (`AsmAt`): those that match one of the program
with the type bindings where they are evaluated (`AsmFrom P tys p`), and that read function values.

- The bodies of the functions and of the interpretations assume what the program does (`ProgAssumes`).
- So do the closures that the semantics admits, up to names: they match a lambda of the program, or are pure
  (`asmFrom_admissible`).
- `lamsPure`, which checks the terms of the input, takes assumptions only about values that evaluation tells apart.

The type bindings are part of the condition because `TyAgree` relates them to the types of `tcE` only up to
refinements. Take `f(k) = assume(forall x: Int. k(x) > 0) 0`. The instances of `tcE` also hold the assumption under other
names, `forall x: T. k(x) > 0` with `T = Int`. Where `T` is bound to `{x: Int | b(x)}` and the answers don't determine
`b(x)`, two consistent oracles may differ on it. Before, `AsmsAlike` asked for that assumption too, so it can't have held
of this program. This argument is not proved in Lean. Now `T` has to be bound to `Int`, as the program says.

## The check

`rankedBy S r sr top P` (`Inox/Joined/AsmRanked.lean`), with the safe names `S := safeFns P`, ranks `r` of the
functions, levels `sr` of the sorts, and a bound `top` of the ranks of the functions that come to no assumption. `ranked P` computes the ranks: it raises that of each function whose body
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

The check also asks what the proof needs of the rest of the program:

- A constructor whose sort has an invariant counts as a call of the invariant.
- A proposition is a value only in an assumption: `x => forall y. ...` is rejected, and so is a lambda or another assumption
  in an operand of an assumed proposition.
- `progPartial P = false`, a premise of its own: with a partial function, a quantifier holds also only where its body
  ends, so that the truth of a proposition asks for more than the truths of its operands.

## What is proved

    theorem asmsAlike_of_plan (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hpp : progPartial P = false)
        (hC : FieldLvls C P) (hQ : AsmPlan O P Good Q) : AsmsAlike O P

(`Inox/Joined/AsmSelf.lean`), for typed terms and values of every type. `AsmPlan` says that the expressions have ranks:

- `Q k` are the parts (`Parts`) of the expressions of the rank `k`. They call functions whose bodies are of `Q j` for a
  `j ≤ k`, or that ask for no assumption (`SilentCall`). The bodies of their lambdas, and the operands of
  what they assume, are of `Q j` for a `j < k`.
- What they assume, and what type-checked closures assume, is a proposition that type checks (`PropR`), and that quantifies over closed
  types without functions (`QuantOk`). Each may type check with a table of instances of its own, so that no one finite table is
  needed for the whole program.
- The bodies of the closures that the semantics admits are of some rank.

The check gives such ranks:

    theorem asmsAlike_of_ranked (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hpp : progPartial P = false)
        (h : rankedBy S r sr top P = true) (hA : AsmsTyped O P (silentName ..) r) : AsmsAlike O P

(`Inox/Joined/AsmPlanOf.lean`). A function that comes to no assumption needs no rank (`silentCall_of`), as its evaluation
reads no answers. `AsmsTyped` asks that what the bodies and the closures assume type checks, and that closures and assumptions
that match those of the program have ranks. It follows from the check as well, but for one part:

    theorem asmsTyped_of_ranked (hLL : LamsListed O P T) (h : rankedBy S r sr top P = true)
        (hB : ∀ g, r g ≤ B) (hF : FoAsms O P) : AsmsTyped O P (silentName ..) r

(`Inox/Joined/AsmTyped.lean`). Ranks carry over to what matches (`rankParts_pair`), and the instances of `tcE` have the type
check of each assumption about function values (`assumed_opT`). They have none of the assumptions about values that evaluation
tells apart, which `tcE` lets through: `FoAsms` asks that these type check. It is enough to check the bodies of the program once, with
their type parameters for themselves (`RootsOk`):

    theorem foAsms_of_roots (hO : O.Sound) (hLL : LamsListed O P S) (hR : RootsOk P S) : FoAsms O P

(`Inox/Joined/AsmGeneric.lean`).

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
4. The values that the semantics admits are related to themselves (`self_rel`, in `AsmSelf.lean`). Any two propositions are related
   as values (`TRi.any`), since no ranked expression reads one.
5. Now `AsmsAlike`, whose environments are related by another leaf relation, with one oracle. An assumption that holds in
   the first is determined to, by 3 and 4. By induction on determination, what is determined to be true in the first
   environment is in the second (`ask_alike`): the answers that say only what a step of determination needs make the
   operands true in the first, so the oracle's answers do in the second, where 3 and 4 make that determined.

## What is left

1. A check that gives `RootsOk`. For each assumption of the program about values that evaluation tells apart, a finite list of
   the instances that its calls reach, over the type parameters of the function that makes it. The list is type checked once, and its
   instances follow, as type checks survive instantiation.
2. The use of `ranked` in the checker next to `asmsFixed`, and in the theorem of the certificates.

**The interpretations.** `AssumptionsAlike` ranges over all programs that `InputProgram` gives, with any
interpretations of the uninterpreted functions, and one of them may be `u(x) = h(y => u(y))`. So the check has
to read the interpretations as well (`rankedBy` does), and the theorem of the certificates would ask it of the
interpretations that a user gives: a condition that is decidable, in place of one that isn't. That changes what
the final theorem says, and is to be decided before it is used there. In an input without uninterpreted
functions, no premise is left.
