# Programs whose assumptions are well-founded, by a check

The theorems of the certificates take `AssumptionsAlike` as a premise in every program whose functions
assume something about function values. `assumptionsAlike_of_founded` derives it from `FoundedAsms`, which
nothing decides yet. This page states what a check can give, and plans the proof. Nothing on it is proved
except where a name of a theorem is given.

## The check

`rankedBy S r sr P` (`Inox/Joined/AsmRanked.lean`), with the safe names `S := safeFns P`, ranks `r` of the
functions and `sr` of the sorts. `ranked P` computes the ranks: it raises that of each function whose body
doesn't pass, until all do, or as often as the ranks could need.

- A function calls none of a higher rank. In its lambdas, and in the propositions that it assumes, it
  calls only ones of lower ranks.
- An assumed proposition quantifies over closed types whose values hold no functions, without refinements.
- Functions that come to no assumption, and whose arguments and results hold no functions, are free.
- A sort whose values hold functions is strictly positive, by the ranks of the sorts.

Why each condition is there:

| Without it | Program whose assumption depends on itself |
|---|---|
| Lower ranks in assumptions | `f(g) = assume(forall x. g(x) > f(g)) 0` |
| Lower ranks in lambdas | `h(k) = assume(forall x. k(x) > 0) 0`, `g(x) = h(y => g(y))` |
| No quantifier over functions | `h() = assume(forall k: Int => Int. k(0) = k(0)) 0`, at `k = (x => h())` |
| Closed quantified types | the same with `forall k: T`, at `T = Int => Int` |
| Positive sorts | `D(k: D => Int)`, whose values can be applied to themselves |

The ordinary use passes: `h(f) = assume(forall x: Int. f(x) > 0) f(0)`, called with any lambda, and
functions such as `map` that recurse outside of lambdas and assumptions. A function that assumes its own
postcondition at a recursive call doesn't, although its recursion may decrease: it keeps the premise. So
does a quantifier over a type parameter.

## The statement

    theorem foundedAsms_of_ranked (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hP : closedTC P = true)
        (h : ranked P = true) : FoundedAsms O P

for all typed terms and values that `FoundedAsms` quantifies over, at every type. Two changes come first,
as the statement is false without them.

1. **`FoundedAsms` asks too much of recursion.** `PropOk` and `Oracle.EndsFor` ask that the operands of an
   assumption have evaluations that end (`Oracle.EndsLow`). In a program with `loop(x) = loop(x)`, the
   closure `x => loop(x)` is a value of `Int => Int`, and `f(x) > 0` doesn't end at it, although this
   evaluation asks no assumption and its result is determined. What the proofs need is that the evaluation
   *asks only for determined assumptions*. In place of `EndsLow E P env e`:

       def Oracle.Settled (O : Oracle) (E : Question → Bool → Prop) (P : Program) (env : Env) (e : Expr) : Prop :=
         ∀ qa, (∀ r γ, E r γ → qa r = γ) → ∀ v, v ≠ .OutOfFuel →
           (∃ n, eval_with O qa P true n env e = v) → ∃ n, eval_with O (lowOf E) P true n env e = v

   An evaluation that ends with the low answers is settled, so this only weakens the premise.
   The condition of partial functions on the bodies of quantifiers (`he` of `PropOk.all`) goes away with it.
2. **The interpretations.** `FoundedInputs` ranges over all programs that `InputProgram` gives, with any
   interpretations of the uninterpreted functions, and one of them may be `u(x) = h(y => u(y))`. So the
   check has to read the interpretations as well (`rankedBy` does), and the theorem of the certificates
   would ask it of the interpretations that a user gives: a condition that is decidable, in place of one
   that isn't. That changes what the final theorem says, and is to be decided before it is used there.
   In an input without uninterpreted functions, no premise is left.

## The proof

Call a value *settled* at a type if it holds no functions, or if its parts are settled at theirs, or if it is
a closure whose application to settled arguments is settled with any fuel, and gives settled results. This is
defined by recursion on the ranks of the sorts and on the types, and as the least such relation on the data
of one rank, which the positivity of the sorts allows (`posField`).

1. `Settled` in place of `EndsLow` in `StrictDet.lean`, `AsmFounded.lean` and `AsmDetermined.lean`. The step
   that uses it is `bool_alike`: related environments give the same results by `tr_congr_k`, applied
   with the low answers and with the consistent ones, in both directions.
2. The settled values, and that values without functions are settled.
3. **Main lemma**: a typed expression whose calls outside lambdas and propositions are of ranks up to `k`,
   and the others of ranks below `k`, is settled in a settled environment, and its results are settled. By
   induction on `k`, then on the fuel, then on the expression. A call of the rank `k` takes the fuel. A lambda
   needs all fuels, and an assumption too, and both have only calls of lower ranks, for which the lemma holds
   with any fuel. An application is settled since the function value is.
4. An assumption is strictly determined in a settled environment: its operands are settled by 3 with the
   quantified values by 2, and its typings are determined, as the types have no refinement and the
   invariants of the sorts come to no assumption (`NoAsmTypesDet.lean`). A nested assumption is a smaller expression.
5. Every value that `FoundedAsms` takes is settled: a closure that type checks is a typed expression, in an
   environment of smaller values, whose calls are of the functions of the program, for all of which 3
   holds now. What it assumes, if the oracle lists it, is what a function of the program assumes
   (`AsmOk`), so that the check has read it.
6. `ranked`, its use in the checker next to `asmsFixed`, and the theorem of the certificates.

Recursion that reaches no assumption (`silentFn`) is settled at once, as such an evaluation reads no answers
(`NoAsmEval.lean`). The first part to prove is 1, which stands alone and weakens the premise for everyone.
