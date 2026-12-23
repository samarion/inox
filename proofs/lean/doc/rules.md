# The rules of the unrolling, one soundness lemma per kind

The plan for proving the rules of the unrolling sound kind by kind, rather than recognising the
facts of each certificate. `Inox/Rules/` holds what is done of it.

## The claim

The README of the certificates (`src/main/scala/inox/solvers/certificates/README.md`) and
`unrolling/RuleKernel.scala` say what the unrolling relies on: **every clause of the script holds
under the intended interpretation of every solution**, where a blocker holds iff evaluation reaches
the path it guards and a call term is the value of the call. Each of the 17 kinds of `RuleKernel` says why its clauses hold under that
interpretation, in one sentence.

The Lean checker doesn't prove that sentence per kind. It proves it for 4 kinds by construction
(`Define`, `Hypothesis`, `Root`, `Outside` are fresh-symbol steps), for 2 in every model
(`Congruence` and `Decreases`), and for the other 11 it recognises the
individual facts that a certificate has (`reachedCoveredT`, 30 recognisers and clause families,
below), and leaves the rest to `TrustedFacts`. A recogniser looks at the
terms of one fact and rebuilds, from the shapes of the clauses around it, what the template's
source already says: which path a blocker guards, which call or assumption it reaches.

The direct route:

> **Theorem (rules).** Let `σ` be a solution of the query, and `M σ` the intended model of `σ`
> extended to every symbol of the script by its meaning. If every template's clauses are those of
> its source (`sourcesCheck`, the check of `Sources.scala`, on terms) and every rule passes the check of its
> kind (`kindCheck`), then every assert of the script holds in `M σ`.

With `no_model_of_accept`, the query has no solution. Trust is only what the kinds need of the
solution and the program, as named hypotheses that the link already discharges (below), and the facts of rules that fail their kind check, counted as today.

## The intended model, extended to the script's symbols

`doc/bridge.md` ("The intended model") gives `M σ` on the variables and the functions: `Agrees`
of `Reached/Steps.lean`. The script has more symbols: blockers, local values of instances, Enables
targets, literals of `Define` and `Hypothesis`, skolems, witnesses, representatives of lambdas,
unconstrained symbols. Today each is any value that its clauses allow (`Step.Only`), and facts must
hold in all such models. Here each gets one value, its meaning:

| Symbol | Meaning in `M σ` | Read from |
| --- | --- | --- |
| a local value `v` of instance `I` (result of a subexpression, nested call, constructor) | its meaning term at `I`'s arguments, evaluated in `M σ` | `Meanings.meanings` (exists), checked by `sourcesCheck` |
| a local blocker `b` of `I` at path `π` | `start I ∧ cond π`, its definition `(and p c)` evaluated in `M σ` | the source's blocker definitions `(= b (and p c))`, merges `(= (or b1 ..) m)` |
| the start of instance `I` (an Enables target, a Root) | semantic: for a `function`/`definition` source, the call gives a value (`Called` of `Reach.lean`, at the values of `I`'s arguments); for an `expression` source, the expression is `Ok true` | the template of the rule |
| `Define` literal | its value under its guard, as now | the rule |
| `Hypothesis` literal | `false`, as now | the rule |
| skolems of a `Counterexample` instance, `Outside` element | as now (`skolem_extends`, `outside_extends`) | the rule |
| `Witness` arguments `ws` | a distinguishing input of `f1`, `f2` where they differ, anything otherwise | the rule (new: a step, not a fact) |
| `SameLambda` representative | the lambda's value | the rule (already a step) |
| an invariant symbol `inv$T` declared without a body | the program's invariant of `T` (the `invariants` of the lowering witness) | `(lowering (invariants ..))` |
| a typing symbol (`tp!k`, typing functions) | `has_type` of its value at its type, not `true` | the template's `where` meanings |
| a Boolean function that neither the query nor the program has (`fails!3` in `(= fails!2 (fails!3 f x))`) | `false` everywhere (`Silent`) | the clauses of the steps and the facts, `Inox/Rules/Silent.lean` |
| unconstrained symbols (`rest`, `diverges`, open typings) | the meaning their junction states (`rest` of a dispatch: true) | `(unconstrained ...)` and `OpenJunctions` |

The start of an instance is the one symbol whose meaning is semantic rather than a term: it is
what the call or expression evaluates to, not the disjunction of its first enablers as
`Step.Only` has it today. Everything else is defined by a term over earlier symbols, in the order
of the steps, so `M σ` is well defined without a fixed point, and a cycle of Enables rules is no
problem. Today the second Enables rule of a target is a fact that nothing covers (coverage.tsv,
`Enables`), because the target only means the disjunction of its first blockers. Under the
semantic start it holds by the Enables lemma like the first one.

All the reachability reasoning moves into one lemma, the Enables lemma:

> **Lemma (Enables).** For an Enables rule `(=> b c)`, where `b` is a local blocker of instance
> `J` on path `π` of `J`'s source, and `c` the start of instance `I`: if `J`'s start holds in `M σ`
> and so do `π`'s conditions, then `I`'s start holds. The check (`enablesCheck`) is that `I`'s
> source is the call or expression that `J`'s source reaches on `π`, at `I`'s arguments.

Proof: `called_of_reaches` and `called_of_call` (`Reach.lean`, exist) on `J`'s own source term,
with the path's literals as `K`, and `Mono` for fuel. It replaces the `Paths` / `guardedCalls` /
`reachedBy` / `closeK` machinery of `Reached/Check.lean`, which finds the same paths by matching a
fact's terms against every equation of the program, rather than reading them from the template
the fact comes from.

## The source check

`Sources.scala` checks that each template's clauses are those of its source, on the text, with a
normaliser of its own. Porting that text-level check as is would leave a 600-line normaliser to
prove sound against nothing. The Lean checker already has each template's source as a Logos term
(`Checked.sources`, `lambdaSources`, `expressions`, read into `TermSteps.equations` and `query`),
read back to the semantics (`back`, `sourceCheck`), and the meanings of the local symbols
(`Meanings.lean`, `Checked.defined`). So the source check is written on terms, as
`Inox/Sources/Check.lean`, following the clause shapes of `Sources.scala` (blocker definitions,
merges, values on a path, assumptions on a path, the call's value, `(=> start t)`,
`(=> fail start)`), with the reasoning on paths done by `reachesW`/`assumesW` of `Reach.lean` on
the template's own source instead of `Logic.simplify`. Its theorem, in `Inox/Sources/Sound.lean`:

> **Theorem (source).** If `sourceClausesCheck T = true`, then for every instance `I` of `T`, in
> a model where `I`'s arguments have values, its local symbols their meanings and its start its
> semantic meaning, each clause of `I` holds.

Its proof is the agreement theorem (`Bridge/Agreement.lean`) and `called_of_call` along the
source, plus: an assumption reached with `Ok` holds (it would be `Stuck` otherwise), a branch's
value is the value of the branch the path takes, and substitution commutes with evaluation
(`eval_subst`, exists). Where the Lean and Scala checks disagree on a corpus template, that is a
finding to look at, not a reason to copy the normaliser.

## The 20 statements

Each kind gets `Inox/Rules/<Kind>/Check.lean` (what `kindCheck` asks beyond `ruleClauses`) and
`Inox/Rules/<Kind>/Sound.lean`, one lemma of the shape

```lean
theorem <kind>_sound (hk : kindCheck r src ρ = true) (hσ : Solution σ) (hyps : <its hypotheses>) :
    ∀ t ∈ ρ.clauses, __smtx_model_eval (M σ) (__eo_to_smt t) = .Boolean true
```

and `Inox/Rules/Table.lean` dispatches by kind name, as the tag table and `Steps/Table.lean` do.

| Kind | Statement: in `M σ`, the clauses hold because | Hypotheses (owner) | Replaces |
| --- | --- | --- | --- |
| Define | the literal is its value under its guard | none | `define_*_extends` (kept) |
| Enables | `b` true means `J`'s start and `π`, so `I`'s call is reached in an `Ok` evaluation (lemma Enables) | none | `enables_extends`; the uncovered cyclic Enables facts; `guardedTrue` |
| Hypothesis | the literal is false | none | `hypothesis_extends` (kept) |
| Root | the query holds (`σ` is a solution); a free variable's typing holds of a typed solution | typed solution for typing roots | `root_extends` (kept) |
| Unfold | theorem source at the call's instance: the start means the call has a value, so its body's clauses hold | none | `unfoldB` outside the fragment, `guardedEq`, `Paths.assumed`, `Paths.bodyInst`, `bodyInst2`, `Paths.lamEq`, `Paths.lamClos`, `substituted`, `substitutedE`, `foldedE`, `guardedSubst`, `plainSubst`, `valueClauses`, `substClauses`, `instanceFacts`/`verify` (kept as a fast path), `closFailClauses`, `closValClauses`, `closHoldClauses`, `closCallClauses`, `lamClauses` |
| Instance (expression) | theorem source at the expression's instance: the query holds, a typing holds of a typed value, closures are their values where created | typed solution | `Paths.assumedQuery`, `typedFn`, `typedAppsX`, `setCoveredByN`, `predEq`, `exhaustClauses` |
| Instance (axiom) | the quantification holds where its path is reached, so each instance on matched terms holds, or fails as `failure` says | none | `Paths.instQuery`, `instE` |
| Instance (counterexample) | skolems chosen as the counterexample where the quantifier is false; its body has a value there, so the instance is read without its failure literal where this stays a local symbol | none | `skolem_extends` (kept), `cxInst` |
| Typed | `blocker` reaches a free value `w`, which a typed solution makes of its type, so `has_type w T` is true | typed solution | `typedFn`, the typing tags of the tag table that are typings of free values |
| Holds | the quantification is reached in a position that must hold (a conjunct of the query, an assumption) on the way to `Ok true`, so it holds | none | the clauses of `Holds` that today come only inside instances (`instQuery`) |
| Unreachable | `literal` is the blocker of a call whose ground arguments fail (a call that gives a value has arguments with values), or a failure of a template that isn't a body (a solution doesn't fail) | none | `Paths.unreach`, `Paths.failsAt` |
| Decreases | `diverges` is true where a call doesn't return, and ranks are evaluation depth; captured functions before lambdas by size, under intensional equality only | none | the unconstrained-`diverges` root step (kept); `ordClauses` for captures |
| Congruence | evaluation is a function of its operands, and functions respect the equalities they're given | equality laws (below) | `congB` (kept) |
| Outside | as now | none | kept |
| Witness | `start` means `f1 ≠ f2` where they need a witness; under extensional equality distinct functions differ on some input, which `ws` is (a step) | extensional function values (`AppExts`, link) | `witClausesV`, `WitsV`, `WitOk` |
| Reflexivity, Symmetry, Transitivity (no longer emitted: the solvers compare the values of quotients) | `eq` means the type's equality, an equivalence relation | equality laws (below) | `reflClauses` for Reflexivity through a dispatcher (proved, no law assumed); nothing yet for Symmetry and Transitivity |
| Dispatched | `rest` means the caller is a function value not yet found; an application reached has a function value, so `rest` is true or the blocker false | none | the unconstrained-`rest` root step (kept) |
| DispatchFailure | an application dispatched to a lambda evaluates its body, so it fails iff the body does | none | `closFailClauses`, `lamClauses` (their failure half) |
| SameLambda | as now (a step) | none | kept |
| LambdaEquality | intensional: lambdas are equal iff body and closures are; otherwise equal closures and body give equal lambdas | intensional or extensional function equality as the program says (`fe`) | `lamEqClauses`, `LamSame`, `lamNe`/`lamApp` special theorems in part |

Plus one that isn't a rule: the **completeness assumptions** of the refutation (`OpenJunctions`,
`AssumedComplete.Always`: `reads`, `equalLambdas`, `typedResults`). Each is an assert, so it needs
the same lemma: the junction's `rest` meaning is what the assumption says in `M σ`. Three
statements, in `Inox/Rules/Complete/`.

## The rules theorem, once

Every rules theorem has the same hypotheses on the certificate, the program and the query, and
the theorems differ only in the facts they cover and in the models they are about.
[`Inox/Rules/Ctx.lean`](../Inox/Rules/Ctx.lean) states them once:

- `RulesCtx` bundles the shared hypotheses: the soundness of Logos and of the oracle, the typings
  of the program and of the environment, the acceptance of the certificate and the checks of its
  steps, `intendedCheck`, and that the base clauses, the equations, the paths and the query are
  the translations of the program and of the query.
- A `FactRule` is a family of facts: the models it is about (`Good`), that the fresh symbols of
  the steps keep them (`keeps`), the facts it covers (`covers`), and that these hold in the
  intended models it is about (`sound`). `FactRule.ofHolds` makes one of a check whose facts hold
  in every intended model, `FactRule.or` and `FactRule.any` combine them, and
  `FactRule.restrict` narrows one to the models of a predicate.
- `no_agreeing_model_of_rules C R` is the rules theorem: no model where the calls and the
  variables agree with a solution, and that `R` is about, satisfies the base clauses, given that
  the facts that `R` doesn't cover hold.

The kinds of the base theorem are a rule, `ruleIT` (`coveredITX`). A new family is one more `FactRule` from its soundness lemma (`holds_…`), not
one more theorem with the shared hypotheses.

## What this changes

- New: `Inox/Sources/{Check,Sound}.lean`, `Inox/Rules/Model.lean` (`M σ`), the Enables lemma, `Inox/Rules/<Kind>/{Check,Sound}.lean`, `Inox/Rules/Table.lean`, and one theorem
  `no_solution_of_rules` beside `no_solution_of_reachedTr`, with `TrustedFacts` over the facts
  whose rule fails `kindCheck`, counted as today. Its hypotheses are those the link already
  discharges (typed solution, AppExts) plus the equality laws.
- Unchanged: `Accept`, `Checker` (`ruleClauses`), `Terms`, the fresh-step framework (it stays for
  the existing theorems), the final theorem families. The final theorem picks which script
  theorem the final theorem composes with.
- Retired once `no_solution_of_rules` covers what `reachedCheckU` covers: the recognisers in the
  last column. Not before.
- Emitter: nothing. The source, the meanings (`where`), the `made` symbols
  and the unconstrained symbols are all recorded already. If `sourcesCheck` finds a template whose
  clauses aren't those of its source, that's an emitter bug to fix in Inox, not a checker case.

## Open questions

1. **Equality laws (decided: a stated condition `EqLaws P`).** This question and `EqLaws` are about
   the certificates before quotients (`IsQuotient`), whose values the solvers compare with their own
   equality: the three equality kinds are gone, and what the solver assumes of quotients is stated
   in `semantics.md` (Admissible programs). `RuleKernel` said "the equality rules assume that custom equalities are
   equivalence relations, and Congruence that functions respect them. Nothing checks either."
   The semantics (`semantics.md`, Equality) calls the sort's equality function, so nothing in the
   semantics makes it an equivalence. Reflexivity, Symmetry, Transitivity and Congruence on custom
   equalities can only be proved under that as a hypothesis. The proposal is a named condition of the
   theorem, `EqLaws P`, like the other conditions on a program (true of structural equality, which is proved;
   for custom ones it's what Stainless's `@law`s on `equals` state), counted in `inox-solution`
   only for certificates that use a custom equality. The alternative is no custom equalities in
   these four kinds, leaving their facts trusted.
2. **One model instead of all models.** Today a fact must hold in every model of the clauses
   before it (`Holds Good`), which is why the cyclic Enables facts and the witnesses can't be
   proved. The kinds theorem proves the asserts in the one model `M σ`. That is the README's
   statement and enough for `no_model_of_accept`, but it means `no_solution_of_rules` is a new
   script theorem, not new cases of `reachedCoveredT`. 

## Order of work

1. `Inox/Rules/Model.lean`: `M σ` and the semantic meaning of starts.
2. `Inox/Sources/Check.lean`: the source check on terms, run on the corpus to confirm every
   template passes (measured, but not as the goal: a failure is an emitter bug or a gap in the port).
3. `Inox/Sources/Sound.lean` and the Enables lemma.
4. The kinds that only need the Enables lemma and the source theorem: Unfold, Instance, Enables,
   Unreachable, Holds, DispatchFailure, Dispatched.
5. The kinds with solution hypotheses: Typed, Witness,
   LambdaEquality, then the equality kinds after question 1.
6. `no_solution_of_rules` and its trust counter.

### Status

- `Inox/Rules/Means.lean`: the semantic meanings of the targets of `Enables` steps (`SemOnly`,
  `StepsSemOk`, `no_good_model_of_accept_sem`). The intended model needs no construction of its
  own: the models where the calls and the variables agree (`Agrees`) are the ones the lemmas are
  about, and a target means that each call that it guards gives a value (`callMeans`).
- `Inox/Rules/EnablesCheck.lean` and `Inox/Rules/Enables.lean`: the Enables rule for calls,
  cycles included. Each `Enables` step is checked with the steps before it (`enablesSemAll`), and
  `no_agreeing_model_of_accept_calls` concludes that no agreeing model satisfies the base, given
  the facts in the models where the targets mean their calls. `enables_fact_sem` covers an
  `Enables` fact `(=> b c)` of a target that holds where its calls do.
- The targets have mixed meanings (`mixMeans`): a target that a cyclic fact `(=> b c)` names
  (`cycTargets`) means its calls, and any other means its blocker, so its step keeps `Step.Only`
  (`OnlyNC`) for the paths of `Reached`. The top-level theorems take `RulesGood` and trust the facts
  outside `coveredMix`, which adds the cyclic facts that `cyclicFactB` shows when `enablesCheck`
  holds (`no_agreeing_model_of_accept_rules`); inox-solution counts them the same way. On
  answers-main this removes every trusted Enables fact but those of refined-boolean-results #5,
  where `enablesCheck` fails.
- `Inox/Rules/Equality.lean`: the equality rules under `EqLaws` (two parameters of one type;
  reflexive and transitive up to the translation of values, symmetric). `symmetry_fact_sem`
  proves a `Symmetry` clause from the start of the equality's template, which guards its call;
  `transitivity_eval` and `reflexivity_eval` need the calls' arguments to be values of their type.
  A `Reflexivity` rule has no blocker, so its clause holds where the equality's call at its
  terms gives a value. The certificates apply the equality symbol of a type, a variable of the
  query that its template defines as the closure of the type's equality function, through a
  dispatcher, which these lemmas don't recognize. `reflClauses` (`Inox/Reached/ReflCheck.lean`)
  covers those `Reflexivity` facts instead, from the body of the closure: `reflFact_sound`
  (`Inox/Reached/Steps.lean`) proves them where the body calls a function that `reflFns` shows
  reflexive, with no law assumed.
- `Inox/Rules/Typed.lean`: generalizes `Inox/Rules/Kinds.lean` and `Inox/Rules/Theorem.lean` in
  the intended model to arbitrary field refinements `Rf`, typed queries (`typed`, `AdtOk`),
  `bodyInst`/`bodyInst2` (when `Rf = []`), `substituted`/`substitutedE`/`foldedE` wrappers,
  `typedFn`, and extra clauses `X` that hold in the intended models, and proves
  `no_agreeing_model_of_rulesITK_nf` through the rule `ruleIT`.
- The extra clauses `X` have what is known of the calls of uninterpreted functions
  (`typedAppsX` of `Inox/Joined/AppResults.lean`): their results are of the types of their results,
  refinements included, unless the typing of an argument fails.
  - The calls are those of the starts and of the facts, and those that the clauses only name, where
    evaluation goes through them (`stepCalls` of `Inox/Rules/StepCalls.lean`).
- `X` also has what is known of the failures of the applications of lambdas that evaluation goes
  through: each fails where the body of the lambda does (`lamFailClauses`, `Inox/Rules/LamRule.lean`).
  - The typings of the arguments follow from the typing symbols that the clauses call
    (`symRefs` of `Inox/TypedTerms/Symbols.lean`): those of the types of scalars, of sets, maps and
    tuples of them (`collTy`), and of datatypes of integers, Booleans and such datatypes. A type with a
    real has none: a real of the models needs not be a fraction, and the graph says nothing of the others.
- `Inox/Rules/Silent.lean`: the models are those that also read as `false` the Boolean functions that
  the query doesn't constrain, such as the ones that say where the applications of an uninterpreted
  function fail. So a definition that calls such a function doesn't fail where its call has a value.
  `exists_silent` changes a model of the query to one of these, and `silentClauses` are what they
  add to the entailment of the facts (`silentX` in `rulesCheck`).
  The functions that say where the applications of codes fail are read as what they mean instead
  (`codeFailClauses` of `Inox/Certify/CodeFails.lean`, [function values](input.md#function-values)).

### The rules about lambdas (`Inox/Rules/LamRule.lean`, `Inox/Certify/Lambdas.lean`)

The dispatcher of a function type applies a function value that the script knows only by its code.
What a rule needs of a code is what its applications do, which `LamCode` states of a lambda of the
query with its parameters, its body and the variables that it captures:

| Rule | What it needs of the code | Theorem |
|---|---|---|
| Unfold of an application, and the conditions of the `assume`s of the body | the applications of the code run the body (`LamCode.Runs`) | `lamCode_runs` |
| Any fact under a guard where the body goes through an assumption that is false, such as a divisor that is zero there | the same, so that evaluation doesn't get there (`lamUnreachRule`) | `lamCode_runs` |
| DispatchFailure | they fail exactly where the body does (`LamCode.FailsAs`) | `lamCode_failsAs` |
| LambdaEquality, equal captured variables give equal lambdas | the two codes are then one (`LamsSame`) | `lamCodes_same` |
| LambdaEquality, the lambdas are compared by their closures | equal codes have equal captured variables (`LamsApart`) | false in general, see below |

`lamCodesOf` computes the lambdas of an input whose codes the link relates to the script, and
`lamTab_means` shows that they have these properties in every intended model of the linked program,
at parameters, results and captured variables of any type. `holds_lamFactsB` concludes that every
fact that `lamFactsB` covers holds, and the list of rules of an input (`coveredITExt`) has it.
Nothing is assumed of the graph of function values.

The link reads a function value of the query in one of two ways, as an integer code or as a closure
that applies the graph (`mkClo`), and the theorems are of both (`Inox/Joined/LamRuns.lean`).

What is false, and what the checks ask instead:

- **The lowered body may have a value where the body of the input has none.** The lowering of
  `let x = 1 / 0 in y` is `y`. `reflB` (`Inox/Joined/Reflect.lean`) checks that each part of the body
  that can have no value is read by the lowered body, so that the two fail together.
- **An application to an integer that stands for no function value fails**, where the body may
  ignore its argument. The rule of failures is for arguments of types without function values
  (`lamArgsB`, `Inox/Joined/ArgKinds.lean`): the primitive types, tuples, and datatypes, recursive
  ones included.
- **Different lambdas may have one code.** `y => y + 1` and `y => 1 + y` are one function, so a graph
  may answer them alike. The rule that compares lambdas by their closures is `lamApartRule`, a rule of
  its own with `LamsApart` as its premise.

The table starts from every lambda equation of the certificate (`lamEqs`), whether the query reads
the code of the lambda as an integer or as a function value.

**The lambdas that the bodies of functions create.** The value of such a lambda is that of a function
symbol at the values that it captures, which are the arguments of an instance of the function
(`liftCodesOf`). They have the same properties, by the same theorems, at any captured terms that
stand for values of the input (`capTermB`). For a captured function value this is a condition: the
term is an integer of the script, an integer that no function value has as its code is possible, and
the applications of a lambda that captures it are then not those of its body. The check takes

- the variables of function values of the input, and of the lambdas that the link knows
  (`capCodeB`);
- calls of functions of the input that always give a value (`classOf`, `Inox/Joined/Valued.lean`),
  such as a composition of functions, at arguments that it takes. A call that may give no value is
  excluded, since the script says nothing of such a call;
- constants that a step of the certificate defines as such a term, such as another lambda that the
  same body creates. The rules ask for these definitions as a guard of the lambda.

The lambda may capture variables that lets of the body bind, of any types. The query passes the
function symbol the arguments of the instance only, so the link reads the lambda with these lets
around it (`Link.ld`), and the function stands for the closure that the lambda has with the values of
the lets (`letsFn`, `Inox/Joined/LetVals.lean`). The theorems are:

- values of the same codes give the lets values of the same codes, or none (`let_val`), so the
  function is one of the codes of the arguments (`letsFn_code`);
- the applications of the lambda are those of the lambda with the lets at the front of its body,
  whether the lets have values or not (`letsFn_apply`). This asks that no let binds or reads a
  parameter of the lambda (`letsIn`).

A lambda that the body of another lambda creates is the function symbol of its own captures, among
which are the parameters of the outer one. The certificate names no such lambda, so the checker finds
it by the definition of the function (`Inox.liftNested`, `Inox.nestedDefs`), and the link by the
equation of the outer lambda (`nestedLams`). The lambdas that a lambda of a constraint creates are
read in the same way: the outer one is a constant of the query, which the checker matches with a lambda
of the constraints (`Inox.queryCall`), and the inner ones are functions of the constants of the query
and of the parameters that they capture (`queryLifted`).

**Operations that Inox makes lambdas.** An operation of the body of a lambda that may fail, such as
`(mod x y)`, is a lambda of its own in the script, `(lambda ((v Int)) (mod v y))`, applied to the
operands that have a variable of the lambda around it. So the body of the input is compared with these
applications in the places of the operations (`opBodies`). `applyOps_vals` (`Inox/Joined/LamBeta.lean`)
states that the two bodies have the same values, wherever the operation is and whether the
evaluation reaches it or not, so that both the unfoldings and the failures transfer. The operations are
divisions, applications of function values and calls of uninterpreted functions.

**The bodies that Inox simplified.** Inox simplifies the functions and the constraints of the input
before it unfolds them, so a lambda of the script may have another body than that of the input:
`m + a + a` is `(+ m a a)`, and a local function is replaced by its lambda. The certificate gives the
steps, and `simpBodies` (`Inox/Joined/LamSteps.lean`) takes those that are in the body of the lambda,
or in the lets around it, each where its check accepts it. The unfolding needs one direction: wherever
the application of the lambda of the input has a value, that of the lambda with the simplified body
has the same value (`runTo_of_simpBodies`). Where the result is of a primitive type or a tuple, the
steps may also change the bodies of the function values that the body makes on the way
(`ext_stepResTy`). The rule of failures needs the other direction, which the steps have that keep the
results both ways (`runTo_of_simpBodiesRev`).

A step may also be at any position of the body, inside of the arguments of calls and of other lambdas,
with the types of the variables and the conditions around it (`lamStepAt`, on the same `stepIn` as the
steps of the constraints, see [input.md](input.md)). The body type checks where its variables have the
types that their kinds in the query tell (`bodyTys`), and its values must be of a type without functions
and propositions (`sameValTy`), as those are then the same and not only up to the bodies of function
values (`vr_same`). For the other direction, the step back from the result gives the body
(`lamStepBack`).

**Which applications the facts may speak of.** An unfolding holds where evaluation goes through the
application. `lamCalls` (`Inox/Rules/LamReach.lean`) follows the evaluation through the bodies of
lambdas: from the calls that it goes through, an application of a known lambda adds the calls of the
body at its arguments, so an application inside the body of a lambda, or of the result of a call, is
covered too.

**Bodies that the solver simplified.** The equation of a lambda that a function creates is that of the
instance, where captured values may have been folded in: a lambda that captures one value twice, or a
value that is also a literal of its body, can't be read back from it. The certificate has the
equation of the function that lifts the lambda (`TermSteps.lifts`), and `liftLams` reads the body
from there, and from the instance where the two differ.

**Functions that return function values.** The applications of the codes that a dispatcher returns are
those of another dispatcher, that of the type of the result (`Link.resCode`, `Link.wr`), to any depth
of currying. Inox types such a result where it types the function value and its arguments
(`codeTy_res`). One condition is on the lambdas: they return function values only at types that no
quantifier of the query ranges over (`LamLow.noQf`). With `g` quantified, an integer that codes no
function value stands for the default one (`CodeOf`), and the lambda `x => g` evaluates to that
integer, while the graph can only answer the code of the default function value. The equality of the
two is then false.

**Partial functions.** The theorems ask that every question of the evaluation is decided (`Decides`),
which holds of every program (`decides`, by `Inox.Complete.good_of_detC`), so the rules cover the
programs whose functions may not terminate. An uninterpreted function without an interpretation at
some type arguments stands for `noAppV`, a function value of its type whose applications have no
value: the applications of its code get stuck, as its calls do.

#### Steps that depend on each other (`Inox/Rules/Blocks.lean`, `Inox/Rules/Arrange.lean`)

- **One meaning per target.** A target of an `Enables` step means that the calls that it starts give
  values, or that one of its blockers holds (`StartMeans`). `semTargets` picks which: the first
  where its blockers reach its calls, and the second elsewhere, such as for the target of an
  instance of a quantifier, which starts no call.
- **Blocks.** Steps that depend on each other are introduced together: `blocksOf` groups the steps
  whose symbols earlier steps mention, and `extend_sat_block` gives the targets with a semantic
  meaning theirs, and every other symbol of the block, a Boolean, its value in the least fixed point
  of the definitions and of the disjunctions of blockers. `blockMonoB` checks that these are
  monotone in the symbols of the block. A step alone is a block of its own, as before.
- **The steps as arranged.** `arranged` gives a target that means its blockers all of them, those of
  the clauses `(=> b c)` that a later `Enables` rule adds included, and puts the steps that then
  depend on each other next to each other. `Inox/Rules/Model.lean` holds of any steps that have the
  assumptions of the proof as clauses (`closedCheck`), so that nothing relies on the arrangement.
- **Equality-aware `Enables` (`Inox/Rules/CycleBlock.lean`):** `enablesEqB` closes call arguments
  under chains of equalities and bounded `Apply` congruence in `p.under b` (`eqClose`, `termEqAltsK`,
  `callEqAlts`), proved sound in `Intended G O P D S Γ env r` (`holds_enablesEqB`).

#### Remaining fact families (`Inox/Rules/FactRules.lean`)

- **Guarded ADT invariants & recursive field refinements:** `adtInvFunOkB` (via `pureRefPredB`,
  `symInvLeafOkB`, and `symInvOkB`) recognizes computable ADT invariant functions verified sound
  by `adtInv_sound`, and `AdtInvsOk` packages verified invariant pairs alongside constructor
  `Refinement` chains. `collectTypedTerms` and `adtFactsUnder` harvest guarded ADT invariants and
  constructor/selector subfield refinement facts along reached terms (`collectTypedTerms_sound`,
  `adtFactsUnder_sound`).
- **Assumptions, root facts, uninterpreted calls, & unreachable paths:** `pathContextClauses`
  assembles `noBinder` facts along `p := pathsI r` under `K` from `baseCtx`, `p.defs`,
  `substituted`/`foldedE`, unfolded `funEqs` equations (`eqInstOfCall?`), query/body assumptions
  (`assumeQueryFactsUnder`, `assumeBodyFactsUnder`), `failsAtTermsIn`, `adtFactsUnder`,
  `rrFactsUnder` (including unguarded equality-reached `rrEqDirectClauses`), and `raFactsUnder`.
  `unreachPathB` (`clashKB` / `unreachWithCtxB` deriving `false`) and `goalWithCtxB` (supporting
  `eqClose` and `termEqAltsK`) drive bounded path-sensitive peeling in `factTermWithFuelB` /
  `factTermB` (`factTermB_sound`).
- **The rule:** `factRulesWithB` and `factRulesB` are sound in `Intended G O P D S Γ env r`
  (`holds_factRulesWithB`, `holds_factRulesB`), and `ruleFacts` makes them a `FactRule` (see
  [the rules theorem, once](#the-rules-theorem-once)).

