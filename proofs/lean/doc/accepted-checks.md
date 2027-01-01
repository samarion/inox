# What a certificate passes, and what is proved to pass

The converse of soundness says that the checker accepts every certificate that Inox can produce. This page lists
every check on the way, in the order in which a certificate passes them, and says for each whether a theorem gives
it for the certificates of Inox. A premise on Inox counts as open here, even where the theorem that uses it is proved.
For an input with quotients, or with bags through their encoding as quotients, the arms of the quotients take the place of parts 4 and 5; they
have the same parts.

| Part | Check | What is proved | What is open |
|---|---|---|---|
| 1. The rules account for the script | `Inox.check` | `ruleClauses_kernel` reads the clauses of each kind of rule back | That the certificate states each clause of its script by a rule |
| | `logos_check_proof` | Nothing, and nothing planned: whether Logos accepts the proof of the solver is a question on Logos and the solver | |
| 2. The input is read | `readInput` | Each part reads back from its print: types (`tyOf_print`), expressions (`read_print`), functions and datatypes (`funsOf_print`, `sortsOf_prints`), in [`InputReadPrint.lean`](../Inox/InputReadPrint.lean) and [`InputTyRoundTrip.lean`](../Inox/InputTyRoundTrip.lean) | That the whole section reads back (`readInputKinds`): what it does before it reads the parts, such as the names of instances and of uninterpreted functions |
| | The simplification steps, `finalOf` | For each step that the simplifier records, that its rule's check accepts it, under the conditions of [`Steps/Accepts*.lean`](../Inox/Steps), which name their gaps | The gaps, and that the checker knows at each position the facts that the simplifier used |
| | `genericB`, `funTysOk` | Nothing | That a typed program passes them |
| 3. The steps are read | `termStepsOf` | `ruleSteps_read` and `Read.fresh`: each rule that introduces a symbol gives its step | |
| 4. The rules hold (`rulesCheck`) | `cxsOk` | Every certificate passes it (`cxsOk_choicesOf`) | Nothing |
| | `closedCheck` | `closedCheck_of_derived`: what is left is that a derived clause is a conjunct of a definition | That it is where the steps are cut |
| | `intendedCheckAny` | `intendedCheck_arranged_of_leveled`: levels of the symbols suffice. In the model of the generator, the symbols that the instances of templates make have them. `leveled_of_stepsLeveledB` ([`GeneratorLeveled.lean`](../Inox/Rules/Coverage/GeneratorLeveled.lean)): the levels that `stepLevels` finds suffice where their check `stepsLeveledB` holds, once the loops of the calls are cut | Checked, not proved: that Inox's steps pass `stepsLeveledB`, whose levels cross the instances (the query's instance defines a blocker under which an instance of a quantifier defines a symbol that the query's instance mentions). `RuleChecker` runs the same check while Inox runs. That Inox's templates are those of the model |
| | `apart` | `apart_of_names`: names of their own suffice | That the fresh names of Inox are none of the program's |
| | `coverAll` | `coverAll_of_all`: each fact may be covered on its own. For each kind of rule, see [Which clauses of Inox the checker is proved to accept](accepted-rules.md) | The premises listed there |
| 5. The link (`linkedCheck`) | `linkCheck` | `lower_accepts`, `lower_accepts_prop` and `lowerForallG_accepts`: the lowering is total on typed expressions, propositions and quantifiers, where the signature of the link names what they use (the premises `sig…`) and for the kinds without a gap (`gap…`). [`LinkAccepts.lean`](../Inox/Joined/LinkAccepts.lean): `Link.choose_of_first`, `Link.choose` is its first link where that one links; `qArms_of_typed`, the query's conjunct is accepted (`qArms`) where it is what the constraints lower to (`lowerC`), given their typings (`HCP`, `WT`) under the link's signature, from a fuel on (`lowerC_accepts`); `ctxAt_plainVars`, the link lowers the variables of plain types (integers, Booleans, reals, strings, characters, unit, floating-point numbers, rounding modes, bit-vectors) at the kinds of their types (`CtxAt`, which takes a variable at any kind that the lowering reads as that of its type, as the signed view of the bits of a signed bit-vector); `funAt_plainFn`, the signature names a function without type parameters that the link matches (`φ`), the premise `sig` of `WT.call`; `ctorAt_oneInst`, `fields_link` and `kindAt_adt_link`, the same of the constructors, fields and datatypes of a link without quotients | That the query has the conjunct that the constraints lower to (`hq`, on Inox's encoder); that the fuel 1000 suffices (`gapFuel`); `CtxAt` for variables of refined types, datatypes, tuples and function values; the other `sig…` premises (the kinds of the arguments of calls and constructions, `sigK`, `sigS`, the functions with type parameters, applications, lambdas), from the certificate's lowering witness or the matching of the input with the query (`pairs`); the other arms of `qArms` (negated quantifiers, assumptions, calls of functions whose bodies are quantifiers, propositions); the gaps |
| | `sourceCheck`, `predsCheckP` | Nothing | That the terms of the query read back (`back`) as expressions of the fragment which translate to them |
| | `typedCheck`, `fnTCheck`, `perLinkOk` | Nothing | That the typings of the query are those of the input's types |
| | The guards are typing symbols of the link | Every certificate passes it (`guards_choicesOf`): the checker keeps only these | Nothing |

`certify_accepts` ([`Converse.lean`](../Inox/Rules/Coverage/Converse.lean)) is the whole statement: `certify` accepts a certificate where part 1 holds, the
input and the script are read in one of the ways that it tries, and the link of that reading passes parts 4 and 5 (`linkedAt_accepts`). All
other readings can only accept more.

`rulesCheck_accepts` and `linkedAt_arm_accepts` ([`Accepted.lean`](../Inox/Rules/Coverage/Accepted.lean)) put parts 4 and 5
together: their premises are the rows above, so that nothing else can refuse a certificate there.

Some certificates are refused on purpose, where the semantics gives an input a solution that Inox rules out: those that
compare function values by what they are and not by their results. [What is not proved yet](not-proved.md) lists them.
