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
| 2. The input is read | `readInput` | By reading each constructor (`coverage.md`) | No theorem says that it reads every input of Inox |
| | The simplification steps, `finalOf` | For each step that the simplifier records, that its rule's check accepts it, under the conditions of [`Steps/Accepts*.lean`](../Inox/Steps), which name their gaps | The gaps, and that the checker knows at each position the facts that the simplifier used |
| | `genericB`, `funTysOk` | Nothing | That a typed program passes them |
| 3. The steps are read | `termStepsOf` | `ruleSteps_read` and `Read.fresh`: each rule that introduces a symbol gives its step | |
| 4. The rules hold (`rulesCheck`) | `cxsOk` | Every certificate passes it (`cxsOk_choicesOf`) | Nothing |
| | `closedCheck` | `closedCheck_of_derived`: what is left is that a derived clause is a conjunct of a definition | That it is where the steps are cut |
| | `intendedCheckAny` | `intendedCheck_arranged_of_leveled`: levels of the symbols suffice. In the model of the generator, the symbols that the instances of templates make have them | The levels of the symbols of the other rules, and that Inox's templates are those of the model |
| | `apart` | `apart_of_names`: names of their own suffice | That the fresh names of Inox are none of the program's |
| | `coverAll` | `coverAll_of_all`: each fact may be covered on its own. For each kind of rule, see [Which clauses of Inox the checker is proved to accept](accepted-rules.md) | The premises listed there |
| 5. The link (`linkedCheck`) | `linkCheck` | `lower_accepts`, `lower_accepts_prop` and `lowerForallG_accepts`: the lowering is total on typed expressions, propositions and quantifiers, where the signature of the link names what they use (the premises `sig…`) and for the kinds without a gap (`gap…`). [`LinkAccepts.lean`](../Inox/Joined/LinkAccepts.lean): `Link.choose_of_first`, `Link.choose` is its first link where that one links; `qArms_of_typed`, the query's conjunct is accepted (`qArms`) where it is what the constraints lower to (`lowerC`), given their typings (`HCP`, `WT`) under the link's signature, from a fuel on (`lowerC_accepts`); `ctxAt_plainVars`, the link lowers the variables of plain types (integers, Booleans, reals, strings, characters, unit, floating-point numbers, rounding modes, unsigned bit-vectors) at the kinds of their types (`CtxAt`) | That the query has the conjunct that the constraints lower to (`hq`, on Inox's encoder); that the fuel 1000 suffices (`gapFuel`); `CtxAt` for variables of signed bit-vectors, which the link lowers to `(BVUnsignedToSigned y)` at `.bv true w` where `CtxAt` asks for `.sbv w` (the lowering itself is right, through `bitsOf`), of refined types, datatypes, tuples and function values; the other `sig…` premises, from the certificate's lowering witness; the other arms of `qArms` (negated quantifiers, assumptions, calls of functions whose bodies are quantifiers, propositions); the gaps |
| | `sourceCheck` | For `baseCheck`, the terms of the query read back. [`ReadBack.lean`](../Inox/Sources/ReadBack.lean): `readsAs`, a Boolean or other expression of the fragment (`infer`) reads back from the term that Inox prints of it (`trM`, its assumptions marked), also under the bound variables of quantifiers, as an expression of the fragment of its kind up to signedness, of the same translation; `forallReads`, a quantifier that `formulaCheck` accepts reads back as one over the same parameters that it accepts, of the same translation. [`ReadBackQ.lean`](../Inox/Sources/ReadBackQ.lean): `qReads`, an expression of `QTy` reads back as one that `inferQ` accepts, of the same translation, the Boolean conditions of whose assumptions (`condsE`) have ones of the same translations; `baseCheck_of`, `baseCheck` accepts the query and the base clauses that Inox prints of such expressions and of their conditions (`plainBaseB_of`) | What Inox prints, as premises: the names, hints and sorts of the reader agree with the program (`ReadsBack`), the expressions are printable (`Printable`, `PrintableQ`, `QPrintable`: no `let`, no direct call of a dispatcher, sets of no or one element of types that read back, parameters of quantifiers of types that read back and named after no call nor function value of the hints), and each term of the query is `trM` of such an expression (`PrintsQ`); the propositions of the query (`pinfer`, `propBaseB`); the other checks of `sourceCheck` (`dataCheck`, `sigCheck`, `eqCheckP`, `varsCheck`) |
| | `predsCheckP` | Nothing | That the terms of the query read back (`back`) as expressions of the fragment which translate to them |
| | `typedCheck`, `fnTCheck`, `perLinkOk` | Nothing | That the typings of the query are those of the input's types |
| | The guards are typing symbols of the link | Nothing | That each guard of an instance of a quantifier is the typing of its variable |

`rulesCheck_accepts` and `linkedAt_arm_accepts` ([`Accepted.lean`](../Inox/Rules/Coverage/Accepted.lean)) put parts 4 and 5
together: their premises are the rows above, so that nothing else can refuse a certificate there.

Some certificates are refused on purpose, where the semantics gives an input a solution that Inox rules out: those that
compare function values by what they are and not by their results. [What is not proved yet](not-proved.md) lists them.
