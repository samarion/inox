# What is not proved

The theorem of an UNSAT answer in [`semantics.md`](../../semantics.md) is
`certify_sound` ([`Inox/Certify/Sound.lean`](../Inox/Certify/Sound.lean),
[The verdict on a certificate](bridge-proved.md#the-verdict-on-a-certificate)): where `certify`
holds of a certificate and `readInput` reads its input as `R`, then, for all interpretations `is` of
the uninterpreted functions and all values `vs` of the variables, `vs` is not a solution of `R`
with these interpretations (`InputSolution`). `certify` is computed. This page lists what the
theorem assumes, and then why `certify` may not hold.

## What the theorems assume

On Logos:

- `LogosSound`: a proof that Logos finds `correct` shows that its assumptions have no model.
- `LogosTyping`: the evaluation of Logos preserves types and gives canonical values, and the values
  of Booleans are Booleans.

On the oracle, which answers for the quantifiers over values, for typing and for the equality of
function values:

- `O.Sound`: it answers as the semantics defines.
- `O.ExtCoherent`: its answers on extensional equalities are those of their definitions.
- `O.Respects`: it answers alike on equivalent function values.
- `O.TypingWF`, for every program: it answers `true` only to well-founded questions of typing.
- `LamsListed`, for every program: the closures that it admits in a program include those of the
  lambdas of the bodies of its functions, with the types that these have where the bodies are typed
  with their type parameters for themselves.

On the interpretations and the values:

- `InputRead.InterpsOfTypes`. The contracts of the functions of the input hold
  (`InputRead.ContractsHold`): the body of a function, at arguments of the types of its parameters,
  has values of the type of its result, which the front-end checks for each function. Each
  uninterpreted function without type parameters has an interpretation, and every interpretation
  is a function value of its type.
- `InterpsFit`. Every uninterpreted function has one declaration, that of the input where it is read,
  whose types its interpretations have at their type arguments (`SigsFit`), and these are the types
  that the input declares (`InterpsDeclared`). Their bodies are pure, without quantifiers
  (`InterpsPure`).
- `InputRead.CallsChecked`. It asks something only of an input with total functions
  (`--assume-checked`): that function values give results of their result types, also outside the
  domains of their contracts (`ResultsTyped`).
- `InputRead.QuotientsAssumed` and `InputRead.CongruentValues`
  ([`ReadForm.lean`](../Inox/Certify/ReadForm.lean)). They ask something only of an input with
  quotients, sorts whose values are compared by an equivalence that the program gives. The first is
  what the solver assumes of these: that the equivalences are ones on the representations of the
  quotients' values, and that no function or constraint tells the members of a class apart, nor the
  body of a quantifier that a constraint negates (`InputRead.negated`). Stainless
  proves it of its quotient classes with their laws. The second says that the function values among
  `vs` don't tell them apart either, so the theorem concludes only about such function values.

The checker checks none of these.

Next to quotients, the lambdas that the query names by codes may take and give values of datatypes
whose constructors have fields of function types, where the program doesn't compare these datatypes and
their sorts have no equality of their own (`Link.clsSortL`,
[`QuotModel.lean`](../Inox/Joined/QuotModel.lean)). What `QuotientsAssumed` asks of such a lambda is
the congruence that it asks of function values, field by field
([`CongruentArgs.lean`](../Inox/Quotient/CongruentArgs.lean)): two such arguments are related
(`ArgRel`, `FieldRel` with `ArgFn`) where they are built by the same constructor, their fields of
function types hold the same congruent function value, of a first-order type, and their other fields
are related as arguments of their types; two such results are related (`ResRel`, `FieldRel` with
`ResFn`) where they are built by the same constructor, their fields of function types hold congruent
function values, and their other fields are related as results of their types. Its `lamReads` asks
that the body of such a lambda gives the same value as its closure where the result holds such a
datatype (`resFnFree`), as it already did where the result is a function value. Where the types at
which a function value is admitted have no such datatypes, `congruentArgsAt_iff_cmp`
([`CongruentCmp.lean`](../Inox/Quotient/CongruentCmp.lean)) proves that `CongruentArgsAt` is what was
asked before; where no constructor has fields of function types, `resFnFree` is `fnFreeT`. Every input
with quotients that the checker accepted before is such an input, so for these the hypotheses mean what
they meant.

The class dispatchers whose results hold function values (`resCodeOk`) need the results of the
applications of the function values whose applications the solver answers to hold closures of lambdas
that the query may name by codes only. `InputRead.Answers` asks of these function values that the
closures they hold at any depth are coded (`DeepBy`), and `deepBy_apply`
([`CodedClosed.lean`](../Inox/Joined/CodedClosed.lean)) proves the rest from evaluation's invariant
([`LamsBy.lean`](../Inox/Joined/LamsBy.lean)). For this, unless the input has variables of functions,
the checker refuses such an input where a lambda is not one that the query may name by a code
(`InputRead.codedClosedB`), in the body of a function of the input (reached or not), of a coded lambda,
or of a divisor of one (`InputRead.codedDivs`). That includes a lambda that is applied where it is
written, and one more than 1000 deep. It also refuses such an input with uninterpreted functions, whose
interpretations may make closures of any lambda; `InputRead.unintsFoB` and `interp_deepBy` are there to
allow those whose results are of first-order types, once evaluation's invariant takes the types of
interpretations into account.

The other forms of the theorem differ in these hypotheses:

| Theorem | Hypotheses on Logos and the oracle | What differs |
|---|---|---|
| `certify_sound` | all the above | |
| `certify_sound_intended` | `LogosSound`, `LogosTyping` | the oracle is `Oracle.listing`, which answers as the semantics means and has the five properties |
| `certify_sound_closed` ([`Inox/Closed.lean`](../Inox/Closed.lean)) | none | that oracle, with the proofs of Logos (the `InoxClosed` target) |
| `certifyTotal_sound` | all the above, and `TypesDetR` of the programs of the input whose functions are total | about `certifyTotal` |

`certify_sound_sem`, `certify_sound_intended_sem` and `certify_sound_closed_sem` conclude that there
is no `DecidedSolution`, and `certify_sound_semantic_all` that there is no `SemanticSolution`.

The input is the input section of the certificate as `readInput` reads it. That it is what Inox was
asked is not proved.

## Why `certify` may not hold

`inox-solution` says of each certificate whether `certify` holds, and otherwise which check fails.
[`measure.sh`](../measure.sh) counts the reasons over the answers of the test suite, as the
`Lean checker on the regression suite` workflow does.

- **Trusted steps.** A proof with a trusted step is refused unless what the step trusts, that its
  premises imply its conclusion, holds in every model by the entailment that the rules use and the
  laws of the sets that it mentions, of elements of any sort (`trustOk` of
  [`Trust.lean`](../Inox/Certify/Trust.lean), `setLaws` of
  [`SetLaws.lean`](../Inox/Certify/SetLaws.lean)). This refuses the proofs about
  floating-point numbers that cvc5 doesn't check ([README](../README.md)).
- **Lambdas that assume propositions about function values.** `type-of` of
  [`semantics.md`](../../semantics.md) gives a type to a lambda that assumes a proposition, or that
  calls a function whose body does, only where the variables that the proposition reads are of types
  whose related values are the same (`eq-type`), which types with functions are not. So a lambda whose
  body calls a function that assumes `forall x. pre(f)(x)` of its parameter `f`, as Stainless writes
  the contracts of functions that take functions, has no type, and an input that needs one is refused.
- **The facts that no rule covers.** Each clause of the certificate that is neither a defining
  equation, a base clause nor the clause of a step that introduces a fresh symbol is a fact, which
  has to hold in the intended models. Every fact has to be covered by a rule or follow from those
  before it ([rules.md](rules.md)). `inox-solution` counts the others by the kinds of their rules
  and the tags of their clauses.
- **Lambdas that the solver makes up, at functions that fail.** The solver may compare two lambdas at a
  lambda of its own that compares its argument with function values. The input has the same lambda, which
  compares applications of the two instead, at the point where they differ
  ([input.md](input.md)). Where only one of the two has a value there, no lambda of Inox gives other results
  for them: it fails where the application does. The facts about what the solver's lambda returns at such an
  argument aren't covered. No rule can cover them, as the solver answers UNSAT for inputs that have a
  solution here: `h ≠ k ∧ (λg. g h = 1 ∧ g k = 2) = (λg. g h = 1 ∧ g k = 3)` holds for an `h` that fails at
  an argument at which `k` has a value and that is `k` elsewhere. Evaluation doesn't compare functions, so a
  `g` with a value at `h` has the same one at `k`; the `g` of the solver is `λf. if (f = h) 1 else 2`. This is a
  difference between the two semantics: with `function-equality` set to `extensional`, Inox takes such a `g`
  as a function, and here the evaluation of a conditional on an extensional equality is stuck. Where
  functions are total, one of the two applications can't fail alone. Where the certificate doesn't have the
  body of the solver's lambda, the link gives the variable of such an argument any value of its type
  (`codeArgWits`), and the facts about what it returns aren't covered either.
- **Functions that fail at different arguments, where the program doesn't compare functions.** Without function
  equality, the solver assumes of two function values that aren't of one code that they differ at an argument where
  neither fails. Under partial functions this doesn't hold in the semantics of `x => x` and
  `x => assume(x > 0); x`, which only differ where the second fails. The fact is covered where both functions
  have a value at every argument, as `x => x + m` and `x => m + x` do ([input.md](input.md)), where the two have
  one code, as those that are the same once simplified, or of which one only applies the other
  ([rules.md](rules.md)). For two functions that fail at the same arguments because of a variable of the input
  that may fail, as `x => h(x) + x` and `x => x + h(x)`, it isn't covered under partial functions, and can't be
  for all `h` in the theorem of `certify`: the classes of its function values compare what these return under all
  consistent answers of the oracle, so for an `h` that has a value at an argument only under other answers the two
  may differ in class and nowhere else. Where functions are total, the theorem compares the
  results under the answers at hand, and a function value may still fail outside of a refinement. The check then
  covers two such functions if they fail at the same arguments ([input.md](input.md)). It reads what the bodies
  evaluate, and the conditionals at their top. It doesn't do arithmetic on conditions, and two bodies that fail
  alike because of what the functions that they call do aren't covered.
- **Lambdas that capture lets, where the program doesn't compare functions.** The constants that the solver has for
  such lets are linked where the let is of a type that the program compares, of a type of functions, or of a
  tuple or datatype that holds functions. Lets of sets and maps of functions aren't. Where functions are total, a let of a function
  value is linked where the types of the variables say that the value is a total function, as those of the
  application of a variable do, or where it is a lambda whose body always has a value; a conditional between two
  lambdas is neither. Where functions are partial, a lambda inside of another that captures such a let isn't
  linked if the solver lifts it with the expression of the let in the place of its variable.
- **The inputs that the lowering doesn't relate to the query.** The input
  is read and the certificate is in the fragment, but `linkCheck` doesn't
  relate the input after its simplification to the query that Logos reads. The
  expressions that the lowering has no case for, and the steps of the
  simplification that no theorem covers, are the `none` of the
  [coverage](coverage.md); a certificate may also fail the link though each of
  its expressions has a case, where the query is not what its constraints are
  lowered to, or the typing of a variable or the dispatcher of a function
  variable is not the one that the link expects, and `inox-solution` says which.
- **The inputs that are not read.** A certificate whose input has a sort, a
  parameter or an expression that [`Input.lean`](../Inox/Input.lean) doesn't
  read gets no theorem; `inox-solution` says what is not read. So does a certificate outside the fragment of `sourceCheck`
  (functions of `Unit`, the constant arrays that Logos reads as declared
  symbols).
- **Bags under total functions, where results hold functions.** Under total functions
  (`--assume-checked`), the checker takes the encoding of the bags of an input whose uninterpreted
  functions, those of the merges of maps included, have results of first-order types
  (`foResultsCheck`): `InputRead.CallsChecked` then asks only of the interpretations themselves that
  they have results of their types at all arguments (`callsTyped_of_foResults`,
  `MergeTyped.callsTyped_merges`). Where a result may hold a function, as a merge of maps of
  functions does with the keys of its arguments, nothing tells that this function has results of its
  types at all arguments.
- **Function values that needn't terminate next to ones that must.** Where functions are total and the classes go
  by results (`certifyTotal`), the link takes the types made of functions with refined parameters where evaluation
  alone tells their classes (`selfFn`). It refuses the others: those with a parameter that takes functions which
  must terminate, such as the type of the functions of a `(-> (! Int :var m :restrict (> m 0)) Int)` and a
  `(-> (-> Int Bool) Int)`, and an input that has both `(-> (-> Int Int) Int)` and
  `(-> (! Int :var m :restrict (> m 0)) Int)` where it needs that function values of the first terminate, as to
  compare them.
- **Reads in functions on quotients built in place.** The solver unfolds a call on a value of a quotient
  that is built from a representation with this representation for the reads of the value
  (`InputRead.QuotientsOk.builts`). The checker takes such a function where each read is of a
  parameter or of a field of one, anywhere in its body, or of another expression without reads, such
  as the result of a function parameter, that the body evaluates wherever it is evaluated
  (`strictAt`): in an argument of a call, of a construction or of an application, or in a binding.
  The read of such an expression under a branch, a function value or a quantifier, of an expression
  that reads a representation itself, or of one that the link doesn't lower to a value of a datatype
  of the query, is refused (`builtReads`), and the function then gets no equations. `built_of_check`, which proves `BuiltChosen` of the functions that
  `Decls.builtOk` accepts, still takes only reads of parameters.
- **Comparisons of functions under intensional equality.** The semantics
  compares functions extensionally, or not at all. An input that compares values
  with functions where `function-equality` is `intensional`, that compares
  elements or keys with functions in bags, maps, intersections or differences,
  that compares values of quotients whose equivalences are propositions in
  operations on sets, or that compares values whose types the reader can't infer,
  is refused (`Inox.PropRead.gaps`).
- **Cycles of `Enables` rules through a value.** Steps that depend on each other are
  introduced together, as the least model of their definitions
  ([`Inox/Rules/Blocks.lean`](../Inox/Rules/Blocks.lean)), where each of them defines a Boolean
  and is monotone in the others. A cycle through a target that starts no call and the definition
  of a value of another sort, or through a negation, isn't covered.
- **The sources of the templates.** The checker lowers the source of every
  template to the syntax of the session, as the Scala checker does
  ([`Lowering.lean`](../Inox/Lowering.lean), a port of
  [`Lowering.scala`](../../src/main/scala/inox/certificates/Lowering.scala)), and
  refuses a certificate with a source that doesn't lower. An error of a source,
  `(error S "message")`, is lowered to an assumption that never holds,
  `(assume false v)` with `v` the `0` or the `false` of its sort, since Logos
  reads the terms of a source, and an error of another sort is refused. Only
  the Scala checker checks that every clause of a template is one of its
  source
  ([`Sources.scala`](../../src/main/scala/inox/certificates/Sources.scala)), and
  the theorems don't need it: the sources give the equations, which the link
  relates to the functions of the input (`funCheck`), and each clause of a
  template is a fact, which the check covers by these equations and the
  meanings of the template's symbols. A clause that is not one of its source is then
  not covered, so that `certify` doesn't hold: it is never relied on
  unchecked.
- **The input and the encoders.** The checker checks that each encoded
  constraint of the certificate's input is what the encoders that the
  certificate names make of its constraint, and relates the input after its
  simplification to the query that Logos reads, so that
  `certify_sound` says that the input has no solution where its checks
  hold. [The input and the encoders](input.md) says what is checked and
  proved of each part. The theorem trusts none of the encoders: it is about
  the input as it is, with its propositions and merges of maps, and about the
  encoded input only for bags, where a solution of the input gives one of it
  (`BagInput.solution_encoded`). What is left: bags in inputs with functions or
  datatypes of their own; nothing relates
  the encoded constraints to the sources of the templates; and the constructs
  that the lowering doesn't relate.
- **The link between the proof and the script.** Nothing is left to prove
  here, but the text of the script is not what the theorems are about. The
  checker checks that each assumption of the proof is the text of an assert of
  the script, up to how cvc5 prints testers (`(is C e)` for `((_ is C) e)`)
  and the insertion of several elements into a set, once the terms that the
  proof defines are in place; that check only refuses a certificate early.
  What the theorems rely on is `TermSteps.check`
  ([`Inox/Terms.lean`](../Inox/Terms.lean)): every assumption of the proof, as
  Logos reads it, is a clause as Logos reads it, or what a trusted step
  concludes ([What is proved](proved.md)). The clauses are related to the
  input by `linkCheck` and `sourceCheck`, so each theorem that concludes that
  the input has no solution has these
  checks as hypotheses, and none mentions the script's own text.

As for Logos itself: its parser is not verified, it doesn't read the constant
arrays of Inox's maps and bags, which are in cvc5's expert signature (the
checker then checks the rules, and Ethos the proof), and it reports a proof
outside of what its theorem covers as `incomplete`, which `inox-check` refuses.

## Maps with finite key sorts

A certificate over a map whose keys are Booleans, bit-vectors or the unit type
is refused: `Source.kind` (`Inox/Source.lean`) gives a map a kind only where
`infSort` holds of the sort of its keys.

No lemma can lift this with the semantics as it is. There, two maps are equal
where their defaults are equal and their entries agree (`same_upto`,
`proofs/semantics/Inox/Semantics.lean`), also where the entries cover every key.
So `FiniteMap(Seq(() -> 1), 0)` and `FiniteMap(Seq(), 1)`, of the type
`Map[Unit, Int]`, are different values. The arrays of the solver are
extensional and do not tell them apart, so a translation of the values to Logos
that keeps equality does not exist. The evaluator of Inox also compares the
defaults (`RecursiveEvaluator.valuesEqual`).

A proof needs the semantics, and the evaluator with it, to compare maps over
finite key sorts key by key. Then, for each such sort, it needs:

- the list of its canonical values, with a proof that it is complete;
- the map of Logos of a map of Inox over such keys: the default of the sort of
  the values, with an entry for every key whose value differs from it;
- for that map, what `mapOf_canonical`, `mapOf_lookup`, `mapOf_ext` and
  `map_inv` say of `mapOf`;
- then `kind` without the `infSort` condition, and the same in
  `Inox/Joined/ElemLow.lean`, `Inox/Joined/LowAll.lean` and the check of types
  in `Inox/Joined/Read.lean`.
