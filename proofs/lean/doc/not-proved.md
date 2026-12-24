# What is not proved

The theorem of an UNSAT answer in [`semantics.md`](../../semantics.md) is
`certify_sound` ([The verdict on a certificate](bridge-proved.md)): where
`certify` holds of a certificate, its input has no solution. `certify` is
computed, and the only hypotheses are on Logos, on the oracle and on the quotients
of the input, if it has some (below), and that the interpretations and, under
`--assume-checked`, the calls are typed
([The theorem on inputs](input.md): `InterpsOfTypes`, `CallsTyped`).
`inox-solution` says of each certificate whether it holds, and otherwise which
check fails. What is left are the reasons why it may not.
[`measure.sh`](../measure.sh) counts them over the answers of the test suite, as
the `Lean checker on the regression suite` workflow does.

- **The facts that no rule covers.** Each clause of the certificate
  that is neither an equation, a base clause nor the clause of a step that
  introduces a fresh symbol is a fact, which has to hold where the input has a
  solution. The check covers the unfoldings of the defining equations, the
  clauses of instances that hold by the meanings of their symbols, and the
  facts that hold as they are or follow from those before them
  ([What is proved](proved.md),
  [the clauses about lambdas](input.md#the-clauses-about-lambdas-that-the-check-takes)).
  `inox-solution` counts the others by the kinds of their rules and the tags
  of their clauses: the typings of function values, of
  sets and of values of datatypes with invariants (`typing holds`,
  `typing result`, `root holds`, `type-adttype guarded`,
  `type-set-type assumption`); the unfoldings of bodies of lambdas
  that the link does not relate to the input or of programs that may fail, and of
  bodies of functions under quantifiers or assumptions (`lambda body`,
  `function body`, `assume holds`, `uninterpreted-call refinement`); instances
  of quantifiers (`forall body`); and rules about function values
  (`DispatchFailure`, `Witness`, `LambdaEquality`, `SameLambda`) and `Enables`.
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

On the interpretations and the values:

- `InputRead.InterpsOfTypes`. The contracts of the functions of the input hold
  (`InputRead.ContractsHold`): the body of a function, at arguments of the types of its parameters,
  has values of the type of its result, which the front-end checks for each function. Each
  uninterpreted function without type parameters has an interpretation, and every interpretation
  is a function value of its type.
- `InputRead.CallsChecked`. It asks something only of an input with total functions
  (`--assume-checked`): that function values give results of their result types, also outside the
  domains of their contracts (`ResultsTyped`).

The checker checks neither of these two.

The other forms of the theorem differ in these hypotheses:

| Theorem | Hypotheses on Logos and the oracle | What differs |
|---|---|---|
| `certify_sound` | all the above | |
| `certify_sound_intended` | `LogosSound`, `LogosTyping` | the oracle is `Oracle.intended.extVariant`, which the semantics means and which has the four properties |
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
- **Lambdas that the solver makes up.** The solver may compare two lambdas at a lambda of its own
  (the function that the instance of an expression makes, such as one that fails at one of the
  captured lambdas). The link gives the variable of such an argument any value of its type
  (`codeArgWits`) rather than that lambda, so the facts about what it returns aren't covered.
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
- **The hypothesis on quotients.** Of an input with quotients, sorts whose
  values are compared by an equivalence that the program gives, `certify_sound`
  takes what the solver assumes of them (`InputRead.QuotientsAssumed`): that the
  equivalences are ones and that no function or constraint tells the members of a
  class apart. Inox doesn't check it, and Stainless proves it of its quotient
  classes with their laws. An input without quotients satisfies it. Next to
  quotients, the theorem concludes about the function values that don't tell the
  members of a class apart (`InputRead.CongruentValues`).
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
  datatypes of their own, or of other elements than integers; nothing relates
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
