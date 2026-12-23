# The lowering as one theorem: where it stands and what is left

This note records the state of the lowering proof designed in [lowering.md](lowering.md): which
inputs the total lowering function `lower` (`Lowered/Lower.lean`) relates to the query through
`Lowers` (`Lowered/Relation.lean`) and so through `input_link_model_base` (`Joined/Applications.lean`),
which it still rejects, and the plan to cover the rest. The goal is the whole language with no
added trust: an input that `lower` rejects, and that `linkCheck` doesn't relate to the query either, gets no
theorem (see [not-proved.md](not-proved.md)).

## What is proved

- `lower` is a function of the input, and `LowerSound` proves that what it returns is related to
  the input by `Lowers`. `lowers_eval` (`Lowered/LowersEval.lean`) proves that related expressions
  evaluate to related values, and `input_link_model_base` turns this into: every solution of the input
  gives a model of the query.
- Function values and function variables, with parameters and results of every type:
  type-checked closures, tuples, sorts with type arguments, reals, strings, chars, unit,
  bit-vectors, floats and rounding modes.
- Sets and maps, up to the order of their elements. Their stored element types are erased.
  Function variables can return sets and maps of primitive values, type parameters and
  datatypes, which are read back in a canonical order. Sets of primitive elements and maps with
  integer or real keys and primitive values can be parameters.
- Maps read member by member (`.mmap`), keys that are sets included: lookups, updates, merges and
  equality (`mapeq_mmap`, `Lowered/MapEq.lean`). Their lowered results leave out lone entries
  mapped to the default, so maps with the same lookups lower to the same list.
- Equality of every kind whose equality the lowering keeps (`eqLK`, `Lowered/Kinds.lean`):
  - primitive values, characters, unit, strings
  - values of uninterpreted sorts, and of datatypes whose equality is kept
  - sets and maps of element kinds whose equality is kept
  - tuples of such kinds, nested ones included

  One rule (`eqKept`) lowers these, and `eqK_of` (`Lowered/EqKinds.lean`) proves once, by
  induction on the kind, that such values compare as their lowerings do.

### Quotients

A sort with an equality of its own is a quotient, whose values the solvers compare with their own
equality. The lowering relates a value of a quotient to the lowering of a representative of its
class, the least member (`Lowered/QuotientReps.lean`):

- A construction is lowered to a call of the class function of the sort (`Lowers.quot`), and a call
  of a function that reads the representation to a selection of the field (`Lowers.read`).
- The input is evaluated with a graph that answers these functions with the chosen members, which is
  the evaluation that the solver's assumption of quotients is about (`QuotientAssumption`).
- Comparisons are kept (`KeepsEq`, `Lowered/KeepsEq.lean`), also those of the elements of sets and
  of the keys of maps, and of datatypes that hold values of quotients.
- `source_of_typed` (`Lowered/QuotientTypes.lean`) proves all that the lowering needs of this
  reading (`Source`) from the assumption, where what the input constructs is typed.
- `quotKindsB` (`Lowered/QuotientCheck.lean`) checks what the lowering needs of the kinds of the
  fields of quotients, and `withQuots` and `quotGraph` (`Lowered/QuotientSig.lean`) add the class
  functions and the reads of the query to the signature and the graph of a link.
- Lemmas of the link are about any graph of the input. What they need of refinements, invariants
  and truths (`RefsOn`, `InvsOn`, `TruthOn`) is proved for the graph that answers nothing, and
  `Joined/HeldGraph.lean` proves it of the expressions that hold for any other.

The representations are of primitive values, and of datatypes, tuples and sets of these (`repKind`,
`Lowered/QuotientReps.lean`), which may hold values of other quotients. The lowering of a set is unique only
up to the order of its elements, so the class functions choose a lowering, and agree on values that are the
same SMT value (`graphTy_abs`, `Joined/QuotFacts.lean`). The sets are of integers, Booleans, strings and
unsigned bit-vectors where the input constructs them (`flatTyB`, `Joined/QuotTypes.lean`), and the results of
the dispatchers hold none (`plainTyB`). Representations with function values or maps inside aren't lowered yet.
Sets and maps of values of quotients are lowered with the representatives of their
elements, keys and values (`Joined/ElemRep.lean`), which keeps their comparisons and their types.

The link of an input with quotients is one whose only function values are those of the variables of the
input (`Joined/QuotLink.lean`, `Joined/QuotModel.lean`), and whose functions of the query `Link.withQuots` finds
(`Joined/QuotChoose.lean`) and whose checks are computed (`quotLinkCheck`, `quotTypesCheck`). A solution
of the input then gives one of the query (`quot_model_checked`), and the class functions of the query
give the values of a quotient as the solver's clauses say (`quotClasses_ok`,
`Joined/QuotClasses.lean`). `quotientWhy` (`Certify/Check.lean`) is the arm of the verdict for these inputs
(`no_input_solution_quotients`, `Certify/QuotCheck.lean`), and `certify_sound` assumes what the solver does
of the quotients (`InputRead.QuotientsAssumed`) only of inputs that have some.

A variable of a function type is applied by its dispatcher, whose graph gives the results of the function
value in the input (`appsBy`, `Lowered/QuotientApps.lean`). The solver's dispatchers give equal results at
equal codes, so a certificate says something only of the function values that are congruent: those that
give results of one class at arguments of one class (`InputRead.Congruent`). `certify_sound` concludes that
an input has no solution with such function values (`InputRead.CongruentValues`), which are all of them for an
input without quotients or without variables of functions. The arguments and results of the dispatchers are
scalars or of the datatypes whose equality is kept.

A function of the input that reads the representations of its arguments may be unfolded by the solver at a
value of a quotient that the input constructs, with the representation that it constructs it from. The graph
of the query answers the calls of such a function by their results in the input (`Quots.ans`,
`Lowered/Answered.lean`), and `builtX` (`Certify/BuiltClauses.lean`) gives the equations of these calls, which
hold where the solver assumes that the function gives one result on the members of a class
(`InputRead.QuotientsOk.builts`). The classes that such an equation gives as a result are arguments of further
calls, whose equations `builtX` gives too, with the constants that the steps define for these classes in
their place (`defUnits`, `Certify/DefClauses.lean`). The calls that evaluation goes through in the body of such a
function have values (`inv_builtVals`, `Certify/BuiltCalls.lean`). Where the query defines such a function by an equation, the equation is
marked `answered`: it holds from a call that has a value to the body, which has the same value
(`QuotBase.answerOk`, `Joined/BuiltFacts.lean`), and the rules use it in no other way
(`no_solutionQ_rules`). The assumption of the solver is false of a function that returns a representation, and a certificate
that needs this assumption of one says nothing of the input.

The result of a call of a function is read as the representation that the call builds, which the solver names
by a function of its own. `quotientRead` (`QuotientRead.lean`) defines that function by the body of the
function, with the representations that it builds in the place of their classes, so that its clauses are
those of any other function. What the clauses say of two classes then holds of two calls that give them
(`eqClauses`, `Certify/DefClauses.lean`), and where the bodies of these have branches, in each of them
(`caseClauses`, `Certify/CaseClauses.lean`).

The result of a call of a function of the query is its own class where the function builds quotients only by
their class functions (`call_own`, `Certify/OwnResults.lean`), so that the clauses of the quotient hold of
the call where it has a value, with the selection of its field as its representation (`callX`,
`Certify/CallClauses.lean`). The graph of the link gives such values where it answers only the class
functions and functions whose results hold no quotient (`graphOwn_link`, `Certify/CallLink.lean`).

The clauses that the solver states of the classes of the terms of a query hold in its intended models
(`quotX_holds`, `Certify/QuotientClauses.lean`), and the calls of the class functions and of the
equivalences have values in them (`inv_quotCalls`), so that the unfoldings of these calls hold. A
selection of the field of a value of a quotient is lowered as a call of a function that does only that
(`Lowers.selRead`), as the graph of the input answers it with the field of the chosen representative
(`Graph.sel`).

The solver assumes the typing of the variables of the input. That of a set names an element of the set and
the set of the others, by variables that the input doesn't have, and that of other types is a call of a
function that nothing defines. The link leaves these out of the constraint (`dropTypings`,
`Joined/SetUnfold.lean`): the element and the rest have the values that they have in what the set of the
input is lowered to, and these functions hold of every value. The set may be a field of a variable, or a
component of a tuple in one (`partV_spec`), under constructors that are the only ones of their datatypes. An
element of a type of a quotient is then its own class (`ownClass_part`, `Joined/QuotClasses.lean`).
The solver unfolds these typings further, and `setX` (`Certify/SetClauses.lean`) gives the clauses that
these steps follow from. The quotients inside of the fields of a variable, at any depth, are their own
classes too (`quotClasses_parts`, `Certify/PartLink.lean`), and `partX` (`Certify/PartClauses.lean`) gives the
clauses of the terms that select them, under the tests of the constructors that they are fields of.

The sort of a representation may have an invariant with Boolean results that assumes nothing (`invsFlat`,
`Joined/InvFlat.lean`), as the values of the input then have their types whatever the solver assumes. The query
states it of the parts of its variables, and it holds of these as they are what values of the input are lowered
to (`invsHold_of_check`, `Joined/QuotInvs.lean`). Not every value of the datatype of such a representation is
one that a value of the input is lowered to, so that the clauses of the quotient are of its variables only
(`ClassSig.full`).

The checks take quotients with type parameters, quotients inside datatypes and representations,
representations that are tuples or sets, function variables, and variables of sets, maps and tuples of
quotients, and of datatypes with such fields: the constructions of these have no types to check
(`typedInsts`, `Joined/QuotInsts.lean`), as the typing of a set asks for elements that the program finds
different. They take the lambdas that capture no variables and that the query names by codes (`lamsClosed`,
`Joined/QuotLink.lean`), whose applications the solver assumes to be congruent (`InputRead.QuotientsOk.lams`,
which `lams_of_checked` derives from the laws of the quotients in `Joined/QuotLamsOk.lean`), and reject other
lambdas next to quotients. The certificates of these are refused too:

- those that unfold a function whose results are sets, maps or function values, and that the query defines
  by an equation, at a value of a quotient that the input constructs (`ansEqOk`),
- those with an invariant on the sort of a quotient itself, or that construct values of a quotient, or have sets of
  values of one, whose representations have an invariant.

Inox gives no certificates for variables that are maps of quotients, whose typing it can't state to cvc5, nor
for merges of maps with quotients as keys.

The full build of `Lowered/` has no `sorry`.

## What the lowering still rejects

Forms that never reach `lower`, because another part of the pipeline handles them:

- Propositions (`PropAnd`, `PropOr`, `PropImplies`, `PropNot`, `PropEquals`, `PropIf`,
  `PropAssume`), quantifiers (`Forall`) and `Error`: the conjunct lowering in
  `Lowered/Conjuncts.lean` (`lowerProp`, `lowerHolds`, `lowerForall`, `lowerFails`).
- Bags and the extensional forms (`ExtEquals`, `ExtElementOfSet`, `ExtSubsetOf`): the encoders
  replace them before the lowering (see [input.md](input.md)).

Equalities that `lower` rejects:

1. **Signed bit-vectors, floats and rounding modes.** The semantics compares these values
   structurally, and their lowerings (unsigned bit-vectors) are injective encodings. So adding
   `.sbv`, `.fp` and `.rm` to `eqLK` needs only one case each in `eqK_of`.
2. **Datatypes with an equality of their own** (`sort_equality`), as the link gives the lowering no
   functions for them. The proof covers them (see the section on quotients above).
3. **Closures.** The semantics gets stuck on `value_eq` of closures, so `Equals` of two closures
   never evaluates and there is nothing to relate. Equality of function values is what the
   extensional forms express, and those are encoded before the lowering.

Elements and keys of kinds outside `EK`: sets and maps can hold only element kinds of `EK`
(primitive values, uninterpreted sorts, datatypes, sets). Sets and maps of strings, chars, unit,
tuples or maps, and maps as set elements, are rejected. Plan: extend `EK` with these kinds and
reuse `eqK_of` for their comparisons, since `EK.ok` already plays the role that `eqLK` plays for
equality.

Mismatched or ill-typed inputs (for example an `Equals` of operands of different kinds, a `MapApply`
of a value that isn't a map, or a character literal out of range) are rejected on purpose. They
don't evaluate, or they evaluate only where the lowering doesn't need to relate them.

## Clean-ups

- Fold the per-kind equality rules (`eqWrap`, `eqData`, `eqConv`, `eqSetM`, `eqMapM`) into `eqKept`,
  so that `lower` and the checker use one rule for every equality of a kept kind. This adds no
  coverage but removes four evaluation cases.

## Order of work

1. Signed bit-vectors, floats and rounding modes in `eqLK` (small).
2. More element kinds in `EK` (strings, chars, unit, tuples, then maps), one kind at a time.
3. Datatypes with an equality of their own.
4. The clean-up of the per-kind equality rules.

Related work happens elsewhere: quantifiers over more binder types, and input gates for map
parameters.
