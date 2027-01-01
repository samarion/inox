# Quantifiers over sets

Notes of the branch `set-witnesses`, on `sixteenth-batch`.

## What was missing

The query of a certificate unfolds the typing of a set: a set `q` is empty, or the union of a set of
one element `e` and a rest `rest`, which the query names by variables of their own
(`setElem!n`, `setRest!n`), with the typings of the element and of the rest:

```
(ite (= q ∅) true (assume (= q (union (insert ∅ e) rest)) b))
```

`Link.sd` gives values to these parts for the sets of integers that are variables of the input. A
set that is the witness of a quantifier of the input (a variable of `L.wkeys`) had no values for its
parts, so the guard of the instance of the quantifier at the witness was refused, whatever the type
of the elements.

Measured on the `quantifier-*-set` cells of `feature_matrix.py` (set, setbool, setbv, setreal,
settup, eight shapes each), two other readings came first:

- An uninterpreted function of the input that takes or gives sets, such as `p : Set[BigInt] =>
  Boolean`, was read as an uninterpreted function with a code (`calledIn`, `compSort` in
  Joined/Read.lean), so the query couldn't type its typing under total functions ("outside the
  fragment"). It is now read as a variable of function values, as over integers. In the matrix only
  these cells have uninterpreted functions over sets; maps and tuples don't hit this, and keep it.
- The clause of a counterexample that splits the set, `(=> g (= c (set.union (set.insert e ∅) r)))`,
  was taken as the definition of the counterexample `c` (`cxDefsAt` in Terms.lean), so the query
  applied the quantifier's body to `{e} ∪ r`, and the fold reading of total functions replaced `e` by
  `set.choose c`. The clause holds only where `c` isn't empty (Inox guards it by `setNonEmpty`), so it
  is no definition of `c`: `c` stays the counterexample, and the link gives `e` and `r` their values
  from it (`Link.sw`, which `Link.choose` now also fills from the split facts, `splitsOf`).

Results (partial / total functions, of 40 each): 13 / 17 before, 13 / 33 now. Under total functions
only the setreal cells fail, on facts of the real-valued body that aren't covered. Under partial
functions the disjunct, fails, named-true, named-false and premise cells are still "not linked": the
quantifier of the input doesn't lower to the literal of the query that stands for it. The 399
regression files (581 rows of `measure.sh`) give the same 557 accepted rows as the sixteenth batch.

## What the branch adds

- `Link.sw` (Joined/Names.lean): the witnesses of sets of the query, of any type of sets of the
  input, with the variables of their element and of their rest. `Link.choose` fills it from the
  unfolded typings of the query (`setUnfolds`, `swOf`), apart from the parts of `L.sd`.
- `swVal` (Applications/Captures.lean): the value the query gives a part. The element is the first
  element of the set, or a default of the type of the elements (`qDflt`) where it is empty. The rest is
  the set itself, so `q = {e} ∪ rest` holds without removing the element.
- `swTyping` (Foralls.lean), a new case of `typGuards`: the guard is this unfolding, at a witness of
  `L.sw`, with conjuncts that are the typings of `leafTypingOk` at the element or at the rest.
- `Link.swVarOk` (Foralls.lean), the case of `linkCheckOn` for a part: the set is a witness, of the
  type of sets that `L.sw` gives it; the element is of the type of the elements, which the semantics
  compares by SMT values (`eqTyCheck`) and which has a default; and the part names no lambda, stands
  for the truth of no quantifier and is no part of `L.sd`. `freeTrue`, `litOk` and `cxVars`
  exclude the parts, since their values come from the sets.

## Proofs

- `swTyping_holds` (Applications/Unfolded.lean), from `SwAt`: where the parts have the values of
  `swVal`, the unfolded typing holds. `typGuards_ok` takes `SwAt`.
- `setUnfold_eval_self` (KeySets.lean, moved out of SetUnfold.lean with `KeyEq` so that Model
  can use it): the unfolding holds where the rest is the set itself.
- Model.lean proves `SwAt` (`hSWX`), and that the parts are no other variables of the query
  (`hSwF`, with `swPart_false`).
- `noInput_hasV` and `noInput_typed` (Applications/NoInput.lean) give the parts the types of the
  elements or of the sets, from those of the witnesses (`qDflt_hasV`, `qDflt_witV`).

## Not covered

- Sets of sets: `qDflt` has defaults for the types of `keptTy` and tuples of them only (signed
  bit-vectors have none), so the empty set of such elements has no element.
- Parts of sets that are variables of the input of other types than integers (`L.sd` is still for
  integers only).
