# Quantifiers over sets

Notes of the branch `quantifiers-over-sets`, on `fourteenth-batch`.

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
of the elements. That is the gap of the `quantifier-*-set` cells of `feature_matrix.py`.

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
