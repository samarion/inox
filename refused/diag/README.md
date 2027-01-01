# Why varsOf refuses the samples

`Diag.lean` prints, for each certificate, each reading of the encoded input and each coverage that
`Inox.BagInput.varsOf` tries, the checks of `varsChecks` that fail, with a breakdown of some of them,
and, where all pass, the checks of `encodedQuotWhy` (`encodedQuotsOk`, `congruentTysB`).

It needs a build of the verification package (lib/lean of Inox, Cpc/Logos with its proofs, Mathlib):

    LEAN_PATH=<roots> lean --run refused/diag/Diag.lean refused/gf_inv.txt

Lean finds a package's modules in the first root that has its top folder, so the two `Cpc` roots
(LogosVerification/.lake/build/lib/lean and LogosVerification/verification/.lake/build/lib/lean) have to be
merged into one (`cp -rs` both into a new folder). It takes about 15 seconds a file.

## Findings (on the build of proof-gaps 8203a001a; captured-lambdas is 43 commits later)

- gf_inv, gi_inv, lg_inv (datatype `Bx T` with an invariant on `Bag T`): `fitCheckQ` fails, at
  `polyOk` → `elemsFit`. The other generic function (`apr`, `idg`/`apg`, `capg`) only passes its `T`
  around, so its element of `T` is not first-order (`nonFo`, Input.lean `passTPs`), and `elemsFit` then
  asks that every function with type parameters be `localPassed`; `Bx$0$inv` compares its `T` values
  (they key the bag), so it isn't. The condition is used once, `localPassed_of_nonFo` in `hcanon`
  (PolyFns.lean `instSub_fits`), to get `polyQOk C g (is.map (instBag C xs us))` at the instances of
  the passing function. gi_inv also fails `valsPlainCheck`.
- lg_fp, lg_ip, lg_rec (with quantifiers): `exactLamsCheck` → `encLamsCheck` fails. The lambda of
  `capg` captures `h : T`, so it is a lambda with type parameters (`LamsCert.poly`, not `certs`), and
  its type `Int → Int` is one of `exactFns` (from the refined parameter of `V`, or from the field
  `rf` of `Rc`), where `encLamsCheck` asks for a closed input lambda that encodes to it. In lg_lstf the
  exact types don't include `Int → Int`, so it passes.
- lg_rec without quantifiers: `varsEncCheck` ("the functions of the variables have encodings").
- dep4: `unintInterpsCheck` → `unintCallOk C F R0 Re u` is false for `u : (n : {z > 0}) (f : Int → Int) →
  {y | f n < y}` (a refinement of the result that applies a function parameter).
- eq_inv: varsOf accepts it; `encodedQuotsB` fails at `invsHeldB` (the encoded invariant of `Bx`
  reads the representation of the bag: `treeGet`, `inv!0 (tree!0 (c!0 b))`), and `congruentTysB` fails
  for `F : Bx Int → Int` (`Bx` holds the quotient of bags, so it isn't flat).

## eq_inv, in more depth

- `encodedQuotsB` asks `invsHeldB`: every invariant of a sort reads no representation. Bx's invariant
  `(= 1 (bag.multiplicity (v b) (c b)))` reads the bag. The encoded path proves `QuotientsOk.invs`
  (`InvsRead` on the graph `linkSrc`) only through `invsRead_of_held`; nothing proves `InvsRead` for an
  invariant that reads representations. A proof would follow `builts` (`builtVeq_of_check_congruent` on a
  `bodyVeqAt` check of the invariant's body), then turn the Veq of the Boolean results into the two
  directions of `InvsRead`. The datatype-prop-invariants branch is changing `InvsRead` right now.
- `congruentTysB` refuses `F : Bx Int -> Int` because `flatTyS` takes only sorts without an invariant
  (`plainSortS`). This is needed for soundness as the definitions stand: `CongruentAt`/`CongruentFn`
  quantify over all `Alike` arguments of the shape `adt Bx [Int]`, and `HasS` of an ADT shape does not ask the
  invariant. A closure that Inox types at `Bx Int -> Int` is only congruent on arguments that meet the
  invariant, so it can tell apart the members of a bag class in an `mkBx` that breaks the invariant
  (e.g. `lambda b. if mult(v b, c b) == 1 then 0 else <read of the representation of c b>`).
  Accepting eq_inv needs congruence over typed arguments only (a change to `CongruentFn` or to the shapes),
  which is a change to the core definitions, not a new check.

## eq_inv: why congruence over typed arguments isn't a local change (checked on datatype-prop-invariants 630e6f3)

- That branch leaves both blockers as they were: `CongruentFn` still asks for congruence on every `Alike` argument,
  and `encodedQuotsB` still asks `invsHeldB`.
- Where the congruence is used: `Decls.Fns.congruent`'s `res` field (Inox/Quotient/Congruent.lean:88). That is
  where the fundamental theorem applies `CongruentFn` to arguments of a function value. It gets them from the
  logical relation at `.sh T` (`r_sh`), which gives only `Alike`, so shape and equivalence, and no typing. Limiting
  `CongruentFn` to arguments that meet the invariant then leaves `res` with nothing to apply it to.
- Route 1, the relation carries invariants: `HasS`/`Good` on an ADT shape whose sort has an invariant would ask
  `InvHolds`. That is the clean route, but those definitions have about 1,000 uses in 151 files (ValueEq, AllKeys,
  Equal, the fundamental theorem and its users). It overlaps with the work on collections in function values.
- Route 2, the model: build the solver's interpretation of a function value on the classes that break the
  invariant by choice, instead of by applying the closure. This changes the model construction
  (Joined/QuotModel.lean, LinkModel) and the congruence hypothesis of the final theorem.
- Separately, an invariant that reads a bag still needs a proof of `InvsRead` through the encoding, along the lines
  of `builts` (`builtVeq_of_check_congruent` on a `bodyVeqAt` check of the invariant's body).
- Decision: eq_inv stays refused for now.
