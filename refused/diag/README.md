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
