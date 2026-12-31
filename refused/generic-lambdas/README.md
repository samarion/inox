# Lambdas with type parameters at the exact types of functions (lg_fp, lg_ip, lg_rec)

Branch `generic-exact-lambdas`: `captured-lambdas` + 7d6b6adb5 (fp-key-count) + one commit.

## What was refused

`capg[T](h : T, F : T => Int) = (z : Int) => z + F(h)`. Its lambda has type `Int -> Int`, one of
`exactFns`, so `encLamsCheck` wants an input lambda that encodes to its encoding.

1. The lambda captures `h : T`, so `lamsCertOf` puts it in `LamsCert.poly`, and `exactLamsCheck` only
   looked at `LamsCert.certs`. The poly entry is a `LamCert` at substitution `[]` (type parameters stay),
   and the closures that `AdmitsLams` is about are in `Env [] vs`, so their captured values of `T` are
   `GenericV T _`. The entry encodes those closures as one without type parameters would.
   Fix: `LamsCert.allCerts` (certs ++ poly), used by `exactLamsCheck` in `varsChecks`; the `hin` of
   `no_solution_of_checkVars` is over `allCerts`, which `no_solution_of_varsOf` gets from `certLams` as before
   (`lams_lamsCertOf`). The proofs (`encLamsCheck_sound`, `encOracle_admitsLams`, `varOracle_admitsLams`) were
   already generic in the list of certificates.
2. With that, `capCheck` failed for `F : T -> Int` at kind `fn(other T)->int`: `argFnTyCheck` takes function
   types only from `exactFns`. Fix: `capKinds` (types of functions in the types of captured variables of the
   input's lambdas), added to `fnKinds` by `varsCover ... (caps := true)`.

`varsOf` order: (quants, caps, exact) = (F,F,F) (T,F,F) (F,F,T) (T,F,T) (F,T,T) (T,T,T), where `exact = false`
accepts only coverages with `exactFns C = []`. `admCheck` refuses every coverage with `exactFns ≠ []`, and at
`exactFns = []` the new `checkVars` is the old one, so a certificate accepted before gets the same coverage.

## Where they stop now

`varsOf` accepts all three (lg_rec at quants = true; at quants = false it still fails "the functions of the
variables have encodings", which no longer matters). They are then refused by `admCheck`, like lg_lstf:
"no quantifiers range over functions, and no functions take functions" (exactFns is 9, 9 and 6), and
`encodedQuotsOk` and `congruentTysB` fail too. That is the work of `functions-on-bags`.

## Tools

`Diag.lean`: the diagnosis of `bag-invariants-diagnosis` (refused/diag), with, per coverage, the variant with
`capKinds` and a breakdown of `encLamCheck` per entry and captured variable. `VarsOf.lean`: what `varsWhy`
checks after `varsOf`. Run as `LEAN_PATH=<merged roots> lean --run X.lean cert.txt` (see refused/diag/README.md
on bag-invariants-diagnosis). The certificates are in refused/ on function-bag-samples.

## Checked

`lake build inox-solution` (which builds Certify.Sound) at the branch head, without errors. The bag
certificates of certificates-current-inox give the verdicts of proof-gaps-af013f136 (split-preserves-content
answers now, where it timed out there).
