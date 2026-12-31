# Which fact the rule check of quotients is refused at

Not for merging: a probe on top of `quotient-rule-speed` d5f956fd3.

- `cover-trace.patch`: `coverFromLast` prints each fact that no rule covers, and how many facts are left with it.
- `QDrv.lean`: runs `quotArm` by the reading of `encodedQuotWhy` (`varsOf`, `refinedIn`), and prints when an arm starts and ends.
- `facts-b3.txt`, `facts-split.txt`: what they printed (seconds first). Both runs were stopped at 757 s, so `END` is not a verdict.

## What was run

- b3: `inox-solution` of d5f956fd3 with the patch, on `/mnt/project-files/quotients/gaps/bags/b3.cert`, which is refused by
  `encodedBagsWhy` (`QDrv` has no arm for it: `varsOf` gives nothing). No commit of assume-lets in it.
- split: `QDrv` of d5f956fd3 with the patch and the change to `markAssumes` of 7e3be9751 (as in assume-lets 634a7050e, not
  assume-lets-alt), without which it doesn't link, on `smtlib3_bags_split-preserves-content.smt3.txt` of
  `/mnt/project-files/regression-certificates-814/certificates.tgz`.

assume-lets-alt 275f4bfee was not tried. It has ad7e35fe0 but not d5f956fd3, which it needs: without it the check of split takes
more than 10 GB of memory.

## Building it without a full rebuild

Unpack `/mnt/project-files/lean-builds/proof-gaps-8203a001a` (lib and ir). Call `lean` on each changed file with `LEAN_PATH` on that
lib (`-o`, `-i` and `-c` over the old files), in this order; it took about 6 minutes in all:

    Rules/RulesIndexed Rules/CoverOnce Certify/Rules Certify/TestedCases Certify/ClosedGuards Certify/QuotientClauses
    Certify/NestClauses Certify/QuotientRules Certify/QuotCheck Certify/Reads Certify/QuotReads Certify/Check Certify/Once

Then only the C (`-c`) of `Inox/Terms.lean` (its olean can stay the old one: everything imports it, and only the bodies of the hash
and of `markAssumes` differ), of `Certify/Cover.lean` with the patch, of `SolutionMain.lean` and of `QDrv.lean`. Compile the C files
that changed with `clang`, and link.

An executable built so is for finding out, not a check of the proofs: that needs the full build.
