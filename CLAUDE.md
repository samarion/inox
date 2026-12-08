# Working on this fork

This is `samarion/inox`, a fork of `epfl-lara/inox`. This file lives only on the
fork's `main` and must never end up in a branch meant for upstream.

## Branches and PRs

- Base every feature branch on epfl-lara's `main`, not on this fork's `main`.
  The fork's `main` carries fork-only commits (this file, the CI setup) that
  must not be upstreamed.
- Open PRs against this fork's `main`. CI uses the base branch's workflow, so
  feature branches get the fork CI without containing it.
- To update a PR, rebase it onto epfl-lara's `main`. Never merge the fork's
  `main` into a feature branch.
- Work that depends on an unmerged fix stacks on that fix's branch.
- Upstreaming is a PR from the feature branch to `epfl-lara/inox:main`.
- When a commit carries a `Stainless: skip` line, put the same line, at the
  start of a line, in the PR description too (in the fork PR and in the
  upstream PR body you draft). epfl-lara squash-merges with the PR description
  as the commit message, so a line only in the branch's commits is lost, and
  the Stainless downstream CI stops skipping (see
  `.github/scripts/stainless-skip.sh`).

## Building and testing

- `sbt test` runs the unit tests (`src/test`), and `sbt it:test` runs the
  integration tests (`src/it`). `-Dtest-parallelism=N` runs suites in
  parallel.
- Solver-dependent tests need `z3`, `cvc4`, `cvc5` and `bitwuzla` on the
  `PATH`. `scripts/fetch-solvers.sh <dir>` installs the versions pinned in
  `solvers.json`. Princess and
  Eldarica come in through Maven.
- In cloud sessions sbt isn't preinstalled, and some hosts are unreachable.
  The local workarounds are in `/mnt/project-files/sbt-setup/`: a Maven
  Central mirror, remapping `uuverifiers` to `io.github.uuverifiers`, and
  bumped sbt plugins. Never commit them.

## CI on the fork

- The workflows are upstream's, on GitHub-hosted runners. The fork-only
  commit on `main` adds the `prs` input below, makes the Stainless downstream
  CI manual-only, adds the Bolts downstream workflow, and this file. To sync
  with upstream, rebase that one commit onto epfl-lara's `main`.
- `Inox coverage` tests pull requests on Linux. `Inox CI` runs the other
  platforms on pushes to `main`, or when triggered manually.
- To test several PRs together, run `Inox CI` manually with the `prs` input,
  e.g. `2 3`. It merges those PR heads into `main` before testing.
- `Stainless downstream CI` builds epfl-lara/stainless against this Inox and
  runs its tests (Bolts excluded) with Stainless's own `stainless-tests.yml`,
  in two shards. It takes about 15 minutes, so on the fork it only runs when
  triggered manually, with the same `prs` input:
  `gh workflow run stainless-downstream-CI.yml -R samarion/inox -f prs="1 2"`.
  Run it before opening an upstream PR that could affect Stainless.
- The downstream CI skips Stainless's `verification/false-valid` and
  `termination/false-invalid` benchmarks, which encode known Stainless bugs
  and would block Inox fixes. Pass `-f false_benchmarks=true` to run them.

