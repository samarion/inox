# Which clauses of Inox the checker is proved to accept

The rules theorems say that what the checker accepts holds. This page is about the converse: for
each kind of `Rule` of `unrolling.RuleKernel`, whether a theorem says that the checker accepts the
clause that Inox builds, for terms of any types. [`coverage.md`](coverage.md) says instead which
kinds the checker has a case for.

All kinds without a template are read back: `ruleClauses_kernel`
([`Coverage/Read.lean`](../Inox/Rules/Coverage/Read.lean)) gives the clauses of a printed rule from its
arguments, but for `Outside` with bags, which the checker refuses. The theorems below are in
[`Inox/Rules/Coverage/`](../Inox/Rules/Coverage). They say that `clausesIT` or `coveredITX` accepts one
fact, under the premises in the last column. That Inox meets these premises where it applies the rule
is not proved for any kind.

For the kinds without a template whose clause is a fact, `Enables` but for the first rule of each target,
`Holds`, `Typed`, `Congruence`, `Unreachable` and `Dispatched`, the premises of the last column are cases of
one premise, `Chained` ([`Chains.lean`](../Inox/Rules/Coverage/Chains.lean)): unit propagation over clauses of
`clausesOfIT`, such as those of the steps of the rules before the fact, makes a term both true and false where
the premise of the fact is true and its conclusion false. `clausesIT_of_chained` and
`clausesIT_of_chained_steps` accept every chained fact, of any kind and on terms of any type, and
`chained_of_stepChain`, `chained_typed_of_stepChain`, `chained_holds_true`, `chained_holds_subsumed_*`,
`chained_cong_true`, `chained_cong_bool_both`, `chained_unreachable_*` and `chained_dispatched_*` show that
the premises of the theorems of each kind are chains. `RuleChecker` checks `Chained` over the steps before each
fact while Inox runs; most facts of these kinds have no such chain (below).

| Kind | Theorem | What it assumes, or what is missing |
|---|---|---|
| `Define`, `Hypothesis`, `Root` | `freshB_define`, `freshB_defineGuarded`, `freshB_hypothesis`, `freshB_root`, `freshB_mono`, `stepsFreshB_{singleton,append_left,append_right,snoc,freshB_mem,isFact_false,clauses_bool,wf}`, `stepsFreshB_cons_{define,defineGuarded,hypothesis,root}`, `clausesIT_defineGuarded`, `clausesIT_hypothesis`, `clausesIT_define_imp`, `_imp_symm`, `_under`, `clausesIT_root_imp` ([`Steps.lean`](../Inox/Rules/Coverage/Steps.lean)) | Nothing of the checker: `ruleSteps_read` and `Read.fresh` ([`Introduced.lean`](../Inox/Rules/Coverage/Introduced.lean)) give each rule its step, and these are fresh in the order of `orderSteps`. Of Inox: that no two of these rules introduce the same symbol, which `RuleChecker` checks, that their clauses are Booleans, and that the symbols have an order (`InOrder`, below) |
| `Enables` | `freshB_enables`, `stepsFreshB_cons_enables`, `clausesIT_enables_step`, `_all`, `_of_root`, `_of_define`, `_of_define_symm`, `clausesIT_derived`, `clausesIT_derived_of_mem`, `_of_stepChain`, `clausesIT_define_of_stepChain`, `clausesIT_enables_cyclic`, `clausesIT_enables_of_blocker` ([`Steps.lean`](../Inox/Rules/Coverage/Steps.lean)) | The first clause of each target that doesn't follow from a definition is its step, unless another rule introduces the target, and the others are facts (`ruleSteps_read`, `Read.fresh`). What is missing is that the later (`cyclic`) clauses follow a `StepChain`; and of Inox, `InOrder` |
| `Outside` | `outside_sets_read`, `outside_empty_sets_refused`, `outside_mentions_refused` ([`Read.lean`](../Inox/Rules/Coverage/Read.lean)); `outsideB_int`, `_real`, `_string`, `outsideB_iff`, `freshB_outside`, `freshB_outside_spec`, `stepsFreshB_cons_outside`, `clausesIT_outside`, `clausesIT_outside_all`, `clausesIT_outside_of_{derives,uderives,root,stepChain,inConj}` ([`Outside.lean`](../Inox/Rules/Coverage/Outside.lean)) | For sets of infinite sorts (`Int`, `Real`, `Seq Char`) that don't mention the element, given a `Step.outside` in `r.fresh`, which `ruleSteps_read` and `Read.fresh` give. Bags are refused (`outside_bags_refused`; `Checker.lean`/`Terms.lean`/`Extend.lean` have no `bags` field) |
| `Congruence` | `congB_apps_of`, `congB_apps_same`, `mem_lits_of_inConj`, `verify_congEq`, `verify_imp_congEq`, `verify_imp_congEq_apps_of`, `verify_imp_congEq_apps_same`, `eqKnown_append_left`, `congB_mono`, `congB_append_left`, `eqKnown_of_mem_consistent`, `_symm`, `congB_of_eqKnown_symm`, `mem_under_of_inConj`, `eqKnown_under_of_inConj`, `_symm`, `congB_under_of_inConj`, `_symm`, `verify_imp_congEq_of_inConj`, `_symm`, `verify_imp_congEq_apps_same_of_inConj`, `verify_imp_congEq_apps_of_inConj`, `verify_imp_congEq_or`, `verify_imp_congEq_quant_eq`, `_symm` ([`Congruence.lean`](../Inox/Rules/Coverage/Congruence.lean)); `clausesIT_cong_same_def`, `clausesIT_cong_quant_of_X`, `clausesIT_cong_quant_of_clause_eq`, `clausesIT_cong_bool_both_true`, `clausesIT_cong_bool_both_false`, `clausesIT_cong_trans_{of_derives,define,defineGuarded}`, `clausesIT_cong_bool_trans_{true,false}`, `clausesIT_cong_bool_of_defs_{true,false}` ([`CongruenceDefs.lean`](../Inox/Rules/Coverage/CongruenceDefs.lean)) | That the premises (as literals of a non-`or` antecedent) make the equality of the function/arguments known under `withUnits (lits (red K p) true ++ lits p true ++ K)`. `CongruenceDefs.lean` handles quantifier-instance definition congruence and transitivity across `(= q1 d1)`, `(= q2 d2)`, `(= d1 d2)` accepted by `clausesIT`; general transitivity inside `Inox.congB` / `verify` (`Terms.lean`) remains unproved |
| `Decreases` | `decreases_read_none`, `decreases_read_unless`, `unconstrainedOk_iff`, `mem_unconstrained_*`, `unconstrained_sound_root`, `freshB_unconstrained_root`, `clausesIT_decreases_unless_root`, `_root_nary`, `_unconstrained`, `_unconstrained_nary`, `_uderives`, `clausesIT_decreases_left_uderives`, `clausesIT_decreases_plain_derives`, `_plain_uderives`, `_of_mem` ([`Decreases.lean`](../Inox/Rules/Coverage/Decreases.lean)) | With `unless`: that Inox emits the symbol via `unconstrained` into `r.fresh` (or derives `u` or `d` by unit propagation). Without `unless`: that `d` is derived from `b`; the order of a function that a lambda captures is not proved |
| `Holds` | `holdsClause_true`, `holdsClause_imp`, `verify_true`, `verify_imp_true`, `hornFact_holds_true`, `clausesIT_holds_true`, `clausesIT_holds_subsumed_*` ([`Holds.lean`](../Inox/Rules/Coverage/Holds.lean)) | For the literal `true`, the clause is `true`. Otherwise, that an earlier quantifier literal `p` holds under `b` (via `Derives`, `StepChain`, or `UDerives`) and subsumes `q` via an implication or equality in `clausesOfIT` or `X` |
| `Typed` | `clausesIT_typed`, `Yields.projL`, `Yields.projR`, `Derives.projL`, `Derives.projR`, `Derives.trans`, `Yields.trans`, `StepChain.uderives`, `_enables_self`, `_define_self`, `_defineR_self`, `_guarded_self`, `_guardedR_self`, `_fact_self`, `_of_inConj`, `_inConj_pre`, `clausesIT_typed_of_derives`, `_trans`, `_of_root`, `_of_enables`, `_of_define`, `_of_defineR`, `_of_inConj`, `unitFact_of_false`, `unitFact_of_not_true`, `mem_propagate_of_eq_true_false`, `uDerives_foldr_and_clash`, `mkAndAll`, `eo_to_smt_mkAndAll`, `clausesIT_typed_of_eq_andAll`, `_define_true`, `_define_andAll`, `_defineGuarded_andAll`, `_define_and2`, `_defineGuarded_and2`, `_refined`, `_adt_ctor`, `_collection_step` ([`Typed.lean`](../Inox/Rules/Coverage/Typed.lean)) | A chain of steps from the blocker to the typing (`StepChain` / `Derives` / conjunctive unit propagation), which the unrolling of each type has to give |
| `Unreachable` | `clausesIT_unreachable`, `_path`, `_split`, `_of_uderives`, `_guarded_path`, `_guardedR_path`, `_def_false`, `_of_clause_not`, `_of_clause_not_X`, `_of_blocker_clash`, `_of_blocker_false`, `_of_blocker_not`, `_of_blocker_not_X`, `_of_blocker_failPath`, `_ground_call`, `_split_direct`, `refuted_orAll`, `refuted_of_or_failPaths`, `clausesIT_unreachable_split_{or,orAll,orAll_direct,orAll_failPath,def2}`, `splitFact_of_def2` ([`Unreachable.lean`](../Inox/Rules/Coverage/Unreachable.lean)) | That the failure is one of an expression of the query, on a path whose conditions the blocker gives (`FailPath`), a single-chain guarded/ground-call failure, a disjunctive `Refuted`/`splitFact` failure, or a two-step definition chain. Case-splitting on a disjunctive *blocker* inside `splitFact` / `refute` (`Refute.lean`) remains unproved |
| `Witness` | `clausesIT_witness`, `mem_witClausesV_witClauseF`, `mem_witClausesV_witClauseF_of_witFsOf`, `mem_witClausesV_appOkClause`, `gapClause_of_witFsC`, `gapClause_of_witClause`, `clausesIT_witness_of_{derives,witFsC,witFsC_derives,witFsC_stepChain,witFsOf,witClause,witClauseT_plain,witClauseT_guarded}`, `clausesIT_witness_appOk_unreachable`, `_guarded` ([`Witness.lean`](../Inox/Rules/Coverage/Witness.lean)) | Eliminates `GapClause` for `witFsC` / `witFsOf` / `appOkClause` via `Inox.Bridge.witClausesV`, and for `witClause`/`witClauseT` when supplied by `X`; non-`witFsC` quantifier counterexamples filtered out of `witClausesV` require `X` to supply the witness clause |
| `Dispatched` | `clausesIT_dispatched_step`, `_of_uderives`, `_of_clause_chain`, `_chain`, `_of_imp`, `_of_enables_trans`, `_of_define`, `_of_define_symm`, `_andL`, `_andR`, `_of_fact` ([`Dispatched.lean`](../Inox/Rules/Coverage/Dispatched.lean)) | That the blocker of the application (or an implied blocker via `UDerives` / clause chain / `enables` / `define`) enables `rest` |
| `DispatchFailure` | `clausesIT_dispatchFailure`, `_same`, `Yields.of_orAll_false`, `UDerives.of_orAll`, `mem_condClause`, `mem_codeFailClauses_lam`, `mem_codeFailClauses_called`, `clausesIT_dispatchFailure_of_{orAll,subst_orAll_false,subst_orAll_false_imp,guardedSubst,guardedSubst_selAll}`, `_of_codeFail_{orAll,direct,subst,subst_orAll_false,called,called_stepChain}` ([`DispatchFailure.lean`](../Inox/Rules/Coverage/DispatchFailure.lean)) | Eliminates `GapClause` via `Inox.Certify.codeFailClauses` for direct/substituted/called cases, `or (.Boolean false) y` substitution, and `guardedSubst` (`entailedBy`); combining arbitrary non-`false` guards directly with `hornSubst` requires extending `give`/`Yields` in `Horn.lean` |
| `SameLambda`, `LambdaEquality` | `clausesIT_of_premises`, `clausesIT_of_conclusion`, `clausesIT_of_impAll`, `clausesIT_of_lamEqClause`, `clausesIT_of_lamEqClauses`, `_no_guards`, `_rev`, `clausesIT_lamEq_refl`, `clausesIT_sameLambda_of_lamEqClauses`, `clausesIT_lambdaEquality_of_lamEqClauses` ([`LamEq.lean`](../Inox/Rules/Coverage/LamEq.lean)) | Built directly on `Inox.Rules.mem_lamEqClauses`, given derived premises. Nothing on the intensional equality of different bodies |
| `Unfold`, `Instance` of an expression | `coveredITX_role`, `clausesBaseIT_of_typedFn`, `coveredITX_typedFn`, `_of_step`, `clausesIT_adt_guarded_eq_and`, `coveredITX_adt_guarded_{eq_and,of_typedFn}`, `coveredITX_refinement_{of_clause,of_hornSubst,and}` ([`Instance.lean`](../Inox/Rules/Coverage/Instance.lean)) | That the clause has one of the roles of `Role` once the meanings are in place, and that the literals decide what the role reads (`GapUnknown`, `GapSubstStable`). `Instance.lean` covers `typedFn`, `type-adttype guarded`, and uninterpreted-call refinement clauses under `clausesIT`/`hornSubst` |
| `Unfold` of the templates of captures, quotients and values of ground calls | `capture_holds_*`, `capture_decreases_*` (incl. `_setSplit`, `_entailedBy_clausesIT`), `capture_order_eq_cong_coveredITX`, `quotientRead_{eq,free_typing,invariant}_*`, `quotientPair_eq_{self,red,cong,cong_apps_same,setSplit,clash}_coveredITX`, `quotientPair_eq_{clausesIT_*,stepChain_clausesIT}`, `quotientPair_holds_coveredITX`, `quotientPoint_{then,else}_coveredITX`, `quotientHalf_*`, `quotientTie_*`, `quotient_quant_{queryIT,axiomB}_coveredITX`, `BoolEqChain`, `RedEqChain`, `reachesBody_of_eq`, `valueTemplate_{eqInst,eqInst_reaches_eq,eq_*,body_role,failure,failurePath,bool_eval_chain}_*` ([`Templates.lean`](../Inox/Rules/Coverage/Templates.lean)) | Under `Role` / `verifyS` (`eqInstS`) / `clausesIT` premises (`GapUnknown`, `GapSubstStable`, Boolean typing, `Lits`), including congruence/set-split/clash, `StepChain`, free typing conjunctions, mixed per-leaf `valueTemplate_eq_cases`, `reachesBody`, `quotientPoint`/`Half`/`Tie`/`quant`, and `BoolEqChain`/`RedEqChain` multi-step evaluation. Remaining gaps: `CaptureTemplate`'s `Decreases` without `unless` under extensional equality; arbitrary multi-step non-Boolean `evaluator.eval` beyond `eqInstB`/`reachesBody`/`red`/`congB`/`setSplit`/`clash`/`entailedBy` |
| `Instance` of an axiom | `substIter_{boolean,imp,eq,not,and,or,ite}`, `qNoReal_*`, `exsNoReal_of_non_exists`, `axiomB_of_skolem`, `_red`, `_setSplit`, `_clash`, `_or`, `_query`, `_query_{true,congEq,red,setSplit,clash}`, `_body_defineGuarded`, `_body_defineGuarded_true`, `_body_define`, `_body_define_true`, `_true`, `_congEq`, `coveredITX_axiom`, `groundInstW_of_{groundInst,imp}`, `varInstW_of_{varInst,imp}`, `orFailInstW_of_{orFailInst,imp}`, `orFailInst_of_varInst`, `queryIT_of_instQuery`, `_orFailQuery`, `_orFailInst`, `_orFailInst_imp`, `_assumedQuery`, `_substitutedE`, `_foldedE`, `_substitutedE_orFail`, `_foldedE_orFail`, `_substitutedE_ground`, `_foldedE_ground`, `_plain`, `_plain_imp`, `_ground`, `_ground_imp`, `_var`, `_var_imp`, `instQuery_typed_mono`, `queryIT_typed_mono`, `coveredITX_query_*` ([`Axiom.lean`](../Inox/Rules/Coverage/Axiom.lean)) | That the axiom satisfies the `axiomB` premises (membership in `skolemsJ`, `instanceOf`, binder-free 3-step substitution, and `verify`) or the `queryIT` premises (`qNoReal`/`instanceOfW`, `groundInstW`, `varInstW`, `orFailInstW`, `assumesW`, `qSafeB`). `groundInstW`, `varInstW`, and `orFailQuery` do not require `qNoReal`, so quantifiers over reals and failing call-result instantiations are accepted via those branches when their premises hold; proving Inox satisfies those premises for arbitrary terms remains unproved |
| `Instance` of a counterexample | `skolemB_forall1`, `_iff`, `freshB_skolem`, `_spec`, `stepsFreshB_cons_skolem`, `mem_clausesOfIT_skolem`, `clausesIT_skolem`, `_of_derives`, `_of_stepChain`, `cxsOk_iff`, `_of_empty`, `_cxCheck`, `_cxVacCheck`, `cxCheck_of_all`, `cxsOk_of_free_all`, `vacSkolemB_of_not_inst`, `_of_ant`, `cxVacCheck_iff`, `_of_all`, `_of_not_inst_all`, `_of_ant_all`, `cxsOk_of_vac_all` ([`Counterexample.lean`](../Inox/Rules/Coverage/Counterexample.lean)) | `withSkolems` places every `Step.skolem` in a fresh order wherever the steps with those of the counterexamples have one (`withSkolems_fresh`, `withSkolems_mem` in [`Introduced.lean`](../Inox/Rules/Coverage/Introduced.lean)). Of Inox: that they have one, that the base clauses mention no constant of a counterexample, and that no two steps introduce the same. What is missing is that every counterexample satisfies `cxCheck` (free variable in `cxVars` + base entailment) or `cxVacCheck` (base entailment of `¬ψ` or `¬A ∨ ¬ψ`) |

## Where Inox has no chain

`RuleChecker` checks `Chained` for each fact of these kinds when Inox applies its rule
(`checkChained`), over the clauses of the steps of the rules before it: those of `Define`,
`Hypothesis`, `Root`, `Outside`, `SameLambda` and the first `Enables` rule of each target (unit
propagation as `Chain` has it, `UnitChains.scala`). It also tries all the clauses that the rules built
before, templates included, to tell a chain that the steps miss from none. On the unit and integration
suites (`-Dinox.chains.report=<file>`):

| Kind | Chained by the steps | Only by all clauses | No chain | What the fact rests on |
|---|---|---|---|---|
| `Enables`, a later blocker of a target | 6841 | 3215 | 23417 | A new place that reaches the target (another call of the same function, matcher of the same quantifier, read of the same collection). The target stands for the disjunction of its blockers, but the checker makes a step of the first one only (`RuleAcc.steps`), so the others need a chain, which they have only where they come from inside the target |
| `Typed` | 0 | 0 | 1746 | `tp` is the result of a deferred typing, which Inox leaves open: no rule before mentions it |
| `Holds` | 2 | 0 | 2 | The literal of an earlier counterexample instance whose quantification subsumes this one: that it holds where the path does is the semantics of the query |
| `Congruence` | 2124 | 16 | 4706 | The chained ones are of quantifiers that hold, `(= true true)`. The others equate the literals of two counterexample instances with the same body under the equalities of their closures, which takes their definitions and congruence, not unit propagation |
| `Unreachable` | 4 | 180 | 9546 | The failure of an expression of the query, or of a ground call that doesn't evaluate: that a solution doesn't fail is the semantics of the query, which the theorems take from `X` (`(not ψ) ∈ X`) |
| `Dispatched` | 0 | 1 | 22204 | `rest` is the fresh rest of the open disjunction of the application, which no rule before mentions |

So the chain exists for few of these facts, and the gaps are in the rules or the checker rather than in
the proofs:

- `Dispatched` and `Typed` introduce what they speak of (`rest`, `tp`) as `Enables` does its target:
  the checker would have to read them as steps (`clausesIT_dispatched_step` already assumes a
  `Step.enables rest [b]`), with `rest` and `tp` fresh and later defined consistently with them.
- A later blocker of an `Enables` target that doesn't depend on the target should be a blocker of its
  step, not a fact; only those that come from inside the target (recursion) are chained, and `InOrder`
  would then have to cover all the blockers.
- `Unreachable` and `Holds` rest on the query: the premise needs its no-failure clauses and the
  quantifications that hold on its paths, which no step gives.
- `Congruence` of two counterexample instances needs congruence over the definitions of the
  instances, which `Chain` doesn't have (`CongruenceDefs.lean`).

Every kind has facts without a chain, so the check fails no test by default: `-Dinox.chains.fail=<kinds>`
(or `all`) makes it fail on the facts of those kinds that have none.

`InOrder` is that the symbols of the steps have an order in which each comes after those that the other
arguments of its step mention, in whatever order Inox applies the rules: `orderSteps_fresh` proves that
the checker then finds one. The rules may define a symbol after others mention it, as for the `rest` of an
open conjunction. Where Inox may break it:

- An `Enables` rule whose blocker depends on its own target, when it is the first of the target that
  doesn't follow from a definition. Later ones may, as they are facts. Inox applies the rules that
  enable the blocker of a new matcher before the instances of the axioms that it guards, for this
  reason, but nothing checks the order at the other places that call `enables`.
- A `Define` of the `rest` of an open conjunction or disjunction whose new operands depend on the
  conjunction itself.

The same holds of the definitions of the local symbols of the instances, which `addDefinitions_fresh`
adds to the steps, and of the steps of counterexamples, which `withSkolems` puts among them
(`withSkolems_fresh`, `withSkolems_mem`). A strict definition of `strictDefs` mentions what the guarded one
does, so that it needs no more. `Read.steps_fresh` puts these together for the steps of a certificate.

End-to-end composition for `coverAll` and `coverAllLast` is proved in
[`Coverage/CoverAll.lean`](../Inox/Rules/Coverage/CoverAll.lean): `follows_mono_cx`,
`coverFrom_iff`, `_mono_cx`, `_mono_cov`, `coverAll_iff`, `_mono_cx`, `_mono_cov`, `_append`,
`coverAll_of_{all,entailedQuick,near_or_cov,clausesIT,near_or_clausesIT}`,
`coverAllLast_of_{all,parts,coverAll,clausesIT,near_or_clausesIT}`, `coverAllLast_mono`, `_mono_cx`,
`coveredITX_of_disjunct`, `coverAll_coveredITX`, and `coverAllLast_coveredITX` show that `coverAll`
and `coverAllLast` return `true` whenever every fact in `r.facts` is accepted by `nearOf`,
`coveredITX` (or `cov`, `mid`, `last`), `entailedQuick`, or `follows`. That Inox's emitted facts
satisfy those per-fact premises remains unproved.
