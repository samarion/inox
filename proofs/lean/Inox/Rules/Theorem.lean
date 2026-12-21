/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Kinds
import Inox.Sources.Axiom
import Inox.Entailed
import Inox.Reached.Theorem
import Inox.Rules.EqualityCheck
import Inox.Rules.LamCheck
import Inox.Rules.Ctx

/-!
# The rules theorem, in the intended model

The kinds whose lemmas hold in the intended model of `Inox/Rules/Model.lean`, together:

- the clauses of the instances, by their sources (`Sources.sourceFacts`, `holds_sourceFact`);
- the instances of the axioms, by the counterexamples of their quantifiers (`Sources.axiomB`,
  `holds_axiom`), where the counterexamples of the query are ones;
- the clauses that the lemmas of the paths decide (`reachedI`, `holds_reachedI`): `Unreachable`,
  the instances of defining equations whose guards guard their calls, the assumptions of calls;
- the `Enables` facts `(=> b c)` of a target after its step, under whose blocker evaluation goes
  through each call of the instances that the target starts (`enablesI`, `holds_enablesI`): every
  target means its starts, so these hold by the lemma of the kind `Enables`
  (`enables_fact_sem`);
- the facts that follow from the clauses of the steps and the facts that the lemmas above cover
  (`clausesI`, `holds_clausesI`), such as a `Dispatched` fact `(=> (not rest) (not b))` whose
  `rest` the definitions of the steps and their roots make true.

`no_agreeing_model_of_rulesI` concludes that an accepted certificate has no model where the calls
and the variables agree with a solution, given that the other facts hold in the intended models.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

/-- The `Enables` facts `(=> b c)` of a target `c` of a step, under whose blocker `b` evaluation
goes through each call of the instances that `c` starts, with all the steps (`cyclicFactP` where
every target means its starts). -/
def enablesI (r : TermSteps) (t : Term) : Bool :=
  cyclicFactP r (pathsOf r) (startCands r) (semTargets r) t

/-- The facts that the lemmas of the sources, the paths and `Enables` cover in the intended model,
whatever the facts before them. -/
def baseCovI (r : TermSteps) (t : Term) : Bool :=
  (Sources.sourceFacts r).contains t || (reachedI r t || enablesI r t || queryI r t)

/-- The guarded definitions `(=> g (= c rhs))` of Booleans as the clauses that their steps make
true beyond their clauses (`Step.Only`): `c` is true where `g` is false, and so `c` itself where
`rhs` is `true` (`guardedTrue` without the targets of `Enables` steps, which mean their starts in
the intended model). -/
def guardedTrueD (r : TermSteps) : List SmtTerm :=
  r.fresh.filterMap fun st => match st with
    | .defineGuarded c g rhs =>
      if __smtx_typeof (__eo_to_smt c) = .Bool ∧ __smtx_typeof (__eo_to_smt g) = .Bool then
        some (if rhs = .Boolean true then __eo_to_smt c else .or (__eo_to_smt g) (__eo_to_smt c))
      else none
    | _ => none

/-- The clauses that hold in the intended models of the clauses of the steps: these clauses, the
facts that `baseCovI` covers, the guarded definitions as `guardedTrueD` reads them, that terms of
datatypes are of their constructors (`exhaustClauses`), the clauses with the definitions of values
and of the local symbols of instances in place (`valueClauses`, `substClauses`), and the clauses
of the witnesses of the query (`witClausesV`). -/
def clausesOfI (r : TermSteps) (X : List SmtTerm := []) : List SmtTerm :=
  (extend r.base r.fresh ++ r.facts.filter (baseCovI r)).map __eo_to_smt ++ guardedTrueD r ++
    exhaustClauses (dataOf r) ((r.base ++ r.facts).map __eo_to_smt) ++ valueClauses r ++
    substClauses r (baseCovI r) ++
    witClausesV r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) true ++
    X

/-- The facts that follow from `clausesOfI`, with the literals that the base clauses and the roots
make known (`entailedBy`), also once the definitions of guards or of values are in place
(`guardedSubst`, `plainSubst`). -/
def clausesI (r : TermSteps) (X : List SmtTerm) (t : Term) : Bool :=
  Inox.entailedBy [] (clausesOfI r X) r.baseLits (__eo_to_smt t) ||
    (guardedSubst r.fresh (clausesOfI r X) r.baseLits t ||
      plainSubst r.fresh (clausesOfI r X) r.baseLits t)

/-- The facts that the lemmas of the kinds cover in the intended model, with the clauses `X` that
hold in the models that the theorem is about. -/
def coveredIX (r : TermSteps) (X : List SmtTerm) (t : Term) : Bool :=
  ((Sources.sourceFacts r).contains t || Sources.axiomB r (Sources.axiomSubst r t) t) ||
    (reachedI r t || (enablesI r t || (queryI r t || clausesI r X t)))

/-- The clauses of the closures of the lambdas of the query (`lamsOf`) that hold where their codes
are the closures of their bodies (`LamCodes`): the values and the failures of the applications
of their dispatchers to them, and the orders of their codes. -/
def lamClausesI (r : TermSteps) : List SmtTerm :=
  closValClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (lamsOf r) ++
    closFailClauses r (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (lamsOf r) ++
    ordClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (lamsOf r)

/-- The facts that the lemmas of the kinds cover in the intended models where the codes of the
lambdas of the query are the closures of their bodies. -/
def coveredIL (r : TermSteps) (t : Term) : Bool := coveredIX r (lamClausesI r) t

section Theorem
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The clauses of `guardedTrueD` hold in the models of the clauses of the steps where each guarded
definition is as its step says (`Step.Only`). -/
theorem guardedTrueD_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel} {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    (hO : ∀ st ∈ r.fresh, isEnablesStep st = false → st.Only M) :
    ∀ c ∈ guardedTrueD r, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨st, hst, hc⟩ := List.mem_filterMap.mp hc
  cases st <;> simp only [reduceCtorEq] at hc
  rename_i a g rhs
  split at hc
  · next hT =>
    cases hc
    have ho := hO _ hst rfl hT.1
    obtain ⟨bg, hbg⟩ := eval_bool hty hsat.1 hT.2
    obtain ⟨ba, hba⟩ := eval_bool hty hsat.1 hT.1
    split
    · next hr =>
      subst hr
      cases bg
      · exact ho hbg
      · have hcl := hsat.2 _ (hsub (clause_mem_extend hst (List.mem_singleton.mpr rfl)))
        simp only [eo_to_smt_mkImp, eo_to_smt_mkEq, __smtx_model_eval, hbg] at hcl
        rcases imp_true hcl with h' | h'
        · cases h'
        · exact Inox.eval_eq_bool (M := M) (x := __eo_to_smt a)
            (y := __eo_to_smt (.Boolean true)) (by simpa only [__smtx_model_eval] using h')
            (by simp [__eo_to_smt, __smtx_model_eval])
    cases bg
    · rw [ho hbg] at hba
      cases hba
      simp only [__smtx_model_eval, hbg, ho hbg]
      rfl
    · simp only [__smtx_model_eval, hbg, hba]
      cases ba <;> rfl
  · cases hc

/-- **Enables, of a target after its step, in the intended model.** A fact `(=> b c)` that
`enablesI` accepts holds in the intended models of the clauses of the steps. -/
theorem holds_enablesI (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {t : Term} (ht : enablesI r t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hM hsat
  unfold enablesI cyclicFactP cyclicFactQ at ht
  split at ht
  · next b c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ht
    obtain ⟨⟨⟨hbool, hcy⟩, st, hst, hc⟩, hchk⟩ := ht
    cases st <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at hc
    case enables c' bs =>
      subst hc
      exact enables_fact_sem hO hTW hty hS hP hEnv hst hcy hchk hbool hbase hE halls hnd hM.1
        (fun st hs t ht => hsub (clause_mem_extend hs ht)) hsat
        hM.2
  · cases ht

/-- The equality rules (`equalityI`) of the functions `eqIds`, whose laws hold (`EqLaws`). -/
def ruleEq {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}
    {eqIds : List Id} (heq : EqLaws G O P D S eqIds) : FactRule G O P D S Γ env r Rf :=
  .ofHolds (equalityI r eqIds) fun C _ ht _ hsub => by
    obtain ⟨PW, hTW⟩ := C.hTW
    exact holds_equalityI C.hO hTW C.hty C.hS C.hP C.hEnv C.nodup C.hbase C.hE C.halls heq ht hsub

end Theorem

section TheoremClasses

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.style.haveILetI false

variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

end TheoremClasses

end Inox.Rules
