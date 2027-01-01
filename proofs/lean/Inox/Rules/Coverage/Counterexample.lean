/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Cover
public import Inox.Rules.Coverage.Steps
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Instances of counterexamples (`Step.skolem` and `cxsOk`)

A counterexample of a quantifier `q` of one variable at a fresh constant `c` with instance `ψ`
is introduced as a `Step.skolem c q ψ` step (with clause `(=> ψ q)` and well-formedness check
`skolemB c q ψ`). For query counterexamples `r.skolems`, `Inox.Certify.cxsOk` checks that either
each is at a free variable of the link (`Inox.Justified.cxFreeB`), or the base
clauses make its instance false or its quantifier's variable-free antecedent false
(`Inox.Justified.cxVacB`), or the query assumes its quantifier (`Inox.Certify.cxAllB`).

This module proves:

* `skolemB_forall1`, `freshB_skolem`, `mem_clausesOfIT_skolem`, and `clausesIT_skolem` for the
  counterexample step and its clause `(=> ψ q)`;
* `cxsOk_iff`, `cxsOk_of_empty`, `cxsOk_okSkolems`: each counterexample is justified on its own;
* `cxFreeB_iff`, `vacSkolemB_of_not_inst` and `vacSkolemB_of_ant`: when each reason applies.

`withSkolems` places every counterexample step in a fresh order wherever there is one
(`Introduced.withSkolems_mem`, `Introduced.withSkolems_fresh`). What remains unproved is that Inox's
counterexamples always satisfy `cxFreeB`, `cxVacB` or `cxAllB`.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-! ## Counterexample steps (`skolemB`, `Step.skolem`) -/

theorem skolemB_forall1 {s : native_String} {T F c ψ : Term} {sc : native_String} {Tc : SmtType}
    (hc : __eo_to_smt c = .UConst sc Tc)
    (hi : Inox.Instantiate.instanceOf (Inox.Skolem.forall1 s T F) ψ = true)
    (hu : Inox.Instantiate.instTerm (Inox.Skolem.forall1 s T F) ψ = some c)
    (hg : ψ = Inox.Instantiate.unguard ψ)
    (hT : Tc = __eo_to_smt_type T) :
    skolemB c (Inox.Skolem.forall1 s T F) ψ = true := by
  change Inox.Instantiate.instanceOf (Inox.Skolem.forall1 s T F) ψ &&
    decide (Inox.Instantiate.instTerm (Inox.Skolem.forall1 s T F) ψ = some c) &&
    decide (ψ = Inox.Instantiate.unguard ψ) &&
    (match __eo_to_smt c with
     | .UConst _ T' => decide (T' = __eo_to_smt_type T)
     | _ => false) = true
  rw [hi, hu, hc, hT]
  simp only [decide_eq_true hg, decide_true, Bool.and_self]

theorem freshB_skolem {c q ψ : Term} {names : Std.HashSet native_String}
    {s : native_String} {T : SmtType}
    (hc : __eo_to_smt c = .UConst s T) (hs : Unreserved s)
    (hn : names.contains s = false)
    (hq : mentions s T (__eo_to_smt q) = false)
    (hbool : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp ψ q)) = .Bool)
    (hwf : skolemB c q ψ = true) :
    freshB (Step.skolem c q ψ) names = true := by
  refine (freshB_iff _ _).mpr
    ⟨s, T, by change asConst (__eo_to_smt c) = some (s, T); rw [hc]; rfl, rfl, hs, hn, ?_, ?_, hwf⟩
  · intro t ht
    cases List.mem_singleton.mp ht
    exact hq
  · intro t ht
    cases List.mem_singleton.mp ht
    exact hbool

theorem mem_clausesOfIT_skolem {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {c q ψ : Term} (hs : Step.skolem c q ψ ∈ r.fresh) :
    __eo_to_smt (Inox.Extend.mkImp ψ q) ∈ Inox.Rules.clausesOfIT r Rf typed X :=
  mem_clausesOfIT_one hs rfl

/-- `clausesIT` accepts the clause `(=> ψ q)` of a `Step.skolem` step in `r.fresh`. -/
theorem clausesIT_skolem {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {c q ψ : Term}
    (hs : Step.skolem c q ψ ∈ r.fresh)
    (hψ : __smtx_typeof (__eo_to_smt ψ) = .Bool)
    (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp ψ q) = true :=
  clausesIT_imp_of_mem (by simpa only [eo_to_smt_mkImp] using mem_clausesOfIT_skolem hs) hψ hq

/-! ## Acceptance by `cxsOk`: `cxFreeB`, `cxVacB` and `cxAllB` -/

/-- Each counterexample is justified on its own: by the variable of the query that it is at, by the base
clauses, or by a quantifier that the query assumes. -/
theorem cxsOk_iff (R : Inox.Joined.InputRead) (r : TermSteps) (L : Inox.Joined.Link) :
    Inox.Certify.cxsOk R r L = true ↔ ∀ s ∈ r.skolems, Inox.Justified.cxFreeB R r L s = true ∨
      Inox.Justified.cxVacB r s = true ∨ Inox.Certify.cxAllB r s = true := by
  simp only [Inox.Certify.cxsOk, Inox.Certify.cxOkB, Inox.Certify.cxQueryB, List.all_eq_true,
    Bool.or_eq_true]

theorem cxsOk_of_empty {R : Inox.Joined.InputRead} {r : TermSteps} {L : Inox.Joined.Link}
    (h : r.skolems = []) : Inox.Certify.cxsOk R r L = true := by
  simp only [Inox.Certify.cxsOk, h, List.all_nil]

/-- The counterexamples that `okSkolems` keeps are ones, whether or not the others are. -/
theorem cxsOk_okSkolems {R : Inox.Joined.InputRead} {r : TermSteps} {L : Inox.Joined.Link} :
    ∀ s ∈ Inox.Certify.okSkolems R r L, Inox.Certify.cxOkB R r L s = true := by
  intro s hs
  obtain ⟨-, h⟩ := List.mem_filter.mp hs
  split at h
  · exact h
  · simp only [Inox.Certify.cxOkB, h, Bool.or_true]

theorem cxFreeB_iff {R : Inox.Joined.InputRead} {r : TermSteps} {L : Inox.Joined.Link}
    {c k q ψ : Term} : Inox.Justified.cxFreeB R r L (c, k, q, ψ) = true ↔
      skolemB k q ψ = true ∧
      (∃ y ∈ Inox.Joined.cxVars R L
          (Inox.Bridge.varsOf r.tuples (Inox.Bridge.fnVars r.tuples r.fns)
            (Inox.Bridge.sigsR r) r.query),
        __eo_to_smt k = .UConst (Inox.Bridge.nm y) .Int ∧
        Unreserved (Inox.Bridge.nm y) ∧
        mentions (Inox.Bridge.nm y) .Int (__eo_to_smt q) = false) ∧
      Inox.entailedBy [] (r.base.map __eo_to_smt) [] (__eo_to_smt ψ) = true := by
  simp only [Inox.Justified.cxFreeB, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', and_assoc]

theorem vacSkolemB_of_not_inst {base : List SmtTerm} {qs ψs : SmtTerm}
    (h : Inox.entailedBy [] base [] (.not ψs) = true) :
    Inox.Justified.vacSkolemB base qs ψs = true := by
  simp only [Inox.Justified.vacSkolemB, h, Bool.true_or]

theorem vacSkolemB_of_ant {base : List SmtTerm} {qs ψs A B : SmtTerm}
    {s : native_String} {T : SmtType}
    (hf : Inox.Justified.vacForm qs = some (s, T, A, B))
    (hA : Inox.Fresh.noVarB A = true)
    (hB : __smtx_typeof B = .Bool)
    (hent : Inox.entailedBy [] base [] (.or (.not A) (.not ψs)) = true) :
    Inox.Justified.vacSkolemB base qs ψs = true := by
  simp only [Inox.Justified.vacSkolemB, hf, hA, hB, decide_true, hent, Bool.and_self, Bool.or_true]

/-! ## Exact characterizations and composition helpers -/

theorem skolemB_forall1_iff (s : native_String) (T F c ψ : Term) :
    skolemB c (Inox.Skolem.forall1 s T F) ψ = true ↔
      Inox.Instantiate.instanceOf (Inox.Skolem.forall1 s T F) ψ = true ∧
      Inox.Instantiate.instTerm (Inox.Skolem.forall1 s T F) ψ = some c ∧
      ψ = Inox.Instantiate.unguard ψ ∧
      ∃ sc, __eo_to_smt c = .UConst sc (__eo_to_smt_type T) := by
  change (Inox.Instantiate.instanceOf (Inox.Skolem.forall1 s T F) ψ &&
    decide (Inox.Instantiate.instTerm (Inox.Skolem.forall1 s T F) ψ = some c) &&
    decide (ψ = Inox.Instantiate.unguard ψ) &&
    (match __eo_to_smt c with
     | .UConst _ T' => decide (T' = __eo_to_smt_type T)
     | _ => false)) = true ↔ _
  cases hc : __eo_to_smt c <;> simp [and_assoc]

theorem freshB_skolem_spec {c q ψ : Term} {names : Std.HashSet native_String}
    (hf : freshB (Step.skolem c q ψ) names = true) :
    ∃ s T, __eo_to_smt c = .UConst s T ∧
      Unreserved s ∧
      names.contains s = false ∧
      mentions s T (__eo_to_smt q) = false ∧
      __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp ψ q)) = .Bool ∧
      skolemB c q ψ = true := by
  obtain ⟨s, T, hc, _, hU, hn, hparts, hbool, hwf⟩ := (freshB_iff _ _).mp hf
  have hce : __eo_to_smt c = .UConst s T := by
    unfold asConst at hc
    split at hc
    · next s' T' heq => cases hc; exact heq
    · cases hc
  exact ⟨s, T, hce, hU, hn, hparts q List.mem_cons_self, hbool _ List.mem_cons_self, hwf⟩

theorem stepsFreshB_cons_skolem {c q ψ : Term} {names : Std.HashSet native_String}
    {sts : List Step} {s : native_String} {T : SmtType}
    (hc : __eo_to_smt c = .UConst s T) (hs : Unreserved s)
    (hn : names.contains s = false)
    (hq : mentions s T (__eo_to_smt q) = false)
    (hbool : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp ψ q)) = .Bool)
    (hwf : skolemB c q ψ = true)
    (hrest : stepsFreshB (addClauseNames names (Step.skolem c q ψ).clauses) sts = true) :
    stepsFreshB names (Step.skolem c q ψ :: sts) = true :=
  (stepsFreshB_cons names _ sts).mpr ⟨freshB_skolem hc hs hn hq hbool hwf, hrest⟩

/-- `clausesIT` accepts `(=> b q)` whenever `Step.skolem c q ψ ∈ r.fresh` and `b` derives `ψ`
in `clausesOfIT`. -/
theorem clausesIT_skolem_of_derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c q ψ : Term}
    (hs : Step.skolem c q ψ ∈ r.fresh)
    (hd : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt ψ))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_of_derives
    (.clause (by simpa only [eo_to_smt_mkImp] using mem_clausesOfIT_skolem hs) (.imp .self hd))
    hb hq

/-- `clausesIT` accepts `(=> b q)` whenever `Step.skolem c q ψ ∈ r.fresh` and a `StepChain`
reaches `ψ` from `b`. -/
theorem clausesIT_skolem_of_stepChain {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c q ψ : Term}
    (hs : Step.skolem c q ψ ∈ r.fresh)
    (hchain : StepChain r b ψ)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hq : __smtx_typeof (__eo_to_smt q) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b q) = true :=
  clausesIT_skolem_of_derives hs (hchain.derives (Rf := Rf) (typed := typed) (X := X)) hb hq

end Inox.Rules.Coverage
