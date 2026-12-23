/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Horn
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

/-!
# Every `Typed` rule along a chain of steps is covered

A `Typed` rule says that the typing `c` is true under the blocker `b`: its fact is
`(=> b (= c true))`. Inox prints it where the unrolling of a type has made `c` true under `b`
(`TemplateGenerator.mkTypeClauses`, `LambdaTemplates.registerApplication`,
`TypeTemplates.typeRead`). Each of these sites makes `c` true along a chain of the steps of the
certificate:

* `c` is a root: an open symbol that no step defines (`Step.root`, from `unconstrained`), as the
  results of the applications of free functions and the reads of free collections are;
* `c` is `b`, or a conjunct of `b`;
* a step enables `c` under a blocker that the chain makes true (`Step.enables`: the meanings of
  `Enables` rules and the typing holds clauses `(=> pathVar tpe)`);
* a step defines `c`, perhaps under a guard, as a term that the chain makes true, or the other way
  round (`Step.define`, `Step.defineGuarded`, `Step.defineGuardedR`);
* a step is a fact `(=> g c)` whose guard the chain makes true.

`StepChain` is these chains, by their length, over any steps, types and queries, and
`hornIT_typed` proves that `hornIT` covers the fact of every `Typed` rule along such a chain.

Named gaps:

* `GapChainDepth`: the chain has at most five links, so that `hornFuel` suffices. Each link costs
  three levels of `Derives` (`StepChain.derives`).
* `GapTypedBool`: the blocker and the typing are Boolean terms, as Logos types them.
* That each site of `Typed` gives a chain is what the theorems of the typing unrolling state (the
  thread on typing clauses), and not this file.
-/

@[expose] public section

namespace Inox.Rules.Coverage

set_option linter.internalConstructors false

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-- The chains of steps of `r` along which `c` is true under `b`, by their length. -/
inductive StepChain (r : TermSteps) : Nat → Term → Term → Prop
  | refl {n : Nat} {b : Term} : StepChain r (n + 1) b b
  | andL {n : Nat} {x y c : Term} : StepChain r n x c → StepChain r (n + 1) (Inox.Extend.mkAnd x y) c
  | andR {n : Nat} {x y c : Term} : StepChain r n y c → StepChain r (n + 1) (Inox.Extend.mkAnd x y) c
  | root {n : Nat} {b c : Term} : Step.root c ∈ r.fresh → StepChain r (n + 1) b c
  | enables {n : Nat} {b g c : Term} {bs : List Term} : Step.enables c bs ∈ r.fresh → g ∈ bs →
      StepChain r n b g → StepChain r (n + 1) b c
  | define {n : Nat} {b c rhs : Term} : Step.define c rhs ∈ r.fresh →
      StepChain r n b rhs → StepChain r (n + 1) b c
  | defineR {n : Nat} {b p c : Term} : Step.define p c ∈ r.fresh →
      StepChain r n b p → StepChain r (n + 1) b c
  | guarded {n : Nat} {b g c rhs : Term} : Step.defineGuarded c g rhs ∈ r.fresh →
      StepChain r n b g → StepChain r n b rhs → StepChain r (n + 1) b c
  | guardedR {n : Nat} {b g c rhs : Term} : Step.defineGuardedR c g rhs ∈ r.fresh →
      StepChain r n b g → StepChain r n b rhs → StepChain r (n + 1) b c
  | fact {n : Nat} {b g c : Term} : Step.fact (Inox.Extend.mkImp g c) ∈ r.fresh →
      StepChain r n b g → StepChain r (n + 1) b c

/-- The chain has at most five links, which `hornFuel` follows. -/
def GapChainDepth (n : Nat) : Prop := 3 * n ≤ hornFuel

/-- The blocker and the typing are Boolean terms. -/
def GapTypedBool (b c : Term) : Prop :=
  __smtx_typeof (__eo_to_smt b) = .Bool ∧
    __smtx_typeof (.eq (__eo_to_smt c) (.Boolean true)) = .Bool

/-- The clauses of the fresh steps are clauses of `clausesOfIT`. -/
theorem mem_clausesOfIT {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {st : Step} (hst : st ∈ r.fresh) {φ : Term} (hφ : φ ∈ st.clauses) :
    __eo_to_smt φ ∈ Inox.Rules.clausesOfIT r Rf typed X := by
  have hmem : φ ∈ extend r.base r.fresh := by
    rw [extend_eq_fast]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨st, hst, hφ⟩)
  unfold Inox.Rules.clausesOfIT
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨φ, Or.inl hmem, rfl⟩)))))

/-- The clause of a fresh step that has one clause. -/
theorem mem_clausesOfIT_one {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {st : Step} (hst : st ∈ r.fresh) {φ : Term} (hφ : st.clauses = [φ]) :
    __eo_to_smt φ ∈ Inox.Rules.clausesOfIT r Rf typed X :=
  mem_clausesOfIT hst (by rw [hφ]; exact List.mem_singleton_self φ)

theorem three_mul_succ (n : Nat) : 3 * (n + 1) = 3 * n + 3 := by omega

/-- A chain of `n` links is a `Derives` chain of `3 * n` levels over the clauses of `clausesOfIT`. -/
theorem StepChain.derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} :
    ∀ {n : Nat} {b c : Term}, StepChain r n b c →
      Derives (Inox.Rules.clausesOfIT r Rf typed X) (3 * n) (__eo_to_smt b) (__eo_to_smt c)
  | _, _, _, @StepChain.refl _ n _ => by
    rw [three_mul_succ]; exact Derives.le (Derives.refl (n := 0)) (by omega)
  | _, _, _, @StepChain.andL _ n _ _ _ h => by
    have hd := h.derives (Rf := Rf) (typed := typed) (X := X)
    rw [three_mul_succ]; exact Derives.le (Derives.andL hd) (by omega)
  | _, _, _, @StepChain.andR _ n _ _ _ h => by
    have hd := h.derives (Rf := Rf) (typed := typed) (X := X)
    rw [three_mul_succ]; exact Derives.le (Derives.andR hd) (by omega)
  | _, _, _, @StepChain.root _ n _ c hs => by
    have hcl := mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs (φ := c) rfl
    rw [three_mul_succ]
    exact Derives.le (Derives.clause (n := 1) hcl Yields.self) (by omega)
  | _, _, _, @StepChain.enables _ n b g c bs hs hg h => by
    have hcl : __eo_to_smt (Inox.Extend.mkImp g c) ∈ Inox.Rules.clausesOfIT r Rf typed X :=
      mem_clausesOfIT hs (by simp only [Step.clauses]; exact List.mem_map.mpr ⟨g, hg, rfl⟩)
    have hd := h.derives (Rf := Rf) (typed := typed) (X := X)
    cases n with
    | zero => cases h
    | succ k =>
      rw [three_mul_succ] at hd ⊢
      exact Derives.le (Derives.clause hcl (Yields.imp (n := 3 * k + 3) .self hd)) (by omega)
  | _, _, _, @StepChain.define _ n b c rhs hs h => by
    have hcl := mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
      (φ := Inox.Extend.mkEq c rhs) rfl
    have hd := h.derives (Rf := Rf) (typed := typed) (X := X)
    cases n with
    | zero => cases h
    | succ k =>
      rw [three_mul_succ] at hd ⊢
      exact Derives.le (Derives.clause hcl (Yields.eqR (n := 3 * k + 3) .self hd)) (by omega)
  | _, _, _, @StepChain.defineR _ n b p c hs h => by
    have hcl := mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
      (φ := Inox.Extend.mkEq p c) rfl
    have hd := h.derives (Rf := Rf) (typed := typed) (X := X)
    cases n with
    | zero => cases h
    | succ k =>
      rw [three_mul_succ] at hd ⊢
      exact Derives.le (Derives.clause hcl (Yields.eqL (n := 3 * k + 3) .self hd)) (by omega)
  | _, _, _, @StepChain.guarded _ n b g c rhs hs hg h => by
    have hcl := mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
      (φ := Inox.Extend.mkImp g (Inox.Extend.mkEq c rhs)) rfl
    have hdg := hg.derives (Rf := Rf) (typed := typed) (X := X)
    have hd := h.derives (Rf := Rf) (typed := typed) (X := X)
    cases n with
    | zero => cases h
    | succ k =>
      rw [three_mul_succ] at hd hdg ⊢
      exact Derives.le (Derives.clause hcl
        (Yields.imp (n := 3 * k + 4) (Yields.eqR (n := 3 * k + 3) .self hd) hdg.mono)) (by omega)
  | _, _, _, @StepChain.guardedR _ n b g c rhs hs hg h => by
    have hcl := mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
      (φ := Inox.Extend.mkImp g (Inox.Extend.mkEq rhs c)) rfl
    have hdg := hg.derives (Rf := Rf) (typed := typed) (X := X)
    have hd := h.derives (Rf := Rf) (typed := typed) (X := X)
    cases n with
    | zero => cases h
    | succ k =>
      rw [three_mul_succ] at hd hdg ⊢
      exact Derives.le (Derives.clause hcl
        (Yields.imp (n := 3 * k + 4) (Yields.eqL (n := 3 * k + 3) .self hd) hdg.mono)) (by omega)
  | _, _, _, @StepChain.fact _ n b g c hs h => by
    have hcl := mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
      (φ := Inox.Extend.mkImp g c) rfl
    have hd := h.derives (Rf := Rf) (typed := typed) (X := X)
    cases n with
    | zero => cases h
    | succ k =>
      rw [three_mul_succ] at hd ⊢
      exact Derives.le (Derives.clause hcl (Yields.imp (n := 3 * k + 3) .self hd)) (by omega)

/-- `hornIT` covers the fact `(=> b (= c true))` of a `Typed` rule along a chain of steps, over any
steps, refinements and extra clauses, up to the named gaps. -/
theorem hornIT_typed {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {n : Nat} {b c : Term} (h : StepChain r n b c)
    (hdepth : GapChainDepth n) (hbool : GapTypedBool b c) :
    hornIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true := by
  have hd := (h.derives (Rf := Rf) (typed := typed) (X := X)).le hdepth
  simp only [hornIT, eo_to_smt_mkImp, eo_to_smt_mkEq]
  have htrue : __eo_to_smt (Term.Boolean true) = .Boolean true := rfl
  rw [htrue]
  unfold GapTypedBool at hbool
  simp only [hornFact, hbool.1, hbool.2, decide_true, Bool.true_and, holdsAt_of_derives hd,
    Bool.or_true]

end Inox.Rules.Coverage
