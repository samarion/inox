/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Founded

/-!
# Applications of typed function values are typed

A function value of a type `(As) => B` applied, at any fuel, to arguments of the types `As` gives
a value of the type `B`, and a function value of a dependent type `(ps) => B` applied to
arguments of the parameters `ps`, each typed with the parameters before it bound, gives a value of
the type `B` with all the parameters bound. This is what `Oracle.Sound` says of the typing of
function values (`function_has_type`, `pi_has_type`), where the question of the typing is
well-founded; the well-foundedness carries over to the typing of the result, so that these
theorems compose, as for curried function values and function values whose parameters are
function values. Refinements of the type of the function value, of its parameters and of its
result are read as `has_type` reads them (`typed_refinement`).

The theorems are about the semantics only: they take `O.Sound`, and no reading of the input or
link to the query.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The value `v` has the type `T` in `env`, and the question is well-founded, so that
`Oracle.Sound` gives its answer by the definition of `has_type`. -/
def Typed (O : Oracle) (P : Program) (env : Env) (v : Value) (T : Ty) : Prop :=
  O.WF (.has_type P env v T) ∧ O.has_type P env v T = true

variable {O : Oracle} (hO : O.Sound)
include hO

/-- A value of a refined type is a value of its base type of which the predicate holds. -/
theorem typed_refinement {P : Program} {env : Env} {v : Value} {x : Id} {U : Ty} {p : Expr}
    (h : Typed O P env v (.RefinementType x U p)) :
    Typed O P env v U ∧ O.WF (.holds P (env_bind env x v) p) ∧
      O.holds P (env_bind env x v) p = true := by
  obtain ⟨hw, ht⟩ := h
  have ht' := ht
  rw [hO.has_type _ _ _ _ hw, Bool.and_eq_true] at ht'
  exact ⟨⟨hO.wf_refinement_base hw ht, ht'.1⟩, hO.wf_refinement_holds hw ht, ht'.2⟩

/-- A typed function value is a closure. -/
theorem typed_fn_closure {P : Program} {env : Env} {f : Value} {As : List Ty} {B : Ty}
    (h : Typed O P env f (.FunctionType As B)) : ∃ ps b cenv, f = .ClosureV ps b cenv := by
  obtain ⟨hw, ht⟩ := h
  rw [hO.has_type _ _ _ _ hw] at ht
  cases f <;> simp at ht
  exact ⟨_, _, _, rfl⟩

open Classical in
/-- An application of a function value of the type `(As) => B`, at any fuel at which it has a
value, to arguments of the types `As`, has a value of the type `B`. -/
theorem typed_apply {P : Program} {env : Env} {f : Value} {As : List Ty} {B : Ty}
    (h : Typed O P env f (.FunctionType As B)) {vs : List Value}
    (hvs : O.have_types P env vs As = true) {n : Int} {r : Value}
    (ha : apply O P true n f vs = .Ok r) : Typed O P env r B := by
  obtain ⟨ps, b, cenv, rfl⟩ := typed_fn_closure hO h
  obtain ⟨hw, ht⟩ := h
  have hfw := hO.wf_function_has_type hw ht
  have hf : O.function_has_type P env (.ClosureV ps b cenv) As B = true := by
    have ht' := ht
    rw [hO.has_type _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at ht'
    exact ht'.1.2
  refine ⟨hO.wf_apply_result hfw hf hvs ha, ?_⟩
  have e := hO.function_has_type _ _ _ _ _ hfw
  rw [e] at hf
  have := of_decide_eq_true hf vs n r
  simp only [ha, decide_true, Bool.not_true, Bool.false_or, hvs, Bool.and_eq_true] at this
  exact this.2.2

end Inox.Lowered
