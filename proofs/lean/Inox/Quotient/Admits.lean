/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Admitting
public import Inox.CheckEquiv
public import Inox.ConstFns
public import Inox.Typing
public import Inox.Quotient.Reflexive
import all Inox.Semantics

@[expose] public section


/-!
# Oracles that admit fewer closures

The oracle of the semantics admits every closure, so its function values don't obey the discipline
of a program with quotients. That of `Inox/Admitting.lean`
admits the closures that it is given.

The semantics admits the closures whose body is a literal, whatever the oracle. These obey the
discipline (`discipline_inert`), which is then about the closures that the oracle admits
(`discipline_of_admits`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv

/-! ## The closures of literals -/

section
variable {E : Bool → Id → Bool} {D : Rules} {O : Oracle} {P : Program}
  {Te : List TypeBinding → List TypeBinding → Prop}

/-- A closure whose body is a literal obeys the discipline. -/
theorem discipline_inert (hO : O.Sound) (hr : ∀ tys, Te tys tys)
    {Rep : Id → List Ty → Value → Prop} {T : Ty} {ts : List Ty} {u : Ty} {L : List LambdaEntry} {ps : List Param} {b : Expr} {env : Env}
    (hT : erase T = .FunctionType ts u) (h : admissible O P L T (.ClosureV ps b env) = true)
    (hb : inert_expr b = true) :
    R D O P Rep Te (.fn (stA E ts) (stT E u)) (.ClosureV ps b env) (.ClosureV ps b env) := by
  obtain ⟨tys, vs⟩ := env
  have hu := erase_erase T
  rw [hT] at hu
  simp only [erase, Ty.FunctionType.injEq] at hu
  replace h : admissible O P L (.FunctionType ts u) (.ClosureV ps b (.Env tys vs)) = true := by
    unfold admissible at h ⊢
    rwa [← hT, erase_erase]
  rcases Inox.Encoded.inert_cases hb with rfl | ⟨w, k, hw⟩
  · exact (Inox.Encoded.error_checks hO h).elim
  obtain ⟨h1, h2⟩ := Inox.Encoded.const_checks hO hw h
  have hl : (stA E ts).length = ps.length := by
    have := congrArg List.length h1
    simp only [erase_all_length', Inox.Encoded.resolve_all_length hO,
      param_types_length] at this
    rw [stA_length, ← this]
  have key : ∀ U, J D O P tys ((param_ids ps).zip (stA E ts) ++ []) b U →
      stT E u = U → R D O P Rep Te (.fn (stA E ts) (stT E u)) (.ClosureV ps b (.Env tys vs))
        (.ClosureV ps b (.Env tys vs)) := fun U hj e =>
    e ▸ discipline_closure hr hl hj (fun x T v hx => by simp [look] at hx)
  rw [hu.2] at h2
  subst h2
  cases b <;> simp only [Inox.Encoded.constVal, reduceCtorEq] at hw <;> exact key _ (.lit rfl) rfl

/-- The discipline is about the closures that the oracle admits. -/
theorem discipline_of_admits (hO : O.Sound) {Rep : Id → List Ty → Value → Prop}
    (hr : ∀ tys, Te tys tys)
    (h : HasQuotients P → ∀ T v ts u, erase T = .FunctionType ts u →
      admissible O P (O.lambdas P) T v = true →
      O.admits P (.FunctionType ts u) v = true →
        R D O P Rep Te (.fn (stA E ts) (stT E u)) v v) :
    ReadDiscipline E D O P Rep Te := by
  intro hQ T v ts u hT hv
  cases v <;> simp only [admitted, Bool.and_false, Bool.false_eq_true, Bool.and_eq_true,
    Bool.or_eq_true] at hv
  rcases hv.2 with hb | hb
  · exact discipline_inert hO hr hT hv.1 hb
  · exact h hQ T _ ts u hT hv.1 (hT ▸ hb)

end

end Inox.Quotient
