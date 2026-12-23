/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.CheckEquiv
import Inox.IntendedClass
import Inox.Typing
import Inox.Quotient.Reflexive

/-!
# Oracles that admit fewer closures

The oracle of the semantics admits every closure, so its function values don't obey the discipline
of a program with quotients (`Inox/Quotient/Undisciplined.lean`). `admitting a` is the oracle of
the semantics but for the closures that it admits, those of `a`. It has the properties that the
theorems take of theirs, with `Oracle.TypingWF` at each program where `a` admits every closure.

The semantics admits the closures whose body is a literal, whatever the oracle. These obey the
discipline (`discipline_inert`), which is then about the closures that the oracle admits
(`discipline_of_admits`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv

/-! ## The oracle -/

/-- The functions of the semantics that aren't questions, with the closures of `a`. -/
noncomputable def baseAdmitting (a : Program → Ty → Value → Bool) : Oracle :=
  { Oracle.base with admits := a }

set_option smartUnfolding false in
theorem call_baseAdmitting (a : Program → Ty → Value → Bool) :
    call (baseAdmitting a) = call Oracle.base := by
  with_unfolding_all rfl

/-- The oracle of the semantics, but that it admits the closures of `a`. -/
noncomputable def admitting (a : Program → Ty → Value → Bool) : Oracle :=
  (baseAdmitting a).withAnswers ((baseAdmitting a).detCAnswer SQ)

section
variable {a : Program → Ty → Value → Bool}

theorem baseAdmitting_soundRest : (baseAdmitting a).SoundRest :=
  have h := Oracle.base_soundRest
  { value_eq := fun P n x y => by rw [call_baseAdmitting]; exact h.value_eq P n x y
    values_eq := h.values_eq, set_contains := h.set_contains, subset := h.subset,
    bag_get := h.bag_get, sub_bag := h.sub_bag, map_get := h.map_get,
    same_entries := h.same_entries, resolve := h.resolve, resolve_params := h.resolve_params,
    resolve_all := h.resolve_all }

theorem admitting_admits : (admitting a).admits = a := rfl

variable (ha : ∀ P t v w, equiv_value v w = true → a P t v = a P t w)
include ha

theorem baseAdmitting_respects : (baseAdmitting a).Respects :=
  have h := Oracle.base_respects
  ⟨h.value_eq, h.set_contains, h.subset, h.bag_get, h.map_get, h.resolve, h.resolve_all,
    h.assumption, fun P t v w => by
      by_cases e : equiv_value v w = true
      · simp [respects_admits, baseAdmitting, ha P t v w e]
      · simp [respects_admits, e]⟩

/-- The oracle is determined as `Oracle.TypingDet` says, whatever closures it admits. -/
theorem admitting_typingDet : (admitting a).TypingDet := by
  have hrhs := rhs_sq (baseAdmitting_soundRest (a := a)) (baseAdmitting_respects ha)
  have hans : (admitting a).answer = (baseAdmitting a).detCAnswer SQ := by
    rw [admitting, Oracle.answer_withAnswers]
  constructor
  case rhs_sq => rw [admitting, Oracle.rhsWith_withAnswers]; exact hrhs
  case respecting => rw [hans]; exact Oracle.detCAnswer_respecting sq_equivalence hrhs
  case detC =>
    rw [hans, admitting, Oracle.detC_withAnswers]
    exact fun _ _ h => Oracle.detCAnswer_eq sq_equivalence hrhs h
  case true_detC =>
    intro q _ h
    rw [hans] at h
    rw [admitting, Oracle.detC_withAnswers]
    unfold Oracle.detCAnswer at h
    split at h
    · next he => exact h ▸ he.choose_spec
    · cases h

theorem admitting_typingWF {P : Program} (hP : ∀ t v, a P t v = true) :
    (admitting a).TypingWF P :=
  { admitting_typingDet ha with admits_iff := Oracle.admits_iff_of_all (O := admitting a) hP }

/-- The oracle is sound, whatever closures it admits. -/
theorem admitting_sound_det : (admitting a).Sound :=
  (admitting_typingDet ha).toSound (Oracle.soundRest_withAnswers baseAdmitting_soundRest _)

theorem admitting_sound {P : Program} (_hP : ∀ t v, a P t v = true) : (admitting a).Sound :=
  admitting_sound_det ha

end

/-! ## The closures of literals -/

section
variable {E : Bool → Id → Bool} {D : Rules} {O : Oracle} {P : Program}
  {Te : List TypeBinding → List TypeBinding → Prop}

/-- A closure whose body is a literal obeys the discipline. -/
theorem discipline_inert (hr : ∀ tys, Te tys tys) {Rep : Id → List Ty → Value → Prop} {T : Ty}
    {ts : List Ty} {u : Ty} {ps : List Param} {b : Expr} {env : Env}
    (hT : erase T = .FunctionType ts u) (h : admissible O P T (.ClosureV ps b env) = true)
    (hb : inert_expr b = true) :
    R D O P Rep Te (.fn (stA E ts) (stT E u)) (.ClosureV ps b env) (.ClosureV ps b env) := by
  obtain ⟨tys, vs⟩ := env
  have hu := erase_erase T
  rw [hT] at hu
  simp only [erase, Ty.FunctionType.injEq] at hu
  simp only [admissible, hT, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨gt, -, h⟩ := h
  rw [value_checks] at h
  split at h
  case h_2 => cases h
  next ft hft =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [value_type] at hft
  split at hft
  case h_2 => cases hft
  split at hft
  case h_2 => cases hft
  next w hw =>
  cases hft
  have h1 := h.1
  simp only [erase, Ty.FunctionType.injEq, hu] at h1
  have hl : (stA E ts).length = ps.length := by
    have := congrArg List.length h1.1
    simp only [erase_all_length', subst_types_length, param_types_length] at this
    rw [stA_length, ← this]
  have key : ∀ U, J D O P tys ((param_ids ps).zip (stA E ts) ++ []) b U →
      stT E u = U → R D O P Rep Te (.fn (stA E ts) (stT E u)) (.ClosureV ps b (.Env tys vs))
        (.ClosureV ps b (.Env tys vs)) := fun U hj e =>
    e ▸ discipline_closure hr hl hj (fun x T v hx => by simp [look] at hx)
  cases P
  cases b <;> simp only [inert_expr, Bool.false_eq_true] at hb <;> simp [type_of] at hw <;>
    subst hw <;> rw [← h1.2] at key ⊢ <;> exact key _ (.lit rfl) rfl

/-- The discipline is about the closures that the oracle admits. -/
theorem discipline_of_admits {Rep : Id → List Ty → Value → Prop} (hr : ∀ tys, Te tys tys)
    (h : HasQuotients P → ∀ T v ts u, erase T = .FunctionType ts u → admissible O P T v = true →
      O.admits P (.FunctionType ts u) v = true →
        R D O P Rep Te (.fn (stA E ts) (stT E u)) v v) :
    ReadDiscipline E D O P Rep Te := by
  intro hQ T v ts u hT hv
  cases v <;> simp only [admitted, Bool.and_false, Bool.false_eq_true, Bool.and_eq_true,
    Bool.or_eq_true] at hv
  rcases hv.2 with hb | hb
  · exact discipline_inert hr hT hv.1 hb
  · exact h hQ T _ ts u hT hv.1 (hT ▸ hb)

end

end Inox.Quotient
