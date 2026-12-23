/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ExtCoherent
import Inox.Quotient.Admits
import Inox.Joined.NoAsmEquiv
import Inox.Joined.NoAsmTypesDet

/-!
# The oracle of the closures without assumptions

`noAsmOracle` is the oracle of the semantics, but that it admits in `P` only the closures of
`Oracle.AdmitNeed`: in programs whose functions are total, those whose evaluation, and that of the closures they capture, can't come to a
`PropAssume`, calling only safe functions (`safeAll P`). The
others are the closures whose typings needn't be determined (`Inox/Joined/TypesDetCex.lean`). The
oracle answers the extensional equalities by the greatest fixed point of their definitions
(`Oracle.extVariant`). It is sound, answers the extensional equalities as their definitions do,
respects equivalence, and meets `Oracle.TypingWF` at every program, as `certifyTotal_sound` asks.
Its quantifiers range over the closures of `AdmitNeed` only: a value of a type of functions is such
a closure, or one whose body is a literal or an error.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Quotient Inox.QEquiv

/-- The closures that the oracle admits in `P`: those of `AdmitNeed P`, at every type. -/
noncomputable def noAsmA (P : Program) (_ : Ty) (v : Value) : Bool :=
  progPartial P || noAsmV (safeAll P) v

theorem noAsmA_ev : ∀ P t v w, equiv_value v w = true → noAsmA P t v = noAsmA P t w :=
  fun _ _ _ _ h => by simp only [noAsmA, NoAsmEquiv.noAsmV_ev h]

/-- The oracle of the semantics, but that it admits the closures of `AdmitNeed` only, and answers the
extensional equalities by the greatest fixed point of their definitions. -/
noncomputable def noAsmOracle : Oracle := (admitting noAsmA).extVariant

theorem noAsmOracle_admits : noAsmOracle.admits = noAsmA := rfl

theorem admitting_noAsm_respects : (admitting noAsmA).Respects :=
  respects_withAnswers (baseAdmitting_respects noAsmA_ev) fun P _ _ _ _ e =>
    ⟨qe_eq (admitting_typingDet noAsmA_ev).respecting (.assumption_holds (P := P) e),
      qe_eq (admitting_typingDet noAsmA_ev).respecting (.assumption_fails (P := P) e)⟩

theorem noAsmOracle_typingDet : noAsmOracle.TypingDet :=
  Oracle.extVariant_typingDet (admitting_typingDet noAsmA_ev)

/-- The oracle admits the closures that the proofs of typings take as admitted, in every
program. -/
theorem noAsmOracle_typingWF (P : Program) : noAsmOracle.TypingWF P :=
  { noAsmOracle_typingDet with
    admits_iff := fun t v => by
      show noAsmA P t v = true ↔ _
      constructor
      · intro h
        simp only [noAsmA, Bool.or_eq_true] at h
        exact .inr h
      · rintro (h | h | h)
        · exact h t v
        · simp [noAsmA, h]
        · simp [noAsmA, h] }

theorem noAsmOracle_sound : noAsmOracle.Sound :=
  Oracle.extVariant_sound_det (admitting_sound_det noAsmA_ev) (admitting_typingDet noAsmA_ev)

theorem noAsmOracle_extCoherent : noAsmOracle.ExtCoherent :=
  Oracle.extVariant_extCoherent_det (admitting_typingDet noAsmA_ev)

theorem noAsmOracle_respects : noAsmOracle.Respects :=
  Oracle.extVariant_respects admitting_noAsm_respects

/-- The oracle determines the types of the closures that it admits where functions are total. -/
theorem noAsmOracle_typesDet {P : Program} (hP : progPartial P = false) : TypesDet noAsmOracle P :=
  typesDet_noAsm noAsmOracle_sound fun t v => by
    show noAsmA P t v = _
    simp [noAsmA, hP]

end Inox.Joined
