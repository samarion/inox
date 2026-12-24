/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnApply
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.AdmissibleIff
public import Inox.Joined.CollDistinct
public import Inox.Joined.KeptAdmitted
public import Inox.Joined.EvalAdmitsOf
import all Inox.Semantics

@[expose] public section

/-!
# Evaluation keeps the values that the semantics admits

`Keeps O P plain` holds of an oracle that keeps admitted values (`KeepsAdmitted`), for the types
that the semantics types by `TCV` (`HasTyOk`) (`keeps_of_admitted`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle} {P : Program}

/-- Applying a function that the semantics admits to arguments that it admits comes to a value
that it admits, whatever the answers. -/
theorem admitted_apply [KeepsAdmitted O P] (hO : O.Sound) :
    ∀ ts u f vs, admissible O P (O.lambdas P) (.FunctionType ts u) f = true →
      admissible O P (O.lambdas P) (.TupleType ts) (.TupleV vs) = true → ∀ qa n r,
        apply_with O qa P true n f vs = .Ok r → admissible O P (O.lambdas P) u r = true := by
  have hD : DistinctEv O P := KeepsAdmitted.distinct
  have hAd : AskChecked (.admitted O P) O P := KeepsAdmitted.checked
  have hE : AskEv (.admitted O P) := KeepsAdmitted.ev
  have hI : ∀ {T : Ty} {v : Value}, admissible O P (O.lambdas P) T v = true ↔ TCV O P (erase T) v :=
    fun {_ _} => admissible_iff_tcad hD hO.toSoundRest hAd hE
  intro ts u f vs hf hv qa n r hr
  have hf' := hI.1 hf
  have hv' := hI.1 hv
  simp only [erase] at hf' hv'
  obtain ⟨xs, he, hx⟩ := tcv_tuple hv'
  cases he
  have := collsOk_admitted (P := P) hO (Oracle.soundRest_withAnswers hO.toSoundRest qa)
  exact hI.2 (apply_with_tcv hO qa hf' hx hr)

/-- Evaluation keeps the values that the semantics admits, of the types that `has_type` checks as
`TCV` does. -/
theorem keeps_of_admitted [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.Answered)
    (hF : HasTyFields P) : Inox.Encoded.Keeps O P (fun t => HasTyOk (pSs P) t = true ∧ EqCov P (erase t)) := by
  have hD : DistinctEv O P := KeepsAdmitted.distinct
  have hAd : AskChecked (.admitted O P) O P := KeepsAdmitted.checked
  have hE : AskEv (.admitted O P) := KeepsAdmitted.ev
  have hI : ∀ {T : Ty} {v : Value}, admissible O P (O.lambdas P) T v = true ↔ TCV O P (erase T) v :=
    fun {_ _} => admissible_iff_tcad hD hO.toSoundRest hAd hE
  exact ⟨fun t _ hp vars v h => hI.2 (tcv_of_has_type_nil hO hTW hF hp.1 hp.2 h),
    fun ts u f vs hf hv qa _ => admitted_apply hO ts u f vs hf hv qa⟩

/-- `KeepsAdmitted` of a sound oracle that admits the closures that check and lists the lambdas of the
program, for a program whose bodies type check generically, whose type check is closed, and whose
interpretations have pure bodies. -/
theorem keepsAdmitted_lamsListed {S : USig} (hO : O.Sound) (hTW : O.Answered) (hCh : O.AdmitsChecked P) (hLL : LamsListed O P S)
    (hG : GenericWith P S) (hcl : closedTC P = true) (hIP : InterpsPure P) : KeepsAdmitted O P :=
  keepsAdmitted_of_checked hO hTW hCh (collsOk_admitted hO)
    (evalAdmits_lamsListed hO.toSoundRest (distinctEv_of_respecting hO.toSoundRest hTW.respecting)
      hCh hLL hG hcl hIP)

/-- `keeps_of_admitted` for such an oracle. -/
theorem keeps_lamsListed {S : USig} (hO : O.Sound) (hTW : O.Answered) (hCh : O.AdmitsChecked P) (hLL : LamsListed O P S)
    (hG : GenericWith P S) (hcl : closedTC P = true) (hIP : InterpsPure P) (hF : HasTyFields P) :
    Inox.Encoded.Keeps O P (fun t => HasTyOk (pSs P) t = true ∧ EqCov P (erase t)) :=
  have := keepsAdmitted_lamsListed hO hTW hCh hLL hG hcl hIP
  keeps_of_admitted hO hTW hF

end Inox.Joined
