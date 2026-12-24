/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.GuardedLinked
public import Inox.Joined.TyClassCheck
public import Inox.Joined.TcvOfTyped
public import Inox.Joined.GtOf
import all Inox.Semantics

@[expose] public section

/-!
# The queries next to guarded interpretations

Where `guardCheck` holds of some uninterpreted function of the input, the guarded interpretations
(`guardInterps`) differ from those of a solution, and the queries must hold alike under both. That follows from
the agreement of evaluation across interpretations (`ftruth_interps_iff`) for queries that type check as
propositions (`tcQ`), with the classes of the types of their quantifiers checked (`paramsClassCheck`), and whose
leaves assume no propositions (`qNoAsm`). `queryGuardOk` checks this of the queries, in the context of the
variables at their types, with the instances of the functions that the queries call. Where `guardCheck` holds of
no function, the guarded interpretations are the interpretations (`guardInterps_of_unused`), and nothing is
asked of the queries.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- The context of the variables of the input, at their types. -/
def queryCtx (R : InputRead) : List (Id × Ty) :=
  R.vars.map fun p => (p.1, R.tyOf p.1 p.2)

/-- The instances of the functions that the queries of `R` call, and of those that their bodies call, whose bodies
type check, with those of the uninterpreted functions of `R` at their declared types (`gtOfU`). -/
def queryGT (R : InputRead) : List (Callee × List Ty × List Ty × Ty) :=
  gtOfU R.unintTys R.funs R.ctors R.sorts (.PropAnd R.query)

/-- The queries of `R` type check as propositions in the context of its variables, with the classes of the
types of their quantifiers checked, and their leaves assume no propositions. -/
def queryGuardOk (R : InputRead) : Bool :=
  hasTyFieldsB R.program && (queryCtx R).all (fun p => HasTyOk R.sorts p.2) &&
  R.query.all fun q =>
    tcQ R.ctors R.sorts (queryGT R) (paramsClassCheck R.ctors R.sorts (queryGT R)) (queryCtx R) q && qNoAsm q

theorem queryGuardOk_spec {R : InputRead} (h : queryGuardOk R = true) :
    hasTyFieldsB R.program = true ∧ (∀ p ∈ queryCtx R, HasTyOk R.sorts p.2 = true) ∧
    ∀ q ∈ R.query, tcQ R.ctors R.sorts (queryGT R) (paramsClassCheck R.ctors R.sorts (queryGT R)) (queryCtx R) q =
      true ∧ qNoAsm q = true := by
  simp only [queryGuardOk, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- `guardCheck` holds of no uninterpreted function of the input. -/
def guardsUnused (C : Coverage) (R0 Re : InputRead) : Bool :=
  R0.unintTys.all fun p => !guardCheck C R0 Re p.1

theorem guardCheck_false_of_unused {C : Coverage} {R0 Re : InputRead} (h : guardsUnused C R0 Re = true) (f : Id) :
    guardCheck C R0 Re f = false := by
  cases hg : guardCheck C R0 Re f with
  | false => rfl
  | true =>
    obtain ⟨-, -, -, T, -, -, -, -, -, -, -, -, hT, -⟩ := guardCheck_spec hg
    have hm := unintTyOf_mem hT
    have := List.all_eq_true.1 h _ hm
    simp [hg] at this

/-- Where `guardCheck` holds of no function, an interpretation is its own guarded one. -/
theorem guardInterp_of_unused {C : Coverage} {R0 Re : InputRead} (h : guardsUnused C R0 Re = true)
    (i : Interpretation) : guardInterp C R0 Re i = i := by
  obtain ⟨f, tps, qs, pts, r, c⟩ := i
  unfold guardInterp
  split
  · split
    · simp [guardCheck_false_of_unused h f]
    · rfl
  · rfl

/-- Where `guardCheck` holds of no function, the guarded interpretations are the interpretations. -/
theorem guardInterps_of_unused {C : Coverage} {R0 Re : InputRead} (h : guardsUnused C R0 Re = true)
    (is : List Interpretation) : guardInterps C R0 Re is = is := by
  unfold guardInterps
  conv => rhs; rw [← List.map_id is]
  exact List.map_congr_left fun i _ => guardInterp_of_unused h i

/-- Where `guardCheck` holds of no function, the interpretations carry over to the guarded ones, which are the
same, under the same oracle. -/
theorem guardTransfer_of_unused {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hE : O.ExtCoherent)
    (hTA : O.Answered) (hAA : ∀ Q, O.AdmitsAll Q) (hLL : ∀ P, LamsListed O P (genSig P))
    {C : Coverage} {R0 Re : InputRead} (hu : guardsUnused C R0 Re = true) {is : List Interpretation}
    (hid : InterpsDeclared { R0 with interps := is })
    (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) : GuardTransfer O C R0 Re is := by
  refine ⟨O, hO, hR, hE, hTA, hAA, hLL, ?_⟩
  rw [guardInterps_of_unused hu]
  exact ⟨hid, hIP, hfit, hit, fun _ h => h⟩

end Inox.BagInput
