/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GuardedSoundNA
public import Inox.Joined.InterpsSame
import all Inox.Semantics

@[expose] public section

/-!
# The program of the input evaluates alike with any answers

At `Ask.collsNA` of the program of the stand-ins `P0`, the program of the input with pure interpretations and
functions without assumptions has the hypotheses of the agreement of evaluation with itself (`interpHyps_self`): its
interpretations agree with themselves at each fuel where evaluation agrees below it (`interpsAgreeAt_same`). So a
type-checked expression has the same results with any two answers (`eval_answers_iff`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bridge Inox.Joined

section
variable {O : Oracle} {R0 : InputRead} {is : List Interpretation}

/-- The bodies of the interpretations of the input type check in the program of the stand-ins and come to no
assumption, where they are pure. -/
theorem bodies_standIn_na (hO : O.SoundRest) (hid : InterpsDeclared { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) (hL : O.LamsPure { R0 with interps := is })
    (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program) :
    ∀ GT, GTOk (standInProgram { R0 with interps := is }) GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) →
      ∀ f' us ps pts r body, lookup_interpretation (pIs ({ R0 with interps := is } : InputRead).program) f tps =
        .Ok (.Interpretation f' us ps pts r body) →
      ∃ GT', GTOk (standInProgram { R0 with interps := is }) GT' ∧ ps.length = Ts.length ∧
        tcE (pCs (standInProgram { R0 with interps := is })) (pSs (standInProgram { R0 with interps := is })) GT' []
          (ps.zip (erase_all Ts)) body = some (erase U) ∧
        LamsOk (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is })
          GT' [] (ps.zip (erase_all Ts)) body ∧ AsmsOk (fun _ => False) body := by
  intro GT hGT f tps Ts U hf f' us ps pts r body hl
  have hIN := interpsNA_of_pure hIP
  obtain ⟨GT', h1, h2, h3, h4⟩ := bodies_standIn hO (A := Ask.collsNA O (standInProgram { R0 with interps := is }))
    (fun _ _ _ _ _ _ _ _ _ _ hl' => lamsOk_collsNA (hIN _ _ _ _ _ _ _ _ hl')) hid hit hL hGT hf hl
  exact ⟨GT', h1, h2, h3, h4, hIN _ _ _ _ _ _ _ _ hl⟩

/-- **The program of the input has the hypotheses of the agreement of evaluation with itself**, at `Ask.collsNA` of the
program of the stand-ins and at the program of the stand-ins of no interpretations. -/
theorem interpHyps_self (hO : O.Sound) (hfna : funsNoAsm R0 = true) (hsne : sortsNoEq R0 = true)
    (hid : InterpsDeclared { R0 with interps := is }) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hL : O.LamsPure { R0 with interps := is }) (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk (standInProgram { R0 with interps := is }) GT) :
    InterpHyps (Ask.collsNA O (standInProgram { R0 with interps := is })) O (standInProgram { R0 with interps := is })
      (standInNil R0) ({ R0 with interps := is } : InputRead).program ({ R0 with interps := is } : InputRead).program
      GT := by
  have hEq := eqAlike_inputs hO.toSoundRest (R := { R0 with interps := is }) hsne
    (pCs_standInProgram _) (pSs_standInProgram _) (pCs_program _) (pSs_program _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInNil R0) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := [] }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is }))
      (standInProgram { R0 with interps := is }) :=
    evalAdmits_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_standIn _)
  have hB := bodies_standIn_na hO.toSoundRest hid hit hL hIP
  exact interpHyps_of hO (by unfold AlikeBut; rfl) (by unfold AlikeBut; rfl) (alikeBut_standInNil R0 is)
    (alikeBut_standInNil R0 is) (fun qa => collsIn_collsNA_with hO hEq qa)
    (fun qa => collsIn_collsNA_at rfl rfl hO (Oracle.soundRest_withAnswers hO.toSoundRest qa).unguarded hEq)
    (interpsTypedAt_collsNA hO hEq (interpsNA_of_pure hIP) hid hit hL) (fun _ n => interpsTypedAt_nil rfl n)
    (eqTyIn_noEqs rfl rfl (noEqs_of_sortsNoEq hsne))
    (fun qa qa' _ hb => interpsAgreeAt_same (O₁ := O.withAnswers qa) (O₂ := O.withAnswers qa') rfl rfl hB
      fun h => (hb h).1)
    (fun _ _ n _ => (interpsAgree_nil rfl _ _ _ _).at n)
    (fun qa qa' _ hb => interpsAgreeAt_same (O₁ := O.withAnswers qa') (O₂ := O.withAnswers qa) rfl rfl hB
      fun h => (hb h).1)
    (fun _ _ n _ => (interpsAgree_nil rfl _ _ _ _).at n)
    (asmsIn_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna)) hGT (fun _ _ h => tcva_standIn h)

end

end Inox.BagInput
