/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GuardedSound
import all Inox.Semantics

@[expose] public section

/-!
# The parts of `hq_guarded` at `Ask.collsNA` that don't depend on the guards

At `Ask.collsNA` of the program of the stand-ins `P0` and at the program of the stand-ins of no interpretations `Pu`:
evaluation in `Pu` makes closures as `Ask.collsNA` of `P0` asks (`evalAdmits_collsNA_at`), and so do the operations on
collections, with the values typed in `Pu` (`collsIn_collsNA_at`); the interpretations of the input are typed in `P0`
where their bodies come to no assumption (`interpsTypedAt_collsNA`); and in `Pu`, which has no interpretations, the
calls of interpretations agree vacuously (`interpsAgree_nil`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bridge Inox.Joined

/-- In a program without interpretations, the tables have no instance of an interpretation, so the calls of
interpretations agree vacuously. -/
theorem interpsAgree_nil {A : Ask} {P : Program} (h : pIs P = []) (O₁ : Oracle) (P₁ : Program) (O₂ : Oracle)
    (P₂ : Program) : InterpsAgree A P O₁ P₁ O₂ P₂ := by
  intro GT hGT f tps Ts U hf
  obtain ⟨_, _, _, _, _, _, hl, -⟩ := findInterp_sig hGT hf
  rw [h] at hl; simp [lookup_interpretation] at hl

/-- `interpsTypedAt_standIn` at `Ask.collsNA`, where the bodies of the interpretations come to no assumption and the
program and that of the stand-ins compare values alike. -/
theorem interpsTypedAt_collsNA {O : Oracle} (hO : O.Sound) {R : InputRead}
    [EvalAdmits (Ask.collsNA O (standInProgram R)) (standInProgram R)]
    (hEq : EqAlike O (standInProgram R) R.program) (hIN : InterpsNA R.program) (hid : InterpsDeclared R)
    (hit : InputRead.InterpsTyped O R) (hL : O.LamsPure R) :
    ∀ qa n, InterpsTypedAt (Ask.collsNA O (standInProgram R)) (standInProgram R) (O.withAnswers qa) R.program n :=
  interpsTypedAt_standIn hO (collsIn_collsNA_with hO hEq)
    (fun _ _ _ _ _ _ _ _ _ _ hl => lamsOk_collsNA (hIN _ _ _ _ _ _ _ _ hl)) hid hit hL

/-- **`hq_guarded` with the parts that don't depend on the guards**: the evaluation in the program of the stand-ins of
no interpretations, its collections, the typings of the interpretations, whose bodies come to no assumption, and the
agreement of the interpretations of the unguarded evaluation, which has none. -/
theorem hq_guarded_na {O : Oracle} (hO : O.Sound) (hTA : O.Answered) {R0 : InputRead} {is is' : List Interpretation}
    (hqk : queryGuardOk R0 = true) (hsne : sortsNoEq R0 = true)
    (hid : InterpsDeclared { R0 with interps := is }) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hL : O.LamsPure { R0 with interps := is }) (hIN : InterpsNA ({ R0 with interps := is } : InputRead).program)
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    [KeepsAdmitted O ({ R0 with interps := is } : InputRead).program]
    (hTWF : O.TypingWF ({ R0 with interps := is } : InputRead).program)
    (hI : ∀ qa qa', InterpsAgree (Ask.collsNA O (standInProgram { R0 with interps := is }))
        (standInProgram { R0 with interps := is }) (O.withAnswers qa)
        ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := is' } : InputRead).program ∧
      InterpsAgree (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is })
        (O.withAnswers qa') ({ R0 with interps := is' } : InputRead).program (O.withAnswers qa)
        ({ R0 with interps := is } : InputRead).program)
    (hpa : ParamsAgree (Ask.collsNA O (standInProgram { R0 with interps := is })) O
      (standInProgram { R0 with interps := is }) ({ R0 with interps := is } : InputRead).program
      ({ R0 with interps := is' } : InputRead).program (paramsPok R0.ctors R0.sorts (queryGT R0))) :
    ∀ vs, InputSolution O { R0 with interps := is } vs → ∀ bs, bind_all (R0.vars.map Prod.fst) vs = .Ok bs →
      ∀ q ∈ R0.query, (∃ n, ftruth noGraph O ({ R0 with interps := is } : InputRead).program n (.Env [] bs) q = .Ok true) →
        ∃ n, ftruth noGraph O ({ R0 with interps := is' } : InputRead).program n (.Env [] bs) q = .Ok true := by
  obtain ⟨hfna, -⟩ := queryGuardOk_plain hqk
  have hEq := eqAlike_inputs hO.toSoundRest (R := { R0 with interps := is }) hsne
    (pCs_standInProgram _) (pSs_standInProgram _) (pCs_program _) (pSs_program _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInNil R0) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := [] }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is }))
      (standInProgram { R0 with interps := is }) :=
    evalAdmits_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_standIn _)
  exact hq_guarded hO hTA hqk hsne hid hit hU hTWF
    (fun qa => collsIn_collsNA_at rfl rfl hO (Oracle.soundRest_withAnswers hO.toSoundRest qa).unguarded hEq)
    (interpsTypedAt_collsNA hO hEq hIN hid hit hL) hI
    (fun qa qa' => ⟨interpsAgree_nil rfl _ _ _ _, interpsAgree_nil rfl _ _ _ _⟩) hpa

end Inox.BagInput
