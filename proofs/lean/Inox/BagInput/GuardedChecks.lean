/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GuardedLinked
public import Inox.BagInput.GuardedCaptured
public import Inox.BagInput.GuardQuery
public import Inox.BagInput.GuardedInterpsHyps
public import Inox.BagInput.GuardedProgram
public import Inox.BagInput.GuardHoldsNA
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# What the checks of `varsOf` and `admCheck` give `guardTransfer_parts`

The uninterpreted functions of the input have the types that it declares (`hU`), which are declared (`hd`), the
input is total where the encoded input is (`htot`), the oracles that admit every closure admit those that check
(`hTWF`), and where some function is guarded, the lambdas that the oracle lists for the input are pure (`hL`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

section
variable {C : Coverage} {R0 Re : InputRead}

/-- `hU` of `guardTransfer_parts`. -/
theorem unintTyOf_of_decl (h : unintDeclCheck C R0 = true) :
    ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T :=
  fun _ _ hm => (unintDeclCheck_spec h hm).2.2.1

/-- `hd` of `guardTransfer_parts`. -/
theorem declared_of_decl (h : unintDeclCheck C R0 = true) :
    ∀ f T, (f, [], T) ∈ R0.unintTys → declared_type R0.sorts (erase T) = true := fun _ _ hm => by
  obtain ⟨-, -, -, ts, u, he, -, -, -, -, hd, -⟩ := unintDeclCheck_spec h hm
  rw [he]; exact hd

/-- Where some uninterpreted function of the input is guarded, the signature of the coverage has uninterpreted
functions. -/
theorem unint_ne_of_guarded (h : unintDeclCheck C R0 = true) (hu : guardsUnused C R0 Re = false) :
    C.sig.unint ≠ [] := by
  intro he
  simp only [guardsUnused, List.all_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true] at hu
  obtain ⟨⟨f, tparams, T⟩, hm, -⟩ := hu
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hs, -⟩ := unintDeclCheck_spec h hm
  rw [he] at hs
  simp [entryAt] at hs

end

/-- `hTWF` of `guardTransfer_parts`: an oracle that admits every closure admits those that check. -/
theorem admitsChecked_of_all {O : Oracle} {P : Program} (h : O.AdmitsAll P) : AdmitsChecked O P :=
  fun T ps b e ha => admitted_of_checked h.checked T ps b e ha

/-- **What `varsOf` and `admCheck` say of the input, at any interpretations**: the uninterpreted functions are of
the types of functions of the coverage, the input is total where the encoded input is, and the lambdas that an
oracle lists for the input are pure where the coverage has uninterpreted functions. -/
theorem guardFacts_of_checks {O : Oracle} (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hK : admCheck L C R0 Re = true) (is : List Interpretation)
    (hid : InterpsDeclared { R0 with interps := is })
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) :
    unintDeclCheck C R0 = true ∧ (Re.total = true → R0.total = true) ∧
      (C.sig.unint ≠ [] → O.LamsPure { R0 with interps := is }) ∧
      GenericBodies ({ R0 with interps := is } : InputRead).program ∧
      closedTC ({ R0 with interps := is } : InputRead).program = true := by
  obtain ⟨-, hv⟩ := varsOf_sound h
  rw [← checkVars_interps _ _ _ _ _ _ _ is] at hv
  rw [← admCheck_interps _ _ _ _ is] at hK
  simp only [admCheck, admChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.isEmpty_iff, beq_iff_eq] at hK
  obtain ⟨-, -, hg0, -, hb0, -⟩ := hK
  obtain ⟨hGB, hcl⟩ := genericB_ok hg0 hfit
  have hGw0 := genSig_spec hGB
  simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at hv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hud, -, -, -, -, -, -, -, htot, -, -, hlp, -⟩ := hv
  have hAg := sigAgree_of_declared hud hid hit hGw0.1
  refine ⟨hud, fun he => by rw [htot]; exact he, fun hu ps b ctx hm => ?_, hGB, hcl⟩
  have hL : LambdaEntry.LambdaEntry ps b ctx ∈ certLams C R0 := by
    obtain ⟨Δ, rfl, hl⟩ := (hLL _ ps b ctx).1 hm
    rw [← progLamsC_eq hAg hb0] at hl
    exact List.mem_append_left _ (List.mem_map.2 ⟨_, hl, rfl⟩)
  simp only [Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at hlp
  exact hlp.resolve_left hu _ (lamsCertOf_lams C R0 (withMerges C Re) hL)

/-! ## The guarded transfer from the checks -/

/-- What is left of `guardTransfer_parts` once the checks have given the rest, at the ask `Ask.collsNA` of the program
of the stand-ins: of the program of the guarded interpretations, that evaluation keeps what the semantics admits,
that it accepts the tables of the input and admits what the input admits, and that the lambdas that the oracle lists
for it are pure; the hypotheses of the moves of typings across the interpretations (`hH`); the contracts in the
guarded program; the class of the types of the functions and of the variables; and the truth of the queries across
the interpretations. -/
structure GuardRest (O : Oracle) (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) : Prop where
  adm : ∀ t v, admitted O ({ R0 with interps := is } : InputRead).program t v = true →
    admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program t v = true
  contracts : InputRead.ContractsHold O { R0 with interps := guardInterps C R0 Re is }
  cl : ∀ f tparams T tps qs pts r c, (f, tparams, T) ∈ R0.unintTys →
    Interpretation.Interpretation f tps qs pts r c ∈ is → tparams.length = tps.length →
      TyC O ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
        (Ask.collsNA O (standInProgram { R0 with interps := is })) (.Env [] []) (tyAt (tparams.zip tps) T) ∧
      ∀ vars, TyC O ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
          (Ask.collsNA O (standInProgram { R0 with interps := is })) (.Env [] vars) (resultTy (tyAt (tparams.zip tps) T)) ∧
        tcvTy R0.sorts (tcvSorts R0.ctors R0.sorts)
          (erase (Intended.resolveT [] (resultTy (tyAt (tparams.zip tps) T)))) = true
  ty : ∀ vs, ∀ T ∈ R0.vars.map (fun p => ({ R0 with interps := is } : InputRead).tyOf p.1 p.2),
    TyC O ({ R0 with interps := is } : InputRead).program
        ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
        (Ask.collsNA O (standInProgram { R0 with interps := is }))
        (.Env [] (({ R0 with interps := is } : InputRead).bindsOf vs)) T ∧
      tcvTy R0.sorts (tcvSorts R0.ctors R0.sorts) (erase (Intended.resolveT [] T)) = true
  params : InputRead.InterpsTyped O { R0 with interps := guardInterps C R0 Re is } →
    ParamsAgree (Ask.collsNA O (standInProgram { R0 with interps := is })) O (standInProgram { R0 with interps := is })
      ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      (paramsPok R0.ctors R0.sorts (queryGT R0))

/-- **The guarded interpretations keep the conditions of the theorem of inputs whose variables may hold functions**,
under total functions, from the checks of `varsOf` and `admCheck` and what is left of the guarded program
(`GuardRest`), with the same oracle: where no function is guarded, the interpretations are their own guarded ones
(`guardTransfer_of_unused`); otherwise the checks give the rest of `guardTransfer_parts` at `Ask.collsNA` of the
program of the stand-ins, which the semantics admits closures as, since the lambdas of the oracle are pure. -/
theorem guardTransfer_of_checks {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hE : O.ExtCoherent)
    (hTA : O.Answered) (hAA : ∀ Q, O.AdmitsAll Q) (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hK : admCheck L C R0 Re = true) (is : List Interpretation)
    [hk : KeepsAdmitted O ({ R0 with interps := is } : InputRead).program]
    (hid : InterpsDeclared { R0 with interps := is })
    (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hchk : guardsUnused C R0 Re = false → queryGuardOk R0 = true ∧ fieldsClassCheck R0.ctors R0.sorts = true)
    (hrest : guardsUnused C R0 Re = false → GuardRest O C R0 Re is) :
    GuardTransfer O C R0 Re is := by
  cases hu : guardsUnused C R0 Re
  case true => exact guardTransfer_of_unused hO hR hE hTA hAA hLL hu hid hIP hfit hit
  case false =>
  obtain ⟨hud, htot, hLP, hGB, hclP⟩ := guardFacts_of_checks hLL h hK is hid hfit hit
  have hL := hLP (unint_ne_of_guarded hud hu)
  have hsne : sortsNoEq R0 = true := by
    simp only [guardsUnused, List.all_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true] at hu
    obtain ⟨⟨f, tparams, T⟩, -, hg⟩ := hu
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hs⟩ := guardCheck_noFn (Bool.not_eq_false _ ▸ hg)
    exact hs
  obtain ⟨hPG, hC', hcl, hty, hpa⟩ := hrest hu
  have hkG := keepsAdmitted_guarded (C := C) (Re := Re) hO hTA hAA hLL hGB hclP hIP
  have hGT' := fun GT => gtOk_of_guarded (C := C) (Re := Re) (GT := GT) hO.toSoundRest hIP
  have hA' := Ask.admitted_of_guarded_noEq (C := C) (Re := Re) hO.toSoundRest hAA hLL hsne hIP
  have hLG := lamsPure_guarded (C := C) (Re := Re) hLL hL
  have hadm : ∀ t v, admitted O ({ R0 with interps := is } : InputRead).program t v =
      admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program t v := fun t v => by
    cases h1 : admitted O ({ R0 with interps := is } : InputRead).program t v
    · cases h2 : admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program t v
      · rfl
      · rw [admitted_of_guarded hO.toSoundRest hAA hLL hIP (fun n xs => distinct_values_of_alike hO.toSoundRest
          (eqAlike_inputs hO.toSoundRest (R := { R0 with interps := is }) hsne
            (pCs_program { R0 with interps := guardInterps C R0 Re is })
            (pSs_program { R0 with interps := guardInterps C R0 Re is }) (pCs_program _) (pSs_program _)) n xs) h2] at h1
        cases h1
    · exact (hPG t v h1).symm
  obtain ⟨hqk, hfc⟩ := hchk hu
  have hfna := (queryGuardOk_plain hqk).1
  have hH := interpsHyps_guard_input hO hTA hfna hsne hid hit hL hIP (unintTyOf_of_decl hud) htot hLG hGT' hadm hfc
  have : AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is }))
      O ({ R0 with interps := is } : InputRead).program :=
    admitsCaptured_collsNA_input hO.toSoundRest rfl rfl hL hsne
  have : AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is }))
      O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program :=
    admitsCaptured_collsNA_input (R := { R0 with interps := guardInterps C R0 Re is }) hO.toSoundRest rfl rfl hLG hsne
  have hmono := collsNA_of_admitted_input hO.toSoundRest (R' := { R0 with interps := is }) rfl rfl hL hsne
  have hAg : ∀ f T, unintTyOf R0 f = some T → guardCheck C R0 Re f = true → ∀ {vs},
      TCVLA (Ask.collsNA O (standInProgram { R0 with interps := is })) ({ R0 with interps := is } : InputRead).program
        (erase_all (paramTys T)) vs →
      TCVLA (.admitted O ({ R0 with interps := is } : InputRead).program) ({ R0 with interps := is } : InputRead).program
        (erase_all (paramTys T)) vs :=
    fun f T hT hg _ hx => tcvl_guarded_admitted_input hO.toSoundRest hT hg hx
  have hTWF : O.TypingWF ({ R0 with interps := is } : InputRead).program :=
    { hTA with admits_iff := Oracle.admits_iff_of_all (hAA _) }
  have hitG := interpsTyped_guardInterps hO hTA hmono hH hGT' hA' hit hC' (unintTyOf_of_decl hud) hcl
    (guarded_of_check hO hTA hH hAg (admitsChecked_of_all (hAA _)) hL hit (unintTyOf_of_decl hud) htot
      (declared_of_decl hud))
  have hq := hq_guarded_steps hO hTA hqk hsne hid hit hL hIP (unintTyOf_of_decl hud) htot hTWF (hpa hitG)
  refine ⟨O, hO, hR, hE, hTA, hAA, hLL, ?_⟩
  exact guardTransfer_parts hO hTA hid hIP hfit hit hmono hH hAg hGT' hA' hC'
    (unintTyOf_of_decl hud) hcl (admitsChecked_of_all (hAA _)) hL htot (declared_of_decl hud) hty hq

end Inox.BagInput
