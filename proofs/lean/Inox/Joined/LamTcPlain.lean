/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ChainCodes
import Inox.Joined.LamTy
import Inox.Joined.LamTCongr

/-!
# Lambdas whose bodies type check are plain function values

A lambda of integer and Boolean parameters whose body type checks (`tcE`) at the integer or Boolean
type of its result, in the context of its parameters and of integer and Boolean variables that it
captures, with the instances of the functions that it calls (`GTOk`), is a plain function value
(`FunPlain`): its applications to integers and Booleans have values of the type of its result, with
any answers to the questions of the evaluation that are consistent (`ResAll`). The body may create
lambdas, apply function values and call functions of any rank: `tcE` types them all, and the typed
relation (`tr_congr`) gives the type of the value of the body.

The answers enter through the oracle of these answers, which is sound where the oracle is
(`sound_withAnswersC`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The oracle with answers that are consistent with determination by answers that answer
equivalent questions alike is sound, where the oracle is. -/
theorem sound_withAnswersC {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {qa : Question → Bool}
    (hqa : O.ConsistentC qa) : (O.withAnswers qa).Sound := by
  refine Oracle.Sound.of_answer (Oracle.soundRest_withAnswers hO.toSoundRest qa) fun q hq => ?_
  rw [Oracle.answer_withAnswers, Oracle.rhsWith_withAnswers]
  obtain ⟨β, h⟩ := hq
  rw [Oracle.det_withAnswers] at h
  have hc : O.DetC QEquiv.SQ q β := hTW.detC_of_det h
  rw [hqa.2 q β hc, hc.rhs hqa]

theorem ibvs_of_args {O : Oracle} {R : InputRead} : ∀ {Ts : List Ty} {xs : List Value},
    (∀ T ∈ Ts, intOrBool T = true) → List.Forall₂ (ArgOf O R) xs Ts → List.Forall₂ IBV Ts xs
  | [], [], _, _ => .nil
  | T :: Ts, x :: xs, hT, .cons h hs =>
    .cons (by
        have hT1 := hT T List.mem_cons_self
        cases T <;> simp [intOrBool] at hT1 <;> cases h.1 <;> trivial)
      (ibvs_of_args (fun U hU => hT U (List.mem_cons_of_mem _ hU)) hs)

/-- The values of integer and Boolean variables are related to themselves at their types. -/
theorem tenv_ib {O : Oracle} {P : Program} {Γ : List (Id × Ty)} {vs : List Binding}
    (hCap : ∀ x T, ibVarTy Γ x = some T → ∀ w, lookup_var vs x = .Ok w → IBV (erase T) w) :
    TEnv O P Γ vs vs := by
  refine ⟨fun _ _ _ _ hw h => ?_, fun x T a a' hx ha ha' => ?_, fun _ _ _ h => h⟩
  · rw [hw] at h; cases h
  · rw [ha] at ha'
    cases ha'
    exact .base (ibv_baseV (hCap x T hx a ha))

/-- A lambda of integer and Boolean parameters whose body type checks at the integer or Boolean
type of its result, where the variables that it captures are integers and Booleans of their types,
is a plain function value, where it is admissible. -/
theorem funPlain_tc {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk R.program GT) {Γ : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr} {vs : List Binding}
    (hpe : erase_all (O.resolve_all [] (param_types ps)) = erase_all Ts)
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true) (hTs : ∀ T ∈ Ts, intOrBool T = true) (hU : intOrBool (baseTy U) = true)
    (hb : tcE (pCs R.program) (pSs R.program) GT [] ((param_ids ps).zip (param_types ps) ++ Γ) b =
      some (baseTy U))
    (hCap : ∀ x T, ibVarTy Γ x = some T → ∀ w, lookup_var vs x = .Ok w → IBV (erase T) w)
    (hA : admissible O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true) :
    FunPlain O R (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) := by
  have hpt : param_types ps = Ts := by
    rw [Inox.Bridge.resolve_all_empty hO, erase_all_ibs hpi, erase_all_ibs hTs] at hpe
    exact hpe
  refine ⟨hA, ⟨ps, b, _, rfl, by simpa only [env_types] using hpe⟩, fun xs hxs qa hqa m r hr => ?_⟩
  have hO' := sound_withAnswersC hO hTW hqa
  rw [QEquiv.apply_with_eq] at hr
  have hb' : tcE (pCs R.program) (pSs R.program) GT [] ((param_ids ps).zip (erase_all
      ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) ++ Γ) b =
      some (baseTy U) := by
    rw [esubsts_ib _ hpi, erase_all_ibs hpi]; exact hb
  have ht := tenv_ib (O := O.withAnswers qa) (P := R.program) hCap
  have hcl := TR.clo (O := O.withAnswers qa) (tys := []) (vs1 := vs) (vs2 := vs) GT hGT [] Γ hb'
    ht.1 ht.2.1 ht.2.2
  have hUe : erase (baseTy U) = baseTy U := by
    revert hU; cases baseTy U <;> simp [intOrBool, erase]
  rw [esubsts_ib _ hpi, erase_all_ibs hpi, hUe, hpt] at hcl
  have hib := ibvs_of_args hTs hxs
  obtain ⟨-, a, -, hTR⟩ := tr_apply_all hO' hcl (trl_of_ibv hib) hr
  have hsc : baseTy U = .IntegerType ∨ baseTy U = .BooleanType ∨ baseTy U = .UnitType := by
    cases h : baseTy U <;> simp_all [intOrBool]
  obtain ⟨-, hba⟩ := tr_scalar hTR hsc
  refine ⟨ofTy_of_ibv (ibv_of_baseV hU hba), fun _ => ?_⟩
  cases U <;> simp_all [FunInner, baseTy, intOrBool]

end Inox.Joined
