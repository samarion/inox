/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CodedLow
public import Inox.Joined.PerCheck
public import Inox.Joined.TypedEval
public import Inox.Joined.WitFns
public import Inox.LocalTyping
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
# The default function values where the classes go by results

The default function values (`dfltV`) have results of one class at any arguments: the values of their
bodies in related environments are related (`dfltE_per`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- First-order types are of `perTy`. -/
theorem perTy_of_fo : ∀ (T : Ty), foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → perTy P T = true
  | .TupleType Ts, h => by
    simp only [foTy, foTys_all] at h
    simp only [perTy]
    exact perTys_iff.2 fun T hT => perTy_of_fo T (h T hT)
  | .FunctionType _ _, h => by simp [foTy] at h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h => by simpa only [perTy] using h

theorem dfltCtx_ok : ∀ L : List Id, DfltCtxOk (dfltCtx L) L
  | [], _, h, _, _ => by cases h
  | b :: L, a, h, T, hT => by
    simp only [dfltCtx, List.map_cons, ibVarTy] at hT
    split at hT
    · next hab =>
      cases hT
      have : a = b := by simpa [dfltN] using hab
      rw [this, erase]
    · next hab => exact dfltCtx_ok L a ((List.mem_cons.mp h).resolve_left fun h => hab (by rw [h])) T hT

theorem lamTys_dflt {Ts : List Ty} (hE : erase_all Ts = Ts) :
    lamTys ([] : List (Id × Ty)) (Ts.map (.Param "$x")) = Ts := by
  simp only [param_types_dflt, esubsts_nil, hE]

/-- Closures of one body in related environments are related, where the body has related values in
related environments, and the oracle admits closures. -/
theorem per_clo (hO : O.Sound) (hA : ∀ T v, O.admits P T v = true) {Γ : List (Id × Ty)}
    {Ts : List Ty} {U B : Ty} {b : Expr} {vs vs' : List Binding} (hEs : erase_all Ts = Ts)
    (hT : perTys P Ts = true) (hU : perTy P U = true)
    (hb : tcE (pCs P) (pSs P) [] [] ((param_ids (Ts.map (.Param "$x"))).zip Ts ++ Γ) b = some B)
    (hB : erase B = U) (hE : TEnvp (fnSpec O P) Γ vs vs')
    (b1 : CtxBound Γ vs (.Lambda (Ts.map (.Param "$x")) b))
    (b2 : CtxBound Γ vs' (.Lambda (Ts.map (.Param "$x")) b))
    (h : ∀ ws ws', TEnvp (fnSpec O P) ((param_ids (Ts.map (.Param "$x"))).zip Ts ++ Γ) ws ws' →
      CtxBound ((param_ids (Ts.map (.Param "$x"))).zip Ts ++ Γ) ws b →
      CtxBound ((param_ids (Ts.map (.Param "$x"))).zip Ts ++ Γ) ws' b → ∃ m v v',
        eval O P true m (.Env [] ws) b = .Ok v ∧ eval O P true m (.Env [] ws') b = .Ok v' ∧
          PerS O P U v v') :
    PerS O P (.FunctionType Ts U) (.ClosureV (Ts.map (.Param "$x")) b (.Env [] vs))
      (.ClosureV (Ts.map (.Param "$x")) b (.Env [] vs')) := by
  subst hB
  have hl := lamTys_dflt hEs
  unfold lamTys at hl
  have hadm : ∀ {ws ws'}, TEnvp (fnSpec O P) Γ ws ws' → CtxBound Γ ws (.Lambda (Ts.map (.Param "$x")) b) →
      (fnSpec O P).adm (.FunctionType Ts (erase B)) (.ClosureV (Ts.map (.Param "$x")) b (.Env [] ws)) := by
    intro ws ws' hE hB
    have he : erase (.FunctionType Ts (erase B)) = .FunctionType Ts (erase B) := by
      simp only [erase, hEs, erase_erase]
    have ht : TCV O P (.FunctionType Ts (erase B)) (.ClosureV (Ts.map (.Param "$x")) b (.Env [] ws)) := by
      have := TCV.clo (O := O) (P := P) [] gtOk_nil [] Γ (ps := Ts.map (.Param "$x"))
        (by rw [hl]; exact hb)
        hB (ctxV_of_tenvp hE) tyAgree_nil
      rwa [hl] at this
    have := (admissible_iff_tcv hO.toSoundRest (T := .FunctionType Ts (erase B))).2 (by rw [he]; exact ht)
    exact ⟨he, by simp only [perTy, hT, hU, Bool.and_self], by simp [admitted, this, hA], ht⟩
  simp only [PerT]
  refine ⟨hadm hE b1, hadm (tenvp_symm hE) b2, fun xs ys hxy => ?_⟩
  have hlen : (param_ids (Ts.map (.Param "$x"))).length = Ts.length := by
    simp [Inox.Typing.param_ids_length']
  obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hlen.trans (tcvl_length (perL_tcvl hxy)))
  obtain ⟨bs', hbs', hE'⟩ := tenv_bind (Ts := Ts) hE
    (by rw [hEs]; exact (trlq_iff_per hT _ _).2 hxy) hbs
  obtain ⟨m, v, v', h1, h2, hr⟩ := h _ _ hE'
    (.bind hlen hbs fun x hx hxb => b1 x (by simp [occurs_free, hx, hxb]))
    (.bind hlen hbs' fun x hx hxb => b2 x (by simp [occurs_free, hx, hxb]))
  have key : ∀ {bs us zs v}, bind_all (param_ids (Ts.map (.Param "$x"))) zs = .Ok bs →
      eval O P true m (.Env [] (append_env bs us)) b = .Ok v →
      apply O P true (max m 0 + 1) (.ClosureV (Ts.map (.Param "$x")) b (.Env [] us)) zs = .Ok v := by
    intro bs us zs v hb hv
    rw [apply, dite_eq_right (by omega), hb]
    exact eval_up (evalOk_of_sound hO) (by omega) hv
  have a1 := key hbs h1
  have a2 := key hbs' h2
  refine ⟨fun _ => ⟨_, v, a1⟩, fun m r' hr' => ?_, fun m s' hs' => ?_⟩
  · obtain rfl := Inox.Bridge.apply_ok_unique hO a1 hr'
    exact ⟨_, v', a2, hr⟩
  · obtain rfl := Inox.Bridge.apply_ok_unique hO a2 hs'
    exact ⟨_, v, a1, hr⟩

/-- The default expression of a type has related values in related environments. -/
theorem dfltE_per (hO : O.Sound) (hA : ∀ T v, O.admits P T v = true) {S : List (Id × Id)}
    {L : List Id} : ∀ (n : Nat) {seen : List Ty} {T A : Ty} {e : Expr} {Γ : List (Id × Ty)},
      DfltCtxOk Γ L → dfltE (pCs P) (pSs P) S L n seen T = some e → erase T = T → perTy P T = true →
      tcE (pCs P) (pSs P) [] [] Γ e = some A → ∀ vs vs', TEnvp (fnSpec O P) Γ vs vs' →
        CtxBound Γ vs e → CtxBound Γ vs' e → ∃ m v v', eval O P true m (.Env [] vs) e = .Ok v ∧
          eval O P true m (.Env [] vs') e = .Ok v' ∧ PerS O P T v v' := by
  have hσ : ∀ T : Ty, erase (esubst (fun y => ([] : List (Id × Ty)).lookup y) T) = erase T :=
    fun T => (congrArg erase (esubst_nil T)).trans (erase_erase T)
  have hO' := evalOk_of_sound (P := P) hO
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro seen T A e Γ hΓ h hE hp ht vs vs' hvs b1 b2
    -- the values of each of the components are related
    have ihL : ∀ {seen : List Ty} {Ts As : List Ty} {es : List Expr},
        allSome (dfltE (pCs P) (pSs P) S L n seen) Ts = some es → erase_all Ts = Ts →
        perTys P Ts = true → tcL (pCs P) (pSs P) [] [] Γ es = some As →
        (∀ x, occurs_free_exprs x es = true → occurs_free x e = true) →
          ∃ m xs xs', eval_list O P true m (.Env [] vs) es = .Ok xs ∧
            eval_list O P true m (.Env [] vs') es = .Ok xs' ∧ PerL (fnSpec O P) Ts xs xs' := by
      intro seen Ts
      induction Ts with
      | nil =>
        intro As es h _ _ _ _
        cases h
        exact ⟨0, [], [], by rw [eval_list], by rw [eval_list], by simp only [PerL]⟩
      | cons T Ts ihT =>
        intro As es h hE hp ht hx
        simp only [allSome] at h
        split at h
        · next e' es' he hes =>
          cases h
          simp only [tcL] at ht
          split at ht
          · next B Bs hB hBs =>
            cases ht
            simp only [erase_all, List.cons.injEq] at hE
            simp only [perTys, Bool.and_eq_true] at hp
            obtain ⟨m, v, v', h1, h2, hv⟩ := ih hΓ he hE.1 hp.1 hB vs vs' hvs
              (fun x h => b1 x (hx x (by simp [occurs_free_exprs, h])))
              (fun x h => b2 x (hx x (by simp [occurs_free_exprs, h])))
            obtain ⟨k, xs, xs', h3, h4, hxs⟩ := ihT hes hE.2 hp.2 hBs
              (fun x h => hx x (by simp [occurs_free_exprs, h]))
            refine ⟨max m k, v :: xs, v' :: xs', ?_, ?_, by simp only [PerL]; exact ⟨hv, hxs⟩⟩
            · rw [eval_list, eval_up hO' (le_max_left m k) h1]
              simp only [up_list hO' (le_max_right m k) _ h3]
            · rw [eval_list, eval_up hO' (le_max_left m k) h2]
              simp only [up_list hO' (le_max_right m k) _ h4]
          · cases ht
        · cases h
    have hty := dfltE_ty hσ (n + 1) hΓ h ht
    rw [hE] at hty
    subst hty
    have tv : ∀ {ws ws' m v}, TEnvp (fnSpec O P) Γ ws ws' → CtxBound Γ ws e →
        eval O P true m (.Env [] ws) e = .Ok v → TCV O P A v := fun hE' hB hv => by
      have := eval_with_tcv hO O.answer (gtOk_nil (P := P)) ht (ctxV_of_tenvp hE') hB tyAgree_nil
        (by rw [eval_with_answer]; exact hv)
      rwa [hE] at this
    -- values of one normal form of a first-order type are related
    have fo : ∀ {m v v'}, foTy (pSs P) (foSorts (pCs P) (pSs P)) A = true →
        eval O P true m (.Env [] vs) e = .Ok v → eval O P true m (.Env [] vs') e = .Ok v' →
        canonD v = canonD v' → ∃ m v v', eval O P true m (.Env [] vs) e = .Ok v ∧
          eval O P true m (.Env [] vs') e = .Ok v' ∧ PerS O P A v v' := fun hf h1 h2 hc =>
      ⟨_, _, _, h1, h2, perT_of_fo _ _ _ hf (tcv_valTy (tv hvs b1 h1))
        (tcv_valTy (tv (tenvp_symm hvs) b2 h2)) hc⟩
    cases A <;> simp only [dfltE, Option.some.injEq, reduceCtorEq] at h
    case IntegerType | BooleanType | UnitType | CharType | StringType | RoundingModeType | BVType
        | FPType =>
      subst h
      exact fo (m := 0) (by simpa only [perTy] using hp) (by rw [eval]) (by rw [eval]) rfl
    case RealType =>
      subst h
      exact fo (m := 0) (by simpa only [perTy] using hp) (by rw [eval]; rfl) (by rw [eval]; rfl) rfl
    case TypeParameter a =>
      split at h
      rotate_left
      · cases h
      cases h
      simp only [tcE, Option.map_eq_some_iff] at ht
      obtain ⟨B, hB, hB'⟩ := ht
      obtain ⟨v, hv⟩ := (b1 (dfltN a) (by simp [occurs_free])).1 (by rw [hB]; rfl)
      obtain ⟨v', hv'⟩ := (b2 (dfltN a) (by simp [occurs_free])).1 (by rw [hB]; rfl)
      have hr := hvs.2.1 _ _ _ _ hB hv hv'
      rw [hB'] at hr
      exact ⟨0, v, v', by simp [eval, env_vars, hv], by simp [eval, env_vars, hv'],
        (trq_iff_per _ hp _ _).1 hr⟩
    case SetType T =>
      subst h
      exact fo (m := 0) (by simpa only [perTy] using hp) (by simp [eval, eval_list]; rfl)
        (by simp [eval, eval_list]; rfl) (by simp [env_types])
    case BagType T =>
      subst h
      exact fo (m := 0) (by simpa only [perTy] using hp) (by simp [eval, eval_bag_entries]; rfl)
        (by simp [eval, eval_bag_entries]; rfl) (by simp [env_types])
    case MapType K V =>
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
      have hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V) = true := by
        simpa only [perTy] using hp
      have hf' := hf
      simp only [foTy, Bool.and_eq_true] at hf'
      simp only [erase, Ty.MapType.injEq] at hE
      have ht' := ht
      simp only [tcE] at ht'
      split at ht'
      rotate_left
      · cases ht'
      next B hB =>
      obtain ⟨m, v, v', h1, h2, hv⟩ := ih hΓ hd hE.2 (perTy_of_fo _ hf'.2) hB vs vs' hvs
        (fun x h => b1 x (by simp [occurs_free, h])) (fun x h => b2 x (by simp [occurs_free, h]))
      exact fo (m := m) hf (by rw [eval]; simp only [h1, eval_map_entries]; rfl)
        (by rw [eval]; simp only [h2, eval_map_entries]; rfl)
        (by simp only [canonD, canonDE, firstKeys, List.filter_nil, (perT_fo _ _ _ hf'.2 hv).2.2])
    case TupleType Ts =>
      obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
      have ht' := ht
      simp only [tcE, Option.map_eq_some_iff] at ht'
      obtain ⟨As, hAs, -⟩ := ht'
      simp only [erase, Ty.TupleType.injEq] at hE
      simp only [perTy] at hp
      obtain ⟨m, xs, xs', h1, h2, hx⟩ := ihL hes hE hp hAs fun x h => by simpa [occurs_free] using h
      exact ⟨m, _, _, by rw [eval]; simp only [h1]; rfl, by rw [eval]; simp only [h2]; rfl,
        by simp only [PerT]; exact ⟨_, _, rfl, rfl, hx⟩⟩
    case FunctionType Ts U =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      have ht' := ht
      simp only [tcE, Option.map_eq_some_iff] at ht'
      obtain ⟨B, hB, hBU⟩ := ht'
      simp only [erase, Ty.FunctionType.injEq] at hE
      have hl := lamTys_dflt hE.1
      unfold lamTys at hl
      rw [hl] at hB hBU
      have hBU : B = U := by simpa using hBU
      have hBU : erase B = U := by rw [hBU, hE.2]
      simp only [perTy, Bool.and_eq_true] at hp
      refine ⟨0, _, _, by rw [eval]; rfl, by rw [eval]; rfl,
        per_clo hO hA hE.1 hp.1 hp.2 hB hBU (tenv_trim hvs _) b1.trim b2.trim
          fun ws ws' hw c1 c2 => ih (dfltCtxOk_params hΓ _ _) hb hE.2 hp.2 hB ws ws' hw c1 c2⟩
    case ADTType s Us =>
      have hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s Us) = true := by
        simpa only [perTy] using hp
      split at h
      · cases h
      split at h
      rotate_left
      · cases h
      next c hc =>
      split at h
      rotate_left
      · cases h
      next Fs hF =>
      obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
      have hfs := foTys_all.1 (ctorTys_foTys hF hf)
      have ht' := ht
      simp only [tcE] at ht'
      split at ht'
      rotate_left
      · cases ht'
      next s' hs' =>
      split at ht'
      rotate_left
      · cases ht'
      next Gs As hG hAs =>
      split at ht'
      rotate_left
      · cases ht'
      next hc' =>
      simp only [Option.some.injEq, Ty.ADTType.injEq] at ht'
      obtain ⟨rfl, -⟩ := ht'
      simp only [Bool.and_eq_true] at hc'
      obtain ⟨m, xs, xs', h1, h2, hx⟩ := ihL hes (erase_all_erase_all _)
        (perTys_iff.2 fun T hT => perTy_of_fo T (hfs T hT)) hAs fun x h => by simp [occurs_free, h]
      have hcon : ∀ {ws m xs}, eval_list O P true m (.Env [] ws) es = .Ok xs →
          eval O P true m (.Env [] ws) (.ADT c Us es) =
            .Ok (.ADTV c (erase_all (O.resolve_all [] Us)) xs) := by
        intro ws m xs h1
        have h3 := hc'.1.1
        rw [eval]
        simp only [h1]
        obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
        simp only [pCs, pSs] at h3 hs' hF
        obtain ⟨c', fl, hk⟩ : ∃ c' fl, lookup_ctor cs c = .Ok (.Constructor c' s' fl) := by
          unfold ctorSortP at hs'
          split at hs'
          · next hk => cases hs'; exact ⟨_, _, hk⟩
          · cases hs'
        obtain ⟨nm, tp, eqf, hs⟩ : ∃ nm tp eqf, lookup_sort ss s' = .Ok (.Sort nm tp none eqf) := by
          unfold invOk at h3
          split at h3
          · next hs => exact ⟨_, _, _, hs⟩
          · simp [findInst] at h3
          · cases h3
        simp only [construct, hk, hs]
        rfl
      exact fo (m := m) hf (hcon h1) (hcon h2) (by
        simp only [canonD, perL_fo hfs hx])

/-- Where the oracle admits every closure, the default function values are of a class. -/
theorem dfltPer_of [ByResults] (hO : O.Sound) (hA : ∀ T v, O.admits P T v = true) : DfltPer O P := by
  have key : ∀ T v, erase T = T → perTy P T = true → dfltV (pCs P) (pSs P) T = some v →
      PerS O P T v v := by
    intro T v hE hp h
    cases T <;> simp only [dfltV, reduceCtorEq] at h
    case FunctionType Ts U =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [perTy, Bool.and_eq_true] at hp
    simp only [erase, Ty.FunctionType.injEq] at hE
    have ht := dfltB_tc hb
    have hl := lamTys_dflt hE.1
    unfold lamTys at hl
    rw [hl] at ht
    have hbd : ∀ e, CtxBound (dfltCtx (tyPars (erase U))) (dfltVars (tyPars (erase U))) e := fun e x _ =>
      ⟨fun h => by
        obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨a, -, ha⟩ := ibVarTy_dfltCtx hT
        exact ⟨_, ha⟩, fun ⟨_, h⟩ => lookup_dfltVars h⟩
    have hvs : TEnvp (fnSpec O P) (dfltCtx (tyPars (erase U))) (dfltVars (tyPars (erase U)))
        (dfltVars (tyPars (erase U))) := by
      refine ⟨fun x T a _ ha h => (by rw [ha] at h; cases h), fun x T a a' hx ha ha' => ?_, fun _ _ _ h => h⟩
      obtain ⟨p, rfl, hp⟩ := ibVarTy_dfltCtx hx
      rw [hp] at ha ha'
      cases ha; cases ha'
      simp only [erase]
      exact (trq_iff_per _ (by simp [perTy, foTy]) _ _).2
        (perT_self_fo (by simp [FoTy, foTy]) (.base (by simp [baseV])))
    have hbE := (Option.filter_eq_some_iff.mp hb).1
    rw [hE.2] at hbE ht hbd hvs ⊢
    exact per_clo hO hA hE.1 hp.1 hp.2 ht hE.2 hvs (hbd _) (hbd _) fun ws ws' hw c1 c2 =>
      dfltE_per hO hA 100 (dfltCtxOk_params (dfltCtx_ok _) _ _) hbE hE.2 hp.2 ht ws ws' hw c1 c2
  intro T v hp h
  exact key (erase T) v (erase_erase T) hp h

end Inox.Joined
