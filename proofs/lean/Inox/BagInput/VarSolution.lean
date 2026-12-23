/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.QuantFns

/-!
# The solutions of an input whose variables are functions

The values of the variables of the input have encodings under `varOracle` (`varsFwd_of`), also of types of functions
with refinements, whose parameters may be such functions, so that a solution of the input gives one of the encoded
input (`solution_vars`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- The values of the types `C.varFns` have encodings under `varOracle`. -/
theorem varsFwd_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.TypingWF Q)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS) {F : List (Id × List Ty × Kind)}
    (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F) (hW : OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C))
    (hvc : varFnsCheck C F = true) :
    VarsFwd (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) C.varFns := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hfr := Inox.Rules.fRespects_noGraph_answered (P := R0.program) hO1 hR1 hT1
  intro Te k t t' hm hT vars v hv
  have hv1 := List.all_eq_true.1 hvc _ hm
  simp only [Bool.and_eq_true] at hv1
  obtain ⟨hTe, hrt⟩ := hv1
  have r0 := Inox.Bridge.resolve_empty hO1
  -- the types without refinements
  have pos : ∀ t k, foPosTyCheck C F Te t k = true → erase t = t →
      EncPos (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k ∧
      SameTy (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k := fun t k h1 he => by
    have := (foPos_enc hO hTW hR (hTWF _) hok h hi hc hU hne htot hsc hbl how hel hf hEx hk hTe hT hD h1 he).2
    rwa [r0] at this
  have hadm := fun {S ok K X D} => @admitsFwd_of O C R0 Re hO hTW hR (hTWF _) hok hne _ hf _ _ _ hTe hT S ok K X D
  have hex := fun {ok X ts u ks k} => @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ hTe hT ok X ts u ks k
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  have hsc' := hsc
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc'
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc'
  have hna := hna.imp id totalProg_sound
  have ownd := own_of_check hbl hB hfx how
  have elems := elems_of_check hO1 hT1 hok h hi hc hbl hel
  have hall : exactFns C = [] → ∀ t v, (varOracle O C R0 Re Ls).admits Re.program t v = true := fun hx t v => by
    rw [varOracle_admits hx]; exact (hTWF _).admits t v
  have hRD := fun hx hG {Γ t t' k} => refDet_of hO hTW hR hTWF hok h hi hc hU hne htot hsc hbl how hel hpl hf hEx hk hkS
    hx hG refFuel (Γ := Γ) (t := t) (t' := t') (k := k)
  generalize varOracle O C R0 Re Ls = O1 at *
  obtain ⟨hpe, hsk⟩ := coverCheck_skips h
  have hap := fun ks k f f' hr => apply_alike_base hB hSo hFn hR1 (ftOf_same hs) ht0 (ks := ks) (k := k)
    (f := f) (f' := f') hr
  -- the predicates, which may mention the variables in scope
  have hpred : ∀ Γ k x p p', termsCheck C Te ((x, k) :: Γ) p p' = true → ∀ vars vars' v v',
      VarsRel O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) Γ
        vars vars' →
      Rel O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) k v v' →
      O1.holds R0.program (.Env [] (.Binding x v :: vars)) p = true →
        O1.holds Re.program (.Env [] (.Binding x v' :: vars')) p' = true := by
    intro Γ k x p p' hc vars vars' v v' ⟨V, hE, hL⟩ hv hp
    rw [← holds_envEV hT1 (envEV_cons hE x (Inox.Equivalent.eqv_refl v'))]
    refine termsCheck_fwd hB hok hfa hFn hW hpe hsk hR1 hT1 hc (env := .Env [] (.Binding x v :: vars))
      (env' := .Env [] (.Binding x v' :: V)) hT (fun y ky hy => ?_) hp
    simp only [List.lookup_cons] at hy
    by_cases e : y = x
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hy
      subst hy
      exact ⟨v, v', by simp [env_vars, lookup_var], by simp [env_vars, lookup_var], hv⟩
    · have e' : (y == x) = false := by simpa using e
      simp only [e'] at hy
      obtain ⟨a, a', h3, h4, h5⟩ := hL y ky hy
      exact ⟨a, a', by simpa [env_vars, lookup_var, e] using h3, by simpa [env_vars, lookup_var, e] using h4, h5⟩
  -- the functions of types whose results have refinements
  have hfnE : ∀ ts ts' u ks k, fnEncCheck C F Te ts ts' u ks k = true →
      FnEnc O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C)
        (sigOf C) ts ts' u ks k := by
    intro ts ts' u ks k hf
    simp only [fnEncCheck, Bool.and_eq_true, List.any_eq_true] at hf
    obtain ⟨⟨⟨⟨⟨⟨g, gk⟩, hg, hg1, hg2⟩, h1⟩, h3⟩, h4⟩, h5⟩ := hf
    cases tyEq_eq hg1
    cases kindEq_eq hg2
    have hets := erase_all_erase_all ts
    have ha0 := fnTyCheck_sound ownd _ (Nat.lt_succ_self _) h1
    have hut : erase (.TupleType (erase_all ts)) = .TupleType (erase_all ts) := by simp only [erase, hets]
    have ee : erase (.FunctionType ts u) = .FunctionType (erase_all ts) (erase u) := by simp only [erase]
    have hal := posTy_base (X := fun t k => (atTy (elemTy C.elems) Te t, k) ∈ exactFns C) (G := fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds)
      (D := fun s args k => (s, args, k) ∈ F) hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
      (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 hpk hFn.2.2.2 hs hT elems hap
      (fun t k h he => by
        have := hk.plain Te [] [] hT t k (h.mono id id fun hs => (hD _ _ _ hs).1) he
        rwa [r0] at this) (fun ts u ks k h1 h2 h3 h4 => by have := hex h1 h2 h3 h4; rwa [r0] at this)
      (ha0.move (sigOf_extends hfa)) hut h3
    have ad := hadm (fun s args k hs => (hD s args k hs).2.1 [])
      (PosTy.fn hg ha0 h3 (posTyCheck_sound ownd _ (Nat.lt_succ_self _) h4)) hg (by
        rw [r0]; simp only [erase, hets, erase_erase])
    rw [r0] at ad
    have had : ∀ vars f f', O1.has_type R0.program (.Env [] vars) f (.FunctionType ts u) = true →
        RelE O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) (.fn ks k)
          f f' →
        admissible O1 Re.program (O1.lambdas Re.program) (encTy C.names (erase (.FunctionType ts u))) f' = true →
          admitted O1 Re.program (encTy C.names (erase (.FunctionType ts u))) f' = true := by
      intro vars f f' hf1 hr hc
      have ha1 := FnTyping.typed_admitted hO1 hT1 hf1
      rw [env_types, r0, admitted_erase (u := erase (.FunctionType ts u)) (erase_erase _).symm] at ha1
      rw [ee] at hc ha1 ⊢
      refine ad.adm f f' ha1 (fun has => ?_) hr hc
      -- where bodies may assume propositions, the parameters have no refinements
      have hts : erase_all ts = ts := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h5
        rcases h5 with h5 | h5
        · exact tysEq_eq h5.1
        · exact absurd ((show C.sig.asms = true from has).symm.trans h5.1) (by simp)
      have := typed_erase_result hO1 hT1 hts hf1
      rw [hts]
      rwa [has_type_vars hO1 hT1 (by simp only [erase, hts, erase_erase]) _ vars []] at this
    obtain ⟨p1, p2⟩ := pos _ _ h4 (erase_erase u)
    have hal1 := fun vars vars' => hal.1 vars vars'
    simp only [encTy] at hal1
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h5
    rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · have hts := tysEq_eq h5
      cases tysEq_eq h6
      refine ⟨hal.1, hal.2, p1, p2,
        had, fun f hf => ?_, by rw [erase_all_enc], fun vars vs' => ?_, fun vars vars' vs' hv => ?_,
        hna.imp id fun h => ⟨h, hts⟩⟩
      · rw [ee] at hf ⊢
        exact ad.fwd f hf
      · have w := (hal1 vars vars).wf (.TupleV vs')
        rw [hts] at w
        exact hT1.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) w
      · obtain ⟨v, hv, hr⟩ := (hal1 vars vars').back _ ((tupleV_iff hO1 hT1).2 (by rw [hts]; exact hv))
        obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr.1.choose_spec.1 rfl
        exact ⟨vs, (tupleV_iff hO1 hT1).1 (hts ▸ hv), hr⟩
    rcases h6 with h6 | h6
    · have hra := (refArgCheck_sound _ (Nat.lt_succ_self _) h6).move (sigOf_extends hfa)
      obtain ⟨a1, -, a3⟩ := refArg_alike hB hSo (Coverage.funs_parts hok hF).2.2 hT1 hT hra
      have her := hra.erased
      simp only [erase, encTy, Ty.TupleType.injEq] at her a3
      refine ⟨hal.1, hal.2, p1, p2,
        had, fun f hf => ?_, her, fun vars vs' => ?_, fun vars vars' vs' hv => ?_,
        .inl (show C.sig.asms = false by simpa using h5)⟩
      · rw [ee] at hf ⊢
        exact ad.fwd f hf
      · exact hT1.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (hT1.wfc (a1.wfP vars (.TupleV vs')))
      · have hv := (tupleV_iff hO1 hT1).2 hv
        obtain ⟨v, hv1, hr⟩ := a1.back vars vars' _ hv
        obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr rfl
        obtain ⟨_, -, hr'⟩ := (hal1 vars vars').back _ (a3 vars' _ hv)
        exact ⟨vs, (tupleV_iff hO1 hT1).1 hv1, hr.toE, hr'.2⟩
    · simp only [refParamsCheck, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h6
      obtain ⟨hE, hD⟩ := hRD h6.1.1 h6.1.2 h6.2
      have her := hE.erased
      simp only [erase, encTy, Ty.TupleType.injEq] at her
      refine ⟨hal.1, hal.2, p1, p2, had, fun f hf => ?_, her, fun vars vs' => ?_, hD.args_back hO1 hT1,
        .inl (show C.sig.asms = false by simpa using h5)⟩
      · rw [ee] at hf ⊢
        exact ad.fwd f hf
      · exact hT1.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (hD.wf vars vars (.TupleV vs') (varsRel_nil _ _))
  have enc := refTy_enc hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hs hap
    (fun t k ht => ⟨ht.1, (pos t k ht.2 ht.1).1⟩) hpred hfnE
    (fun ps ps' u ks k hp => by
      simp only [piEncCheck, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨⟨⟨⟨h1, hx⟩, h2⟩, h3⟩, h4⟩ := hp
      refine piEnc_of_fnEnc hO1 hT1 (hfnE _ _ _ _ _ h1) (fun f f' hr hc => ?_) (tysEq_eq h2) (tysEq_eq h3) h4
      obtain ⟨ps, b, e, rfl⟩ := relE_closure hO1 hr
      unfold admitted
      simp only [hc, Bool.true_and, Bool.or_eq_true]
      exact .inr (hall (by simpa using hx) _ _))
    (refTyOf_sound _ (Nat.lt_succ_self _) hrt)
  obtain ⟨w, v', q, hr, ht⟩ := enc.fwd vars v hv
  exact ⟨w, v', q, .inr hfr, hr, fun vars' => ht vars' (varsRel_nil _ _)⟩

/-- A solution of the input gives one of the encoded input under `varOracle`, where the checks hold. -/
theorem solution_vars (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.TypingWF Q)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    (hvc : varFnsCheck C (dataSorts C R0.program Re.program) = true)
    (hvs : varSortsCheck C R0.program Re.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true)
    (hel : elemsCheck C R0 Re n = true) {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hW : OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)) {vs : List Value} (hs : Solves O R0 vs) :
    ∃ vs', InputSolution (varOracle O C R0 Re Ls) Re vs' :=
  solution_at (encOracle_sound hO hTW hR hne) (encOracle_answered hO hTW hR hne) hok h hi hc hU
    hW
    (varsFwd_of hO hTW hR hTWF hok h hi hc hU hne htot hsc hbl how hel hf hEx hpl hk hkS
      (dataSorts_sound hO hTW hR (hTWF _) hok h hi hc hU hne htot hsc hvs hbl how hel hf hEx hk hW) hW hvc)
    (hs.sameAt (encOracle_sameAt hO hTW hR hne))

end

end Inox.BagInput
