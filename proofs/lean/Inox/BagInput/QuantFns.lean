/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.ExactLams
import Inox.RefTyDet
import Inox.TypeSubst

/-!
# Quantifiers that range over functions

The values of the types of functions that quantifiers range over and their encodings correspond under `varOracle`
(`oneWay_of`): of the types without refinements by `Coverage.oneWay`, and of those with refinements, such as
`{x : Int | 0 ≤ x} → {r : Int | 0 ≤ r}`, by `refTy_det`, where these mention no type parameter (`refDet_of`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- Whether quantifiers may range over the values of the type `t` of the kind `k`, encoded as `t'`, which has
refinements and mentions no type parameter. -/
def refWayCheck (C : Coverage) (t t' : Ty) (k : Kind) : Bool :=
  !(exactFns C).isEmpty && exactFnsCheck C && tyEq (Inox.TypeSubst.dsubst Inox.TypeSubst.unitS t) t &&
    tyEq (Inox.TypeSubst.dsubst Inox.TypeSubst.unitS t') t' && refDetCheck C refFuel [] t t' k

/-- What the quantifiers that range over functions take of the coverage: their types hold functions as `FnsData`
says, with the sorts of `fnSortsOk`, or have refinements as `refWayCheck` says. -/
def fnsWayCheck (C : Coverage) (R0 Re : InputRead) : Bool :=
  C.sig.fns.isEmpty || fnsFoCheck C && fnSortsOk C R0 Re &&
    C.sig.fns.all fun (_, k, t, t') => tyEq (erase t) t || refWayCheck C t t' k

/-- The typing at a type that mentions no type parameter is that in an environment of no types. -/
theorem sq_closed {Q : Program} {T : Ty} (hc : Inox.TypeSubst.dsubst Inox.TypeSubst.unitS T = T)
    (tys : List TypeBinding) (vars : List Binding) (v : Value) :
    QEquiv.SQ (.has_type Q (.Env tys vars) v T) (.has_type Q (.Env [] vars) v T) := by
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys) Inox.Equivalent.Diag.nil T
  refine .inr (.step (.has_type (Inox.Equivalent.eqv_refl v) ⟨tys, [], vars, vars, [], rfl, rfl, ps, ?_,
    Inox.Equivalent.Rel.same hd fun x => Inox.Equivalent.lookup_refl vars x fun v _ => Inox.Equivalent.eqv_refl v⟩))
  show pair_type tys [] [] T T = some ps
  rw [(Inox.TypeSubst.free_all (tys1 := tys) (tys2 := []) _).2 T (Nat.lt_succ_self _) hc]
  exact hps

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- **The values of the types of `refDetCheck` correspond in both directions** under `varOracle`. -/
theorem refDet_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.TypingWF Q) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hx : exactFns C ≠ []) (hG : exactFnsCheck C = true) : ∀ (fuel : Nat) {Γ : List (Id × Kind)}
    {t t' : Ty} {k : Kind}, refDetCheck C fuel Γ t t' k = true →
    RefEnc (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) Γ t t' k ∧
      RefDet (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) Γ t t' k := by
  intro fuel
  induction fuel with
  | zero => intro Γ t t' k hrt; simp only [refDetCheck, Bool.false_eq_true] at hrt
  | succ fuel IH =>
  intro Γ t t' k hrt
  simp only [exactFnsCheck, Bool.and_eq_true] at hG
  obtain ⟨hre, hG⟩ := hG
  have hre := List.all_eq_true.1 hre
  have hG := fun p hp => List.all_eq_true.1 hG p hp
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  have hro := rel_oracle hs1 (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
    (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C)
  have had1 : ∀ t v, admitted (varOracle O C R0 Re Ls) R0.program t v = admitted O R0.program t v :=
    encOracle_admitted_Ps hO hTW hR hne
  have hae := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hlS : (varOracle O C R0 Re Ls).lambdas R0.program = O.lambdas R0.program := by
    simp [varOracle, encOracle, Oracle.splice, Oracle.withAnswers, hne]
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  have hcov0 := tysAt_cover hO hTW hok h hi hc (Q := (sigOf C).quant)
  have hlt := cover_elems_lt h hc
  have hTe : typesBelow C C.elems = true := by
    simp only [typesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact fun p hp => ⟨hre p hp, hlt p hp⟩
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf C.elems) (elemTy C.elems) [] [] :=
    ⟨fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.1 i T h,
      fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.1 i T h, hcov.2.2.1,
      fun i T h hq => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.2.2 i T h hq⟩
  have r0 := Inox.Bridge.resolve_empty hO1
  -- the types of functions are their own types in the coverage
  have at0 : ∀ {ok : Ty → Prop} {X : Ty → Kind → Prop} {t : Ty} {k : Kind},
      FnsTy (sigOf C) C.names (TeOf C.elems) ok X t k → erase t = t → t = atTy (elemTy C.elems) C.elems t :=
    fun hft he => by
      have := atTy_eq hO1 hre hT0 hft (by rw [r0]; exact he)
      rwa [r0] at this
  have hex := fun {ok X ts u ks k} =>
    @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ hTe hcov ok X ts u ks k
  have ex : exactFns C = C.fnKinds := (exactFns_or C).resolve_left hx
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  have hS := sigOf_grows hfa
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc
  have hna := hna.imp id totalProg_sound
  have hW : ∀ d, (sigOf C).sorts C.names.wbag ≠ some d := fun d hd =>
    hpl _ (hB.sortsS _ d.1 d.2 hd).1
  have ownd : ∀ i ∈ C.own, OwnedC (varOracle O C R0 Re Ls) Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i ∧
      OwnedBack (varOracle O C R0 Re Ls) R0.program (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i :=
    fun i hi => ⟨own_of_check hbl hB hfx how i hi,
      ownedBack_of_checkedAt hbl hfx hB.toBaseCore (List.all_eq_true.1 how i hi)⟩
  have elems := elems_of_check hO1 hT1 hok h hi hc hbl hel
  have back := elemsBack_of_check hO1 hT1 hok h hi hc hbl hel hW
  have hel0 : elemsOk C.plain = true := by
    have h0 := h
    simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
    exact h0.1.1.1.1.1.1.1.2
  have same := elems_same hB.toBaseCore (coverCheck_fo_sigOf h).1 (κOf_fo hel0)
  have hap := fun ks k f f' hr => apply_alike_base hB hSo hFn hR1 (ftOf_same hs) ht0 (ks := ks) (k := k)
    (f := f) (f' := f') hr
  -- the input admits the functions that check
  have hAd : ∀ t ps b e, admissible (varOracle O C R0 Re Ls) R0.program
      ((varOracle O C R0 Re Ls).lambdas R0.program) t (.ClosureV ps b e) = true →
      admitted (varOracle O C R0 Re Ls) R0.program t (.ClosureV ps b e) = true := fun t ps b e hv => by
    rw [had1]
    rw [hlS, ← hae] at hv
    unfold admitted
    simp only [hv, (hTWF R0.program).admits, Bool.or_true, Bool.and_self]
  have hp : ∀ t k, FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i, TeOf C.elems i A →
      OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i)
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) t k → erase t = t →
      plain (encTy C.names ((varOracle O C R0 Re Ls).resolve [] t)) :=
    fun t k hft => hk.plain C.elems [] [] hcov t k (.base hft trivial)
  have hadm : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i, TeOf C.elems i A →
      OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i)
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (.FunctionType ts u) (.fn ks k) →
      (atTy (elemTy C.elems) C.elems (.FunctionType ts u), .fn ks k) ∈ exactFns C →
      ((sigOf C).cmpArgs ks = true → ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) (.fn ks k) :=
    fun ts u ks k hft hg hcmp he => hex hft hg hcmp he
  have hdt : (sigOf C).asms = false ∨ ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i,
      TeOf C.elems i A → OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (elemsAt C) i) (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (.FunctionType ts u)
      (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u →
      ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks) := by
    by_cases ha : C.sig.asms = true
    · refine .inr fun ts u ks k hft he => ?_
      have hg := (hft.fn_inv (coverCheck_fo_sigOf h).2).1
      rw [← at0 hft he] at hg
      have := hG _ hg
      simp only [Bool.and_eq_true, ha, Bool.not_true, Bool.false_or] at this
      exact (argTyCheck_sound _ (Nat.lt_succ_self _) this.2.2).grow hS
    · exact .inl (show C.sig.asms = false by simpa using ha)
  have hfw : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i,
      TeOf C.elems i A → OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (elemsAt C) i) (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (.FunctionType ts u)
      (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u → ∀ f,
      admitted (varOracle O C R0 Re Ls) R0.program ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) f = true →
      ∃ w f', equiv_value f w = true ∧ Rel (varOracle O C R0 Re Ls) Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C)
        (sigOf C) (.fn ks k) w f' := by
    intro ts u ks k hft he f hv
    have hg := (hft.fn_inv (coverCheck_fo_sigOf h).2).1
    rw [← at0 hft he] at hg
    rw [r0, had1] at hv
    obtain ⟨w, f', q, h1, -⟩ := hf _ _ (exactFns_sub _ hg) he f (.inr hv)
    rw [hro, hrel, hveq] at h1
    exact ⟨w, f', q, h1⟩
  have fnsTy : ∀ {t k}, foFnTyCheck C.names C.sig (elemTy C.elems) C.elems C.own (exactFns C) (foOf C.sig) t k = true →
      FnsTy (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
        (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) t k ∧ argFo (foOf C.sig) k = true :=
    fun hc => (foFnTyCheck_sound ownd _ _ hc).move (sigOf_extends hfa)
  have low : ∀ {t k}, FnsTy (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program Re.program
      C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) t k →
      FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i, TeOf C.elems i A →
        OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i)
        (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) t k :=
    fun h => h.mono (fun _ h i hi => (h i hi).1) fun _ _ h => h
  have enc := fun ts u ks k hfa => admitsEnc_of (t := .FunctionType ts u) (k := .fn ks k) hO hTW hR hok h hi hc hne hf hx hfa
  -- each function that the input admits has an encoding that type checks
  have hfwA : ∀ t k, (t, k) ∈ C.fnKinds → erase t = t → ∀ f,
      admitted (varOracle O C R0 Re Ls) R0.program t f = true → ∃ w f', equiv_value f w = true ∧
        Rel (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
          (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) k w f' ∧
          admissible (varOracle O C R0 Re Ls) Re.program ((varOracle O C R0 Re Ls).lambdas Re.program)
            (encTy C.names t) f' = true := by
    intro t k hg he f hv
    rw [had1] at hv
    obtain ⟨w, f', q, h1, h2⟩ := hf _ _ hg he f (.inr hv)
    rw [hro, hrel, hveq] at h1
    exact ⟨w, f', q, h1, by
      rw [← hae, show (varOracle O C R0 Re Ls).lambdas Re.program = Ls from encOracle_lambdas]; exact h2⟩
  -- the types of functions of the coverage
  have hal := fun {t k} (hft : FnsTy _ _ _ _ _ t k) => fnTy_alike hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
    (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 hpk hFn.2.2.2 hs hcov elems hap hft hp hadm
  have hdet := fun {t k} (hft : FnsTy _ _ _ _ _ t k) => fnTy_det hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
    (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 hpk hFn.2.2.2 hs hcov elems hap hp hadm same hdt hfw hft
  have hbk := fun {t k} (hft : FnsTy _ _ _ _ _ t k) => fnTy_back hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
    (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 hpk hFn.2.2.2 hs hcov elems hap hp hadm same hdt hfw hkS.keeps
    (fun t k hft het => by rw [r0]; exact hkS.plain t k hft het) hAd hW back hft
  simp only [r0] at hal hdet hbk hp
  have hk' := hk.keeps
  clear hf hEx hk hO hTW hR hTWF hs1 hrel hveq hro had1 hae hlS hcov0 hadm hfw
  generalize varOracle O C R0 Re Ls = O1 at *
  have pos : ∀ t k, erase t = t ∧ foFnTyCheck C.names C.sig (elemTy C.elems) C.elems C.own (exactFns C) (foOf C.sig)
      t k = true → erase t = t ∧ EncAlike O1 R0.program Re.program C.names (relAt O1 C R0 Re)
        (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) t k ∧
      ∀ r r', RelE O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) k r r' →
        admissible O1 R0.program (O1.lambdas R0.program) t r = true →
        O1.has_type Re.program (.Env [] []) r' (encTy C.names t) = true →
          O1.has_type R0.program (.Env [] []) r t = true := by
    intro t k ⟨he, h1⟩
    obtain ⟨hft, hkf⟩ := fnsTy h1
    exact ⟨he, (hal (low hft) he hkf).2.1, hbk hft he hkf⟩
  have posD : ∀ t k, erase t = t ∧ foFnTyCheck C.names C.sig (elemTy C.elems) C.elems C.own (exactFns C) (foOf C.sig)
      t k = true → ((sigOf C).asms = false → TypeDet O1 R0.program t) ∧ plainS t ∧ plain (encTy C.names t) := by
    intro t k ⟨he, h1⟩
    obtain ⟨hft, hkf⟩ := fnsTy h1
    exact ⟨(hdet (low hft) he hkf).1, hkS.plain t k hft he, hp _ _ (low hft) he⟩
  -- the predicates
  have pred : ∀ Γ k x p p', quantPredCheck C Γ k x p p' = true → ∀ vars vars' v v',
      VarsRel O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) Γ vars vars' →
      Rel O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) k v v' →
      O1.WFC (.holds R0.program (.Env [] (.Binding x v :: vars)) p) ∧
        O1.WFC (.holds Re.program (.Env [] (.Binding x v' :: vars')) p') ∧
        O1.holds R0.program (.Env [] (.Binding x v :: vars)) p =
          O1.holds Re.program (.Env [] (.Binding x v' :: vars')) p' := by
    intro Γ k x p p' hc vars vars' v v' ⟨V, hE, hL⟩ hv
    have ee := envEV_cons hE x (Inox.Equivalent.eqv_refl v')
    suffices key : O1.WF (.holds R0.program (.Env [] (.Binding x v :: vars)) p) ∧
        O1.WF (.holds Re.program (.Env [] (.Binding x v' :: V)) p') ∧
        O1.holds R0.program (.Env [] (.Binding x v :: vars)) p =
          O1.holds Re.program (.Env [] (.Binding x v' :: V)) p' by
      refine ⟨hT1.wfc key.1, ?_, key.2.2.trans (holds_envEV hT1 ee _ _)⟩
      obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self [])
        Inox.Equivalent.Diag.nil p'
      exact wfc_sq hT1 (.inr (.step (.holds ⟨[], [], _, _, [], rfl, rfl, ps, hps,
        Inox.Equivalent.Rel.same hd ee⟩))) (hT1.wfc key.2.1)
    simp only [quantPredCheck, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hc | ⟨has, hc⟩
    · exact (hB.refined _ _ _ _ _ _ (predCheck_sound hc) _ _ hcov vars V hL v v' hv)
    · exact (pred_alike hB hSo hFn has ((encodesCheck_sound hc).move (sigOf_extends hfa))
        (env := .Env [] (.Binding x v :: vars)) (env' := .Env [] (.Binding x v' :: V)) hcov
        (RelEnv.cons (x := x) hL hv))
  -- the functions
  have fns : ∀ ts ts' u ks k, fnDetCheck C (refDetCheck C fuel []) ts ts' u ks k = true →
      FnDet O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C)
        ts ts' u ks k ∧ plainS (.TupleType (erase_all ts)) := by
    intro ts ts' u ks k hc
    simp only [fnDetCheck, Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨hft, hkf⟩ := fnsTy h1
    have hets := erase_all_erase_all ts
    have het : erase (.TupleType (erase_all ts)) = .TupleType (erase_all ts) := by simp only [erase, hets]
    have ee : erase (.FunctionType ts u) = .FunctionType (erase_all ts) (erase u) := by simp only [erase]
    have he : erase (.FunctionType (erase_all ts) (erase u)) = .FunctionType (erase_all ts) (erase u) := by
      rw [← ee, erase_erase]
    have hkf2 := hkf
    simp only [argFo, Bool.and_eq_true] at hkf2
    obtain ⟨hg, hcmp, hts, hu⟩ := hft.fn_inv (coverCheck_fo_sigOf h).2
    have ad := enc _ _ _ _ ⟨exactFns_sub _ (by rw [at0 hft he]; exact hg), he, C.elems, [], [], _, _, _, _, hcov, rfl,
      (r0 _).symm, hcmp⟩
    obtain ⟨-, a1, a2⟩ := hal (low hts) het (by simp only [argFo]; exact hkf2.1)
    obtain ⟨-, u1, u2⟩ := hal (low hu) (erase_erase u) hkf2.2
    obtain ⟨d1, d2⟩ := hdet (low hts) het (by simp only [argFo]; exact hkf2.1)
    obtain ⟨dR, d3⟩ := hdet (low hu) (erase_erase u) hkf2.2
    have det : TypeDet O1 R0.program (.TupleType (erase_all ts)) :=
      hdt.elim d1 fun h => by
        have := argTy_det hB hSo hFn.2.2.2 hcov (h _ _ _ _ (low hft) he) het
        rwa [r0] at this
    have hplS := hkS.plain _ _ hts het
    have hAA : (tysEq (erase_all ts) ts = true ∧ tysEq (encTys C.names ts) ts' = true) ∨
        C.sig.asms = false ∧ (RefArg (sigOf C) C.names (TeOf C.elems) [] (.TupleType ts) (.TupleType ts') (.tuple ks) ∨
          RefEnc O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program)
            (elemsAt C) (sigOf C) [] (.TupleType ts) (.TupleType ts') (.tuple ks) ∧
          RefDet O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program)
            (elemsAt C) (sigOf C) [] (.TupleType ts) (.TupleType ts') (.tuple ks)) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h2
      exact h2.imp id fun h => ⟨h.1, h.2.imp
        (fun h => (refArgCheck_sound _ (Nat.lt_succ_self _) h).move (sigOf_extends hfa)) fun h => IH h⟩
    have args : ArgsDet O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C)
        (sigOf C) ts ts' ks := by
      rcases hAA with ⟨h3, h4⟩ | ⟨h0, h3 | ⟨h3, h4⟩⟩
      · have h3 := tysEq_eq h3
        cases tysEq_eq h4
        rw [h3] at a1 det hplS
        exact argsDet_of_alike hO1 hT1 hkS.keeps h3 a1 det hplS
      · exact argsDet_of_refArg hB hSo hkS.keeps hFn.2.2.2 hcov h3 hplS
      · exact argsDet_of_refDet hO1 hT1 h0 h3 h4
    have her : erase_all ts' = encTys C.names (erase_all ts) := by
      rcases hAA with ⟨h3, h4⟩ | ⟨-, h3 | ⟨h3, -⟩⟩
      · cases tysEq_eq h4
        rw [erase_all_enc]
      all_goals
        have := h3.erased
        simpa only [erase, encTy, Ty.TupleType.injEq] using this
    have hal1 := fun vars vars' => a1 vars vars'
    simp only [encTy] at hal1
    refine ⟨⟨⟨a1, a2, u1.pos, u2, fun vars f f' hf1 hr hc => ?_, fun f hf => ?_, her, fun vars vs' => ?_,
      fun vars vars' vs' hv => ?_, ?_⟩, args, u1, det, dR, d2, d3, hbk hu (erase_erase u) hkf2.2, ?_⟩,
      hplS⟩
    · have ha1 := FnTyping.typed_admitted hO1 hT1 hf1
      rw [env_types, r0, admitted_erase (u := erase (.FunctionType ts u)) (erase_erase _).symm] at ha1
      rw [ee] at hc ha1 ⊢
      refine ad.adm f f' ha1 (fun has => ?_) hr hc
      have hts : erase_all ts = ts := hAA.elim (fun h => tysEq_eq h.1) fun h =>
        absurd ((show C.sig.asms = true from has).symm.trans h.1) (by simp)
      have := typed_erase_result hO1 hT1 hts hf1
      rw [hts]
      rwa [has_type_vars hO1 hT1 (by simp only [erase, hts, erase_erase]) _ vars []] at this
    · rw [ee] at hf ⊢
      exact hfwA _ _ (exactFns_sub _ (by rw [at0 hft he]; exact hg)) he f hf
    · rcases hAA with ⟨h3, h4⟩ | ⟨-, h3 | ⟨-, h3⟩⟩
      · cases tysEq_eq h4
        have w := (hal1 vars vars).wf (.TupleV vs')
        rw [tysEq_eq h3] at w
        exact hT1.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) w
      · obtain ⟨b1, -, -⟩ := refArg_alike hB hSo hFn.2.2.2 hT1 hcov h3
        exact hT1.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (hT1.wfc (b1.wfP vars (.TupleV vs')))
      · exact hT1.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (h3.wf vars vars (.TupleV vs') (varsRel_nil _ _))
    · rcases hAA with ⟨h3, h4⟩ | ⟨-, h3 | ⟨-, h3⟩⟩
      · cases tysEq_eq h4
        obtain ⟨v, hv, hr⟩ := (hal1 vars vars').back _ ((tupleV_iff hO1 hT1).2 (by rw [tysEq_eq h3]; exact hv))
        obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr.1.choose_spec.1 rfl
        exact ⟨vs, (tupleV_iff hO1 hT1).1 (tysEq_eq h3 ▸ hv), hr⟩
      · obtain ⟨b1, -, b3⟩ := refArg_alike hB hSo hFn.2.2.2 hT1 hcov h3
        simp only [erase, encTy] at b3
        have hv := (tupleV_iff hO1 hT1).2 hv
        obtain ⟨v, hv1, hr⟩ := b1.back vars vars' _ hv
        obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr rfl
        obtain ⟨_, -, hr'⟩ := (hal1 vars vars').back _ (b3 vars' _ hv)
        exact ⟨vs, (tupleV_iff hO1 hT1).1 hv1, hr.toE, hr'.2⟩
      · exact h3.args_back hO1 hT1 vars vars' vs' hv
    · rcases hAA with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact hna.imp id fun h => ⟨h, tysEq_eq h3⟩
      · exact .inl h3
    · rw [ee]
      exact ad.enc
  have henc : ∀ Γ T T' k, RefTy C.names (fun t k => erase t = t ∧ foFnTyCheck C.names C.sig (elemTy C.elems) C.elems
      C.own (exactFns C) (foOf C.sig) t k = true) (fun Γ k x p p' => quantPredCheck C Γ k x p p' = true)
      (fun ts ts' u ks k => fnDetCheck C (refDetCheck C fuel []) ts ts' u ks k = true) (fun _ _ _ _ _ => False) Γ T T' k →
      RefEnc O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C)
        Γ T T' k := fun Γ T T' k h => refTy_enc hB hR1 hk' hSo hFn ht0 (ftOf_same hs) hs hap
    (fun t k ht => ⟨ht.1, (pos t k ht).2.1.pos⟩)
    (fun Γ k x p p' h vars vars' v v' hΓ hr hp => by rw [← (pred Γ k x p p' h vars vars' v v' hΓ hr).2.2]; exact hp)
    (fun ts ts' u ks k h => (fns ts ts' u ks k h).1.fn) (fun _ _ _ _ _ h => h.elim) h
  rw [refDetCheck] at hrt
  have hrt := refTyOf_sound _ (Nat.lt_succ_self _) hrt
  simp only [Bool.false_eq_true] at hrt
  exact ⟨henc _ _ _ _ hrt, refTy_det hB hR1 hSo hFn ht0 (ftOf_same hs) hs hk' hkS.keeps hAd henc pos posD pred fns hrt⟩

/-- **The functions of a type with refinements that a quantifier ranges over correspond** under `varOracle`. -/
theorem TypedFwd.of_refDet {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} (hO : O.Sound) (hT : O.Answered) (hR : O.Respects)
    {t t' : Ty} {k : Kind} (hct : Inox.TypeSubst.dsubst Inox.TypeSubst.unitS t = t)
    (hct' : Inox.TypeSubst.dsubst Inox.TypeSubst.unitS t' = t')
    (hE : RefEnc O Ps P N R E T0 S [] t t' k) (hD : RefDet O Ps P N R E T0 S [] t t' k)
    (tys tys' : List TypeBinding) : TypedFwd O Ps P N R E T0 S tys tys' t t' k := by
  have eS := fun vars v => hT.respecting _ _ (sq_closed (Q := Ps) hct tys vars v)
  have eP := fun vars v => hT.respecting _ _ (sq_closed (Q := P) hct' tys' vars v)
  refine ⟨fun vars v => ?_, fun vars vars' v hv => ?_, fun vars vars' v' hv => ?_⟩
  · exact wfc_sq hT (QEquiv.sq_equivalence.symm (sq_closed hct' tys' vars v)) (hD.wf vars vars v (varsRel_nil _ _))
  · obtain ⟨w, v', q, hr, ht⟩ := hE.fwd vars v ((eS vars v).symm.trans hv)
    exact ⟨w, v', q, .inr (Inox.Rules.fRespects_noGraph_answered hO hR hT),
      (eP vars' v').trans (ht vars' (varsRel_nil _ _)), hr⟩
  · obtain ⟨v, ⟨w', hr, q⟩, ht⟩ := hD.exist vars vars' v' (varsRel_nil _ _) ((eP vars' v').symm.trans hv)
    exact ⟨v, (eS vars v).trans ht, w', hr, q, .inr (Inox.Rules.fRespects_noGraph_answered hO hR hT)⟩

/-- The functions that quantifiers range over correspond under `varOracle`. -/
theorem oneWay_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.TypingWF Q) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hfw : fnsWayCheck C R0 Re = true) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS) :
    OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) := by
  by_cases hfns : C.sig.fns = []
  · exact fun _ _ _ _ ⟨_, h, _⟩ => by simp [hfns] at h
  simp only [fnsWayCheck, Bool.or_eq_true, List.isEmpty_iff, hfns, false_or, Bool.and_eq_true] at hfw
  obtain ⟨⟨hak, hfs⟩, hrw⟩ := hfw
  have ex := exactFns_of_fns hfns
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  obtain ⟨-, -, hfa, hTe, hki⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hsc' := hsc
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc'
  obtain ⟨⟨-, hpk⟩, hna⟩ := hsc'
  have ownd := own_of_check hbl hB hfx how
  refine C.oneWay hok (sigOf_extends hfa) (fun L k t t' hm p hp => elemsAt_lt (hTe L k t t' hm p hp))
    hB hFn (Inox.Rules.fRespects_noGraph_answered hO1 hR1 hT1)
    (Inox.Rules.fRespects_noGraph_answered hO1 hR1 hT1) ?_ hk.keeps
    (fun Te tys tys' hT t k hft => hk.plain Te tys tys' hT t k (.base (by rw [ex]; exact hft) trivial))
    (elems_of_check hO1 hT1 hok h hi hc hbl hel) ownd (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 hpk
    (fun _ _ _ _ hm he => by
      have := List.all_eq_true.1 hak _ hm
      simpa only [he, Bool.not_true, Bool.false_or] using this) (hna.imp id totalProg_sound) (fun t k hm => ?_)
    (fun _ => ⟨tysAt_cover hO1 hT1 hok h hi hc, fun p hp => elemsAt_lt (cover_elems_lt h hc p hp)⟩)
    ((dataSortsCheck_sound hO1 (foFnTyCheck_sound ownd) hfs).move fun _ _ h => h.move (sigOf_extends hfa))
    (fun L0 k t t' hm he => by
      have := List.all_eq_true.1 hrw _ hm
      simp only [he, Bool.false_or] at this
      simp only [refWayCheck, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
      obtain ⟨⟨⟨⟨hx, hG⟩, hct⟩, hct'⟩, hrt⟩ := this
      obtain ⟨hE, hD⟩ := refDet_of hO hTW hR hTWF hok h hi hc hU hne htot hsc hbl how hel hpl hf hEx hk hkS hx hG _ hrt
      exact TypedFwd.of_refDet hO1 hT1 hR1 (tyEq_eq hct) (tyEq_eq hct') hE hD)
  · simp only [FnTyping.SameFns, InputRead.program, htot]
  · exact hEx (fun e => by have := hm.1; rw [← ex, e] at this; cases this) t k hm

end

end Inox.BagInput
