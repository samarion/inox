/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.GuardedTransfer
import all Inox.Semantics

@[expose] public section

/-!
# The guarded interpretations agree with the interpretations that they guard

The body of a guarded interpretation (`guardWrap`) has the result of the body that it guards where the guard
evaluates to `true` there, gets stuck where the guard evaluates to anything else or the body gets stuck, and runs
out of fuel where either does (`eval_guardWrap_eq`).

The calls of the guarded interpretations agree with those of the interpretations at the fuel `n`, in both directions,
where evaluation agrees with less fuel (`guardInterps_fwd`, `guardInterps_back`): the guard passes on the results of
the body, by `ResultsRefined` at the answers of the oracle (`guard_of_resultsRefined`), which holds in the guarded
program too (`guard_true`). That move doesn't depend on the interpretations: the guard is typed in the program without
interpretations (`eval_interps_iff_nil`), whose tables have no instance of an uninterpreted function, in an
environment of values that carry no environment (`tcva_plain`), so that `InterpsAgree` holds there with no hypothesis.
The calls of the interpretations agree with themselves with any answers in the same way (`interps_self_step`).
By induction on the fuel, over all answers at once, the guarded interpretations agree with the interpretations in both
directions (`interpsAgree_guardInterps`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-! ### The results of guarded bodies -/

/-- The result of a guarded body, from the result `rb` of the body and the results `rp` of the guard on its
values. -/
def guardRes (rb : Result Value) (rp : Value → Result Value) : Result Value :=
  match rb with
  | .Ok v =>
    match rp v with
    | .Ok (.BoolV true) => .Ok v
    | .OutOfFuel => .OutOfFuel
    | _ => .Stuck
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

theorem guardRes_ok_iff {rb : Result Value} {rp : Value → Result Value} {r : Value} :
    guardRes rb rp = .Ok r ↔ rb = .Ok r ∧ rp r = .Ok (.BoolV true) := by
  cases rb with
  | Ok v =>
    simp only [guardRes]
    constructor
    · intro h
      split at h
      · cases h; exact ⟨rfl, by assumption⟩
      all_goals cases h
    · rintro ⟨h1, h2⟩
      cases h1
      rw [h2]
  | Stuck => simp [guardRes]
  | OutOfFuel => simp [guardRes]

theorem guardRes_oof_iff {rb : Result Value} {rp : Value → Result Value} :
    guardRes rb rp = .OutOfFuel ↔ rb = .OutOfFuel ∨ ∃ v, rb = .Ok v ∧ rp v = .OutOfFuel := by
  unfold guardRes
  split
  · split <;> simp_all
  · simp
  · simp

/-- The body that checks the refinement `p` of the result of `b`, in every case. -/
theorem eval_guardBody_eq {O : Oracle} {P : Program} {g : Bool} {n : Int} {env : Env} {y : Id} {b p : Expr} :
    eval O P g n env (guardBody y b p) =
      guardRes (eval O P g n env b) (fun v => eval O P g n (env_bind env y v) p) := by
  have hv : ∀ v, eval O P g n (env_bind env y v) (.Variable y) = .Ok v := fun v => by
    cases env; simp [eval, env_bind, env_vars, lookup_var]
  rw [guardBody, eval]
  unfold guardRes
  cases eval O P g n env b with
  | Ok v =>
    simp only
    rw [eval, eval_bool]
    cases hp : eval O P g n (env_bind env y v) p with
    | Ok w =>
      cases w <;> simp only [hv]
      rename_i c
      cases c <;> simp [eval]
    | Stuck => rfl
    | OutOfFuel => rfl
  | Stuck => rfl
  | OutOfFuel => rfl

/-- **The result of a guarded body, in every case**: `eval_guardWrap` where the body or the guard may have no
value. -/
theorem eval_guardWrap_eq {O : Oracle} {P : Program} {g : Bool} {n : Int} {tys : List TypeBinding}
    {ps qs xs : List Id} {y y0 : Id} {b p : Expr} {vs : List Value} {vars : List Binding}
    (hq : qs.Nodup) (hl : qs.length = vs.length) (hps : ps.length = qs.length) (hxs : xs.length = qs.length)
    (hpq : ∀ x ∈ ps, x ∉ qs) (hxq : ∀ x ∈ xs, x ∉ qs) (hy0 : y0 ∉ qs) (hy0x : y0 ∉ xs) :
    eval O P g n (.Env tys (bindsOf qs vs ++ vars)) (guardWrap ps qs xs y y0 b p) =
      guardRes (eval O P g n (.Env tys (bindsOf ps vs ++ bindsOf qs vs ++ vars)) b)
        (fun v => eval O P g n (.Env tys (.Binding y v :: bindsOf xs vs ++ .Binding y0 v :: bindsOf qs vs ++ vars))
          p) := by
  have hlk := lookups_bindsOf vars hq hl
  have hr1 : qs.reverse.map (lookup_var (bindsOf qs vs ++ vars)) = vs.reverse.map .Ok := by
    rw [List.map_reverse, hlk, List.map_reverse]
  rw [guardWrap, eval, eval_letVars (by simp [hps]) (fun x hx hm => hpq x (List.mem_reverse.1 hx)
    (List.mem_reverse.1 hm)) hr1, bindsOf_reverse (hps.trans hl)]
  rw [List.append_assoc]
  cases hb : eval O P g n (.Env tys (bindsOf ps vs ++ (bindsOf qs vs ++ vars))) b with
  | Ok v =>
    simp only [env_bind]
    have hr2 : qs.reverse.map (lookup_var (.Binding y0 v :: (bindsOf qs vs ++ vars))) = vs.reverse.map .Ok := by
      rw [← hr1]
      exact List.map_congr_left fun z hz => lookup_not_key (fun e => hy0 (e ▸ List.mem_reverse.1 hz))
    rw [eval_letVars (by simp [hxs]) (fun x hx hm => hxq x (List.mem_reverse.1 hx) (List.mem_reverse.1 hm)) hr2,
      bindsOf_reverse (hxs.trans hl), eval_guardBody_eq]
    have hv : eval O P g n (.Env tys (bindsOf xs vs ++ .Binding y0 v :: (bindsOf qs vs ++ vars)))
        (.Variable y0) = .Ok v := by
      rw [eval]; simp only [env_vars]
      rw [lookup_bindsOf_not hy0x]; simp [lookup_var]
    rw [hv]
    simp [guardRes, env_bind]
  | Stuck => simp [guardRes]
  | OutOfFuel => simp [guardRes]

/-! ### Evaluation typed in a program without interpretations

A program without interpretations accepts only tables without instances of uninterpreted functions
(`findInterp_of_nil`). Evaluation typed in it agrees across interpretations and answers with no hypothesis on the
interpretations (`eval_interps_iff_nil`): the calls of interpretations that `InterpsAgree` and `InterpsTypedAt` speak
of are at instances of its tables, of which there are none. -/

section
variable {P0 : Program} (hnil : pIs P0 = [])
include hnil

theorem findInterp_of_nil {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P0 GT) (f : Id)
    (tps : List Ty) : findInterp GT f tps = none := by
  cases h : findInterp GT f tps with
  | none => rfl
  | some x =>
    obtain ⟨Ts, U⟩ := x
    obtain ⟨q, hq, hk, -, -⟩ := findK_some h
    obtain ⟨-, f', us, ps, pts, r, body, hl, -⟩ := hGT.unint hq hk
    rw [hnil] at hl
    simp [lookup_interpretation] at hl

theorem interpsAgree_of_nil (A : Ask) (O₁ : Oracle) (P₁ : Program) (O₂ : Oracle) (P₂ : Program) :
    InterpsAgree A P0 O₁ P₁ O₂ P₂ := fun _ hGT f tps _ _ hf => by
  rw [findInterp_of_nil hnil hGT f tps] at hf; cases hf

theorem interpsTypedAt_of_nil (A : Ask) (O : Oracle) (Pe : Program) (n : Int) : InterpsTypedAt A P0 O Pe n :=
  fun _ hGT f tps _ _ hf => by rw [findInterp_of_nil hnil hGT f tps] at hf; cases hf

/-- **Evaluation agrees across interpretations and answers, where it is typed in a program without
interpretations**: `eval_interps_iff_in` with no hypothesis on the interpretations, for expressions in a context
of values (`Rooted` in the empty one), without type parameters. -/
theorem eval_interps_iff_nil {A : Ask} [EvalAdmits A P0] [DataFree A] {O O' : Oracle} {P P' : Program}
    [CollsIn A O P0 P] {Q : Expr → Prop} (hO : O.SoundRest)
    (hO' : O'.SoundRest) (hP : AlikeBut P0 P) (hP' : AlikeBut P0 P')
    (hops : OpsAgree A P0 Q O P O' P') (hops' : OpsAgree A P0 Q O' P' O P)
    (hQ : AsmsIn A P0 Q) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P0 GT)
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} {vs : List Binding}
    (hok : tcE (pCs P0) (pSs P0) GT [] Γ e = some T) (hL : LamsAt A P0 GT [] [] [] vs Γ e)
    (hE : CtxVA A P0 Γ vs) (hB : CtxBound Γ vs e)
    (he : AsmsOk Q e) (r : Result Value) (hr : r ≠ .OutOfFuel) :
    (∃ n, eval O P true n (.Env [] vs) e = r) ↔ ∃ n, eval O' P' true n (.Env [] vs) e = r :=
  eval_interps_iff_in hO hO' hP hP' (fun n => interpsTypedAt_of_nil hnil _ O P n) hops hops'
    (interpsAgree_of_nil hnil _ O P O' P') (interpsAgree_of_nil hnil _ O' P' O P) hQ hGT hok
    hL rooted_self hE hB tyAgree_nil he r hr

end

/-! ### Values that carry no environment

The values of types without functions and propositions, with data values only of sorts without equalities of their
own, carry no environment: they are values of type-checked closures in every program with the same constructors and
sorts (`tcva_plain`). -/

-- TEMP: the definitions of `GuardCheck.lean` at 118e3809 on refined-args-on-encoder, until this branch has them.
mutual
/-- Types whose values carry no environments: no functions and no propositions, and data values only of the
sorts `F`. -/
def plainTy (F : Id → Bool) : Ty → Bool
  | .FunctionType .. | .PiType .. | .SigmaType .. | .PropType => false
  | .TupleType Ts => plainTys F Ts
  | .ADTType s tps => F s && plainTys F tps
  | .SetType T | .BagType T | .RefinementType _ T _ => plainTy F T
  | .MapType K V => plainTy F K && plainTy F V
  | _ => true

/-- `plainTy` of each type. -/
def plainTys (F : Id → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => plainTy F T && plainTys F Ts
end

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is is' : List Interpretation}
  {eq : FunctionEquality} {ft : FunctionTypes} {A A' : Ask} {F : Id → Bool}
  (hA : ∀ T v, plainTy F T = true → A T v → A' T v)
  (hF : ∀ s, F s = true → Joined.sortEq ss s = false)
  (hC : ∀ s tps c Fs, F s = true → plainTys F tps = true → ctorTys cs ss s tps c = some Fs →
    plainTys F (erase_all Fs) = true)
include hA hF hC

set_option linter.unusedSectionVars false

mutual
/-- **Values of types that carry no environment are values of type-checked closures in every program with the same
functions, constructors and sorts, that asks less of them**: data values are only of the sorts `F`, without equalities of their own, whose
fields are of such types (`hC`). -/
theorem tcva_plain :
    ∀ {T : Ty} {v : Value}, TCVA A (.Program fs cs ss is eq ft) T v → plainTy F T = true →
      TCVA A' (.Program fs cs ss is' eq ft) T v
  | _, _, .base h, _ => .base h
  | _, _, .tuple h, hp => .tuple (tcvla_plain h (by simpa [plainTy] using hp))
  | _, _, .adt (hA := h1) hF' h _ hta, hp => by
    have hA1 := hA _ _ hp h1.out
    simp only [plainTy, Bool.and_eq_true] at hp
    exact .adt (hA := ⟨hA1⟩) hF' (tcvla_plain h (hC _ _ _ _ hp.1 hp.2 hF'))
      (fun e => absurd e (by simp [pSs, hF _ hp.1])) hta
  | _, _, .prop .., hp => by simp [plainTy] at hp
  | _, _, .set (hA := h1) h hok, hp => .set (hA := ⟨hA _ _ hp h1.out⟩) (tcvea_plain h (by simpa [plainTy] using hp)) hok
  | _, _, .bag (hA := h1) h ht, hp => .bag (hA := ⟨hA _ _ hp h1.out⟩) (tcvba_plain h (by simpa [plainTy] using hp)) ht
  | _, _, .map (hA := h1) h hd hok, hp => by
    have hA1 := hA _ _ hp h1.out
    simp only [plainTy, Bool.and_eq_true] at hp
    exact .map (hA := ⟨hA1⟩) (tcvma_plain h hp.1 hp.2) (tcva_plain hd hp.2) hok
  | _, _, .refine h, hp => .refine (tcva_plain h (by simpa [plainTy] using hp))
  | _, _, .clo (hA := _) .., hp => by simp [plainTy] at hp
theorem tcvla_plain :
    ∀ {Ts : List Ty} {xs : List Value}, TCVLA A (.Program fs cs ss is eq ft) Ts xs → plainTys F Ts = true →
      TCVLA A' (.Program fs cs ss is' eq ft) Ts xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hp => by
    simp only [plainTys, Bool.and_eq_true] at hp
    exact .cons (tcva_plain h hp.1) (tcvla_plain t hp.2)
theorem tcvea_plain :
    ∀ {T : Ty} {xs : List Value}, TCVEA A (.Program fs cs ss is eq ft) T xs → plainTy F T = true →
      TCVEA A' (.Program fs cs ss is' eq ft) T xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hp => .cons (tcva_plain h hp) (tcvea_plain t hp)
theorem tcvba_plain :
    ∀ {T : Ty} {xs : List BagEntry}, TCVBA A (.Program fs cs ss is eq ft) T xs → plainTy F T = true →
      TCVBA A' (.Program fs cs ss is' eq ft) T xs
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hp => .cons (tcva_plain h hp) (tcvba_plain t hp)
theorem tcvma_plain :
    ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A (.Program fs cs ss is eq ft) K V xs → plainTy F K = true →
      plainTy F V = true → TCVMA A' (.Program fs cs ss is' eq ft) K V xs
  | _, _, _, .nil, _, _ => .nil
  | _, _, _, .cons h hv t, hk, hw => .cons (tcva_plain h hk) (tcva_plain hv hw) (tcvma_plain t hk hw)
end

end

/-! ### Calls of interpretations, as evaluations of their bodies -/

/-- Pure expressions come to no assumption. -/
theorem asmsOk_of_pure {ss : List ADTSort} {Q : Expr → Prop} : ∀ e, pure_expr ss e = true → AsmsOk Q e
  | .PropAssume p b, h => by simp [pure_expr] at h
  | .Let _ v b, h => by
    simp only [pure_expr, Bool.and_eq_true] at h
    unfold AsmsOk; exact ⟨asmsOk_of_pure v h.1, asmsOk_of_pure b h.2⟩
  | .Lambda _ b, h => by
    simp only [pure_expr, Bool.and_eq_true] at h
    unfold AsmsOk; exact asmsOk_of_pure b h.2
  | e, h => by
    unfold AsmsOk
    split
    · simp [pure_expr] at h
    · simp only [pure_expr, Bool.and_eq_true] at h
      exact ⟨asmsOk_of_pure _ h.1, asmsOk_of_pure _ h.2⟩
    · simp only [pure_expr, Bool.and_eq_true] at h
      exact asmsOk_of_pure _ h.2
    · exact fun a ha => asmsOk_of_pure a (pure_kid h ha)
termination_by e => sizeOf e
decreasing_by all_goals first | exact sizeOf_valKid (by assumption) | decreasing_tactic

theorem tcvla_length' {A : Ask} {P : Program} : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs →
    Ts.length = xs.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [tcvla_length' t]

theorem callInterp_nonpos {O : Oracle} {P : Program} {g : Bool} {n : Int} (hn : n ≤ 0) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) (xs : List Value) : callInterp O P g n f tps tenv xs = .OutOfFuel := by
  rw [callInterp, dite_eq_left_iff.2 (fun h => absurd hn h)]

/-- A call of an interpretation evaluates its body where its parameters are the arguments. -/
theorem callInterp_eq {O : Oracle} {P : Program} {g : Bool} {n : Int} {f : Id} {tps : List Ty}
    {tenv : List TypeBinding} {xs : List Value} {f' : Id} {us : List Ty} {ps : List Id} {pts : List Ty} {r : Ty}
    {body : Expr} (hn : 0 < n)
    (hl : lookup_interpretation (pIs P) f (erase_all (O.resolve_all tenv tps)) =
      .Ok (.Interpretation f' us ps pts r body)) (hlen : ps.length = xs.length) :
    callInterp O P g n f tps tenv xs = eval O P g (n - 1) (.Env [] (bindsOf ps xs)) body := by
  rw [callInterp, dite_eq_right_iff.2 (fun h => absurd h (by omega))]
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  simp only [pIs] at hl
  simp only [hl, bind_all_eq_bindsOf hlen]

/-- What the body of an interpretation eventually evaluates to, its calls eventually give. -/
theorem evIs_callInterp {O : Oracle} {P : Program} {g : Bool} {f : Id} {tps : List Ty}
    {tenv : List TypeBinding} {xs : List Value} {f' : Id} {us : List Ty} {ps : List Id} {pts : List Ty} {r : Ty}
    {body : Expr} {res : Result Value}
    (hl : lookup_interpretation (pIs P) f (erase_all (O.resolve_all tenv tps)) =
      .Ok (.Interpretation f' us ps pts r body)) (hlen : ps.length = xs.length)
    (h : EvIs (fun m => eval O P g m (.Env [] (bindsOf ps xs)) body) res) :
    EvIs (fun m => callInterp O P g m f tps tenv xs) res := by
  obtain ⟨N, hN⟩ := h
  refine ⟨max (N + 1) 1, fun m hm => ?_⟩
  have h1 := le_max_left (N + 1) 1
  have h2 := le_max_right (N + 1) 1
  show callInterp O P g m f tps tenv xs = res
  rw [callInterp_eq (by omega) hl hlen]
  exact hN _ (by omega)

section
variable {A : Ask} {P0 : Program} {Q : Expr → Prop} {O₁ O₂ : Oracle} {P₁ P₂ : Program} {n : Int}

/-- **Bodies of interpretations agree**, where evaluation agrees with less fuel and the body type checks at the types
of an instance whose arguments the parameters are. -/
theorem evIs_body (hE : 0 < n → EvAgree A P0 Q O₁ P₁ O₂ P₂ (n - 1)) (hn : 0 < n) {xs : List Value} {ps : List Id}
    {body : Expr} {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P0 GT) {Ts : List Ty} {U : Ty}
    (hlen : ps.length = Ts.length) (hok : tcE (pCs P0) (pSs P0) GT [] (ps.zip (erase_all Ts)) body = some (erase U))
    (hL : LamsOk A P0 GT [] (ps.zip (erase_all Ts)) body) (hx : TCVLA A P0 (erase_all Ts) xs) (hq : AsmsOk Q body)
    (hne : eval O₁ P₁ true (n - 1) (.Env [] (bindsOf ps xs)) body ≠ .OutOfFuel) :
    EvIs (fun m => eval O₂ P₂ true m (.Env [] (bindsOf ps xs)) body)
      (eval O₁ P₁ true (n - 1) (.Env [] (bindsOf ps xs)) body) := by
  have hlx : ps.length = xs.length := by rw [hlen, ← erase_all_len Ts]; exact tcvla_length' hx
  have hbs := bind_all_eq_bindsOf hlx
  have hV := ctxV_bind (Ts := erase_all Ts) (ctxV_nil (vs := [])) (by rwa [erase_all_erase_all]) hbs
  have hBd := CtxBound.bind (Γ := []) (vs := []) (b := body) (Ts := erase_all Ts)
    (by rw [erase_all_len]; exact hlen) hbs fun x _ _ => by simp [ibVarTy, lookup_var]
  simp only [append_env_nil, List.append_nil] at hV hBd
  exact hE hn GT hGT [] _ body (erase U) [] _ [] _ hok (hL.root (.inr tysOk_nil)) rooted_self hV hBd
    tyAgree_nil hq hne

/-- **Calls of interpretations with the same parameters and body agree**, where evaluation agrees with less fuel and
the body type checks at the types of the instance. -/
theorem callInterp_agree_body (hE : 0 < n → EvAgree A P0 Q O₁ P₁ O₂ P₂ (n - 1)) {f : Id} {tps0 : List Ty}
    {tenv : List TypeBinding} {xs : List Value} {f₁ f₂ : Id} {us₁ us₂ : List Ty} {ps : List Id} {pts₁ pts₂ : List Ty}
    {r₁ r₂ : Ty} {body : Expr}
    (hl₁ : lookup_interpretation (pIs P₁) f (erase_all (O₁.resolve_all tenv tps0)) =
      .Ok (.Interpretation f₁ us₁ ps pts₁ r₁ body))
    (hl₂ : lookup_interpretation (pIs P₂) f (erase_all (O₂.resolve_all tenv tps0)) =
      .Ok (.Interpretation f₂ us₂ ps pts₂ r₂ body))
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P0 GT) {Ts : List Ty} {U : Ty}
    (hlen : ps.length = Ts.length) (hok : tcE (pCs P0) (pSs P0) GT [] (ps.zip (erase_all Ts)) body = some (erase U))
    (hL : LamsOk A P0 GT [] (ps.zip (erase_all Ts)) body) (hx : TCVLA A P0 (erase_all Ts) xs) (hq : AsmsOk Q body)
    (hne : callInterp O₁ P₁ true n f tps0 tenv xs ≠ .OutOfFuel) :
    EvIs (fun m => callInterp O₂ P₂ true m f tps0 tenv xs) (callInterp O₁ P₁ true n f tps0 tenv xs) := by
  by_cases hn : n ≤ 0
  · exact absurd (callInterp_nonpos hn _ _ _ _) hne
  have hlx : ps.length = xs.length := by rw [hlen, ← erase_all_len Ts]; exact tcvla_length' hx
  rw [callInterp_eq (by omega) hl₁ hlx] at hne ⊢
  exact evIs_callInterp hl₂ hlx (evIs_body hE (by omega) hGT hlen hok hL hx hq hne)
end

/-! ### Guarded bodies, from the results of the body and of the guard -/

section
variable {O : Oracle} {P : Program} {qs qs' xsR : List Id} {y y0 : Id} {c p : Expr} {xs : List Value}
  (hq : qs'.Nodup) (hl : qs'.length = xs.length) (hps : qs.length = qs'.length) (hxs : xsR.length = qs'.length)
  (hpq : ∀ x ∈ qs, x ∉ qs') (hxq : ∀ x ∈ xsR, x ∉ qs') (hy0 : y0 ∉ qs') (hy0x : y0 ∉ xsR)
  (hfc : ∀ x ∈ qs', occurs_free x c = false) (hfp : ∀ z, occurs_free z p = true → z = y ∨ z ∈ xsR)
include hq hl hps hxs hpq hxq hy0 hy0x hfc hfp

/-- The guarded body, where its parameters `qs'` are the arguments, evaluates the body where its own parameters `qs`
are, and the guard where `y` is the result and `xsR` are the arguments. -/
theorem eval_guardWrap_args (n : Int) :
    eval O P true n (.Env [] (bindsOf qs' xs)) (guardWrap qs qs' xsR y y0 c p) =
      guardRes (eval O P true n (.Env [] (bindsOf qs xs)) c)
        (fun v => eval O P true n (.Env [] (.Binding y v :: bindsOf xsR xs)) p) := by
  have h := eval_guardWrap_eq (O := O) (P := P) (g := true) (n := n) (tys := []) (y := y) (b := c) (p := p)
    (vars := []) hq hl hps hxs hpq hxq hy0 hy0x
  rw [List.append_nil] at h
  rw [h, List.append_nil, Inox.Local.eval_local (agree_bindsOf_append hfc (hps.trans hl))]
  congr 1
  funext v
  have hag := agree_bindsOf (p := p) (y := y) (r := v) (.Binding y0 v :: bindsOf qs' xs) [] hfp (hxs.trans hl)
  rw [List.append_nil] at hag
  rw [List.append_nil]
  simpa only [List.cons_append] using Inox.Local.eval_local hag n

/-- **The guarded body eventually has the result of the body**, where the guard eventually passes on its value. -/
theorem evIs_guardWrap_fwd {res : Result Value} (hne : res ≠ .OutOfFuel)
    (hc : EvIs (fun m => eval O P true m (.Env [] (bindsOf qs xs)) c) res)
    (hp : ∀ v, res = .Ok v →
      EvIs (fun m => eval O P true m (.Env [] (.Binding y v :: bindsOf xsR xs)) p) (.Ok (.BoolV true))) :
    EvIs (fun m => eval O P true m (.Env [] (bindsOf qs' xs)) (guardWrap qs qs' xsR y y0 c p)) res := by
  obtain ⟨N, hN⟩ := hc
  cases res with
  | Ok v =>
    obtain ⟨N', hN'⟩ := hp v rfl
    refine ⟨max N N', fun m hm => ?_⟩
    have h1 := le_max_left N N'
    have h2 := le_max_right N N'
    show eval O P true m (.Env [] (bindsOf qs' xs)) (guardWrap qs qs' xsR y y0 c p) = .Ok v
    rw [eval_guardWrap_args hq hl hps hxs hpq hxq hy0 hy0x hfc hfp, guardRes_ok_iff]
    exact ⟨hN m (by omega), hN' m (by omega)⟩
  | Stuck =>
    refine ⟨N, fun m hm => ?_⟩
    show eval O P true m (.Env [] (bindsOf qs' xs)) (guardWrap qs qs' xsR y y0 c p) = .Stuck
    rw [eval_guardWrap_args hq hl hps hxs hpq hxq hy0 hy0x hfc hfp, show eval O P true m _ c = _ from hN m hm]
    rfl
  | OutOfFuel => exact absurd rfl hne

/-- **The guarded body has a result where the body has it**, where the guard eventually passes on its values and its
results only change by running out of fuel: what the body eventually gives elsewhere (`G`), the guarded body gives. -/
theorem evIs_guardWrap_back {n : Int} {G : Int → Result Value}
    (hne : eval O P true n (.Env [] (bindsOf qs' xs)) (guardWrap qs qs' xsR y y0 c p) ≠ .OutOfFuel)
    (hc : eval O P true n (.Env [] (bindsOf qs xs)) c ≠ .OutOfFuel →
      EvIs G (eval O P true n (.Env [] (bindsOf qs xs)) c))
    (hp : ∀ v, eval O P true n (.Env [] (bindsOf qs xs)) c = .Ok v →
      EvIs (fun m => eval O P true m (.Env [] (.Binding y v :: bindsOf xsR xs)) p) (.Ok (.BoolV true)))
    (hmono : ∀ v a b, a ≤ b → Inox.Bridge.Le (eval O P true a (.Env [] (.Binding y v :: bindsOf xsR xs)) p)
      (eval O P true b (.Env [] (.Binding y v :: bindsOf xsR xs)) p)) :
    EvIs G (eval O P true n (.Env [] (bindsOf qs' xs)) (guardWrap qs qs' xsR y y0 c p)) := by
  rw [eval_guardWrap_args hq hl hps hxs hpq hxq hy0 hy0x hfc hfp] at hne ⊢
  cases hcn : eval O P true n (.Env [] (bindsOf qs xs)) c with
  | Ok v =>
    rw [hcn] at hne hc
    obtain ⟨N, hN⟩ := hp v hcn
    have hpv : eval O P true n (.Env [] (.Binding y v :: bindsOf xsR xs)) p = .Ok (.BoolV true) := by
      rcases hmono v n (max n N) (le_max_left _ _) with h | h
      · simp [guardRes, h] at hne
      · exact h.symm.trans (hN _ (le_max_right _ _))
    have : guardRes (.Ok v) (fun v => eval O P true n (.Env [] (.Binding y v :: bindsOf xsR xs)) p) = .Ok v :=
      guardRes_ok_iff.2 ⟨rfl, hpv⟩
    rw [this]
    exact hc (by simp)
  | Stuck =>
    rw [hcn] at hc
    exact hc (by simp)
  | OutOfFuel => rw [hcn] at hne; exact absurd rfl hne

end

/-! ### The truth of the guard -/

/-- An expression without lambdas makes no closure. -/
theorem lamsAt_of_noLam {A : Ask} {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ0 : List (Id × Ty)} {tys : List TypeBinding} {vs0 : List Binding} {Γ : List (Id × Ty)} {e : Expr}
    {q : Ty → Bool} (h : anyE isLam q e = false) : LamsAt A P GT σ Γ0 tys vs0 Γ e :=
  fun _ _ _ hm => absurd (anyE_isLam_of_lamIn (q := q) hm) (by rw [h]; simp)

/-- What evaluation with answers gives without running out of fuel, it eventually gives. -/
theorem evIs_of_eval {O : Oracle} (hO : O.Sound) {qa : Question → Bool} {P : Program} {n : Int} {env : Env}
    {e : Expr} {r : Result Value} (h : eval (O.withAnswers qa) P true n env e = r) (hr : r ≠ .OutOfFuel) :
    EvIs (fun m => eval (O.withAnswers qa) P true m env e) r := by
  subst h
  exact EvIs.of_mono (fun a b hab => by
    rw [← Inox.QEquiv.eval_with_eq]
    exact Inox.BridgeWith.eval_mono_all hO hab _ _) hr

section
variable {A : Ask} {O : Oracle} {R : InputRead} {P0 P' : Program} {Q : Expr → Prop} {qa' : Question → Bool}
  [EvalAdmits A P0] [DataFree A] [CollsIn A (O.withAnswers O.answer) P0 R.program]

/-- **The guard passes on the results of the body, in every program that differs only in its interpretations**,
where the results of the closure of the body are refined (`ResultsRefined`), the arguments are admitted, and the guard
type checks as a Boolean in a program without interpretations, without lambdas, in an environment of values of that
program. -/
theorem guard_true (hO : O.Sound) (hTW : O.Answered) {T B : Ty} {y : Id} {p c : Expr} {qs : List Id}
    {xs : List Value} {v : Value} (hT : isArrow T = true) (hres : resultTy T = .RefinementType y B p)
    (hRR : ResultsRefined O R T (interpClosure T qs c))
    (hxs : TCVLA (.admitted O R.program) R.program (erase_all (paramTys T)) xs) (hlq : qs.length = xs.length)
    (hc : ∃ m, eval (O.withAnswers O.answer) R.program true m (.Env [] (bindsOf qs xs)) c = .Ok v)
    (hnil : pIs P0 = []) (hP : AlikeBut P0 R.program) (hP' : AlikeBut P0 P')
    (hops : OpsAgree A P0 Q (O.withAnswers O.answer) R.program (O.withAnswers qa') P')
    (hops' : OpsAgree A P0 Q (O.withAnswers qa') P' (O.withAnswers O.answer) R.program)
    (hQ : AsmsIn A P0 Q) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P0 GT) {Γ : List (Id × Ty)}
    {U : Ty} (hok : tcE (pCs P0) (pSs P0) GT [] Γ p = some U) (hU : erase U = .BooleanType)
    (hlam : anyE isLam (fun _ => false) p = false)
    (hE : CtxVA A P0 Γ (.Binding y v :: bindsOf (refParams T) xs))
    (hB : CtxBound Γ (.Binding y v :: bindsOf (refParams T) xs) p) (he : AsmsOk Q p) :
    ∃ m, eval (O.withAnswers qa') P' true m (.Env [] (.Binding y v :: bindsOf (refParams T) xs)) p =
      .Ok (.BoolV true) := by
  have hO1 := Oracle.soundRest_withAnswers hO.toSoundRest O.answer
  have hO2 := Oracle.soundRest_withAnswers hO.toSoundRest qa'
  -- the closure of the body has the result `v`
  obtain ⟨m, hm⟩ := hc
  have hap : apply O R.program true (max m 0 + 1) (interpClosure T qs c) xs = .Ok v := by
    rw [← apply_with_answer']
    unfold interpClosure
    rw [apply_with_closed_iff, param_ids_interpParams]
    refine ⟨by omega, hlq, ?_⟩
    have hm' : eval_with O O.answer R.program true m (.Env [] (bindsOf qs xs)) c = .Ok v := by
      rw [Inox.QEquiv.eval_with_eq]; exact hm
    simpa using Inox.Bridge.Le.ok (Inox.BridgeWith.eval_mono_all hO (le_max_left m 0) _ _) hm'
  -- the guard holds of it, in the program of the interpretations
  obtain ⟨fuel, w, hw, hwv⟩ := guard_of_resultsRefined hO hTW rfl hT (fun _ _ h => h) hres hRR hxs hap
  have hw' : eval (O.withAnswers O.answer) R.program true fuel
      (.Env [] (.Binding y v :: bindsOf (refParams T) xs)) p = .Ok w := by
    rw [← Inox.QEquiv.eval_with_eq, eval_with_answer]; exact hw
  have hL : LamsAt A P0 GT [] [] [] (.Binding y v :: bindsOf (refParams T) xs) Γ p := lamsAt_of_noLam hlam
  -- a Boolean
  have hwt : TCVA A P0 (erase U) w :=
    typedBy_in (O' := O.withAnswers O.answer) (P' := R.program) hO1 hP
      (fun n => interpsTypedAt_of_nil hnil _ _ _ n) fuel GT hGT [] Γ p U [] _ [] _ hok hL rooted_self hE hB
      tyAgree_nil w hw' (evIs_of_eval hO hw' (by simp))
  rw [hU] at hwt
  obtain ⟨b, rfl⟩ := tcva_bool hwt
  have hb : b = true := by simpa [value_holds] using hwv
  subst hb
  -- in the other program
  exact (eval_interps_iff_nil hnil hO1 hO2 hP hP' hops hops' hQ hGT hok hL hE hB he _ (by simp)).1
    ⟨fuel, hw'⟩

end

/-! ### Lookups and environments of the calls -/

/-- The interpretation that a call at an instance of a table of the program of the stand-ins finds, with as many
parameters as the instance and of its erased types. -/
theorem lookup_of_findInterp {R : InputRead} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk (standInProgram R) GT) {f : Id} {tps Ts : List Ty} {U : Ty} (hf : findInterp GT f tps = some (Ts, U)) :
    ∃ ps pts r body, lookup_interpretation R.interps f tps = .Ok (.Interpretation f tps ps pts r body) ∧
      Interpretation.Interpretation f tps ps pts r body ∈ R.interps ∧ ps.length = Ts.length ∧
      erase_all Ts = erase_all pts ∧ erase U = erase r := by
  obtain ⟨f0, us0, ps0, pts0, r0, b0, hl0, hlen0, hts0, hu0⟩ := findInterp_sig hGT hf
  obtain ⟨i, hi, he⟩ := lookup_interpretation_map interpKey_standIn (is := R.interps) hl0
  obtain ⟨f', us, ps, pts, r, body⟩ := i
  obtain ⟨rfl, rfl, hm⟩ := lookup_interpretation_spec hi
  simp only [standIn, Interpretation.Interpretation.injEq] at he
  obtain ⟨-, -, rfl, rfl, rfl, -⟩ := he
  rw [freshNames_length] at hlen0
  exact ⟨_, _, _, _, hi, hm, hlen0, hts0, hu0⟩

theorem ctxV_zip {A : Ask} {P : Program} : ∀ {xs : List Id} {Ts : List Ty} {vs : List Value},
    TCVLA A P (erase_all Ts) vs → xs.length = Ts.length → CtxVA A P (xs.zip Ts) (bindsOf xs vs)
  | [], _, _, _, _ => ctxV_nil
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, T :: Ts, vs, hv, hl => by
    cases hv with
    | cons ha t =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.zip_cons_cons, bindsOf]
      exact ctxV_cons (ctxV_zip t hl) x ha

theorem bound_zip : ∀ {xs : List Id} {Ts : List Ty} {vs : List Value}, xs.length = Ts.length →
    Ts.length = vs.length → ∀ z, (ibVarTy (xs.zip Ts) z).isSome = true ↔ ∃ a, lookup_var (bindsOf xs vs) z = .Ok a
  | [], _, _, _, _, z => by simp [ibVarTy, bindsOf, lookup_var]
  | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h
  | x :: xs, T :: Ts, v :: vs, h1, h2, z => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp only [List.zip_cons_cons, bindsOf, ibVarTy, lookup_var]
    by_cases hz : z = x
    · simp [hz]
    · simp only [hz, ite_false, dite_false]
      exact bound_zip h1 h2 z

/-- The environment of the guard: the result `y` and the arguments `xs`, of the types of the instance. -/
theorem ctx_guard {A : Ask} {P : Program} {y : Id} {U : Ty} {v : Value} {xs : List Id} {Ts : List Ty}
    {vs : List Value} (hv : TCVA A P (erase U) v) (hvs : TCVLA A P (erase_all Ts) vs) (hl : xs.length = Ts.length)
    (hl' : Ts.length = vs.length) (e : Expr) :
    CtxVA A P ((y, U) :: xs.zip Ts) (.Binding y v :: bindsOf xs vs) ∧
      CtxBound ((y, U) :: xs.zip Ts) (.Binding y v :: bindsOf xs vs) e := by
  refine ⟨ctxV_cons (ctxV_zip hvs hl) y hv, fun z _ => ?_⟩
  by_cases hz : z = y
  · simp [hz, ibVarTy, lookup_var]
  · simp only [ibVarTy, hz, ite_false, lookup_var, dite_false]
    exact bound_zip hl hl' z

/-! ### The calls of the guarded interpretations agree with those of the interpretations -/

/-- What a guarded interpretation of `f`, of the parameters `qs`, the types `pts` and `r` and the body `c`, whose
refinement of the result in the encoded input is of the variable `y` on the parameters `refParams T'`, asks of the input
`R0` with the interpretations `is`: the type `T` of `f` refines its result by the guard on `y` and the same parameters,
the results of the closure of the body are refined, the types of the interpretation are those of `T`, the parameters and
the base of the result carry no environment, and the guard is a pure predicate without lambdas on them, which type
checks as a Boolean in the program without interpretations. -/
def GuardOk (O : Oracle) (F : Id → Bool) (R0 : InputRead) (is : List Interpretation) (f : Id) (qs : List Id)
    (pts : List Ty) (r : Ty) (c : Expr) (T' : Ty) (y : Id) : Prop :=
  ∃ T B, isArrow T = true ∧ resultTy T = .RefinementType y B (resGuard R0 f) ∧ refParams T' = refParams T ∧
    (refParams T).length = (paramTys T).length ∧ ResultsRefined O { R0 with interps := is } T (interpClosure T qs c) ∧
    erase_all pts = erase_all (paramTys T) ∧ erase r = erase B ∧
    plainTys F (erase_all (paramTys T)) = true ∧ plainTy F (erase B) = true ∧
    (∀ z, occurs_free z (resGuard R0 f) = true → z = y ∨ z ∈ refParams T) ∧
    anyE isLam (fun _ => false) (resGuard R0 f) = false ∧ (∀ Q, AsmsOk Q (resGuard R0 f)) ∧
    ∃ GT, GTOk (standInProgram { R0 with interps := [] }) GT ∧
      tcE R0.ctors R0.sorts GT [] ((y, erase B) :: (refParams T).zip (erase_all (paramTys T))) (resGuard R0 f) =
        some .BooleanType

/-- `GuardOk` of each interpretation that `guardInterps` guards. -/
def GuardsAgree (O : Oracle) (F : Id → Bool) (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) : Prop :=
  ∀ f qs pts r c T' y B' q, Interpretation.Interpretation f [] qs pts r c ∈ is → guardCheck C R0 Re f = true →
    unintTyOf Re f = some T' → resTyOf T' = .RefinementType y B' q → qs.length = (refParams T').length →
      GuardOk O F R0 is f qs pts r c T' y

/-- The bodies of the interpretations `is` type check in the program of their stand-ins at the instances of its
tables, as `interpsTypedAt_of_bodies` asks. -/
def BodiesTyped (A : Ask) (R : InputRead) : Prop :=
  ∀ GT, GTOk (standInProgram R) GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) →
    ∀ f' us ps pts r body, lookup_interpretation R.interps f tps = .Ok (.Interpretation f' us ps pts r body) →
      ∃ GT', GTOk (standInProgram R) GT' ∧ ps.length = Ts.length ∧
        tcE (pCs (standInProgram R)) (pSs (standInProgram R)) GT' [] (ps.zip (erase_all Ts)) body = some (erase U) ∧
        LamsOk A (standInProgram R) GT' [] (ps.zip (erase_all Ts)) body

theorem pIs_standIn_nil (R0 : InputRead) : pIs (standInProgram { R0 with interps := [] }) = [] := rfl

theorem alikeBut_standIn (R0 : InputRead) (is is' : List Interpretation) :
    AlikeBut (standInProgram { R0 with interps := is }) ({ R0 with interps := is' } : InputRead).program := rfl

theorem alikeBut_standIn_nil (R0 : InputRead) (is : List Interpretation) :
    AlikeBut (standInProgram { R0 with interps := [] }) ({ R0 with interps := is } : InputRead).program := rfl

section
variable {A : Ask} {O : Oracle} {F : Id → Bool} {C : Coverage} {R0 Re : InputRead} {is : List Interpretation}
  {Q : Expr → Prop}

/-- **A call of an interpretation eventually has its result with the guarded interpretations**, at the fuel `n`, where
evaluation agrees with less fuel from the interpretations to the guarded ones, and to the interpretations with the
answers of the oracle: the result of the body of a guarded interpretation passes the guard, by `ResultsRefined` at the
oracle's answers, and in the program without interpretations, where the guard is typed. -/
theorem guardInterps_fwd [EvalAdmits A (standInProgram { R0 with interps := [] })] [DataFree A]
    [CollsIn A (O.withAnswers O.answer) (standInProgram { R0 with interps := [] })
      ({ R0 with interps := is } : InputRead).program]
    (hO : O.Sound) (hTW : O.Answered) {qa qa' : Question → Bool} {n : Int}
    (hE : 0 < n → EvAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers qa)
      ({ R0 with interps := is } : InputRead).program (O.withAnswers qa')
      ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (n - 1))
    (hEs : 0 < n → EvAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers qa)
      ({ R0 with interps := is } : InputRead).program (O.withAnswers O.answer)
      ({ R0 with interps := is } : InputRead).program (n - 1))
    (hB : BodiesTyped A { R0 with interps := is })
    (hQb : ∀ f tps ps pts r body, Interpretation.Interpretation f tps ps pts r body ∈ is → AsmsOk Q body)
    (hIT : InterpsTypedAt A (standInProgram { R0 with interps := is }) (O.withAnswers qa)
      ({ R0 with interps := is } : InputRead).program n)
    (hG : GuardsAgree O F C R0 Re is)
    (hops0 : OpsAgree A (standInProgram { R0 with interps := [] }) Q (O.withAnswers O.answer)
      ({ R0 with interps := is } : InputRead).program (O.withAnswers qa')
      ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
    (hops0' : OpsAgree A (standInProgram { R0 with interps := [] }) Q (O.withAnswers qa')
      ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers O.answer)
      ({ R0 with interps := is } : InputRead).program)
    (hQ0 : AsmsIn A (standInProgram { R0 with interps := [] }) Q)
    (hA : ∀ T v, plainTy F T = true → A T v → Ask.admitted O ({ R0 with interps := is } : InputRead).program T v)
    (hF : ∀ s, F s = true → Joined.sortEq R0.sorts s = false)
    (hC : ∀ s tps c Fs, F s = true → plainTys F tps = true → ctorTys R0.ctors R0.sorts s tps c = some Fs →
      plainTys F (erase_all Fs) = true) :
    ∀ GT, GTOk (standInProgram { R0 with interps := is }) GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) →
      ∀ tps0 tenv xs, erase_all ((O.withAnswers qa).resolve_all tenv tps0) = tps →
        TCVLA A (standInProgram { R0 with interps := is }) (erase_all Ts) xs →
        callInterp (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program true n f tps0 tenv xs ≠
          .OutOfFuel →
        EvIs (fun m => callInterp (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
          true m f tps0 tenv xs)
          (callInterp (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program true n f tps0 tenv xs) := by
  intro GT hGT f tps Ts U hf tps0 tenv xs ht hx hne
  have hra : ∀ q, (O.withAnswers q).resolve_all = O.resolve_all := fun _ => rfl
  simp only [hra] at ht
  obtain ⟨ps, pts, r, c, hl, hm, hlen, hts, hu⟩ := lookup_of_findInterp hGT hf
  obtain ⟨GT', hGT', -, hok, hLo⟩ := hB GT hGT f tps Ts U hf _ _ _ _ _ _ hl
  have hl₁ : lookup_interpretation (pIs ({ R0 with interps := is } : InputRead).program) f
      (erase_all ((O.withAnswers qa).resolve_all tenv tps0)) = .Ok (.Interpretation f tps ps pts r c) := by
    rw [hra, ht]; exact hl
  have hl₂ : lookup_interpretation (pIs ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program) f
      (erase_all ((O.withAnswers qa').resolve_all tenv tps0)) =
        .Ok (guardInterp C R0 Re (.Interpretation f tps ps pts r c)) := by
    rw [hra, ht]; exact lookup_interpretation_map_of (interpKey_guardInterp C R0 Re) hl
  have hlx : ps.length = xs.length := by rw [hlen, ← erase_all_len Ts]; exact tcvla_length' hx
  rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) f tps ps pts r c with hg | ⟨T', y, B', q, hT', hr', rfl, hk,
    hlq, hg⟩
  · rw [hg] at hl₂
    exact callInterp_agree_body hE hl₁ hl₂ hGT' hlen hok hLo hx (hQb _ _ _ _ _ _ hm) hne
  rw [hg] at hl₂
  obtain ⟨T, B, hTa, hres, hrp, hrl, hRR, hpts, hrB, hpl, hBl, hfp, hlam, hasm, GTg, hGTg, htg⟩ :=
    hG f ps pts r c T' y B' q hm hk hT' hr' hlq
  by_cases hn : n ≤ 0
  · exact absurd (callInterp_nonpos hn _ _ _ _) hne
  rw [callInterp_eq (by omega) hl₁ hlx] at hne ⊢
  have hlx' : (freshNames (ps ++ refParams T' ++ [y] ++ fvE c) ps.length).length = xs.length := by
    rw [freshNames_length]; exact hlx
  refine evIs_callInterp hl₂ hlx' ?_
  have hcE := evIs_body hE (by omega) hGT' hlen hok hLo hx (hQb _ _ _ _ _ _ hm) hne
  have hfc : ∀ x ∈ freshNames (ps ++ refParams T' ++ [y] ++ fvE c) ps.length, occurs_free x c = false := by
    intro x hx
    cases h : occurs_free x c
    · rfl
    · exact absurd (List.mem_append_right _ (fvE_sound _ h)) (freshNames_not_mem hx)
  refine evIs_guardWrap_fwd (freshNames_nodup _ _) hlx' (freshNames_length _ _).symm
    (by rw [freshNames_length]; exact hlq.symm)
    (fun x hx hm => freshNames_not_mem hm (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
    (fun x hx hm => freshNames_not_mem hm (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
    (freshAfter_not_mem_names _ _)
    (fun hm => freshAfter_not_mem _ _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))))
    hfc (fun z hz => hrp ▸ hfp z hz) hne hcE ?_
  intro v hv
  -- the body, with the answers of the oracle
  have hsE := evIs_body hEs (by omega) hGT' hlen hok hLo hx (hQb _ _ _ _ _ _ hm) hne
  rw [hv] at hsE
  -- the result and the arguments, in the program without interpretations
  have hvt : TCVA A (standInProgram { R0 with interps := is }) (erase U) v :=
    hIT GT hGT f _ Ts U hf tps0 tenv xs (by rw [hra]; exact ht) hx n le_rfl v
      (by rw [callInterp_eq (by omega) hl₁ hlx]; exact hv)
  rw [hu, hrB] at hvt
  rw [hts, hpts] at hx
  have hx0 : TCVLA A (standInProgram { R0 with interps := [] }) (erase_all (paramTys T)) xs :=
    tcvla_plain (fun _ _ _ h => h) hF hC hx hpl
  have hxP : TCVLA (.admitted O ({ R0 with interps := is } : InputRead).program)
      ({ R0 with interps := is } : InputRead).program (erase_all (paramTys T)) xs :=
    tcvla_plain hA hF hC hx hpl
  have hv0 : TCVA A (standInProgram { R0 with interps := [] }) (erase B) v :=
    tcva_plain (fun _ _ _ h => h) hF hC hvt hBl
  obtain ⟨hE0, hB0⟩ := ctx_guard (y := y) (U := erase B) (xs := refParams T) (Ts := erase_all (paramTys T))
    (by rwa [erase_erase]) (by rwa [erase_all_erase_all]) (by rw [erase_all_len]; exact hrl) (tcvla_length' hx0)
    (resGuard R0 f)
  rw [hrp]
  obtain ⟨m, hm⟩ := guard_true (Q := Q) hO hTW hTa hres hRR hxP hlx hsE.exists (pIs_standIn_nil R0)
    (alikeBut_standIn_nil R0 is) (alikeBut_standIn_nil R0 _) hops0 hops0' hQ0 hGTg htg rfl hlam hE0 hB0 (hasm Q)
  exact evIs_of_eval hO hm (by simp)


/-- **A call of a guarded interpretation eventually has its result with the interpretations**, at the fuel `n`, where
evaluation agrees with less fuel from the guarded interpretations to the interpretations, with any answers: the result
of a guarded body is that of the body, whose guard, which passes, doesn't run out of fuel. -/
theorem guardInterps_back [EvalAdmits A (standInProgram { R0 with interps := [] })] [DataFree A]
    [CollsIn A (O.withAnswers O.answer) (standInProgram { R0 with interps := [] })
      ({ R0 with interps := is } : InputRead).program]
    (hO : O.Sound) (hTW : O.Answered) {qa qa' : Question → Bool} {n : Int}
    (hE : 0 < n → EvAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers qa')
      ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers qa)
      ({ R0 with interps := is } : InputRead).program (n - 1))
    (hEs : 0 < n → EvAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers qa')
      ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers O.answer)
      ({ R0 with interps := is } : InputRead).program (n - 1))
    (hB : BodiesTyped A { R0 with interps := is })
    (hQb : ∀ f tps ps pts r body, Interpretation.Interpretation f tps ps pts r body ∈ is → AsmsOk Q body)
    (hIT : ∀ m, InterpsTypedAt A (standInProgram { R0 with interps := is }) (O.withAnswers qa)
      ({ R0 with interps := is } : InputRead).program m)
    (hG : GuardsAgree O F C R0 Re is)
    (hops0 : OpsAgree A (standInProgram { R0 with interps := [] }) Q (O.withAnswers O.answer)
      ({ R0 with interps := is } : InputRead).program (O.withAnswers qa')
      ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
    (hops0' : OpsAgree A (standInProgram { R0 with interps := [] }) Q (O.withAnswers qa')
      ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers O.answer)
      ({ R0 with interps := is } : InputRead).program)
    (hQ0 : AsmsIn A (standInProgram { R0 with interps := [] }) Q)
    (hA : ∀ T v, plainTy F T = true → A T v → Ask.admitted O ({ R0 with interps := is } : InputRead).program T v)
    (hF : ∀ s, F s = true → Joined.sortEq R0.sorts s = false)
    (hC : ∀ s tps c Fs, F s = true → plainTys F tps = true → ctorTys R0.ctors R0.sorts s tps c = some Fs →
      plainTys F (erase_all Fs) = true) :
    ∀ GT, GTOk (standInProgram { R0 with interps := is }) GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) →
      ∀ tps0 tenv xs, erase_all ((O.withAnswers qa').resolve_all tenv tps0) = tps →
        TCVLA A (standInProgram { R0 with interps := is }) (erase_all Ts) xs →
        callInterp (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program true n f
          tps0 tenv xs ≠ .OutOfFuel →
        EvIs (fun m => callInterp (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program true m f tps0 tenv xs)
          (callInterp (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program true n f
            tps0 tenv xs) := by
  intro GT hGT f tps Ts U hf tps0 tenv xs ht hx hne
  have hra : ∀ q, (O.withAnswers q).resolve_all = O.resolve_all := fun _ => rfl
  simp only [hra] at ht
  obtain ⟨ps, pts, r, c, hl, hm, hlen, hts, hu⟩ := lookup_of_findInterp hGT hf
  obtain ⟨GT', hGT', -, hok, hLo⟩ := hB GT hGT f tps Ts U hf _ _ _ _ _ _ hl
  have hl₁ : ∀ q, lookup_interpretation (pIs ({ R0 with interps := is } : InputRead).program) f
      (erase_all ((O.withAnswers q).resolve_all tenv tps0)) = .Ok (.Interpretation f tps ps pts r c) := by
    intro q; rw [hra, ht]; exact hl
  have hl₂ : lookup_interpretation (pIs ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program) f
      (erase_all ((O.withAnswers qa').resolve_all tenv tps0)) =
        .Ok (guardInterp C R0 Re (.Interpretation f tps ps pts r c)) := by
    rw [hra, ht]; exact lookup_interpretation_map_of (interpKey_guardInterp C R0 Re) hl
  have hlx : ps.length = xs.length := by rw [hlen, ← erase_all_len Ts]; exact tcvla_length' hx
  rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) f tps ps pts r c with hg | ⟨T', y, B', q, hT', hr', rfl, hk,
    hlq, hg⟩
  · rw [hg] at hl₂
    exact callInterp_agree_body hE hl₂ (hl₁ qa) hGT' hlen hok hLo hx (hQb _ _ _ _ _ _ hm) hne
  rw [hg] at hl₂
  obtain ⟨T, B, hTa, hres, hrp, hrl, hRR, hpts, hrB, hpl, hBl, hfp, hlam, hasm, GTg, hGTg, htg⟩ :=
    hG f ps pts r c T' y B' q hm hk hT' hr' hlq
  by_cases hn : n ≤ 0
  · exact absurd (callInterp_nonpos hn _ _ _ _) hne
  have hlx' : (freshNames (ps ++ refParams T' ++ [y] ++ fvE c) ps.length).length = xs.length := by
    rw [freshNames_length]; exact hlx
  rw [callInterp_eq (by omega) hl₂ hlx'] at hne ⊢
  refine evIs_callInterp (hl₁ qa) hlx ?_
  have hfc : ∀ x ∈ freshNames (ps ++ refParams T' ++ [y] ++ fvE c) ps.length, occurs_free x c = false := by
    intro x hx
    cases h : occurs_free x c
    · rfl
    · exact absurd (List.mem_append_right _ (fvE_sound _ h)) (freshNames_not_mem hx)
  have hcE := fun hne => evIs_body hE (by omega) hGT' hlen hok hLo hx (hQb _ _ _ _ _ _ hm) hne
  refine evIs_guardWrap_back (freshNames_nodup _ _) hlx' (freshNames_length _ _).symm
    (by rw [freshNames_length]; exact hlq.symm)
    (fun x hx hm => freshNames_not_mem hm (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
    (fun x hx hm => freshNames_not_mem hm (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
    (freshAfter_not_mem_names _ _)
    (fun hm => freshAfter_not_mem _ _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))))
    hfc (fun z hz => hrp ▸ hfp z hz) hne hcE ?_ ?_
  · intro v hv
    have hne' : eval (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program true
        (n - 1) (.Env [] (bindsOf ps xs)) c ≠ .OutOfFuel := by rw [hv]; simp
    -- the body, with the answers of the oracle and with those of `qa`
    have hsE := evIs_body hEs (by omega) hGT' hlen hok hLo hx (hQb _ _ _ _ _ _ hm) hne'
    have hqE := hcE hne'
    rw [hv] at hsE hqE
    -- the result, typed through the call with the interpretations
    obtain ⟨N, hN⟩ := hqE
    have hcall : callInterp (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program true (max N 0 + 1) f tps0
        tenv xs = .Ok v := by
      rw [callInterp_eq (by omega) (hl₁ qa) hlx]
      simpa using hN (max N 0) (le_max_left _ _)
    have hvt : TCVA A (standInProgram { R0 with interps := is }) (erase U) v :=
      hIT _ GT hGT f _ Ts U hf tps0 tenv xs (by rw [hra]; exact ht) hx _ le_rfl v hcall
    rw [hu, hrB] at hvt
    rw [hts, hpts] at hx
    have hx0 : TCVLA A (standInProgram { R0 with interps := [] }) (erase_all (paramTys T)) xs :=
      tcvla_plain (fun _ _ _ h => h) hF hC hx hpl
    have hxP : TCVLA (.admitted O ({ R0 with interps := is } : InputRead).program)
        ({ R0 with interps := is } : InputRead).program (erase_all (paramTys T)) xs :=
      tcvla_plain hA hF hC hx hpl
    have hv0 : TCVA A (standInProgram { R0 with interps := [] }) (erase B) v :=
      tcva_plain (fun _ _ _ h => h) hF hC hvt hBl
    obtain ⟨hE0, hB0⟩ := ctx_guard (y := y) (U := erase B) (xs := refParams T) (Ts := erase_all (paramTys T))
      (by rwa [erase_erase]) (by rwa [erase_all_erase_all]) (by rw [erase_all_len]; exact hrl) (tcvla_length' hx0)
      (resGuard R0 f)
    rw [hrp]
    obtain ⟨m, hm⟩ := guard_true (Q := Q) hO hTW hTa hres hRR hxP hlx hsE.exists (pIs_standIn_nil R0)
      (alikeBut_standIn_nil R0 is) (alikeBut_standIn_nil R0 _) hops0 hops0' hQ0 hGTg htg rfl hlam hE0 hB0 (hasm Q)
    exact evIs_of_eval hO hm (by simp)
  · intro v a b hab
    rw [← Inox.QEquiv.eval_with_eq]
    exact Inox.BridgeWith.eval_mono_all hO hab _ _


/-- **The calls of the interpretations agree with any answers**, at the fuel `n`, where evaluation agrees with less
fuel. -/
theorem interps_self_step {P₀ : Program} {O₁ O₂ : Oracle} {n : Int} {R : InputRead}
    (hE : 0 < n → EvAgree A (standInProgram R) Q O₁ R.program O₂ R.program (n - 1)) (hB : BodiesTyped A R)
    (hQb : ∀ f tps ps pts r body, Interpretation.Interpretation f tps ps pts r body ∈ R.interps → AsmsOk Q body)
    (hr : O₁.resolve_all = O₂.resolve_all) (hP₀ : P₀ = standInProgram R) :
    ∀ GT, GTOk P₀ GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) →
      ∀ tps0 tenv xs, erase_all (O₁.resolve_all tenv tps0) = tps → TCVLA A P₀ (erase_all Ts) xs →
        callInterp O₁ R.program true n f tps0 tenv xs ≠ .OutOfFuel →
        EvIs (fun m => callInterp O₂ R.program true m f tps0 tenv xs) (callInterp O₁ R.program true n f tps0 tenv xs) := by
  subst hP₀
  intro GT hGT f tps Ts U hf tps0 tenv xs ht hx hne
  obtain ⟨ps, pts, r, c, hl, hm, hlen, -, -⟩ := lookup_of_findInterp hGT hf
  obtain ⟨GT', hGT', -, hok, hLo⟩ := hB GT hGT f tps Ts U hf _ _ _ _ _ _ hl
  have hl₁ : lookup_interpretation (pIs R.program) f (erase_all (O₁.resolve_all tenv tps0)) =
      .Ok (.Interpretation f tps ps pts r c) := by rw [ht]; exact hl
  have hl₂ : lookup_interpretation (pIs R.program) f (erase_all (O₂.resolve_all tenv tps0)) =
      .Ok (.Interpretation f tps ps pts r c) := by rw [← hr, ht]; exact hl
  exact callInterp_agree_body hE hl₁ hl₂ hGT' hlen hok hLo hx (hQb _ _ _ _ _ _ hm) hne


/-! ### The induction on the fuel -/

/-- **The calls of the guarded interpretations agree with those of the interpretations**, at every fuel up to `k`,
in both directions and with any answers, and so do the calls of the interpretations with themselves: by induction on
the fuel, from the agreement of evaluation below it (`evAgree_upTo`) and the steps `guardInterps_fwd`,
`guardInterps_back` and `interps_self_step`. -/
theorem guardInterps_agree_k [EvalAdmits A (standInProgram { R0 with interps := is })] [EvalAdmits A (standInProgram { R0 with interps := [] })] [DataFree A]
    [CollsIn A (O.withAnswers O.answer) (standInProgram { R0 with interps := [] }) ({ R0 with interps := is } : InputRead).program]
    (hO : O.Sound) (hTW : O.Answered) (hB : BodiesTyped A { R0 with interps := is })
    (hQb : ∀ f tps ps pts r body, Interpretation.Interpretation f tps ps pts r body ∈ is → AsmsOk Q body)
    (hIT : ∀ qa n, InterpsTypedAt A (standInProgram { R0 with interps := is }) (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program n)
    (hG : GuardsAgree O F C R0 Re is)
    (hops0 : ∀ qa', OpsAgree A (standInProgram { R0 with interps := [] }) Q (O.withAnswers O.answer) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
    (hops0' : ∀ qa', OpsAgree A (standInProgram { R0 with interps := [] }) Q (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers O.answer) ({ R0 with interps := is } : InputRead).program)
    (hQ0 : AsmsIn A (standInProgram { R0 with interps := [] }) Q)
    (hA : ∀ T v, plainTy F T = true → A T v → Ask.admitted O ({ R0 with interps := is } : InputRead).program T v)
    (hF : ∀ s, F s = true → Joined.sortEq R0.sorts s = false)
    (hC : ∀ s tps c Fs, F s = true → plainTys F tps = true → ctorTys R0.ctors R0.sorts s tps c = some Fs →
      plainTys F (erase_all Fs) = true)
    (hopsF : ∀ qa qa', OpsAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
    (hopsB : ∀ qa qa', OpsAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program)
    (hopsS : ∀ qa qa', OpsAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := is } : InputRead).program)
    (hQ : AsmsIn A (standInProgram { R0 with interps := is }) Q)
    (hTF : ∀ qa qa', TypedBy A (standInProgram { R0 with interps := is }) (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
    (hTB : ∀ qa qa', TypedBy A (standInProgram { R0 with interps := is }) (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program)
    (hTS : ∀ qa qa', TypedBy A (standInProgram { R0 with interps := is }) (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := is } : InputRead).program) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → ∀ qa qa',
      InterpsAgreeAt A (standInProgram { R0 with interps := is }) (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program n ∧
      InterpsAgreeAt A (standInProgram { R0 with interps := is }) (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program n ∧
      InterpsAgreeAt A (standInProgram { R0 with interps := is }) (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := is } : InputRead).program n := by
  intro k
  induction k with
  | zero =>
    intro n hn qa qa'
    exact ⟨guardInterps_fwd hO hTW (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) hB hQb (hIT qa n) hG
        (hops0 qa') (hops0' qa') hQ0 hA hF hC,
      guardInterps_back hO hTW (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) hB hQb (hIT qa) hG
        (hops0 qa') (hops0' qa') hQ0 hA hF hC,
      interps_self_step (fun h => absurd h (by omega)) hB hQb rfl rfl⟩
  | succ k ih =>
    intro n hn qa qa'
    have hs := fun q => Oracle.soundRest_withAnswers hO.toSoundRest q
    have evF : ∀ q q', 0 < n → EvAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers q) ({ R0 with interps := is } : InputRead).program (O.withAnswers q') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (n - 1) :=
      fun q q' _ => evAgree_upTo (hs q) (alikeBut_standIn _ _ _) (alikeBut_standIn _ _ _) (hopsF q q') hQ (hTF q q') (n - 1)
        fun m hm => (ih m (by omega) q q').1
    have evB : ∀ q q', 0 < n → EvAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers q') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers q) ({ R0 with interps := is } : InputRead).program (n - 1) :=
      fun q q' _ => evAgree_upTo (hs q') (alikeBut_standIn _ _ _) (alikeBut_standIn _ _ _) (hopsB q q') hQ (hTB q q') (n - 1)
        fun m hm => (ih m (by omega) q q').2.1
    have evS : ∀ q q', 0 < n → EvAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers q) ({ R0 with interps := is } : InputRead).program (O.withAnswers q') ({ R0 with interps := is } : InputRead).program (n - 1) :=
      fun q q' _ => evAgree_upTo (hs q) (alikeBut_standIn _ _ _) (alikeBut_standIn _ _ _) (hopsS q q') hQ (hTS q q') (n - 1)
        fun m hm => (ih m (by omega) q q').2.2
    exact ⟨guardInterps_fwd hO hTW (evF qa qa') (evS qa O.answer) hB hQb (hIT qa n) hG (hops0 qa') (hops0' qa') hQ0
        hA hF hC,
      guardInterps_back hO hTW (evB qa qa') (evB O.answer qa') hB hQb (hIT qa) hG (hops0 qa') (hops0' qa') hQ0
        hA hF hC,
      interps_self_step (evS qa qa') hB hQb rfl rfl⟩


/-- **The guarded interpretations agree with the interpretations**, in both directions and with any answers, at the
values of `TCVA A` in the program of the stand-ins: `InterpsAgree` of `guardInterps_agree_k` at every fuel. These are
the hypotheses `hI` and `hI'` of `ftruth_interps_iff` for the guarded interpretations. -/
theorem interpsAgree_guardInterps [EvalAdmits A (standInProgram { R0 with interps := is })] [EvalAdmits A (standInProgram { R0 with interps := [] })] [DataFree A]
    [CollsIn A (O.withAnswers O.answer) (standInProgram { R0 with interps := [] }) ({ R0 with interps := is } : InputRead).program]
    (hO : O.Sound) (hTW : O.Answered) (hB : BodiesTyped A { R0 with interps := is })
    (hQb : ∀ f tps ps pts r body, Interpretation.Interpretation f tps ps pts r body ∈ is → AsmsOk Q body)
    (hIT : ∀ qa n, InterpsTypedAt A (standInProgram { R0 with interps := is }) (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program n)
    (hG : GuardsAgree O F C R0 Re is)
    (hops0 : ∀ qa', OpsAgree A (standInProgram { R0 with interps := [] }) Q (O.withAnswers O.answer) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
    (hops0' : ∀ qa', OpsAgree A (standInProgram { R0 with interps := [] }) Q (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers O.answer) ({ R0 with interps := is } : InputRead).program)
    (hQ0 : AsmsIn A (standInProgram { R0 with interps := [] }) Q)
    (hA : ∀ T v, plainTy F T = true → A T v → Ask.admitted O ({ R0 with interps := is } : InputRead).program T v)
    (hF : ∀ s, F s = true → Joined.sortEq R0.sorts s = false)
    (hC : ∀ s tps c Fs, F s = true → plainTys F tps = true → ctorTys R0.ctors R0.sorts s tps c = some Fs →
      plainTys F (erase_all Fs) = true)
    (hopsF : ∀ qa qa', OpsAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
    (hopsB : ∀ qa qa', OpsAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program)
    (hopsS : ∀ qa qa', OpsAgree A (standInProgram { R0 with interps := is }) Q (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := is } : InputRead).program)
    (hQ : AsmsIn A (standInProgram { R0 with interps := is }) Q)
    (hTF : ∀ qa qa', TypedBy A (standInProgram { R0 with interps := is }) (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
    (hTB : ∀ qa qa', TypedBy A (standInProgram { R0 with interps := is }) (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program)
    (hTS : ∀ qa qa', TypedBy A (standInProgram { R0 with interps := is }) (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := is } : InputRead).program) : ∀ qa qa',
      InterpsAgree A (standInProgram { R0 with interps := is }) (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program ∧
      InterpsAgree A (standInProgram { R0 with interps := is }) (O.withAnswers qa') ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program := by
  have h := guardInterps_agree_k hO hTW hB hQb hIT hG hops0 hops0' hQ0 hA hF hC hopsF hopsB hopsS hQ hTF hTB hTS
  exact fun qa qa' => ⟨interpsAgree_of_at fun n => (h _ n le_rfl qa qa').1,
    interpsAgree_of_at fun n => (h _ n le_rfl qa qa').2.1⟩

end

end Inox.BagInput
