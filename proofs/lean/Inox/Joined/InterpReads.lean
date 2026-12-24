/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpAnswers
public import Inox.Joined.TypedEval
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
# The definitions of the questions of the class read agreeing answers alike

Answers `qa` about `P` and `qa'` about `P'` that agree through the map to `P'` on the questions of
the class, closed under equivalence, and that answer `false` to the questions determined `false`
in both programs (`AgreeVia`), make the definition of each question of the class (`Asks`) give the
same answer in both programs (`asks_readsAlike`).
-/

namespace Inox.Joined

open Inox.Semantics

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is is' : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes} {A : Ask}

/-- What the proofs of `asks_readsAlike` take of the two programs: the semantics admits the same
closures in both, typings of values that aren't of type-checked closures at types of `tcvTy` are
determined `false` in both (`bothFalse_have_types`), functions of type-checked closures have, at
arguments of their types, the same results in both, which are of their result types, and the
fields of the constructors of the sorts are at types of the class. -/
structure InterpsHyps (O : Oracle) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (is is' : List Interpretation) (eq : FunctionEquality) (ft : FunctionTypes) (A : Ask) :
    Prop where
  sound : O.SoundRest
  admitted : ∀ t v, admitted O (.Program fs cs ss is eq ft) t v = admitted O (.Program fs cs ss is' eq ft) t v
  types_false : ∀ tenv vars vs Ts, tcvTys ss (tcvSorts cs ss) (erase_all (Intended.resolveA tenv Ts)) = true →
    ¬TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA tenv Ts)) vs →
    BothFalse O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
      (.have_types (.Program fs cs ss is eq ft) (.Env tenv vars) vs Ts)
  params_false : ∀ tenv vars vs ps, tcvTys ss (tcvSorts cs ss) (erase_params (Intended.resolveP tenv ps)) = true →
    ¬TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP tenv ps)) vs →
    BothFalse O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
      (.params_have_types (.Program fs cs ss is eq ft) (.Env tenv vars) vs ps)
  apply : ∀ (qa qa' : Question → Bool) Ts U f vs r, TCVA A (.Program fs cs ss is eq ft) (.FunctionType Ts U) f →
    TCVLA A (.Program fs cs ss is eq ft) Ts vs →
    ((∃ n, apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r) ↔
      ∃ n, apply_with O qa' (.Program fs cs ss is' eq ft) true n f vs = .Ok r)
  apply_typed : ∀ (qa : Question → Bool) Ts U f vs n r, TCVA A (.Program fs cs ss is eq ft) (.FunctionType Ts U) f →
    TCVLA A (.Program fs cs ss is eq ft) Ts vs →
    apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r → TCVA A (.Program fs cs ss is eq ft) U r
  fields : ∀ c c' s fps s3 tparams inv eqf args tenv, lookup_ctor cs c = .Ok (.Constructor c' s fps) →
    lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) →
    TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env tenv []) args →
    ParamsC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A
      (.Env (bind_types tparams args tenv) []) fps

variable (hH : InterpsHyps O fs cs ss is is' eq ft A) {qa qa' : Question → Bool}
  (hag : AgreeVia O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
    (SClosure QEquiv.SQ (Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A)) qa qa')

include hag in
/-- Agreeing answers agree on the questions of the class. -/
theorem _root_.Inox.Semantics.AgreeVia.asks {r : Question}
    (h : Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A r) :
    qa r = qa' (Question.setProgram (.Program fs cs ss is' eq ft) r) :=
  hag.1 r ⟨r, QEquiv.sq_equivalence.refl r, h⟩

include hag in
theorem _root_.Inox.Semantics.AgreeVia.false {r : Question}
    (h : BothFalse O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft)) r) :
    qa r = false ∧ qa' (Question.setProgram (.Program fs cs ss is' eq ft) r) = false :=
  hag.2 r h

theorem erase_resolve_fn (tenv : List TypeBinding) (ts : List Ty) (t : Ty) :
    erase (Intended.resolveT tenv (.FunctionType ts t)) =
      .FunctionType (erase_all (Intended.resolveA tenv ts)) (erase (Intended.resolveT tenv t)) := by
  simp only [Intended.resolveT, erase]

theorem erase_resolve_tuple (tenv : List TypeBinding) (ts : List Ty) :
    erase (Intended.resolveT tenv (.TupleType ts)) = .TupleType (erase_all (Intended.resolveA tenv ts)) := by
  simp only [Intended.resolveT, erase]

theorem erase_resolve_adt (tenv : List TypeBinding) (s : Id) (ts : List Ty) :
    erase (Intended.resolveT tenv (.ADTType s ts)) = .ADTType s (erase_all (Intended.resolveA tenv ts)) := by
  simp only [Intended.resolveT, erase]

theorem erase_resolve_refine (tenv : List TypeBinding) (x : Id) (u : Ty) (p : Expr) :
    erase (Intended.resolveT tenv (.RefinementType x u p)) = erase (Intended.resolveT tenv u) := by
  simp only [Intended.resolveT, erase]

theorem erase_params_resolveP (tenv : List TypeBinding) : ∀ ps : List Param,
    erase_params (Intended.resolveP tenv ps) = erase_all (Intended.resolveA tenv (param_types ps))
  | [] => by simp [Intended.resolveP, Intended.resolveA, param_types]
  | .Param x t :: ps => by
    simp only [Intended.resolveP, erase_params, param_types, Intended.resolveA, erase_all,
      erase_params_resolveP tenv ps]

theorem env_types_bind (env : Env) (x : Id) (v : Value) : env_types (env_bind env x v) = env_types env := by
  cases env; rfl

include hH hag in
/-- The definition of a typing of the class reads agreeing answers alike. -/
theorem readsAlike_has_type : ∀ (n : Nat) (env : Env) (v : Value) (t : Ty),
    sizeOf (env_types env) < n →
    TyC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env t →
    TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT (env_types env) t)) v →
    O.rhsWith qa (.has_type (.Program fs cs ss is eq ft) env v t) =
      O.rhsWith qa' (.has_type (.Program fs cs ss is' eq ft) env v t)
  | 0, _, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, env, v, t, hn, ht, hv => by
    cases t with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType _ _
    | FPType _ _ | RoundingModeType => simp only [Oracle.rhsWith]
    | PropType => simp only [Oracle.rhsWith]
    | SetType _ | BagType _ | MapType _ _ | «PiType» _ _ | SigmaType _ _ =>
      cases ht with | prim h => simp [primTy] at h
    | TypeParameter x =>
      cases hl : lookup_type (env_types env) x with
      | none => rw [Oracle.rhsWith_tparam_none _ hl, Oracle.rhsWith_tparam_none _ hl]
      | some b =>
        obtain ⟨y, u, uenv⟩ := b
        rw [Oracle.rhsWith_tparam _ hl, Oracle.rhsWith_tparam _ hl]
        have hu : TyC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env uenv []) u := by
          cases ht with
          | prim h => simp [primTy] at h
          | tp_none h => rw [hl] at h; cases h
          | tp_some h hu => rw [hl] at h; cases h; exact hu
        have hs := Intended.lookup_type_size hl
        rw [Intended.resolveT_tp_some hl] at hv
        exact readsAlike_has_type n (.Env uenv []) v u (by simp only [env_types]; omega) hu hv
    | TupleType ts =>
      have h : TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts := by
        cases ht with
        | prim h => simp [primTy] at h
        | tuple h => exact h
      rw [erase_resolve_tuple] at hv
      obtain ⟨xs, rfl, hx⟩ := tcv_tuple hv
      simp only [Oracle.rhsWith]
      exact hag.asks (r := .have_types (.Program fs cs ss is eq ft) env xs ts) ⟨rfl, h, hx⟩
    | RefinementType x u p =>
      obtain ⟨hu, hp⟩ : TyC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env u ∧
          ∀ v, TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT (env_types env) u)) v →
            HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (env_bind env x v) p := by
        cases ht with
        | prim h => simp [primTy] at h
        | refine hu hp => exact ⟨hu, hp⟩
      rw [erase_resolve_refine] at hv
      simp only [Oracle.rhsWith]
      rw [hag.asks (r := .has_type (.Program fs cs ss is eq ft) env v u) ⟨rfl, hu, hv⟩,
        hag.asks (r := .holds (.Program fs cs ss is eq ft) (env_bind env x v) p) ⟨rfl, hp v hv⟩]
      rfl
    | FunctionType ts t =>
      obtain ⟨hF, hc⟩ : FnC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts t ∧
          CongTy (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types env) ts))
            (erase (Intended.resolveT (env_types env) t)) := by
        cases ht with
        | prim h => simp [primTy] at h
        | fn hF hc => exact ⟨hF, hc⟩
      obtain ⟨hts, hE⟩ : TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts ∧
          tcvTys ss (tcvSorts cs ss) (erase_all (Intended.resolveA (env_types env) ts)) = true := by
        cases hF with | mk hts _ hE _ _ => exact ⟨hts, hE⟩
      by_cases hcl : ∃ ps b e, v = .ClosureV ps b e
      · obtain ⟨ps, b, cenv, rfl⟩ := hcl
        have hv' := hv
        rw [erase_resolve_fn] at hv'
        simp only [Oracle.rhsWith]
        rw [hag.asks (r := .function_has_type (.Program fs cs ss is eq ft) env (.ClosureV ps b cenv) ts t)
            ⟨rfl, hF, hv⟩,
          hag.asks (r := .function_terminates (.Program fs cs ss is eq ft) env (.ClosureV ps b cenv) ts)
            ⟨rfl, hts, hE, _, hv'⟩, hH.admitted]
        by_cases hD : erase_all (O.resolve_all (env_types cenv) (param_types ps)) =
            erase_all (O.resolve_all (env_types env) ts)
        · have hD' := hD
          rw [Intended.soundRest_resolve_all_eq hH.sound] at hD'
          rw [hag.asks (r := .congruent (.Program fs cs ss is eq ft) (.ClosureV ps b cenv))
            ⟨rfl, ps, b, cenv, _, rfl, by rw [hD']; exact hc, by rw [hD']; exact hv'⟩]
          rfl
        · simp only [hD, decide_false, Bool.false_and]
      · cases v <;> simp only [Oracle.rhsWith]; exact absurd ⟨_, _, _, rfl⟩ hcl
    | ADTType s args =>
      obtain ⟨hT, hargs, hinv⟩ : tcvTy ss (tcvSorts cs ss)
            (erase (Intended.resolveT (env_types env) (.ADTType s args))) = true ∧
          TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env (env_types env) []) args ∧
          (∀ s3 tparams f eqf, lookup_sort ss s = .Ok (.Sort s3 tparams (some f) eqf) →
            ∀ v, TCVA A (.Program fs cs ss is eq ft)
              (erase (Intended.resolveT (env_types env) (.ADTType s args))) v →
              InvOk O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) f args (env_types env) v) := by
        cases ht with
        | prim h => simp [primTy] at h
        | adt hT hargs hinv => exact ⟨hT, hargs, hinv⟩
      have hv0 := hv
      rw [erase_resolve_adt] at hv
      obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt hv
      simp only [Oracle.rhsWith]
      cases hc : lookup_ctor cs c with
      | Stuck => rfl
      | OutOfFuel => rfl
      | Ok k =>
        obtain ⟨c', s2, fps⟩ := k
        cases hs : lookup_sort ss s with
        | Stuck => rfl
        | OutOfFuel => rfl
        | Ok srt =>
          obtain ⟨s3, tparams, inv, eqf⟩ := srt
          dsimp only
          by_cases hss : s = s2
          · subst hss
            obtain ⟨Fs', hF', he, -⟩ := fields_bound hc hs hT
            have hFs : Fs = Fs' := by
              have := hF.symm.trans hF'
              cases this; rfl
            subst hFs
            have hx' : TCVLA A (.Program fs cs ss is eq ft)
                (erase_params (Intended.resolveP (bind_types tparams args (env_types env)) fps)) xs := by
              rw [erase_params_resolveP, he]; exact hx
            rw [hag.asks (r := .params_have_types (.Program fs cs ss is eq ft)
                (.Env (bind_types tparams args (env_types env)) []) xs fps)
              ⟨rfl, hH.fields c c' s fps s3 tparams inv eqf args (env_types env) hc hs hargs, hx'⟩]
            cases inv with
            | none => rfl
            | some f =>
              dsimp only
              rw [hag.asks (r := .invariant_holds (.Program fs cs ss is eq ft) f args (env_types env)
                (.ADTV c (erase_all (Intended.resolveA (env_types env) args)) xs))
                ⟨rfl, hinv s3 tparams f eqf hs _ hv0⟩]
              rfl
          · simp only [hss, decide_false, Bool.false_and]

include hag in
theorem readsAlike_have_types {env : Env} : ∀ {vs : List Value} {ts : List Ty},
    TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts →
    TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types env) ts)) vs →
    O.rhsWith qa (.have_types (.Program fs cs ss is eq ft) env vs ts) =
      O.rhsWith qa' (.have_types (.Program fs cs ss is' eq ft) env vs ts)
  | vs, [], _, hv => by
    rw [Intended.resolveA] at hv
    cases hv
    simp only [Oracle.rhsWith]
  | vs, t :: ts, .cons ht hts, hv => by
    rw [Intended.resolveA] at hv
    simp only [erase_all] at hv
    cases hv with
    | cons h1 h2 =>
      simp only [Oracle.rhsWith]
      rw [hag.asks (r := .has_type (.Program fs cs ss is eq ft) env _ t) ⟨rfl, ht, h1⟩,
        hag.asks (r := .have_types (.Program fs cs ss is eq ft) env _ ts) ⟨rfl, hts, h2⟩]
      rfl

include hag in
theorem readsAlike_params_have_types {env : Env} : ∀ {vs : List Value} {ps : List Param},
    ParamsC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ps →
    TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP (env_types env) ps)) vs →
    O.rhsWith qa (.params_have_types (.Program fs cs ss is eq ft) env vs ps) =
      O.rhsWith qa' (.params_have_types (.Program fs cs ss is' eq ft) env vs ps)
  | vs, [], _, hv => by
    rw [Intended.resolveP] at hv
    cases hv
    simp only [Oracle.rhsWith]
  | vs, .Param x t :: ps, .cons ht hps, hv => by
    rw [Intended.resolveP] at hv
    simp only [erase_params] at hv
    cases hv with
    | cons h1 h2 =>
      rename_i v vs
      simp only [Oracle.rhsWith]
      rw [hag.asks (r := .has_type (.Program fs cs ss is eq ft) env v t) ⟨rfl, ht, h1⟩,
        hag.asks (r := .params_have_types (.Program fs cs ss is eq ft) (env_bind env x v) vs ps)
          ⟨rfl, hps v h1, by rw [env_types_bind]; exact h2⟩]
      rfl

/-- What evaluation gives in a holds question, it gives in both programs, and its truth is read
alike. -/
theorem holdable_alike (hag : AgreeVia O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
      (SClosure QEquiv.SQ (Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A)) qa qa')
    {v : Value}
    (h : ResC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A v) :
    value_holds_with O qa (.Program fs cs ss is eq ft) v =
        value_holds_with O qa' (.Program fs cs ss is' eq ft) v ∧
      value_fails_with O qa (.Program fs cs ss is eq ft) v =
        value_fails_with O qa' (.Program fs cs ss is' eq ft) v := by
  cases h with
  | bool b => exact ⟨rfl, rfl⟩
  | @prop t env' hp =>
    simp only [value_holds_with, value_fails_with]
    exact ⟨hag.asks (r := .prop_holds (.Program fs cs ss is eq ft) env' t) ⟨rfl, hp⟩,
      hag.asks (r := .prop_fails (.Program fs cs ss is eq ft) env' t) ⟨rfl, hp⟩⟩

/-- `(∃ fuel v, eval gives v ∧ F v)` alike in both programs, for `F` the truth or the falsity of
the value. -/
theorem holds_alike {env : Env} {e : Expr}
    (h : HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e)
    (F : (Question → Bool) → Program → Value → Bool)
    (hF : ∀ v, ResC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A v →
      F qa (.Program fs cs ss is eq ft) v = F qa' (.Program fs cs ss is' eq ft) v) :
    (∃ (fuel : Int) (v : Value), eval_with O qa (.Program fs cs ss is eq ft) true fuel env e = .Ok v ∧
        F qa (.Program fs cs ss is eq ft) v = true) ↔
      ∃ (fuel : Int) (v : Value), eval_with O qa' (.Program fs cs ss is' eq ft) true fuel env e = .Ok v ∧
        F qa' (.Program fs cs ss is' eq ft) v = true := by
  obtain ⟨hev, hres⟩ := h
  constructor
  · rintro ⟨n, v, he, hv⟩
    obtain ⟨m, hm⟩ := (hev qa qa' (.Ok v) (by simp)).1 ⟨n, he⟩
    exact ⟨m, v, hm, (hF v (hres qa n v he)) ▸ hv⟩
  · rintro ⟨m, v, hm, hv⟩
    obtain ⟨n, he⟩ := (hev qa qa' (.Ok v) (by simp)).2 ⟨m, hm⟩
    exact ⟨n, v, he, (hF v (hres qa n v he)).symm ▸ hv⟩

include hag in
theorem readsAlike_holds {env : Env} {e : Expr}
    (h : HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) :
    O.rhsWith qa (.holds (.Program fs cs ss is eq ft) env e) =
      O.rhsWith qa' (.holds (.Program fs cs ss is' eq ft) env e) := by
  simp only [Oracle.rhsWith]
  refine decide_eq_decide.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact (holds_alike h (fun qa P v => value_holds_with O qa P v)
    fun v hv => (holdable_alike hag hv).1)

include hag in
theorem readsAlike_fails {env : Env} {e : Expr}
    (h : HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) :
    O.rhsWith qa (.fails (.Program fs cs ss is eq ft) env e) =
      O.rhsWith qa' (.fails (.Program fs cs ss is' eq ft) env e) := by
  simp only [Oracle.rhsWith]
  refine decide_eq_decide.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact (holds_alike h (fun qa P v => value_fails_with O qa P v)
    fun v hv => (holdable_alike hag hv).2)

theorem readsAlike_invariant_holds {f : Id} {args : List Ty} {tenv : List TypeBinding} {v : Value}
    (h : InvOk O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) f args tenv v) :
    O.rhsWith qa (.invariant_holds (.Program fs cs ss is eq ft) f args tenv v) =
      O.rhsWith qa' (.invariant_holds (.Program fs cs ss is' eq ft) f args tenv v) := by
  simp only [Oracle.rhsWith]
  obtain ⟨hev, hres⟩ := h
  refine decide_eq_decide.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨n, r, he, hr⟩ => ?_, fun ⟨m, r, hm, hr⟩ => ?_⟩
  · obtain ⟨m, hm⟩ := (hev qa qa' r).1 ⟨n, he⟩
    obtain ⟨b, rfl⟩ := hres qa n r he
    exact ⟨m, _, hm, by simpa [value_holds_with] using hr⟩
  · obtain ⟨n, he⟩ := (hev qa qa' r).2 ⟨m, hm⟩
    obtain ⟨b, rfl⟩ := hres qa n r he
    exact ⟨n, _, he, by simpa [value_holds_with] using hr⟩

include hH hag in
theorem readsAlike_function_has_type {env : Env} {f : Value} {ts : List Ty} {t : Ty}
    (hF : FnC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts t)
    (hf : TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT (env_types env) (.FunctionType ts t))) f) :
    O.rhsWith qa (.function_has_type (.Program fs cs ss is eq ft) env f ts t) =
      O.rhsWith qa' (.function_has_type (.Program fs cs ss is' eq ft) env f ts t) := by
  obtain ⟨tys, vars⟩ := env
  obtain ⟨hts, ht, hE, hts0, ht0⟩ := hF
  simp only [env_types, env_vars] at hts ht hE hts0 ht0 hf
  rw [erase_resolve_fn] at hf
  simp only [Oracle.rhsWith, env_types, env_vars]
  rw [Intended.soundRest_resolve_all_eq hH.sound, Intended.soundRest_resolve_eq hH.sound]
  refine decide_eq_decide.mpr (forall_congr' fun vs => ?_)
  -- the answers that the definition reads at a result `r` of the arguments `vs`
  have hK : ∀ r, TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA tys ts)) vs →
      TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT tys t)) r →
      ((!(qa (.have_types (.Program fs cs ss is eq ft) (.Env [] vars) vs (erase_all (Intended.resolveA tys ts)))) ||
          qa (.has_type (.Program fs cs ss is eq ft) (.Env [] vars) r (erase (Intended.resolveT tys t)))) &&
        (!(qa (.have_types (.Program fs cs ss is eq ft) (.Env tys vars) vs ts)) ||
          qa (.has_type (.Program fs cs ss is eq ft) (.Env tys vars) r t))) =
      ((!(qa' (.have_types (.Program fs cs ss is' eq ft) (.Env [] vars) vs (erase_all (Intended.resolveA tys ts)))) ||
          qa' (.has_type (.Program fs cs ss is' eq ft) (.Env [] vars) r (erase (Intended.resolveT tys t)))) &&
        (!(qa' (.have_types (.Program fs cs ss is' eq ft) (.Env tys vars) vs ts)) ||
          qa' (.has_type (.Program fs cs ss is' eq ft) (.Env tys vars) r t))) := by
    intro r hvs hr
    rw [hag.asks (r := .have_types (.Program fs cs ss is eq ft) (.Env [] vars) vs _)
        ⟨rfl, hts0, by simpa only [env_types, QEquiv.resolveA_nil, erase_all_erase_all] using hvs⟩,
      hag.asks (r := .has_type (.Program fs cs ss is eq ft) (.Env [] vars) r _)
        ⟨rfl, ht0, by simpa only [env_types, QEquiv.resolveT_nil, erase_erase] using hr⟩,
      hag.asks (r := .have_types (.Program fs cs ss is eq ft) (.Env tys vars) vs ts) ⟨rfl, hts, hvs⟩,
      hag.asks (r := .has_type (.Program fs cs ss is eq ft) (.Env tys vars) r t) ⟨rfl, ht, hr⟩]
    rfl
  by_cases hvs : TCVLA A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA tys ts)) vs
  · constructor
    · intro H n r
      by_cases ha : apply_with O qa' (.Program fs cs ss is' eq ft) true n f vs = .Ok r
      · obtain ⟨m, hm⟩ := (hH.apply qa qa' _ _ f vs r hf hvs).2 ⟨n, ha⟩
        have := H m r
        simp only [hm, decide_true, Bool.not_true, Bool.false_or] at this
        simp only [ha, decide_true, Bool.not_true, Bool.false_or]
        rwa [← hK r hvs (hH.apply_typed qa _ _ f vs m r hf hvs hm)]
      · simp only [ha, decide_false, Bool.not_false, Bool.true_or]
    · intro H n r
      by_cases ha : apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r
      · obtain ⟨m, hm⟩ := (hH.apply qa qa' _ _ f vs r hf hvs).1 ⟨n, ha⟩
        have := H m r
        simp only [hm, decide_true, Bool.not_true, Bool.false_or] at this
        simp only [ha, decide_true, Bool.not_true, Bool.false_or]
        rwa [hK r hvs (hH.apply_typed qa _ _ f vs n r hf hvs ha)]
      · simp only [ha, decide_false, Bool.not_false, Bool.true_or]
  · -- arguments that aren't typed are typed by neither program
    have h0 := hag.false (hH.types_false [] vars vs (erase_all (Intended.resolveA tys ts))
      (by simpa only [pSs, pCs, QEquiv.resolveA_nil, erase_all_erase_all] using hE)
      (by simpa only [QEquiv.resolveA_nil, erase_all_erase_all] using hvs))
    have h1 := hag.false (hH.types_false tys vars vs ts (by simpa only [pSs, pCs] using hE) hvs)
    simp only [Question.setProgram] at h0 h1
    simp only [h0.1, h0.2, h1.1, h1.2, Bool.not_false, Bool.true_or, Bool.and_self, Bool.or_true]

include hH hag in
theorem readsAlike_function_terminates {env : Env} {f : Value} {ts : List Ty}
    (hts : TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts)
    (hE : tcvTys ss (tcvSorts cs ss) (erase_all (Intended.resolveA (env_types env) ts)) = true)
    {U : Ty} (hf : TCVA A (.Program fs cs ss is eq ft) (.FunctionType (erase_all (Intended.resolveA (env_types env) ts)) U) f) :
    O.rhsWith qa (.function_terminates (.Program fs cs ss is eq ft) env f ts) =
      O.rhsWith qa' (.function_terminates (.Program fs cs ss is' eq ft) env f ts) := by
  obtain ⟨tys, vars⟩ := env
  simp only [env_types] at hts hE hf
  cases ft with
  | PartialFunctions => simp only [Oracle.rhsWith]
  | TotalFunctions =>
    simp only [Oracle.rhsWith]
    refine decide_eq_decide.mpr (forall_congr' fun vs => ?_)
    by_cases hvs : TCVLA A (.Program fs cs ss is eq .TotalFunctions) (erase_all (Intended.resolveA tys ts)) vs
    · rw [hag.asks (r := .have_types (.Program fs cs ss is eq .TotalFunctions) (.Env tys vars) vs ts) ⟨rfl, hts, hvs⟩]
      have hap : (∃ (fuel : Int) (r : Value), apply_with O qa (.Program fs cs ss is eq .TotalFunctions) true fuel f vs = .Ok r) ↔
          ∃ (fuel : Int) (r : Value), apply_with O qa' (.Program fs cs ss is' eq .TotalFunctions) true fuel f vs = .Ok r :=
        ⟨fun ⟨n, r, h⟩ => let ⟨m, hm⟩ := (hH.apply qa qa' _ _ f vs r hf hvs).1 ⟨n, h⟩; ⟨m, r, hm⟩,
          fun ⟨n, r, h⟩ => let ⟨m, hm⟩ := (hH.apply qa qa' _ _ f vs r hf hvs).2 ⟨n, h⟩; ⟨m, r, hm⟩⟩
      simp only [Question.setProgram, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hap]
    · have h1 := hag.false (hH.types_false tys vars vs ts hE hvs)
      simp only [Question.setProgram] at h1
      simp only [h1.1, h1.2, Bool.not_false, Bool.true_or]

open Classical in
/-- Quantifications over the results of evaluations with the same results read alike. -/
theorem forall_ok_iff {g g' : Int → Result Value} {K K' : Value → Bool}
    (hg : ∀ r, (∃ n, g n = .Ok r) ↔ ∃ n, g' n = .Ok r) (hK : ∀ r n, g n = .Ok r → K r = K' r) :
    (∀ (n : Int) (r : Value), (!(decide (g n = .Ok r)) || K r) = true) ↔
      ∀ (n : Int) (r : Value), (!(decide (g' n = .Ok r)) || K' r) = true := by
  constructor
  · intro H n r
    by_cases ha : g' n = .Ok r
    · obtain ⟨m, hm⟩ := (hg r).2 ⟨n, ha⟩
      have := H m r
      simp only [hm, decide_true, Bool.not_true, Bool.false_or] at this
      simp only [ha, decide_true, Bool.not_true, Bool.false_or]
      rwa [← hK r m hm]
    · simp only [ha, decide_false, Bool.not_false, Bool.true_or]
  · intro H n r
    by_cases ha : g n = .Ok r
    · obtain ⟨m, hm⟩ := (hg r).1 ⟨n, ha⟩
      have := H m r
      simp only [hm, decide_true, Bool.not_true, Bool.false_or] at this
      simp only [ha, decide_true, Bool.not_true, Bool.false_or]
      rwa [hK r n ha]
    · simp only [ha, decide_false, Bool.not_false, Bool.true_or]

theorem forall_and_const_iff {B B' : Int → Value → Bool} {c c' : Bool} (hc : c = c')
    (hB : (∀ n r, B n r = true) ↔ ∀ n r, B' n r = true) :
    (∀ (n : Int) (r : Value), (B n r && c) = true) ↔ ∀ (n : Int) (r : Value), (B' n r && c') = true := by
  subst hc
  have key : ∀ B : Int → Value → Bool,
      (∀ (n : Int) (r : Value), (B n r && c) = true) ↔ (∀ n r, B n r = true) ∧ c = true :=
    fun B => ⟨fun h => ⟨fun n r => (Bool.and_eq_true _ _ ▸ h n r).1,
      (Bool.and_eq_true _ _ ▸ h 0 (.BoolV true)).2⟩,
      fun ⟨h1, h2⟩ n r => by simp only [h1 n r, h2, Bool.and_self]⟩
  rw [key, key, hB]

open Classical in
/-- Termination of evaluations with the same results but running out of fuel. -/
theorem terminates_iff {g g' : Int → Result Value}
    (hg : ∀ r, r ≠ .OutOfFuel → ((∃ n, g n = r) ↔ ∃ n, g' n = r)) :
    (∃ n, (!(decide (g n = .OutOfFuel))) = true) ↔ ∃ n, (!(decide (g' n = .OutOfFuel))) = true := by
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (hg _ hn).1 ⟨n, rfl⟩
    exact ⟨m, hm ▸ hn⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (hg _ hn).2 ⟨n, rfl⟩
    exact ⟨m, hm ▸ hn⟩

section
variable (hag : AgreeVia O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
    (SClosure QEquiv.SQ (Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A)) qa qa')
  {env : Env}
include hag

theorem holds_ask (h : HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) :
    qa (.holds (.Program fs cs ss is eq ft) env e) = qa' (.holds (.Program fs cs ss is' eq ft) env e) :=
  hag.asks (r := .holds _ env e) ⟨rfl, h⟩

theorem fails_ask (h : HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) :
    qa (.fails (.Program fs cs ss is eq ft) env e) = qa' (.fails (.Program fs cs ss is' eq ft) env e) :=
  hag.asks (r := .fails _ env e) ⟨rfl, h⟩

theorem all_hold_alike : ∀ {es : List Expr},
    (∀ e ∈ es, HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) →
    all_hold_with O qa (.Program fs cs ss is eq ft) env es =
      all_hold_with O qa' (.Program fs cs ss is' eq ft) env es
  | [], _ => by simp only [all_hold_with]
  | e :: es, h => by
    simp only [all_hold_with, holds_ask hag (h e (.head _)),
      all_hold_alike fun a ha => h a (.tail _ ha)]

theorem all_fail_alike : ∀ {es : List Expr},
    (∀ e ∈ es, HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) →
    all_fail_with O qa (.Program fs cs ss is eq ft) env es =
      all_fail_with O qa' (.Program fs cs ss is' eq ft) env es
  | [], _ => by simp only [all_fail_with]
  | e :: es, h => by
    simp only [all_fail_with, fails_ask hag (h e (.head _)),
      all_fail_alike fun a ha => h a (.tail _ ha)]

theorem some_holds_alike : ∀ {es : List Expr},
    (∀ e ∈ es, HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) →
    some_holds_with O qa (.Program fs cs ss is eq ft) env es =
      some_holds_with O qa' (.Program fs cs ss is' eq ft) env es
  | [], _ => by simp only [some_holds_with]
  | e :: es, h => by
    simp only [some_holds_with, holds_ask hag (h e (.head _)), fails_ask hag (h e (.head _)),
      some_holds_alike fun a ha => h a (.tail _ ha)]

theorem some_fails_alike : ∀ {es : List Expr},
    (∀ e ∈ es, HoldC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env e) →
    some_fails_with O qa (.Program fs cs ss is eq ft) env es =
      some_fails_with O qa' (.Program fs cs ss is' eq ft) env es
  | [], _ => by simp only [some_fails_with]
  | e :: es, h => by
    simp only [some_fails_with, holds_ask hag (h e (.head _)), fails_ask hag (h e (.head _)),
      some_fails_alike fun a ha => h a (.tail _ ha)]

end

include hH hag in
/-- The definitions of the truth and the falsity of a proposition of the class read agreeing answers
alike. -/
theorem readsAlike_prop {env : Env} {t : Expr}
    (h : PropC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env t) :
    O.rhsWith qa (.prop_holds (.Program fs cs ss is eq ft) env t) =
        O.rhsWith qa' (.prop_holds (.Program fs cs ss is' eq ft) env t) ∧
      O.rhsWith qa (.prop_fails (.Program fs cs ss is eq ft) env t) =
        O.rhsWith qa' (.prop_fails (.Program fs cs ss is' eq ft) env t) := by
  cases h with
  | and_ h => simp only [Oracle.rhsWith]; exact ⟨all_hold_alike hag h, some_fails_alike hag h⟩
  | or_ h => simp only [Oracle.rhsWith]; exact ⟨some_holds_alike hag h, all_fail_alike hag h⟩
  | implies hl hr =>
    constructor <;> simp only [Oracle.rhsWith, holds_ask hag hl, holds_ask hag hr, fails_ask hag hl, fails_ask hag hr]
  | not_ h =>
    constructor <;> simp only [Oracle.rhsWith, holds_ask hag h, fails_ask hag h]
  | equals hl hr =>
    constructor <;> simp only [Oracle.rhsWith, holds_ask hag hl, holds_ask hag hr, fails_ask hag hl, fails_ask hag hr]
  | if_ hc ha hb =>
    constructor <;> simp only [Oracle.rhsWith, holds_ask hag hc, holds_ask hag ha, holds_ask hag hb, fails_ask hag hc,
      fails_ask hag ha, fails_ask hag hb]
  | @forall_ env ps body hps hT hb =>
    obtain ⟨tys, vars⟩ := env
    simp only [env_types, env_vars, capture] at hps hT hb
    have hpa : ∀ vs, TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP tys ps)) vs →
        qa (.params_have_types (.Program fs cs ss is eq ft)
          (.Env tys (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))) vs ps) =
        qa' (.params_have_types (.Program fs cs ss is' eq ft)
          (.Env tys (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))) vs ps) :=
      fun vs hvs => hag.asks (r := .params_have_types _ _ vs ps) ⟨rfl, hps, hvs⟩
    have hpf : ∀ vs, ¬TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP tys ps)) vs →
        qa (.params_have_types (.Program fs cs ss is eq ft)
          (.Env tys (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))) vs ps) = false ∧
        qa' (.params_have_types (.Program fs cs ss is' eq ft)
          (.Env tys (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))) vs ps) = false :=
      fun vs hvs => hag.false (hH.params_false tys _ vs ps hT hvs)
    constructor
    · simp only [Oracle.rhsWith, capture]
      refine decide_eq_decide.mpr (forall_congr' fun vs => ?_)
      by_cases hvs : TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP tys ps)) vs
      · rw [hpa vs hvs]
        cases qa' (.params_have_types (.Program fs cs ss is' eq ft)
          (.Env tys (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vars))) vs ps) with
        | false => simp only [Bool.not_false, Bool.true_or]
        | true =>
          simp only [Bool.not_true, Bool.false_or]
          cases hbs : bind_all (param_ids ps) vs with
          | Stuck => exact Iff.rfl
          | OutOfFuel => exact Iff.rfl
          | Ok bs =>
            dsimp only
            obtain ⟨hev, hres⟩ := hb vs bs hvs hbs
            refine forall_and_const_iff ?_ (forall_ok_iff (fun r => hev qa qa' (.Ok r) (by simp))
              fun r n he => (holdable_alike hag (hres qa n r he)).1)
            cases ft with
            | PartialFunctions =>
              exact decide_eq_decide.mpr (terminates_iff fun r hr => hev qa qa' r hr)
            | TotalFunctions => exact holds_ask hag ⟨hev, hres⟩
      · obtain ⟨h1, h2⟩ := hpf vs hvs
        simp only [h1, h2, Bool.not_false, Bool.true_or]
    · simp only [Oracle.rhsWith, capture]
      refine decide_eq_decide.mpr (exists_congr fun vs => ?_)
      by_cases hvs : TCVLA A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP tys ps)) vs
      · rw [hpa vs hvs]
        cases hbs : bind_all (param_ids ps) vs with
        | Stuck => exact Iff.rfl
        | OutOfFuel => exact Iff.rfl
        | Ok bs =>
          dsimp only
          rw [fails_ask hag (hb vs bs hvs hbs)]
      · obtain ⟨h1, h2⟩ := hpf vs hvs
        simp only [h1, h2, Bool.false_and]

end

end Inox.Joined
