/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HasTypeTcv
public import Inox.Joined.KeepsOf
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
# Values of types closed under the unfolding of the semantics

`tcv_of_has_type` asks `HasTyOk` of the type, which excludes the datatypes with an equality of
their own. `tcva_of_has_type_cl` asks instead that the type, resolved and erased, is of a predicate
`Q` that is closed under the components of types and the fields of datatypes (`TyClosed`), where
the datatypes with an equality of their own have one that evaluates (`EqEv`) at their type
arguments. `keeps_of_admissible_cl` is `keeps_of_admissible` for such a predicate.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The sorts of the program whose fields have an equality. -/
abbrev progEqS (P : Program) : List Id := eqSorts (pCs P) (pSs P) true

/-- A predicate on erased types, closed under their components and the fields of their datatypes,
that excludes propositions, bit-vectors of no width and floating-point numbers of an invalid
format, takes the elements of bags to have an equality, and the datatypes to be of the arity of
their sorts, with an equality that evaluates where they have one of their own. -/
structure TyClosed (P : Program) (Q : Ty → Prop) : Prop where
  prop : ¬ Q .PropType
  bv : ∀ a w, Q (.BVType a w) → HasTyOk (pSs P) (.BVType a w) = true
  fp : ∀ e s, Q (.FPType e s) → HasTyOk (pSs P) (.FPType e s) = true
  tuple : ∀ ts, Q (.TupleType ts) → ∀ t ∈ ts, Q t
  set : ∀ u, Q (.SetType u) → Q u
  bag : ∀ u, Q (.BagType u) → Q u ∧ eqTy (pSs P) (progEqS P) true u = true
  map : ∀ u w, Q (.MapType u w) → Q u ∧ Q w
  adt : ∀ s ts, Q (.ADTType s ts) → sortArityEq (pSs P) s ts = true ∧
    ∀ c Fs, ctorTys (pCs P) (pSs P) s ts c = some Fs →
      (∀ F ∈ Fs, Q (erase F)) ∧ (sortEq (pSs P) s = true → EqEv P s ts Fs)

section
variable {O : Oracle} {P : Program} {Q : Ty → Prop}

theorem tcvl_of_forall₂_cl {A : Ask} {tys : List TypeBinding} {env : Env} :
    ∀ {vs : List Value} {ts : List Ty},
      List.Forall₂ (fun v t => O.has_type P env v t = true) vs ts →
      (∀ R ∈ erase_all (Intended.resolveA tys ts), Q R) →
      (∀ a ∈ vs, ∀ t, Q (erase (Intended.resolveT tys t)) → O.has_type P env a t = true →
        TCVA A P (erase (Intended.resolveT tys t)) a) →
      TCVLA A P (erase_all (Intended.resolveA tys ts)) vs
  | _, _, .nil, _, _ => by rw [Intended.resolveA]; exact .nil
  | _, _, .cons h hs, hok, ih => by
    rw [Intended.resolveA] at hok ⊢
    simp only [erase_all, List.mem_cons, forall_eq_or_imp] at hok
    exact .cons (ih _ List.mem_cons_self _ hok.1 h)
      (tcvl_of_forall₂_cl hs hok.2 fun a ha => ih a (List.mem_cons_of_mem _ ha))

theorem tcvl_of_sigmaTyped_cl {A : Ask} {tys : List TypeBinding} {B0 : Ty} :
    ∀ {env : Env} {vs : List Value} {ps : List Param}, env_types env = tys →
      Lowered.SigmaTyped O P env vs ps B0 →
      (∀ R ∈ append_types (erase_params (Intended.resolveP tys ps))
        [erase (Intended.resolveT tys B0)], Q R) →
      (∀ a ∈ vs, ∀ env' t, env_types env' = tys → Q (erase (Intended.resolveT tys t)) →
        O.has_type P env' a t = true → TCVA A P (erase (Intended.resolveT tys t)) a) →
      TCVLA A P (append_types (erase_params (Intended.resolveP tys ps))
        [erase (Intended.resolveT tys B0)]) vs
  | env, [v], [], he, h, hq, ih => by
    rw [Intended.resolveP] at hq ⊢
    simp only [erase_params, append_types, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq] at hq
    exact .cons (ih v List.mem_cons_self env B0 he hq h) .nil
  | env, v :: vs, .Param x t :: ps, he, h, hq, ih => by
    simp only [Lowered.SigmaTyped] at h
    rw [Intended.resolveP] at hq ⊢
    simp only [erase_params, append_types, List.mem_cons, forall_eq_or_imp] at hq
    exact .cons (ih v List.mem_cons_self env t he hq.1 h.1)
      (tcvl_of_sigmaTyped_cl (by rw [env_types_bind, he]) h.2 hq.2
        fun a ha => ih a (List.mem_cons_of_mem _ ha))
  | _, [], [], _, h, _, _ | _, _ :: _ :: _, [], _, h, _, _
  | _, [], .Param _ _ :: _, _, h, _, _ => by simp [Lowered.SigmaTyped] at h

theorem tcvl_of_paramsTyped_cl {A : Ask} {tenv : List TypeBinding} {σ : List (Id × Ty)}
    (hag : TyAgree σ tenv) :
    ∀ {env : Env} {vs : List Value} {ps : List Param}, env_types env = tenv →
      Lowered.ParamsTyped O P env vs ps →
      (∀ t ∈ param_types ps, Q (erase (esubst (fun x => σ.lookup x) t))) →
      (∀ a ∈ vs, ∀ env' t, env_types env' = tenv → Q (erase (Intended.resolveT tenv t)) →
        O.has_type P env' a t = true → TCVA A P (erase (Intended.resolveT tenv t)) a) →
      TCVLA A P (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) vs
  | _, [], [], _, _, _, _ => by simp [param_types]; exact .nil
  | env, v :: vs, .Param x t :: ps, he, h, hq, ih => by
    simp only [Lowered.ParamsTyped] at h
    simp only [param_types, List.mem_cons, forall_eq_or_imp] at hq
    simp only [param_types, List.map_cons, erase_all]
    have := ih v List.mem_cons_self env t he (by rw [tyAgree_erase hag t]; exact hq.1) h.1
    rw [tyAgree_erase hag t] at this
    exact .cons this (tcvl_of_paramsTyped_cl hag (by rw [env_types_bind, he]) h.2 hq.2
      fun a ha => ih a (List.mem_cons_of_mem _ ha))
  | _, [], _ :: _, _, h, _, _ | _, _ :: _, [], _, h, _, _ => by simp [Lowered.ParamsTyped] at h

variable {A : Ask} [AdmitsCaptured A O P] [AsksData A O P] (hO : O.Sound) (hTW : O.Answered)
include hO hTW

/-- A value that the semantics types at a type whose resolution in the environment is, erased, of
a predicate closed under the unfolding of the semantics, is a value of `TCV` at the erasure of
the resolved type. -/
theorem tcva_of_has_type_cl (hQ : TyClosed P Q) :
    ∀ n (v : Value), sizeOf v < n → ∀ m (env : Env) (T : Ty),
      sizeOf (env_types env) + sizeOf T < m → Q (erase (Intended.resolveT (env_types env) T)) →
      O.has_type P env v T = true →
      TCVA A P (erase (Intended.resolveT (env_types env) T)) v := by
  have hR := Intended.soundRest_resolve_eq hO.toSoundRest
  have hRA := Intended.soundRest_resolve_all_eq hO.toSoundRest
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
  intro v hv m
  have IH : ∀ a, sizeOf a < sizeOf v → ∀ env T, Q (erase (Intended.resolveT (env_types env) T)) →
      O.has_type P env a T = true →
      TCVA A P (erase (Intended.resolveT (env_types env) T)) a :=
    fun a ha env T hT h => ihn a (by omega) _ env T (Nat.lt_succ_self _) hT h
  induction m with
  | zero => intro env T h; omega
  | succ m ihm =>
  intro env T hm hT h
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType =>
    rw [has_type_prim hO hTW (by simp)] at h
    unfold Intended.resolveT
    exact .base (baseV_of_hasTy (ss := pSs P) (h := h) rfl)
  | BVType a w =>
    rw [has_type_prim hO hTW (by simp)] at h
    unfold Intended.resolveT at hT ⊢
    exact .base (baseV_of_hasTy (hQ.bv a w hT) h)
  | FPType e s =>
    rw [has_type_prim hO hTW (by simp)] at h
    unfold Intended.resolveT at hT ⊢
    exact .base (baseV_of_hasTy (hQ.fp e s hT) h)
  | PropType =>
    unfold Intended.resolveT at hT
    exact absurd hT hQ.prop
  | TypeParameter x =>
    cases hl : lookup_type (env_types env) x with
    | none =>
      obtain ⟨i, rfl⟩ := (has_type_tparam_free hO hTW hl).mp h
      rw [resolveT_tp_none hl]
      exact .base (by simp [baseV])
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      rw [has_type_tparam_bound hO hTW hl] at h
      rw [resolveT_tp_some hl] at hT ⊢
      have hs := lookup_type_size2 hl
      exact ihm (.Env uenv []) u (by show sizeOf uenv + sizeOf u < m; simp at hm; omega) hT h
  | TupleType ts =>
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp h
    rw [Intended.resolveT] at hT ⊢
    simp only [erase] at hT ⊢
    exact .tuple (tcvl_of_forall₂_cl hvs (hQ.tuple _ hT) fun a ha t ht h => IH a
      (by have := List.sizeOf_lt_of_mem ha; simp; omega) env t ht h)
  | SetType u =>
    obtain ⟨b, xs, rfl, hb, hxs, fuel, hd⟩ := (has_type_set hO hTW).mp h
    rw [hR] at hb
    rw [Intended.resolveT] at hT ⊢
    simp only [erase] at hT ⊢
    have hu := hQ.set _ hT
    exact .set (hA := ⟨AsksData.out _ _ (by simp) (⟨fuel, hd⟩ : Ask.admitted O P (.SetType _) (.SetV _ _))⟩) (tcve_iff.mpr fun x hx => IH x
      (by have := List.sizeOf_lt_of_mem hx; simp; omega) env u hu (hxs x hx))
      (storedOk_iff.mpr ⟨by rw [erase_erase]; exact hb, prims_distinct_of_distinct_values hO hd⟩)
  | BagType u =>
    obtain ⟨b, xs, rfl, hb, hxs, fuel, hd⟩ := (has_type_bag hO hTW).mp h
    rw [hR] at hb
    rw [Intended.resolveT] at hT ⊢
    simp only [erase] at hT ⊢
    obtain ⟨hu, hbt⟩ := hQ.bag _ hT
    refine .bag (hA := ⟨AsksData.out _ _ (by simp)
      (⟨?_, fun x k hx => (hxs x k hx).1, fuel, hd⟩ : Ask.admitted O P (.BagType _) (.BagV _ _))⟩) (tcvba_iff.mpr fun x k hx => IH x
      (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env u hu (hxs x k hx).2)
      (by rw [erase_erase]; exact hb)
    rw [erase_erase]
    exact hbt
  | MapType u w =>
    obtain ⟨kt, vt, xs, d, rfl, hk, hvt, hd, hxs, fuel, hdv⟩ := (has_type_map hO hTW).mp h
    rw [hR] at hk hvt
    rw [Intended.resolveT] at hT ⊢
    simp only [erase] at hT ⊢
    obtain ⟨hu, hw⟩ := hQ.map _ _ hT
    refine .map (hA := ⟨AsksData.out _ _ (by simp) (⟨fuel, hdv⟩ : Ask.admitted O P (.MapType _ _) (.MapV _ _ _ _))⟩) (tcvm_iff.mpr fun a c hx => ⟨IH a
      (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env u hu (hxs a c hx).1,
      IH c (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env w hw
        (hxs a c hx).2⟩)
      (IH d (by simp) env w hw hd)
      ⟨storedOk_iff.mpr ⟨by rw [erase_erase]; exact hk, prims_distinct_of_distinct_values hO hdv⟩,
        by rw [erase_erase]; exact hvt⟩
  | RefinementType y u p =>
    have h' := ((has_type_ref hO hTW).mp h).1
    rw [Intended.resolveT] at hT ⊢
    simp only [erase] at hT ⊢
    exact ihm env u (by simp at hm; omega) hT h'
  | FunctionType As B =>
    obtain ⟨ps, body, cenv, rfl, -, -, -, -, hadm⟩ := (has_type_fn hO hTW).mp h
    have htcv := AdmitsCaptured.tcv (A := A) hO.toSoundRest hadm
    rw [hR] at htcv
    exact htcv
  | «PiType» ps B =>
    obtain ⟨ps', body, cenv, rfl, -, -, -, -, hadm⟩ := (has_type_pi hO hTW).mp h
    have htcv := AdmitsCaptured.tcv (A := A) hO.toSoundRest hadm
    rw [hR] at htcv
    exact htcv
  | «SigmaType» ps B0 =>
    obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp h
    rw [Intended.resolveT] at hT ⊢
    simp only [erase] at hT ⊢
    exact .tuple (tcvl_of_sigmaTyped_cl rfl hvs (hQ.tuple _ hT) fun a ha env' t he ht h => by
      have := IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) env' t (he ▸ ht) h
      rwa [he] at this)
  | «ADTType» s args =>
    cases P with
    | Program fs cs ss is fe ft =>
    obtain ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hc, hs, htps, hp, -⟩ :=
      (Inox.Lowered.has_type_adt hO hTW).mp h
    rw [Intended.resolveT] at hT
    simp only [erase] at hT
    obtain ⟨har, hfl⟩ := hQ.adt _ _ hT
    simp only [pSs, sortArityEq, hs, beq_iff_eq, erase_all_len, resolveA_length] at har
    rw [hRA] at htps
    subst htps
    rw [Intended.resolveT]
    simp only [erase]
    have hct : ctorTys cs ss s (erase_all (Intended.resolveA (env_types env) args)) c =
        some ((param_types fields).map (esubst fun x =>
          (tparams.zip (erase_all (Intended.resolveA (env_types env) args))).lookup x)) := by
      simp [ctorTys, hc, hs, erase_all_len, resolveA_length, har]
    obtain ⟨hF, heq⟩ := hfl c _ hct
    refine .adt (P := .Program fs cs ss is fe ft) (hA := ⟨by apply AdmitsCaptured.data (A := A) (O := O) (P := .Program fs cs ss is fe ft)⟩) hct ?_ heq rfl
    exact tcvl_of_paramsTyped_cl (tyAgree_bind_resolve (env_types env) tparams args) rfl hp
      (fun t ht => hF _ (List.mem_map_of_mem ht))
      fun a ha env' t he ht h => by
        have := IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) env' t (by rw [he]; exact ht) h
        rwa [he] at this

/-- `tcv_of_has_type_cl`, without type parameters bound. -/
theorem tcva_of_has_type_cl_nil (hQ : TyClosed P Q) {vars : List Binding} {v : Value} {T : Ty}
    (hT : Q (erase T)) (h : O.has_type P (.Env [] vars) v T = true) : TCVA A P (erase T) v := by
  have := tcva_of_has_type_cl (A := A) hO hTW hQ _ v (Nat.lt_succ_self _) _ (.Env [] vars) T
    (Nat.lt_succ_self _) (by rwa [show env_types (.Env [] vars) = [] from rfl,
      Inox.QEquiv.resolveT_nil]) h
  rwa [show env_types (.Env [] vars) = [] from rfl, Inox.QEquiv.resolveT_nil] at this

/-- `tcva_of_has_type_cl_nil`, for `TCV`. -/
theorem tcv_of_has_type_cl_nil [KeepsAdmitted O P] (hQ : TyClosed P Q) {vars : List Binding} {v : Value}
    {T : Ty} (hT : Q (erase T)) (h : O.has_type P (.Env [] vars) v T = true) : TCV O P (erase T) v :=
  tcva_of_has_type_cl_nil (A := .admitted O P) hO hTW hQ hT h

/-- The type checks of values in a program keep their values, of the types of a predicate closed
under the unfolding of the semantics, where evaluation makes admissible closures. -/
theorem keeps_of_admissible_cl (hD : DistinctEv O P) [EvalAdmits (.admissible O P) P]
    (hQ : TyClosed P Q) : Inox.Encoded.Keeps O P Q := by
  have hI : ∀ {T : Ty} {v : Value}, admissible O P (O.lambdas P) T v = true ↔
      TCVA (.admissible O P) P (erase T) v :=
    fun {_ _} => admissible_iff_tcad hD hO.toSoundRest (askChecked_admissible hD) (askEv_admissible hD)
  have := admitsCaptured_admissible hD
  exact ⟨fun t he hp vars v h => hI.2 (tcva_of_has_type_cl_nil (A := .admissible O P) hO hTW hQ
      (by rwa [he]) h),
    fun ts u f vs hf hv qa _ => admissible_apply hO hD ts u f vs hf hv qa⟩

end

end Inox.Joined
