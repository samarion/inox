/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.TypingOf
public import Inox.Joined.TypedEval
public import Inox.Joined.DeepDefs
public import Inox.Joined.Stored
public import Inox.Joined.Read
public import Inox.Joined.TypedTy
public import Inox.Joined.Up
public import Inox.CheckEquiv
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
# Values of a type are type-checked values

A value that the semantics types at `T` in an environment of the types `tys` (`has_type`) is one of
`TCV` at the erasure of `T` resolved in `tys` (`tcv_of_has_type`): the closures it holds at any
depth, which the semantics admits at their types, are type-checked closures (`tcv_of_admissible`),
and the other values are of the shapes that `TCV` describes.

The semantics checks less than `TCV` asks at some types, so the types are restricted
(`HasTyOk`): no type of propositions (`has_type` takes any proposition, of any free variables,
there), bit-vectors of a positive width and floating-point numbers of a valid format (`has_type`
doesn't check them, while `value_in_range` does), and data types of as many type arguments as
their sorts take type parameters (`has_type` binds them pairwise, while `ctorTys` checks the
arity). The types bound in `tys` (`HasTyEnv`) and the types of the fields of the constructors
(`HasTyFields`) are so restricted too. A data type whose sort has an equality of its own is a value of
`TCV` with the typing of this equality at its type arguments, which the semantics doesn't check: the
resolved type is asked to have it, at the data types that it reaches (`EqCov`). Types inside function types aren't: the closures there are
values of their types as the semantics admits them, whatever their types.

The proof is by induction on the size of the value, then on the size of the type and of the
environment of types, as a type parameter bound in `tys` is resolved in the environment of its
binding. The variables in scope are so values of `TCV` at their erased declared types (`declTy`):
those of the input under `InputSolution` (`declV_input`), and the parameters of quantifiers
(`declV_params`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

/-! ## Restricted types -/

theorem hasTysOk_mem {ss : List ADTSort} : ∀ {ts : List Ty}, HasTysOk ss ts = true →
    ∀ t ∈ ts, HasTyOk ss t = true
  | [], _, _, ht => by cases ht
  | t :: ts, h, u, hu => by
    simp only [HasTysOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact hasTysOk_mem h.2 u hu

theorem hasPsOk_mem {ss : List ADTSort} : ∀ {ps : List Param}, HasPsOk ss ps = true →
    ∀ T ∈ param_types ps, HasTyOk ss T = true
  | [], _, _, ht => by simp [param_types] at ht
  | .Param _ t :: ps, h, u, hu => by
    simp only [HasPsOk, Bool.and_eq_true] at h
    simp only [param_types, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact h.1
    · exact hasPsOk_mem h.2 u (by simpa [param_types] using hu)

theorem erase_mem_erase_all {t : Ty} : ∀ {ts : List Ty}, t ∈ ts → erase t ∈ erase_all ts
  | _ :: _, .head _ => by simp only [erase_all]; exact List.mem_cons_self
  | _ :: _, .tail _ h => by simp only [erase_all]; exact List.mem_cons_of_mem _ (erase_mem_erase_all h)

theorem erase_resolve_mem {tys : List TypeBinding} : ∀ {ts : List Ty} {t : Ty}, t ∈ ts →
    erase (Intended.resolveT tys t) ∈ erase_all (Intended.resolveA tys ts)
  | _ :: _, _, .head _ => by rw [Intended.resolveA]; simp only [erase_all]; exact List.mem_cons_self
  | _ :: _, _, .tail _ h => by
    rw [Intended.resolveA]; simp only [erase_all]; exact List.mem_cons_of_mem _ (erase_resolve_mem h)

theorem mem_append_types_right {u : Ty} {Us : List Ty} (h : u ∈ Us) :
    ∀ Ts : List Ty, u ∈ append_types Ts Us
  | [] => by simpa only [append_types] using h
  | _ :: Ts => by simp only [append_types]; exact List.mem_cons_of_mem _ (mem_append_types_right h Ts)

theorem erase_resolve_mem_params {tys : List TypeBinding} {Us : List Ty} :
    ∀ {ps : List Param} {t : Ty}, t ∈ param_types ps →
      erase (Intended.resolveT tys t) ∈ append_types (erase_params (Intended.resolveP tys ps)) Us
  | [], _, h => by simp [param_types] at h
  | .Param _ u :: ps, t, h => by
    rw [Intended.resolveP]
    simp only [param_types, List.mem_cons] at h
    simp only [erase_params, append_types]
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (erase_resolve_mem_params (by simpa [param_types] using h))

/-- The types bound in an environment of types, and in the environments of their bindings, are
of `HasTyOk`. -/
inductive HasTyEnv (ss : List ADTSort) : List TypeBinding → Prop where
  | nil : HasTyEnv ss []
  | cons {x : Id} {u : Ty} {uenv rest : List TypeBinding} (hu : HasTyOk ss u = true)
      (he : HasTyEnv ss uenv) (hr : HasTyEnv ss rest) :
      HasTyEnv ss (.TypeBinding x u uenv :: rest)

/-- The types of the fields of the constructors of the program are of `HasTyOk`. -/
def HasTyFields (P : Program) : Prop :=
  ∀ c c0 s fs, lookup_ctor (pCs P) c = .Ok (.Constructor c0 s fs) → HasPsOk (pSs P) fs = true

theorem hasTyEnv_lookup {ss : List ADTSort} :
    ∀ {tenv : List TypeBinding} {x y : Id} {u : Ty} {uenv : List TypeBinding}, HasTyEnv ss tenv →
      lookup_type tenv x = some (.TypeBinding y u uenv) → HasTyOk ss u = true ∧ HasTyEnv ss uenv
  | _, _, _, _, _, .nil, hl => by simp [lookup_type] at hl
  | _, _, _, _, _, .cons hu he hr, hl => by
    simp only [lookup_type] at hl
    split at hl
    · cases hl; exact ⟨hu, he⟩
    · exact hasTyEnv_lookup hr hl

theorem hasTyEnv_bind {ss : List ADTSort} {tys : List TypeBinding} (h : HasTyEnv ss tys) :
    ∀ (tparams : List Id) (args : List Ty), HasTysOk ss args = true →
      HasTyEnv ss (bind_types tparams args tys)
  | [], _, _ => by simp only [bind_types]; exact .nil
  | _ :: _, [], _ => by simp only [bind_types]; exact .nil
  | _ :: tparams, a :: args, ha => by
    simp only [HasTysOk, Bool.and_eq_true] at ha
    simp only [bind_types]
    exact .cons ha.1 h (hasTyEnv_bind h tparams args ha.2)

theorem resolveA_length (tys : List TypeBinding) : ∀ ts : List Ty,
    (Intended.resolveA tys ts).length = ts.length
  | [] => by rw [Intended.resolveA]
  | t :: ts => by rw [Intended.resolveA, List.length_cons, resolveA_length tys ts]; rfl

/-- The type arguments of a data type, resolved and erased, agree with the environment of types
that binds the type parameters of its sort to them. -/
theorem tyAgree_bind_resolve (tys : List TypeBinding) :
    ∀ (tparams : List Id) (args : List Ty),
      TyAgree (tparams.zip (erase_all (Intended.resolveA tys args))) (bind_types tparams args tys)
  | [], _ => fun x => by
    rw [resolveT_tp_none (by simp [bind_types, lookup_type]), esubst_tp]; rfl
  | _ :: _, [] => fun x => by
    rw [resolveT_tp_none (by simp [bind_types, lookup_type]), esubst_tp, Intended.resolveA]
    simp [erase_all]
  | y :: tparams, T :: args => fun x => by
    by_cases hx : x = y
    · subst hx
      rw [resolveT_tp_some (y := x) (u := T) (uenv := tys) (by simp [bind_types, lookup_type]),
        esubst_tp, Intended.resolveA]
      simp [erase_all, erase_erase]
    · have ih := tyAgree_bind_resolve tys tparams args x
      have e1 : lookup_type (bind_types (y :: tparams) (T :: args) tys) x =
          lookup_type (bind_types tparams args tys) x := by
        simp [bind_types, lookup_type, hx]
      have e2 : Intended.resolveT (bind_types (y :: tparams) (T :: args) tys) (.TypeParameter x) =
          Intended.resolveT (bind_types tparams args tys) (.TypeParameter x) := by
        cases hl : lookup_type (bind_types tparams args tys) x with
        | none => rw [resolveT_tp_none (e1.trans hl), resolveT_tp_none hl]
        | some b =>
          cases b with
          | TypeBinding z u uenv => rw [resolveT_tp_some (e1.trans hl), resolveT_tp_some hl]
      have hb : (x == y) = false := by simpa using hx
      rw [e2, ih, esubst_tp, esubst_tp, Intended.resolveA]
      simp [erase_all, List.lookup_cons, hb]

/-! ## Primitive values and distinct elements -/

/-- A primitive value of a restricted primitive type is a value of `baseV` there. -/
theorem baseV_of_hasTy {ss : List ADTSort} {v : Value} {T : Ty} (hT : HasTyOk ss T = true)
    (h : prim_has_type v T = true) : baseV T v = true := by
  cases T <;> cases v <;>
    simp only [prim_has_type, baseV, value_in_range, HasTyOk, Bool.false_eq_true] at h hT ⊢
  all_goals first
    | exact h
    | (simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hT ⊢
       obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
       exact ⟨⟨rfl, rfl⟩, hT, h1, h2⟩)
    | (simp only [fp_bits_ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hT ⊢
       obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, h3⟩ := h
       exact ⟨⟨rfl, rfl⟩, ⟨hT, h1, h2⟩, h3.symm⟩)

theorem mem_value_false {v : Value} : ∀ {xs : List Value}, v ∉ xs → mem_value v xs = false
  | [], _ => rfl
  | y :: xs, h => by
    simp only [List.mem_cons, not_or] at h
    simp [mem_value, h.1, mem_value_false h.2]

/-- The equality of the semantics finds a value of `eq_prim` in a list, of any values, where it is
one of them. -/
theorem not_mem_of_set_contains' {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {v : Value} (hv : eq_prim v = true) :
    ∀ {xs : List Value}, O.set_contains P fuel xs v = .Ok false → v ∉ xs
  | [], _ => by simp
  | x :: xs, h => by
    rw [hO.set_contains] at h
    dsimp only at h
    have hvv : O.value_eq P fuel v v = .Ok true := by
      rw [hO.value_eq]; cases v <;> simp_all [eq_prim]
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · rw [← he, hvv] at h; simp at h
    · cases hq : O.value_eq P fuel x v with
      | Ok same =>
        rw [hq] at h
        cases same
        · exact not_mem_of_set_contains' hO hv (by simpa using h) hm
        · simp at h
      | Stuck => rw [hq] at h; cases h
      | OutOfFuel => rw [hq] at h; cases h

/-- Values that the semantics finds distinct are distinct where equality compares them as
values. -/
theorem prims_distinct_of_distinct_values {O : Oracle} (hO : O.Sound) {P : Program}
    {fuel : Int} : ∀ {xs : List Value}, distinct_values O P fuel xs = .Ok true →
      prims_distinct xs = true
  | [], _ => rfl
  | x :: xs, h => by
    unfold distinct_values at h
    simp only [prims_distinct, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    split at h
    · next hc =>
      refine ⟨Or.inl ?_, prims_distinct_of_distinct_values hO h⟩
      cases x <;> simp_all [contains_function, eq_prim]
    · split at h
      · next b hb =>
        split at h
        · cases h
        · have hb' : b = false := by simpa using ‹¬b = true›
          subst hb'
          refine ⟨?_, prims_distinct_of_distinct_values hO h⟩
          cases hp : eq_prim x
          · exact Or.inl rfl
          · have hx : contains_function x = false := by cases x <;> simp_all [contains_function, eq_prim]
            exact Or.inr (mem_value_false fun hm =>
              not_mem_of_set_contains' hO hp hb (mem_without_functions.mpr ⟨hm, hx⟩))
      · cases h
      · cases h

/-! ## Values of a type -/

section
variable {O : Oracle} {P : Program}

theorem tcvl_of_forall₂ {A : Ask} {tys : List TypeBinding} {env : Env} {Q : Ty → Prop} :
    ∀ {vs : List Value} {ts : List Ty},
      List.Forall₂ (fun v t => O.has_type P env v t = true) vs ts → (∀ t ∈ ts, Q t) →
      (∀ a ∈ vs, ∀ t, Q t → O.has_type P env a t = true →
        TCVA A P (erase (Intended.resolveT tys t)) a) →
      TCVLA A P (erase_all (Intended.resolveA tys ts)) vs
  | _, _, .nil, _, _ => by rw [Intended.resolveA]; exact .nil
  | _, _, .cons h hs, hok, ih => by
    rw [Intended.resolveA]
    exact .cons (ih _ List.mem_cons_self _ (hok _ List.mem_cons_self) h)
      (tcvl_of_forall₂ hs (fun t ht => hok t (List.mem_cons_of_mem _ ht))
        fun a ha => ih a (List.mem_cons_of_mem _ ha))

theorem env_types_bind (env : Env) (x : Id) (v : Value) :
    env_types (env_bind env x v) = env_types env := by
  cases env; rfl

theorem tcvl_of_sigmaTyped {A : Ask} {tys : List TypeBinding} {B0 : Ty} {Q : Ty → Prop} :
    ∀ {env : Env} {vs : List Value} {ps : List Param}, env_types env = tys →
      Lowered.SigmaTyped O P env vs ps B0 → (∀ t ∈ param_types ps, Q t) → Q B0 →
      (∀ a ∈ vs, ∀ env' t, env_types env' = tys → Q t →
        O.has_type P env' a t = true → TCVA A P (erase (Intended.resolveT tys t)) a) →
      TCVLA A P (append_types (erase_params (Intended.resolveP tys ps))
        [erase (Intended.resolveT tys B0)]) vs
  | env, [v], [], he, h, _, hto, ih => by
    rw [Intended.resolveP]
    exact .cons (ih v List.mem_cons_self env B0 he hto h) .nil
  | env, v :: vs, .Param x t :: ps, he, h, hps, hto, ih => by
    simp only [Lowered.SigmaTyped] at h
    rw [Intended.resolveP]
    exact .cons (ih v List.mem_cons_self env t he (hps t (by simp [param_types])) h.1)
      (tcvl_of_sigmaTyped (by rw [env_types_bind, he]) h.2
        (fun u hu => hps u (by simp only [param_types]; exact List.mem_cons_of_mem _ hu)) hto
        fun a ha => ih a (List.mem_cons_of_mem _ ha))
  | _, [], [], _, h, _, _, _ | _, _ :: _ :: _, [], _, h, _, _, _
  | _, [], .Param _ _ :: _, _, h, _, _, _ => by simp [Lowered.SigmaTyped] at h

theorem tcvl_of_paramsTyped {A : Ask} {tenv : List TypeBinding} {σ : List (Id × Ty)} (hag : TyAgree σ tenv)
    {Q : Ty → Prop} :
    ∀ {env : Env} {vs : List Value} {ps : List Param}, env_types env = tenv →
      Lowered.ParamsTyped O P env vs ps → (∀ t ∈ param_types ps, Q t) →
      (∀ a ∈ vs, ∀ env' t, env_types env' = tenv → Q t →
        O.has_type P env' a t = true → TCVA A P (erase (Intended.resolveT tenv t)) a) →
      TCVLA A P (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) vs
  | _, [], [], _, _, _, _ => by simp [param_types]; exact .nil
  | env, v :: vs, .Param x t :: ps, he, h, hps, ih => by
    simp only [Lowered.ParamsTyped] at h
    have := ih v List.mem_cons_self env t he (hps t (by simp [param_types])) h.1
    simp only [param_types, List.map_cons, erase_all]
    rw [tyAgree_erase hag t] at this
    exact .cons this (tcvl_of_paramsTyped hag (by rw [env_types_bind, he]) h.2
      (fun u hu => hps u (by simp only [param_types]; exact List.mem_cons_of_mem _ hu))
      fun a ha => ih a (List.mem_cons_of_mem _ ha))
  | _, [], _ :: _, _, h, _, _ | _, _ :: _, [], _, h, _, _ => by simp [Lowered.ParamsTyped] at h

variable [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.Answered)
include hO hTW

/-- A value that the semantics types at a restricted type, in an environment of restricted types,
is a value of `TCV` at the erasure of the type resolved in the environment, where the data types of
this type have the typing of their equalities (`EqCov`). -/
theorem tcv_of_has_type_sz (hF : HasTyFields P) :
    ∀ n (v : Value), sizeOf v < n → ∀ m (env : Env) (T : Ty),
      sizeOf (env_types env) + sizeOf T < m → HasTyEnv (pSs P) (env_types env) →
      HasTyOk (pSs P) T = true → EqCov P (erase (Intended.resolveT (env_types env) T)) →
      O.has_type P env v T = true →
      TCV O P (erase (Intended.resolveT (env_types env) T)) v := by
  have hR := Intended.soundRest_resolve_eq hO.toSoundRest
  have hRA := Intended.soundRest_resolve_all_eq hO.toSoundRest
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
  intro v hv m
  have IH : ∀ a, sizeOf a < sizeOf v → ∀ env T, HasTyEnv (pSs P) (env_types env) →
      HasTyOk (pSs P) T = true → EqCov P (erase (Intended.resolveT (env_types env) T)) →
      O.has_type P env a T = true →
      TCV O P (erase (Intended.resolveT (env_types env) T)) a :=
    fun a ha env T hE hT hQ h => ihn a (by omega) _ env T (Nat.lt_succ_self _) hE hT hQ h
  induction m with
  | zero => intro env T h; omega
  | succ m ihm =>
  intro env T hm hE hT hQ h
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType =>
    rw [has_type_prim hO hTW (by simp)] at h
    unfold Intended.resolveT
    exact .base (baseV_of_hasTy hT h)
  | BVType _ _ | FPType _ _ =>
    rw [has_type_prim hO hTW (by simp)] at h
    unfold Intended.resolveT
    exact .base (baseV_of_hasTy hT h)
  | PropType => simp [HasTyOk] at hT
  | TypeParameter x =>
    cases hl : lookup_type (env_types env) x with
    | none =>
      obtain ⟨i, rfl⟩ := (has_type_tparam_free hO hTW hl).mp h
      rw [resolveT_tp_none hl]
      exact .base (by simp [baseV])
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      rw [has_type_tparam_bound hO hTW hl] at h
      rw [resolveT_tp_some hl] at hQ ⊢
      obtain ⟨hu, hue⟩ := hasTyEnv_lookup hE hl
      have hs := lookup_type_size2 hl
      exact ihm (.Env uenv []) u (by show sizeOf uenv + sizeOf u < m; simp at hm; omega) hue hu hQ h
  | TupleType ts =>
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp h
    simp only [HasTyOk] at hT
    rw [Intended.resolveT] at hQ ⊢
    simp only [erase] at hQ ⊢
    exact .tuple (tcvl_of_forall₂ (Q := fun t => HasTyOk (pSs P) t = true ∧
        EqCov P (erase (Intended.resolveT (env_types env) t))) hvs
      (fun t ht => ⟨hasTysOk_mem hT t ht, hQ.tuple _ (erase_resolve_mem ht)⟩)
      fun a ha t ht h => IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) env t hE ht.1 ht.2 h)
  | SetType u =>
    obtain ⟨b, xs, rfl, hb, hxs, fuel, hd⟩ := (has_type_set hO hTW).mp h
    simp only [HasTyOk] at hT
    rw [hR] at hb
    rw [Intended.resolveT] at hQ ⊢
    simp only [erase] at hQ ⊢
    exact .set (hA := ⟨fuel, hd⟩) (tcve_iff.mpr fun x hx => IH x
      (by have := List.sizeOf_lt_of_mem hx; simp; omega) env u hE hT hQ.set (hxs x hx))
      (storedOk_iff.mpr ⟨by rw [erase_erase]; exact hb, prims_distinct_of_distinct_values hO hd⟩)
  | BagType u =>
    obtain ⟨b, xs, rfl, hb, hxs, fuel, hd⟩ := (has_type_bag hO hTW).mp h
    simp only [HasTyOk, Bool.and_eq_true] at hT
    rw [hR] at hb
    rw [Intended.resolveT] at hQ ⊢
    simp only [erase] at hQ ⊢
    refine .bag (hA := ⟨?_, fun x k hx => (hxs x k hx).1, fuel, hd⟩) (tcvba_iff.mpr fun x k hx => IH x
      (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env u hE hT.1 hQ.bag
        (hxs x k hx).2)
      (by rw [erase_erase]; exact hb)
    rw [erase_erase]; exact eqTy_of_bagTy _ _ hT.2
  | MapType u w =>
    obtain ⟨kt, vt, xs, d, rfl, hk, hvt, hd, hxs, fuel, hdv⟩ := (has_type_map hO hTW).mp h
    simp only [HasTyOk, Bool.and_eq_true] at hT
    rw [hR] at hk hvt
    rw [Intended.resolveT] at hQ ⊢
    simp only [erase] at hQ ⊢
    refine .map (hA := ⟨fuel, hdv⟩) (tcvm_iff.mpr fun a c hx => ⟨IH a
      (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env u hE hT.1 hQ.mapK
        (hxs a c hx).1,
      IH c (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env w hE hT.2 hQ.mapV
        (hxs a c hx).2⟩)
      (IH d (by simp) env w hE hT.2 hQ.mapV hd)
      ⟨storedOk_iff.mpr ⟨by rw [erase_erase]; exact hk, prims_distinct_of_distinct_values hO hdv⟩,
        by rw [erase_erase]; exact hvt⟩
  | RefinementType y u p =>
    have h' := ((has_type_ref hO hTW).mp h).1
    simp only [HasTyOk] at hT
    rw [Intended.resolveT] at hQ ⊢
    simp only [erase] at hQ ⊢
    exact ihm env u (by simp at hm; omega) hE hT hQ h'
  | FunctionType As B =>
    obtain ⟨ps, body, cenv, rfl, -, -, -, -, hadm⟩ := (has_type_fn hO hTW).mp h
    have htcv := AdmitsCaptured.tcv (A := .admitted O P) hO.toSoundRest hadm
    rw [hR] at htcv
    exact htcv
  | «PiType» ps B =>
    obtain ⟨ps', body, cenv, rfl, -, -, -, -, hadm⟩ := (has_type_pi hO hTW).mp h
    have htcv := AdmitsCaptured.tcv (A := .admitted O P) hO.toSoundRest hadm
    rw [hR] at htcv
    exact htcv
  | «SigmaType» ps B0 =>
    obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp h
    simp only [HasTyOk, Bool.and_eq_true] at hT
    rw [Intended.resolveT] at hQ ⊢
    simp only [erase] at hQ ⊢
    exact .tuple (tcvl_of_sigmaTyped (Q := fun t => HasTyOk (pSs P) t = true ∧
        EqCov P (erase (Intended.resolveT (env_types env) t))) rfl hvs
      (fun t ht => ⟨hasPsOk_mem hT.1 t ht, hQ.tuple _ (erase_resolve_mem_params ht)⟩)
      ⟨hT.2, hQ.tuple _ (mem_append_types_right List.mem_cons_self _)⟩
      fun a ha env' t he ht h => by
        have := IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) env' t (he ▸ hE) ht.1
          (he ▸ ht.2) h
        rwa [he] at this)
  | «ADTType» s args =>
    cases P with
    | Program fs cs ss is fe ft =>
    obtain ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hc, hs, htps, hp, -⟩ :=
      (Inox.Lowered.has_type_adt hO hTW).mp h
    simp only [HasTyOk, Bool.and_eq_true] at hT
    obtain ⟨har, hargs⟩ := hT
    simp only [pSs, sortArityEq, hs, beq_iff_eq] at har
    rw [hRA] at htps
    subst htps
    rw [Intended.resolveT] at hQ ⊢
    simp only [erase] at hQ ⊢
    have hct : ctorTys cs ss s (erase_all (Intended.resolveA (env_types env) args)) c =
        some ((param_types fields).map (esubst fun x =>
          (tparams.zip (erase_all (Intended.resolveA (env_types env) args))).lookup x)) := by
      simp [ctorTys, hc, hs, erase_all_len, resolveA_length, har]
    refine .adt (P := .Program fs cs ss is fe ft) hct ?_ (fun he => hQ.eqEv hct he) rfl
    have hfs := hF c c0 s fields hc
    have hE' : HasTyEnv ss (bind_types tparams args (env_types env)) :=
      hasTyEnv_bind hE tparams args hargs
    have hag := tyAgree_bind_resolve (env_types env) tparams args
    exact tcvl_of_paramsTyped (Q := fun t => HasTyOk ss t = true ∧
        EqCov (.Program fs cs ss is fe ft)
          (erase (Intended.resolveT (bind_types tparams args (env_types env)) t))) hag rfl hp
      (fun t ht => ⟨hasPsOk_mem hfs t ht, by
        rw [tyAgree_erase hag t]
        exact hQ.fields hct _ (erase_mem_erase_all (List.mem_map_of_mem ht))⟩)
      fun a ha env' t he ht h => by
        have := IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) env' t
          (by rw [he]; exact hE') ht.1 (by rw [he]; exact ht.2) h
        rwa [he] at this

/-- A value that the semantics types at a restricted type, in an environment of restricted types,
is a value of `TCV` at the erasure of the type resolved in the environment, where the data types of
this type have the typing of their equalities. -/
theorem tcv_of_has_type (hF : HasTyFields P) {tys : List TypeBinding} {vars : List Binding}
    {v : Value} {T : Ty} (hE : HasTyEnv (pSs P) tys) (hT : HasTyOk (pSs P) T = true)
    (hQ : EqCov P (erase (Intended.resolveT tys T)))
    (h : O.has_type P (.Env tys vars) v T = true) :
    TCV O P (erase (Intended.resolveT tys T)) v :=
  tcv_of_has_type_sz hO hTW hF _ v (Nat.lt_succ_self _) _ (.Env tys vars) T (Nat.lt_succ_self _)
    hE hT hQ h

/-- A value that the semantics types at a restricted type, without type parameters bound, is a
value of `TCV` at the erased type, where the data types of this type have the typing of their
equalities. -/
theorem tcv_of_has_type_nil (hF : HasTyFields P) {vars : List Binding} {v : Value} {T : Ty}
    (hT : HasTyOk (pSs P) T = true) (hQ : EqCov P (erase T))
    (h : O.has_type P (.Env [] vars) v T = true) :
    TCV O P (erase T) v := by
  have := tcv_of_has_type hO hTW hF .nil hT (by rwa [Inox.QEquiv.resolveT_nil]) h
  rwa [Inox.QEquiv.resolveT_nil] at this

end

/-! ## The declared types of the variables in scope -/

theorem hasTyFieldsB_ok {P : Program} (h : hasTyFieldsB P = true) : HasTyFields P := by
  intro c c0 s fs hl
  exact List.all_eq_true.mp h _ (Inox.Simplified.lookup_ctor_mem hl).1

/-- The declared types of the variables in scope where `ts` declares its variables under `Δ`, those
that `HasTyOk` restricts, and whose data types have the typing of their equalities (`eqCovB`): a
variable of `ts` of another type has none, and hides that of `Δ`. -/
def declTy (P : Program) (ts : List (Id × Ty)) (Δ : Id → Option Ty) (x : Id) : Option Ty :=
  match ts.lookup x with
  | some T => if hasTyFieldsB P && HasTyOk (pSs P) T && eqCovB P (erase T) then some T else none
  | none => Δ x

/-- The declared variables have values, of `TCV` at their erased declared types. -/
def DeclV (O : Oracle) (P : Program) (Δ : Id → Option Ty) (vars : List Binding) : Prop :=
  ∀ x T, Δ x = some T → ∃ a, lookup_var vars x = .Ok a ∧ TCV O P (erase T) a

theorem declV_none {O : Oracle} {P : Program} {vars : List Binding} :
    DeclV O P (fun _ => none) vars := fun _ _ h => by cases h

/-- Under `InputSolution`, the variables of the input are values of `TCV` at their declared types. -/
theorem declV_input {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    DeclV O R.program (declTy R.program (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) fun _ => none)
      bs := by
  intro x T hx
  unfold declTy at hx
  split at hx
  · next U hl =>
    split at hx
    · next hok =>
      cases hx
      simp only [Bool.and_eq_true] at hok
      obtain ⟨w, hw, hQ⟩ := bind_lookup_typed (Q := fun v T =>
          O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true)
        (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
        (by
          rw [List.map_map]
          exact h.1.imp fun _ _ hv => by rcases hv with hv | hv; exacts [hv.2.1, hv.1])
        x T hl
      refine ⟨w, hw, ?_⟩
      exact tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hok.1.1) hok.1.2 (eqCovB_ok hok.2) hQ
    · cases hx
  · cases hx

/-- The variables of parameters, with their declared types. -/
def declParams (ps : List Param) : List (Id × Ty) := ps.map fun | .Param x T => (x, T)

/-- Under quantified parameters that have values of their types, the variables in scope are values
of `TCV` at their declared types. -/
theorem declV_params {O : Oracle} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.Answered)
    {Δ : Id → Option Ty} {vars : List Binding} (hΔ : DeclV O P Δ vars) :
    ∀ {ps : List Param} {vs : List Value} {E : Env} {bs : List Binding}, env_types E = [] →
      O.params_have_types P E vs ps = true → bind_all (param_ids ps) vs = .Ok bs →
      DeclV O P (declTy P (declParams ps) Δ) (append_env bs vars)
  | [], vs, E, bs, _, _, hb, x, T, hx => by
    cases vs with
    | nil =>
      simp only [param_ids, bind_all, Result.Ok.injEq] at hb
      subst hb
      exact hΔ x T hx
    | cons => simp [param_ids, bind_all] at hb
  | .Param y U :: ps, [], _, _, _, _, hb, _, _, _ => by simp [param_ids, bind_all] at hb
  | .Param y U :: ps, v :: vs, .Env tys evs, bs, hE, hp, hb, x, T, hx => by
    have hp := (Lowered.params_have_types_iff hO hTW).mp hp
    simp only [env_types] at hE
    subst hE
    simp only [Lowered.ParamsTyped] at hp
    simp only [param_ids] at hb
    rw [bind_all] at hb
    split at hb
    · next bs0 hb0 =>
      cases hb
      simp only [append_env, lookup_var]
      by_cases hxy : x = y
      · subst hxy
        refine ⟨v, by simp only [dite_true], ?_⟩
        simp only [declTy, declParams, List.map_cons, List.lookup_cons_self] at hx
        split at hx
        · next hok =>
          cases hx
          simp only [Bool.and_eq_true] at hok
          exact tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hok.1.1) hok.1.2 (eqCovB_ok hok.2) hp.1
        · cases hx
      · simp only [hxy, dite_false]
        refine declV_params hO hTW hΔ (E := env_bind (.Env [] evs) y v) (by simp [env_bind, env_types])
          ((Lowered.params_have_types_iff hO hTW).mpr hp.2) hb0 x T ?_
        simpa only [declTy, declParams, List.map_cons, List.lookup_cons, beq_false_of_ne hxy] using hx
    · cases hb
    · cases hb

end Inox.Joined
