/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Adm
public import Inox.Joined.HeldTypes
public import Inox.Joined.HasTypeTcv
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
# The closures in the values of a type are admitted

A value that the semantics types (`has_type`) holds closures that it admits (`adm_of_has_type`), so the results of
functions of a type do (`apply_adm`). `resAdm_of` gives `ResAdm` of an oracle whose admitted functions are of their
types, or have results that hold only functions of types where the oracle admits each closure that checks.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

variable {O : Oracle} {P : Program}

theorem tcvl_mem : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs → ∀ T x, (T, x) ∈ Ts.zip xs → TCV O P T x
  | _, _, .nil => fun _ _ hm => by simp at hm
  | _, _, .cons h t => fun _ _ hm => by
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm; exact h
    · exact tcvl_mem t _ _ hm

theorem admL_of_forall₂ {tys : List TypeBinding} {env : Env} : ∀ {vs : List Value} {ts : List Ty},
    List.Forall₂ (fun v t => O.has_type P env v t = true) vs ts →
    TCVL O P (erase_all (Intended.resolveA tys ts)) vs →
    (∀ a ∈ vs, ∀ t, TCV O P (erase (Intended.resolveT tys t)) a → O.has_type P env a t = true →
      Adm O P (erase (Intended.resolveT tys t)) a) →
    ∀ T x, (T, x) ∈ (erase_all (Intended.resolveA tys ts)).zip vs → Adm O P T x
  | _, _, .nil, _, _ => fun _ _ hm => by simp at hm
  | _, _, .cons h hs, hc, ih => fun _ _ hm => by
    rw [Intended.resolveA] at hc hm
    cases hc with
    | cons c cs =>
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact ih _ List.mem_cons_self _ c h
      · exact admL_of_forall₂ hs cs (fun a ha => ih a (List.mem_cons_of_mem _ ha)) _ _ hm

theorem admL_of_sigmaTyped {tys : List TypeBinding} {B0 : Ty} :
    ∀ {env : Env} {vs : List Value} {ps : List Param}, env_types env = tys → Lowered.SigmaTyped O P env vs ps B0 →
      TCVL O P (append_types (erase_params (Intended.resolveP tys ps)) [erase (Intended.resolveT tys B0)]) vs →
      (∀ a ∈ vs, ∀ env' t, env_types env' = tys → TCV O P (erase (Intended.resolveT tys t)) a →
        O.has_type P env' a t = true → Adm O P (erase (Intended.resolveT tys t)) a) →
      ∀ T x, (T, x) ∈ (append_types (erase_params (Intended.resolveP tys ps))
        [erase (Intended.resolveT tys B0)]).zip vs → Adm O P T x
  | env, [v], [], he, h, hc, ih => fun _ _ hm => by
    rw [Intended.resolveP] at hc hm
    cases hc with
    | cons c _ =>
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact ih v List.mem_cons_self env B0 he c h
      · simp at hm
  | env, v :: vs, .Param x t :: ps, he, h, hc, ih => fun _ _ hm => by
    simp only [Lowered.SigmaTyped] at h
    rw [Intended.resolveP] at hc hm
    cases hc with
    | cons c cs =>
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm; exact ih v List.mem_cons_self env t he c h.1
      · exact admL_of_sigmaTyped (by rw [env_types_bind, he]) h.2 cs
          (fun a ha => ih a (List.mem_cons_of_mem _ ha)) _ _ hm
  | _, [], [], _, h, _, _ | _, _ :: _ :: _, [], _, h, _, _
  | _, [], .Param _ _ :: _, _, h, _, _ => by simp [Lowered.SigmaTyped] at h

theorem admL_of_paramsTyped {tenv : List TypeBinding} {σ : List (Id × Ty)} (hag : TyAgree σ tenv) :
    ∀ {env : Env} {vs : List Value} {ps : List Param}, env_types env = tenv → Lowered.ParamsTyped O P env vs ps →
      TCVL O P (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) vs →
      (∀ a ∈ vs, ∀ env' t, env_types env' = tenv → TCV O P (erase (Intended.resolveT tenv t)) a →
        O.has_type P env' a t = true → Adm O P (erase (Intended.resolveT tenv t)) a) →
      ∀ T x, (T, x) ∈ (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))).zip vs → Adm O P T x
  | _, [], [], _, _, _, _ => fun _ _ hm => by simp at hm
  | env, v :: vs, .Param x t :: ps, he, h, hc, ih => fun _ _ hm => by
    simp only [Lowered.ParamsTyped] at h
    simp only [param_types, List.map_cons, erase_all] at hc hm
    cases hc with
    | cons c cs =>
      rcases List.mem_cons.1 hm with hm | hm
      · cases hm
        have e := tyAgree_erase hag t
        rw [← e] at c ⊢
        exact ih v List.mem_cons_self env t he c h.1
      · exact admL_of_paramsTyped hag (by rw [env_types_bind, he]) h.2 cs
          (fun a ha => ih a (List.mem_cons_of_mem _ ha)) _ _ hm
  | _, [], _ :: _, _, h, _, _ | _, _ :: _, [], _, h, _, _ => by simp [Lowered.ParamsTyped] at h

/-- **The closures that a typed value holds in its data are admitted.** -/
theorem adm_of_has_type_sz (hO : O.Sound) (hTW : O.Answered) :
    ∀ n (v : Value), sizeOf v < n → ∀ m (env : Env) (T : Ty), sizeOf (env_types env) + sizeOf T < m →
      TCV O P (erase (Intended.resolveT (env_types env) T)) v → O.has_type P env v T = true →
      Adm O P (erase (Intended.resolveT (env_types env) T)) v := by
  have hR := Intended.soundRest_resolve_eq hO.toSoundRest
  have hRA := Intended.soundRest_resolve_all_eq hO.toSoundRest
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
  intro v hv m
  have IH : ∀ a, sizeOf a < sizeOf v → ∀ env T, TCV O P (erase (Intended.resolveT (env_types env) T)) a →
      O.has_type P env a T = true → Adm O P (erase (Intended.resolveT (env_types env) T)) a :=
    fun a ha env T hc h => ihn a (by omega) _ env T (Nat.lt_succ_self _) hc h
  induction m with
  | zero => intro env T h; omega
  | succ m ihm =>
  intro env T hm hc h
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType | BVType _ _
  | FPType _ _ =>
    unfold Intended.resolveT at hc ⊢
    cases hc with | base h => exact .base h
  | PropType => unfold Intended.resolveT; exact .prop
  | TypeParameter x =>
    cases hl : lookup_type (env_types env) x with
    | none =>
      rw [resolveT_tp_none hl] at hc ⊢
      cases hc with | base h => exact .base h
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      rw [has_type_tparam_bound hO hTW hl] at h
      rw [resolveT_tp_some hl] at hc ⊢
      have hs := lookup_type_size2 hl
      exact ihm (.Env uenv []) u (by show sizeOf uenv + sizeOf u < m; simp at hm; omega) hc h
  | TupleType ts =>
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp h
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    obtain ⟨_, e, hc⟩ := tcv_tuple hc
    cases e
    exact .tuple (tcvl_len' hc) (admL_of_forall₂ hvs hc fun a ha t c h => IH a
      (by have := List.sizeOf_lt_of_mem ha; simp; omega) env t c h)
  | SetType u =>
    obtain ⟨b, xs, rfl, -, hxs, -⟩ := (has_type_set hO hTW).mp h
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    cases hc with
    | base h => simp [baseV] at h
    | set hc =>
      exact .set fun x hx => IH x (by have := List.sizeOf_lt_of_mem hx; simp; omega) env u
        (tcve_iff.mp hc x hx) (hxs x hx)
  | BagType u =>
    obtain ⟨b, xs, rfl, -, hxs, -⟩ := (has_type_bag hO hTW).mp h
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    cases hc with
    | base h => simp [baseV] at h
    | bag hc =>
      exact .bag fun x k hx => IH x (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env u
        (tcvba_iff.mp hc x k hx) (hxs x k hx).2
  | MapType u w =>
    obtain ⟨kt, vt, xs, d, rfl, -, -, hd, hxs, -⟩ := (has_type_map hO hTW).mp h
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    cases hc with
    | base h => simp [baseV] at h
    | map hc hcd =>
      have hc := tcvm_iff.mp hc
      exact .map (fun a c hx => IH a (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env u
          (hc a c hx).1 (hxs a c hx).1)
        (fun a c hx => IH c (by have := List.sizeOf_lt_of_mem hx; simp at this ⊢; omega) env w
          (hc a c hx).2 (hxs a c hx).2) (IH d (by simp) env w hcd hd)
  | RefinementType y u p =>
    have h' := ((has_type_ref hO hTW).mp h).1
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    exact ihm env u (by simp at hm; omega) hc h'
  | FunctionType As B =>
    obtain ⟨ps, body, cenv, rfl, -, -, -, -, hadm⟩ := (has_type_fn hO hTW).mp h
    rw [hR] at hadm
    rw [← admitted_erase (t := erase _) (erase_erase _)] at hadm
    rw [Intended.resolveT] at hadm ⊢
    exact .fn hadm
  | «PiType» ps B =>
    obtain ⟨ps', body, cenv, rfl, -, -, -, -, hadm⟩ := (has_type_pi hO hTW).mp h
    rw [hR] at hadm
    rw [← admitted_erase (t := erase _) (erase_erase _)] at hadm
    rw [Intended.resolveT] at hadm ⊢
    exact .fn hadm
  | «SigmaType» ps B0 =>
    obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp h
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    obtain ⟨_, e, hc⟩ := tcv_tuple hc
    cases e
    exact .tuple (tcvl_len' hc) (admL_of_sigmaTyped rfl hvs hc fun a ha env' t he c h => by
      have := IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) env' t (by rw [he]; exact c) h
      rwa [he] at this)
  | «ADTType» s args =>
    cases P with
    | Program fs cs ss is fe ft =>
    obtain ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hc0, hs, htps, hp, -⟩ :=
      (Inox.Lowered.has_type_adt hO hTW).mp h
    rw [Intended.resolveT] at hc ⊢
    simp only [erase] at hc ⊢
    cases hc with
    | base h => simp [baseV] at h
    | adt hF hc =>
      have hF' := hF
      simp only [ctorTys, pCs, pSs, hc0, hs] at hF'
      split at hF'
      · cases hF'
        exact .adt hF (admL_of_paramsTyped (tyAgree_bind_resolve (env_types env) tparams args) rfl hp hc
          fun a ha env' t he c h => by
            have := IH a (by have := List.sizeOf_lt_of_mem ha; simp; omega) env' t (by rw [he]; exact c) h
            rwa [he] at this) trivial
      · cases hF'

/-- The closures that a value of a type holds are admitted. -/
theorem adm_of_has_type (hO : O.Sound) (hTW : O.Answered) {vars : List Binding} {T : Ty} {v : Value}
    (hc : TCV O P (erase T) v) (h : O.has_type P (.Env [] vars) v T = true) : Adm O P (erase T) v := by
  have := adm_of_has_type_sz hO hTW _ v (Nat.lt_succ_self _) _ (.Env [] vars) T (Nat.lt_succ_self _)
    (by simp only [env_types, Inox.QEquiv.resolveT_nil]; exact hc) h
  simpa only [env_types, Inox.QEquiv.resolveT_nil] using this

/-- Where the oracle admits each closure that checks at the types of functions that values of the type `T` may hold,
the values of `TCV` of this type hold closures that it admits. -/
theorem adm_of_held {T : Ty} {v : Value} (hc : TCV O P T v) (h : ∀ Ts U ps b e, Held P (.FunctionType Ts U) T →
    admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b e) = true →
      admitted O P (.FunctionType Ts U) (.ClosureV ps b e) = true) : Adm O P T v := by
  suffices ∀ n (v : Value), sizeOf v < n → ∀ T, TCV O P T v → (∀ Ts U ps b e, Held P (.FunctionType Ts U) T →
      admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b e) = true →
        admitted O P (.FunctionType Ts U) (.ClosureV ps b e) = true) →
      Adm O P T v from this _ v (Nat.lt_succ_self _) T hc h
  clear h hc T v
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ih =>
  intro v hv T hc
  suffices ∀ m (T : Ty), sizeOf T < m → TCV O P T v → (∀ Ts U ps b e, Held P (.FunctionType Ts U) T →
      admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b e) = true →
        admitted O P (.FunctionType Ts U) (.ClosureV ps b e) = true) →
      Adm O P T v from this _ T (Nat.lt_succ_self _) hc
  clear hc T
  intro m
  induction m with
  | zero => intro T h; omega
  | succ m ihm =>
  intro T hm hc h
  cases hc with
  | base h => exact .base h
  | tuple hc =>
    exact .tuple (tcvl_len' hc) fun T x hx => ih x (by
      have := List.sizeOf_lt_of_mem (List.of_mem_zip hx).2; simp at hv; omega) T (tcvl_mem hc _ _ hx)
      fun Ts U _ _ _ hh => h Ts U _ _ _ (.tuple (List.of_mem_zip hx).1 hh)
  | adt hF hc =>
    exact .adt hF (fun T x hx => ih x (by
      have := List.sizeOf_lt_of_mem (List.of_mem_zip hx).2; simp at hv; omega) T (tcvl_mem hc _ _ hx)
      fun Ts U _ _ _ hh => h Ts U _ _ _ (.adt hF (List.of_mem_zip hx).1 hh)) trivial
  | prop => exact .prop
  | set hc =>
    exact .set fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at hv; omega) _ (tcve_iff.mp hc x hx)
      fun Ts U _ _ _ hh => h Ts U _ _ _ (.set hh)
  | bag hc =>
    exact .bag fun x k hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at this hv; omega) _
      (tcvba_iff.mp hc x k hx) fun Ts U _ _ _ hh => h Ts U _ _ _ (.bag hh)
  | map hc hd =>
    have hc := tcvm_iff.mp hc
    exact .map (fun a c hx => ih a (by have := List.sizeOf_lt_of_mem hx; simp at this hv; omega) _ (hc a c hx).1
        fun Ts U _ _ _ hh => h Ts U _ _ _ (.key hh))
      (fun a c hx => ih c (by have := List.sizeOf_lt_of_mem hx; simp at this hv; omega) _ (hc a c hx).2
        fun Ts U _ _ _ hh => h Ts U _ _ _ (.val hh))
      (ih _ (by simp at hv; omega) _ hd fun Ts U _ _ _ hh => h Ts U _ _ _ (.val hh))
  | refine hc =>
    exact .refine (ihm _ (by simp at hm; omega) hc fun Ts U _ _ _ hh => h Ts U _ _ _ (.refine hh))
  | clo => rename_i hA; exact .fn (h _ _ _ _ _ (.fn rfl) hA.out)

/-- The values of literals of functions that the semantics admits whatever the oracle. -/
def litV : Value → Bool
  | .IntV _ | .BoolV _ | .UnitV => true
  | _ => false

theorem adm_lit {v : Value} (hv : litV v = true) {T : Ty} (h : TCV O P T v) : Adm O P T v := by
  suffices ∀ n (T : Ty), sizeOf T < n → TCV O P T v → Adm O P T v from this _ T (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intro T h; omega
  | succ n ih =>
    intro T hn h
    cases h with
    | base h => exact .base h
    | refine h => exact .refine (ih _ (by simp at hn; omega) h)
    | _ => simp [litV] at hv

/-- **The results of the functions that the semantics admits hold functions that it admits** (`ResAdm`), where each such
function has a constant body, has typed results at typed arguments, or has a type whose results only hold functions of
types where the oracle admits each closure that checks. -/
theorem resAdm_of (hO : O.Sound) (hTW : O.Answered)
    (h : ∀ Ts U f, admitted O P (.FunctionType Ts U) f = true → (∃ ps b e, f = .ClosureV ps b e ∧ inert_expr b = true) ∨
      (∀ vs, O.have_types P (.Env [] []) vs (erase_all Ts) = true → ∀ qa, O.ConsistentC qa → ∀ n r,
        apply_with O qa P true n f vs = .Ok r → O.has_type P (.Env [] []) r (erase U) = true) ∨
      ∀ ts u ps b e, Held P (.FunctionType ts u) (erase U) →
        admissible O P (O.lambdas P) (.FunctionType ts u) (.ClosureV ps b e) = true →
          admitted O P (.FunctionType ts u) (.ClosureV ps b e) = true) :
    ResAdm O P := by
  intro Ts U f vs hf hvs qa hqa n r hr hc
  rcases h Ts U f hf with ⟨ps, b, e, rfl, hb⟩ | h | h
  · obtain ⟨m, env, h⟩ := Inox.Typing.apply_with_ok_body hr
    refine adm_lit ?_ hc
    cases b <;> simp only [inert_expr, Bool.false_eq_true] at hb <;>
      simp only [eval_with, Result.Ok.injEq, reduceCtorEq] at h <;> subst h <;> rfl
  · have := adm_of_has_type hO hTW (vars := []) (T := erase U) (by rwa [erase_erase]) (h vs hvs qa hqa n r hr)
    rwa [erase_erase] at this
  · exact adm_of_held hc h

end Inox.Joined
