/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.MergeTyped
public import Inox.Joined.Domains
public import Inox.LocalTyping
public import Inox.ContainsFunction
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
# The calls of interpretations whose results hold no functions

`InputRead.CallsTyped` asks, under total functions, that the function values of a solution have results
of the types of their results at all arguments, refinements included, and so the function values that
these results hold. Where the interpretations of the uninterpreted functions have results that hold no
functions, at all arguments as closures check them, only the interpretations themselves are applied:

* `callsTyped_of_interps`: `CallsTyped` of no variables, where each interpretation, of a type of function
  values, has results that hold no functions and are of the type of its results;
* `callsTyped_merges`: so of interpretations that are merges of maps (`MergeTyped.mergesTypedCheck`),
  whose keys and values are of primitive types or type parameters, at any keys and values.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

/-! ## Values without functions -/

theorem mem_id_iff' {x : Id} : ∀ {xs : List Id}, mem_id x xs = true ↔ x ∈ xs
  | [] => by simp [mem_id]
  | y :: ys => by simp [mem_id, mem_id_iff']

/-- The values of the parameters hold no functions where these values hold none. -/
theorem paramPart_noFun : ∀ {E : Env} {ps : List Param} {vs : List Value} {E' : Env} {T' : Ty} {v' : Value},
    ParamPart E ps vs E' T' v' → any_contains_function vs = false → contains_function v' = false
  | _, _, _, _, _, _, .head, h => by
    simp only [any_contains_function, Bool.or_eq_false_iff] at h
    exact h.1
  | _, _, _, _, _, _, .tail hp, h => by
    simp only [any_contains_function, Bool.or_eq_false_iff] at h
    exact paramPart_noFun hp h.2

/-- The parts of a value that holds no functions hold none. -/
theorem part_noFun {cs : List Constructor} {ss : List ADTSort} {E E' : Env} {T T' : Ty} {v v' : Value}
    (hp : Part (fun _ _ vs => vs) cs ss E T v E' T' v') (h : contains_function v = false) :
    contains_function v' = false := by
  cases hp with
  | base => exact h
  | param _ => exact h
  | tuple _ hv =>
    simp only [contains_function] at h
    exact any_no_closure_iff.mp h _ (List.mem_of_getElem? hv)
  | sigma hp =>
    simp only [contains_function] at h
    exact paramPart_noFun hp h
  | elem hx =>
    simp only [contains_function] at h
    exact any_no_closure_iff.mp h _ hx
  | subset hs =>
    simp only [contains_function] at h ⊢
    exact any_no_closure_iff.mpr fun x hx => any_no_closure_iff.mp h x (hs.subset hx)
  | bagElem hx =>
    simp only [contains_function] at h
    exact any_no_closure_bag_iff.mp h _ _ hx
  | key hx =>
    simp only [contains_function, Bool.or_eq_false_iff] at h
    exact (any_no_closure_map_iff.mp h.1 _ _ hx).1
  | value hx =>
    simp only [contains_function, Bool.or_eq_false_iff] at h
    exact (any_no_closure_map_iff.mp h.1 _ _ hx).2
  | default =>
    simp only [contains_function, Bool.or_eq_false_iff] at h
    exact h.2
  | field _ _ hp =>
    simp only [contains_function] at h
    exact paramPart_noFun hp h

/-! ## Typings in environments that agree on the free variables of the type -/

theorem lookup_append_env_agree : ∀ {ids : List Id} {vs : List Value} {bs vars vars' : List Binding} {z : Id},
    bind_all ids vs = .Ok bs → (z ∉ ids → lookup_var vars z = lookup_var vars' z) →
      lookup_var (append_env bs vars) z = lookup_var (append_env bs vars') z
  | [], [], _, _, _, _, hb, h => by
    simp only [bind_all, Result.Ok.injEq] at hb
    subst hb
    exact h List.not_mem_nil
  | [], _ :: _, _, _, _, _, hb, _ => by simp [bind_all] at hb
  | _ :: _, [], _, _, _, _, hb, _ => by simp [bind_all] at hb
  | x :: ids, v :: vs, bs, vars, vars', z, hb, h => by
    rw [bind_all] at hb
    split at hb
    · next bs0 hb0 =>
      cases hb
      by_cases hzx : z = x
      · simp only [append_env, lookup_var, hzx, dite_true]
      · simp only [append_env, lookup_var, hzx, dite_false]
        exact lookup_append_env_agree hb0 fun hz => h (by simp [hzx, hz])
    · cases hb
    · cases hb

theorem has_type_fvT_agree {O : Oracle} (hTW : O.Answered) {P : Program} {tys : List TypeBinding}
    {v1 v2 : List Binding} {v : Value} {T : Ty}
    (h : ∀ z ∈ fvT T, lookup_var v1 z = lookup_var v2 z) :
    O.has_type P (.Env tys v1) v T = O.has_type P (.Env tys v2) v T := by
  have := hTW.respecting _ _ (Inox.Local.sq_has_type_agree (P := P) (v := v) (T := T) (tys := tys)
    (v1 := v1) (v2 := v2) fun z hz => h z (fvT_sound T hz))
  simpa only [Oracle.answer] using this

/-- The result of a function value of the type `T` at the arguments `xs` is of the type of its result in
the environment that `resultTy` gives, where the variables of the environment are those of none on the
free variables of `T`. -/
theorem resultAt_agree {O : Oracle} (hTW : O.Answered) {R : InputRead} {vs : List Binding} {T U : Ty}
    {xs : List Value} {r : Value} {E' : Env} (hag : ∀ z ∈ fvT T, lookup_var vs z = lookup_var [] z)
    (hT : resultTy (.Env [] vs) T xs = some (E', U)) (h : ResultAt O R T xs r) :
    O.has_type R.program E' r U = true := by
  match T, hT with
  | .FunctionType Ts U', hT =>
    simp only [resultTy, Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl⟩ := hT
    simp only [ResultAt] at h
    rw [has_type_fvT_agree hTW fun z hz => hag z (by simp [fvT, hz])]
    exact h
  | .PiType ps U', hT =>
    simp only [resultTy] at hT
    split at hT
    · next bs hbs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hT
      obtain ⟨rfl, rfl⟩ := hT
      simp only [ResultAt] at h
      rw [has_type_fvT_agree hTW fun z hz => lookup_append_env_agree hbs fun hn => hag z (by
        simp only [fvT, List.mem_append, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff]
        exact .inr ⟨hz, fun hm => hn (mem_id_iff'.mp hm)⟩)]
      exact h bs hbs
    · cases hT

/-! ## `CallsTyped` of interpretations whose results hold no functions -/

/-- **`CallsTyped` of no variables, where the interpretations have results without functions**: under
total functions, each interpretation of the input is of a type of function values, and at all arguments as
closures check them, its results hold no functions and are of the type of its results, refinements
included. Then the function values that `CallsTyped` speaks of are the interpretations themselves. -/
theorem callsTyped_of_interps {O : Oracle} (hTW : O.Answered) {R : InputRead} (bs : List Binding)
    (h : R.total = true → ∀ T v, R.InterpOf T v →
      ((∃ Ts U, T = .FunctionType Ts U) ∨ ∃ ps U, T = .PiType ps U) ∧
      ∀ xs n r, ArgsOfClo O R.program v xs → apply O R.program true n v xs = .Ok r →
        contains_function r = false ∧ ResultAt O R T xs r) :
    R.CallsTyped O 0 bs := by
  intro htot
  have key : ∀ E T v, Reached O R.program (R.Given 0 bs) E T v →
      (∃ vs, E = .Env [] vs ∧ (∀ z ∈ fvT T, lookup_var vs z = lookup_var [] z) ∧ R.InterpOf T v) ∨
        contains_function v = false := by
    intro E T v hr
    induction hr with
    | base h =>
      cases h with
      | code h => exact .inl ⟨[], rfl, fun _ _ => rfl, h⟩
      | var hx => simp at hx
    | agree _ hl ih =>
      rcases ih with ⟨vs, he, hag, hi⟩ | hc
      · cases he
        exact .inl ⟨_, rfl, fun z hz => (hl z hz).trans (hag z hz), hi⟩
      · exact .inr hc
    | @part E0 E1 T1 T2 v1 v2 _ hp ih =>
      rcases ih with ⟨vs, -, -, hi⟩ | hc
      · exfalso
        have hs := (h htot _ _ hi).1
        obtain ⟨f, tparams, T0, tps, ps, pts, r, b, -, -, -, -, hv⟩ := hi
        obtain ⟨a, b', e, rfl⟩ : ∃ a b' e, v1 = Value.ClosureV a b' e := by
          rw [hv]; exact ⟨_, _, _, rfl⟩
        rcases hs with ⟨Ts, U, rfl⟩ | ⟨qs, U, rfl⟩ <;> cases hp
      · exact .inr (part_noFun hp hc)
    | result _ _ hx ha ih =>
      rcases ih with ⟨vs, -, -, hi⟩ | hc
      · exact .inr ((h htot _ _ hi).2 _ _ _ hx ha).1
      · exfalso
        obtain ⟨ps, b, e, rfl, -⟩ := hx
        simp [contains_function] at hc
  intro E T v hr xs n r E' U hTU hx ha
  rcases key E T v hr with ⟨vs, rfl, hag, hi⟩ | hc
  · exact resultAt_agree hTW hag hTU ((h htot _ _ hi).2 _ _ _ hx ha).2
  · exfalso
    obtain ⟨ps, b, e, rfl, -⟩ := hx
    simp [contains_function] at hc

end Inox.Joined

namespace Inox.BagInput.MergeTyped

open Inox.Semantics Inox.Joined Inox.Simplified
open Classical

theorem noFun_map {okK okV : Value → Bool} (hk : ∀ v, okK v = true → contains_function v = false)
    (hv : ∀ v, okV v = true → contains_function v = false) :
    ∀ {es : List MapEntry}, (∀ e ∈ es, okK (ekey e) = true ∧ okV (eval' e) = true) →
      any_contains_function_map es = false
  | [], _ => rfl
  | .MapEntry a b :: es, h => by
    have h0 := h _ List.mem_cons_self
    simp only [ekey, eval'] at h0
    simp only [any_contains_function_map, hk _ h0.1, hv _ h0.2, Bool.or_false, Bool.false_or]
    exact noFun_map hk hv fun e he => h e (List.mem_cons_of_mem _ he)

section
variable (hO : O.Sound) {R : InputRead}
  {K V s : Ty} {okK okV okS : Value → Bool} {D : Value → Prop} {E : Value → Value → Prop}
  (hK : KeyEq O R.program R.ctors R.sorts K okK D E) (hV : ValEq O R.program V okV)
  (hs : BinderOk O R.program s okS D)
include hO hK hV hs

/-- The results of the merge, at all the arguments of the types of its parameters as closures check
them, are of the type of the result of the function, refinements included, and hold no functions, where
the values of the maps hold none and these are the arguments that the merge takes. -/
theorem results_merge
    (hst : ∀ v, TCV O R.program (.SetType K) v → setOkE K okK E v = true)
    (hmt : ∀ v, TCV O R.program (.MapType K V) v → mapOkE K V okK okV E v = true)
    (hVf : ∀ v, okV v = true → contains_function v = false)
    {x y m0 a0 b0 m a b : Id}
    (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) (hxy : x ≠ y) (hxm : x ≠ m0) (hxa : x ≠ a0)
    (hxb : x ≠ b0) (hym : y ≠ m0) (hya : y ≠ a0) (hyb : y ≠ b0) (hma0 : m0 ≠ a0) (hmb0 : m0 ≠ b0)
    (hab0 : a0 ≠ b0) {vs : List Value}
    (hargs : TCVL O R.program [.SetType K, .MapType K V, .MapType K V] vs) {n : Int} {r : Value}
    (happ : apply O R.program true n (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] [])) vs =
      .Ok r) :
    contains_function r = false ∧ ResultAt O R (mergeTy K V s x y m0 a0 b0) vs r := by
  cases hargs with | cons t1 hargs =>
  cases hargs with | cons t2 hargs =>
  cases hargs with | cons t3 hargs =>
  cases hargs
  have h0 := hst _ t1
  have h1 := hmt _ t2
  have h2 := hmt _ t3
  obtain ⟨base, ks, rfl⟩ := setOkE_shape h0
  obtain ⟨kt1, vt1, xs, d1, rfl⟩ := mapOkE_shape h1
  obtain ⟨kt2, vt2, ys, d2, rfl⟩ := mapOkE_shape h2
  obtain ⟨hks, hxs⟩ := keys_of_ok hK h0 h1
  obtain ⟨-, hys⟩ := keys_of_ok hK h0 h2
  rw [← apply_with_answer_eq, apply_merge hO hK (param_ids_mergeParams K V m a b) hma hmb hab hks
    hxs hys] at happ
  split at happ
  · cases happ
  cases happ
  refine ⟨?_, ?_⟩
  · obtain ⟨-, -, hd, he, -⟩ := mapOkE_spec (mapOkE_merge hK.equiv hK.dom_ok h0 h1 h2)
    simp only [contains_function, hVf _ hd, Bool.or_false]
    exact noFun_map (fun v hv => hK.noFun _ (hK.dom_ok _ hv)) hVf he
  intro bs hbs
  simp only [param_ids, bind_all, Result.Ok.injEq] at hbs
  subst hbs
  exact hO.det (det_refined hO hK hV hs hxy hxm hxa hxb hym hya hyb
    (by simp [append_env, lookup_var]) (by simp [append_env, lookup_var, Ne.symm hma0])
    (by simp [append_env, lookup_var, Ne.symm hmb0, Ne.symm hab0]) h0 h1 h2)
end

/-- The merges of keys and values of `mergeTcvOk`, at all the arguments of the types of their parameters
as closures check them, have results of the type of the result of the function, refinements included,
that hold no functions. -/
theorem mergeInterp_results (hO : O.Sound) {R : InputRead} {T : Ty} {wide : Ty → Bool}
    (hT : mergeTyOk wide (partialFns R.program) R.ctors R.sorts T = true) (hk : mergeTcvOk T = true)
    {m a b : Id} (hn : [m, a, b].Nodup) {xs : List Value} {n : Int} {r : Value}
    (hx : ArgsOfClo O R.program (interpClosure T [m, a, b] (mergeBody m a b)) xs)
    (ha : apply O R.program true n (interpClosure T [m, a, b] (mergeBody m a b)) xs = .Ok r) :
    contains_function r = false ∧ ResultAt O R T xs r := by
  obtain ⟨K, V, s, x, y, m0, a0, b0, rfl, hK, hV, hs, hn0⟩ := mergeTyOk_spec hT
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hn hn0
  obtain ⟨⟨hma, hmb⟩, hab⟩ := hn
  obtain ⟨⟨hxy, hxm, hxa, hxb⟩, ⟨hym, hya, hyb⟩, ⟨hma0, hmb0⟩, hab0⟩ := hn0
  have hK0 : keyTy K = true := by
    simp only [mergeTy, mergeTcvOk, Bool.and_eq_true] at hk
    cases K <;> simp_all [keyTy]
  have hV' : keyTy V = true := by simp only [mergeTy, mergeTcvOk, Bool.and_eq_true] at hk; exact hk.1
  rw [interpClosure_merge (erase_key hK0) (erase_key hV')] at hx ha
  obtain ⟨okS, hs'⟩ : ∃ okS, BinderOk O R.program s okS (fun v => kindOk K v = true) := by
    simp only [mergeBinderTy, Bool.and_eq_true, Bool.or_eq_true] at hs
    rcases hs with ⟨⟨hs1, -⟩, hs2⟩ | hs
    · exact ⟨_, binderOk_key hO hs1 hs2⟩
    · cases tyBeq_eq _ _ hs
      exact ⟨_, binderOk_self (keyEq_key hO (cs := R.ctors) (ss := R.sorts) hK0)⟩
  have hk' : ∀ v, kindOk K v = true → eq_prim v = true := by
    intro v hv
    simp only [mergeTy, mergeTcvOk, Bool.and_eq_true] at hk
    cases K <;> simp at hk <;> cases v <;> simp_all [kindOk, eq_prim]
  obtain ⟨ps, b', e, he, hargs⟩ := hx
  cases he
  simp only [env_types, Inox.Bridge.resolve_all_empty hO, mergeParams, param_types, erase_all, erase,
    erase_key hK0, erase_key hV'] at hargs
  exact results_merge hO (keyEq_key hO hK0) (valEq_key hO hV') hs'
    (fun v h => setOk_of_tcv hK0 hk' h) (fun v h => mapOk_of_tcv hK0 hV' hk' h)
    (fun v h => contains_function_kind (keyOk_kind hV' h))
    hma hmb hab hxy hxm hxa hxb hym hya hyb hma0 hmb0 hab0 hargs ha

/-- **The merges of `mergesTypedCheck` meet `CallsTyped`**, of no variables: under total functions, their
keys and values are of primitive types or type parameters (`mergeTcvOk`), so their results hold no
functions, and are of the type of the result of the function at all arguments as closures check them. -/
theorem callsTyped_merges (hO : O.Sound) (hTW : O.Answered) {R : InputRead} {is : List Interpretation}
    {wide : Ty → Bool} (h : mergesTypedCheck wide R is = true) (bs : List Binding) :
    InputRead.CallsTyped O { R with interps := is } 0 bs := by
  refine callsTyped_of_interps hTW bs fun htot T v hv => ?_
  obtain ⟨f, tparams, T0, tps, ps, pts, r, b, hf, hb, hl, rfl, rfl⟩ := hv
  simp only [mergesTypedCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hm, hT⟩ := h _ hb
  obtain ⟨m, a, c, rfl, rfl, hn⟩ := mergeInterpOk_spec hm
  have hT := hT _ hf
  simp only [bne_self_eq_false, hl, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hT
  have hT1 : mergeTyOk wide (partialFns ({ R with interps := is } : InputRead).program)
      ({ R with interps := is } : InputRead).ctors ({ R with interps := is } : InputRead).sorts
      (tyAt (tparams.zip tps) T0) = true := by
    rw [partialFns_program]; exact hT.1
  have hk : mergeTcvOk (tyAt (tparams.zip tps) T0) = true :=
    hT.2.resolve_left (by simpa using htot)
  refine ⟨?_, fun xs n r hx ha => mergeInterp_results hO hT1 hk hn hx ha⟩
  obtain ⟨K, V, s, x, y, m0, a0, b0, he, -⟩ := mergeTyOk_spec hT1
  exact .inr ⟨_, _, he.trans (mergeTy_eq _ _ _ _ _ _ _ _)⟩

end Inox.BagInput.MergeTyped
