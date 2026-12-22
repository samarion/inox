/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamTREval
import Inox.Joined.LamTCongr
import Inox.Joined.Admissible
import Inox.QEquiv
import Inox.MonoWith

/-!
# Evaluation with any answers keeps types

A body that type checks (`tcE`) in environments whose variables have related values (`TEnv`)
eventually has related values (`TR`) in both (`tr_congr`), for every oracle that gives its
functions that aren't questions as the semantics defines them (`Oracle.SoundRest`) and whose calls
are monotone in the fuel (`CallMono`). Evaluation
with the answers `qa` is evaluation with the oracle of these answers (`QEquiv.eval_with_eq`),
which is such an oracle whatever the answers are (`Oracle.soundRest_withAnswers`,
`callMono_withAnswers`): evaluation reads them only at the assumptions of propositions, which
evaluate their body or have no value.

So, with any answers, at every type:

* a body that type checks, in an environment whose variables have values of their types, has,
  where it has a value, a value of its type, related to itself by `TR` (`eval_with_tr`, and
  `eval_with_type_of` for the type check of `semantics.md`, `type_of`, with instances whose
  bodies type check, `instances_ok`);
* a function value of a function type applied to arguments of the types of its parameters has
  values of the type of its result (`apply_with_tr`), and so has a closure whose body type checks
  (`apply_with_type_of`), in particular with all the answers that agree with determination
  (`resAll_type_of`).

The answers need not be consistent. The values related to themselves are of the shape of their type
(`tr_valTy`), which doesn't read the oracle, so that the values of such a closure with all the
answers that agree with determination are of the shape of its type (`resAll_valTy`), and integers
or Booleans at the integer or Boolean type (`resAll_ofTy`).
-/

namespace Inox.Joined

open Inox.Semantics

/-! ## Values of type-checked closures, whatever the oracle -/

section
variable {O O' : Oracle} {P : Program}

mutual
/-- `TCV` doesn't read the oracle. -/
theorem tcv_oracle : ∀ {T : Ty} {v : Value}, TCV O P T v → TCV O' P T v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvl_oracle h)
  | _, _, .adt hF h hta => .adt hF (tcvl_oracle h) hta
  | _, _, .prop Γ hfv hval => .prop Γ hfv fun x T a hx ha => tcv_oracle (hval x T a hx ha)
  | _, _, .set h => .set (tcve_oracle h)
  | _, _, .bag h => .bag (tcvb_oracle h)
  | _, _, .map h hd => .map (tcvm_oracle h) (tcv_oracle hd)
  | _, _, .refine h => .refine (tcv_oracle h)
  | _, _, .clo GT hGT σ Γ hb hval hag => .clo GT hGT σ Γ hb (fun x T a hx ha => tcv_oracle (hval x T a hx ha)) hag
theorem tcvl_oracle : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs → TCVL O' P Ts xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_oracle h) (tcvl_oracle t)
theorem tcve_oracle : ∀ {T : Ty} {xs : List Value}, TCVE O P T xs → TCVE O' P T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_oracle h) (tcve_oracle t)
theorem tcvb_oracle : ∀ {T : Ty} {xs : List BagEntry}, TCVB O P T xs → TCVB O' P T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_oracle h) (tcvb_oracle t)
theorem tcvm_oracle : ∀ {K V : Ty} {xs : List MapEntry}, TCVM O P K V xs → TCVM O' P K V xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hv t => .cons (tcv_oracle h) (tcv_oracle hv) (tcvm_oracle t)
end

/-- Variables of `Γ` with values of `TCV` at their erased types relate their environment to
itself. -/
theorem tenv_of_tcv {Γ : List (Id × Ty)} {vs : List Binding}
    (h : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a) :
    TEnv O' P Γ vs vs :=
  ⟨fun _ _ _ _ ha => by simp [ha],
    fun x T a a' hx ha ha' => by
      rw [ha] at ha'; cases ha'; exact tcv_tr (tcv_oracle (h x T a hx ha)),
    fun _ _ _ h => h⟩

end

/-! ## Evaluation with any answers -/

section
variable {O : Oracle} {P : Program}

/-- The calls of the oracle of any answers are monotone in the fuel, where those of the oracle are:
they are its calls with these answers. -/
theorem callMono_withAnswers (hO : O.Sound) (qa : Question → Bool) :
    CallMono (O.withAnswers qa) P := fun g _ _ hnm f tps tenv vs => by
  rw [← Inox.QEquiv.call_with_eq]
  exact Inox.BridgeWith.call_mono_all hO hnm f tps tenv vs

/-- A body that type checks, in an environment whose variables have values of their types (related
to themselves), has with any answers, where it has a value, a value of its type: related to itself
by `TR`, of the oracle of these answers. -/
theorem eval_with_tr (hO : O.Sound) (qa : Question → Bool)
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    {T : Ty} (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) {tys : List TypeBinding}
    {vs : List Binding} (hE : TEnv (O.withAnswers qa) P Γ vs vs) (hag : TyAgree σ tys) {n : Int}
    {v : Value} (hv : eval_with O qa P true n (.Env tys vs) e = .Ok v) :
    TR (O.withAnswers qa) P (erase T) v v := by
  have hS := Oracle.soundRest_withAnswers hO.toSoundRest qa
  have hv' := hv
  rw [Inox.QEquiv.eval_with_eq] at hv'
  obtain ⟨N, w, hvw, hN⟩ := tr_congr hS (callMono_withAnswers hO qa) n GT hGT σ Γ e T tys vs vs hT hE hag v hv'
  have h1 : eval (O.withAnswers qa) P true (max N n) (.Env tys vs) e = .Ok w :=
    hN (max N n) (Int.le_max_left _ _)
  rw [← Inox.QEquiv.eval_with_eq] at h1
  have h2 := (Inox.BridgeWith.eval_mono_all hO (Int.le_max_right N n) e (.Env tys vs)).ok hv
  rw [h1] at h2
  cases h2
  exact hvw

/-- A function value of a function type, applied with any answers to arguments of the types of its
parameters, has values of the type of its result. -/
theorem apply_with_tr (hO : O.Sound) (qa : Question → Bool) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TR (O.withAnswers qa) P (.FunctionType Ts U) f f) {xs : List Value}
    (hxs : TRL (O.withAnswers qa) P Ts xs xs) {n : Int} {r : Value}
    (hr : apply_with O qa P true n f xs = .Ok r) :
    TR (O.withAnswers qa) P U r r := by
  have hS := Oracle.soundRest_withAnswers hO.toSoundRest qa
  have hr' := hr
  rw [Inox.QEquiv.apply_with_eq] at hr'
  obtain ⟨N, w, hrw, hN⟩ := tr_apply (fun _ => tr_congr hS (callMono_withAnswers hO qa) (n - 1)) hf hxs r hr'
  have h1 : apply (O.withAnswers qa) P true (max N n) f xs = .Ok w :=
    hN (max N n) (Int.le_max_left _ _)
  rw [← Inox.QEquiv.apply_with_eq] at h1
  have hw := Inox.BridgeWith.apply_ok_unique hO hr h1
  subst hw
  exact hrw

/-- `eval_with_tr` for the type check of `semantics.md`, with instances whose bodies type check, in
an environment whose variables have values that the semantics admits at their types (`TCV`, see
`tcv_of_admissible`). -/
theorem eval_with_type_of (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    {sub ctx : List Param} {e : Expr} {U : Ty} (hU : type_of P gt sub ctx e = some U)
    {tys : List TypeBinding} {vs : List Binding} (hag : TyAgree (ctxL sub) tys)
    (hE : ∀ x T a, ctx_type ctx x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
    (qa : Question → Bool) {n : Int} {v : Value}
    (hv : eval_with O qa P true n (.Env tys vs) e = .Ok v) :
    TR (O.withAnswers qa) P (erase U) v v := by
  obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
  rw [type_of_eq fs cs ss is eqs x gt _ e (Nat.lt_succ_self _)] at hU
  exact eval_with_tr hO qa (gtOk_of_instances_ok hgt) hU
    (tenv_of_tcv fun z T a hz ha => hE z T a (by rw [ctx_type_eq]; exact hz) ha) hag hv

/-- The variables of `ctx` have values related to themselves at their erased types by `TR` of the
oracle of the answers `qa`: values of `TCV` (`typedWith_of_tcv`), such as values that the semantics
admits at their types, and function values of integers and Booleans whose values with these answers
are integers and Booleans (`tr_withAnswers_ib`), such as the function values of the input. -/
def TypedWith (O : Oracle) (P : Program) (qa : Question → Bool) (ctx : List Param)
    (vs : List Binding) : Prop :=
  ∀ x T a, ctx_type ctx x = some T → lookup_var vs x = .Ok a →
    TR (O.withAnswers qa) P (erase T) a a

theorem typedWith_of_tcv {ctx : List Param} {vs : List Binding}
    (hE : ∀ x T a, ctx_type ctx x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
    (qa : Question → Bool) : TypedWith O P qa ctx vs :=
  fun x T a hx ha => tcv_tr (tcv_oracle (hE x T a hx ha))

theorem tenv_of_typedWith {qa : Question → Bool} {ctx : List Param} {vs : List Binding}
    (hE : TypedWith O P qa ctx vs) : TEnv (O.withAnswers qa) P (ctxL ctx) vs vs :=
  ⟨fun _ _ _ _ ha => by simp [ha],
    fun x T a a' hx ha ha' => by
      rw [ha] at ha'; cases ha'; exact hE x T a (by rw [ctx_type_eq]; exact hx) ha,
    fun _ _ _ h => h⟩

/-- A closure whose body type checks at `U` (`type_of`, at the types `ts` of its parameters, as
`value_type` types closures), with instances whose bodies type check, whose variables have values
of their types (`TypedWith`), applied with the answers `qa` to arguments of the erased types of its
parameters, has values of `U`. -/
theorem apply_with_type_of_tr (hO : O.Sound) {gt : List Instance}
    (hgt : instances_ok P gt gt = true) {sub ctx : List Param} {ps : List Param} {ts : List Ty}
    {b : Expr} {U : Ty}
    (hU : type_of P gt sub (append_params (zip_params (param_ids ps) ts) ctx) b = some U)
    {tys : List TypeBinding} {vs : List Binding} (hag : TyAgree (ctxL sub) tys)
    (qa : Question → Bool)
    (hE : TypedWith O P qa ctx vs) {xs : List Value}
    (hxs : TRL (O.withAnswers qa) P (erase_all ts) xs xs) {n : Int} {r : Value}
    (hr : apply_with O qa P true n (.ClosureV ps b (.Env tys vs)) xs = .Ok r) :
    TR (O.withAnswers qa) P (erase U) r r := by
  obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
  rw [type_of_eq fs cs ss is eqs x gt _ b (Nat.lt_succ_self _), ctxL_append, ctxL_zip] at hU
  rw [apply_with] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs hbs
    obtain ⟨bs', hbs', hE1⟩ := tenv_bind (tenv_of_typedWith hE) hxs hbs
    rw [hbs] at hbs'
    cases hbs'
    exact eval_with_tr hO qa (gtOk_of_instances_ok hgt) hU hE1 hag hr
  · cases hr
  · cases hr

/-- `apply_with_type_of_tr`, where the captured values and the arguments are of `TCV`. -/
theorem apply_with_type_of (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    {sub ctx : List Param} {ps : List Param} {ts : List Ty} {b : Expr} {U : Ty}
    (hU : type_of P gt sub (append_params (zip_params (param_ids ps) ts) ctx) b = some U)
    {tys : List TypeBinding} {vs : List Binding} (hag : TyAgree (ctxL sub) tys)
    (hE : ∀ x T a, ctx_type ctx x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
    {xs : List Value} (hxs : TCVL O P (erase_all ts) xs)
    (qa : Question → Bool) {n : Int} {r : Value}
    (hr : apply_with O qa P true n (.ClosureV ps b (.Env tys vs)) xs = .Ok r) :
    TR (O.withAnswers qa) P (erase U) r r :=
  apply_with_type_of_tr hO hgt hU hag qa (typedWith_of_tcv hE qa) (tcvl_tr (tcvl_oracle hxs)) hr

/-- `apply_with_type_of_tr`, with all the answers that agree with determination: the captured
values and the arguments need only be of their types with these answers. -/
theorem resAll_type_of_tr (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    {sub ctx : List Param} {ps : List Param} {ts : List Ty} {b : Expr} {U : Ty}
    (hU : type_of P gt sub (append_params (zip_params (param_ids ps) ts) ctx) b = some U)
    {tys : List TypeBinding} {vs : List Binding} (hag : TyAgree (ctxL sub) tys)
    (hE : ∀ qa, O.ConsistentC qa → TypedWith O P qa ctx vs) {xs : List Value}
    (hxs : ∀ qa, O.ConsistentC qa → TRL (O.withAnswers qa) P (erase_all ts) xs xs)
    {C : Value → Prop} (hC : ∀ qa r, TR (O.withAnswers qa) P (erase U) r r → C r) :
    ResAll O P (.ClosureV ps b (.Env tys vs)) xs C :=
  fun qa hqa _ r hr => hC qa r (apply_with_type_of_tr hO hgt hU hag qa (hE qa hqa) (hxs qa hqa) hr)

/-- `resAll_type_of_tr`, where the captured values and the arguments are of `TCV`. -/
theorem resAll_type_of (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    {sub ctx : List Param} {ps : List Param} {ts : List Ty} {b : Expr} {U : Ty}
    (hU : type_of P gt sub (append_params (zip_params (param_ids ps) ts) ctx) b = some U)
    {tys : List TypeBinding} {vs : List Binding} (hag : TyAgree (ctxL sub) tys)
    (hE : ∀ x T a, ctx_type ctx x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
    {xs : List Value} (hxs : TCVL O P (erase_all ts) xs) {C : Value → Prop}
    (hC : ∀ qa r, TR (O.withAnswers qa) P (erase U) r r → C r) :
    ResAll O P (.ClosureV ps b (.Env tys vs)) xs C :=
  resAll_type_of_tr hO hgt hU hag (fun qa _ => typedWith_of_tcv hE qa)
    (fun _ _ => tcvl_tr (tcvl_oracle hxs)) hC

/-! ## Captured function values -/

/-- A function value of the input is a value of `TCV` at its erased type: the semantics admits
it there. -/
theorem tcv_of_funPlain (hO : O.SoundRest) {R : InputRead} {T : Ty} {w : Value}
    (h : FunPlain O R T w) :
    TCV O R.program (erase T) w :=
  (tcv_of_admissible hO h.1).choose_spec.2

/-- A closure of parameters of integers and Booleans whose values with the answers `qa` at such
arguments are integers or Booleans of `U` is related to itself at its type by `TR` of the oracle of
these answers (see `ibf_of_funPlain`). -/
theorem tr_withAnswers_ib (hO : O.Sound) (qa : Question → Bool) {Ts : List Ty} {U : Ty}
    {w : Value} (hTs : ∀ T ∈ Ts, intOrBool T = true)
    (hw : ∃ ps b e, w = .ClosureV ps b e)
    (hF : ∀ n xs r, List.Forall₂ IBV Ts xs → apply_with O qa P true n w xs = .Ok r → IBV U r) :
    TR (O.withAnswers qa) P (.FunctionType Ts U) w w :=
  tr_fo_ib hTs (fun n xs r hxs hr => hF n xs r hxs (by rwa [Inox.QEquiv.apply_with_eq]))
    (fun n xs r _ hr => ⟨n, fun m hm => by
      rw [← Inox.QEquiv.apply_with_eq] at hr ⊢
      exact (Inox.BridgeWith.apply_mono_all hO hm w xs).ok hr⟩) hw hw

end

/-! ## Results of the shape of their types -/

section
variable {O : Oracle} {P : Program}

/-- `resAll_type_of` at every type: the values of the closure, with all the answers that agree with
determination, are of the shape of `U` (`valTy`, which doesn't read the oracle). -/
theorem resAll_valTy (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    {sub ctx : List Param} {ps : List Param} {ts : List Ty} {b : Expr} {U : Ty}
    (hU : type_of P gt sub (append_params (zip_params (param_ids ps) ts) ctx) b = some U)
    {tys : List TypeBinding} {vs : List Binding} (hag : TyAgree (ctxL sub) tys)
    (hE : ∀ x T a, ctx_type ctx x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
    {xs : List Value} (hxs : TCVL O P (erase_all ts) xs) :
    ResAll O P (.ClosureV ps b (.Env tys vs)) xs fun r => valTy (pCs P) (pSs P) (erase U) r = true :=
  resAll_type_of hO hgt hU hag hE hxs fun _ _ h => tr_valTy h

/-- A value related to itself at the integer or the Boolean type is a value of that type. -/
theorem ofTy_of_tr {T : Ty} (hT : intOrBool T = true) {v : Value} (h : TR O P T v v)
    (cs : List Constructor) (ss : List ADTSort) : Inox.Simplified.OfTy cs ss T v := by
  have hv := tr_valTy h
  cases T <;> simp [intOrBool] at hT <;> cases v <;> simp [valTy, baseV] at hv <;> constructor

/-- `resAll_type_of` where the type of the body is the integer or the Boolean type, up to its
refinements: the values of the closure are integers or Booleans of that type. -/
theorem resAll_ofTy (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    {sub ctx : List Param} {ps : List Param} {ts : List Ty} {b : Expr} {U : Ty}
    (hU : type_of P gt sub (append_params (zip_params (param_ids ps) ts) ctx) b = some (erase U))
    (hIB : intOrBool (baseTy U) = true) {tys : List TypeBinding} {vs : List Binding}
    (hag : TyAgree (ctxL sub) tys)
    (hE : ∀ x T a, ctx_type ctx x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
    {xs : List Value} (hxs : TCVL O P (erase_all ts) xs) (cs : List Constructor)
    (ss : List ADTSort) :
    ResAll O P (.ClosureV ps b (.Env tys vs)) xs (Inox.Simplified.OfTy cs ss (baseTy U)) := by
  have hB : erase (erase U) = baseTy U := by
    rw [erase_erase, erase_baseTy]
    revert hIB
    cases baseTy U <;> simp [intOrBool, erase]
  refine resAll_type_of hO hgt hU hag hE hxs fun _ r h => ?_
  rw [hB] at h
  exact ofTy_of_tr hIB h cs ss

/-- `resAll_ofTy`, where the captured values and the arguments need only be of their types with
the answers that agree with determination (`TypedWith`), such as function values of integers and
Booleans of the input (`tr_withAnswers_ib`). -/
theorem resAll_ofTy_tr (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    {sub ctx : List Param} {ps : List Param} {ts : List Ty} {b : Expr} {U : Ty}
    (hU : type_of P gt sub (append_params (zip_params (param_ids ps) ts) ctx) b = some (erase U))
    (hIB : intOrBool (baseTy U) = true) {tys : List TypeBinding} {vs : List Binding}
    (hag : TyAgree (ctxL sub) tys)
    (hE : ∀ qa, O.ConsistentC qa → TypedWith O P qa ctx vs) {xs : List Value}
    (hxs : ∀ qa, O.ConsistentC qa → TRL (O.withAnswers qa) P (erase_all ts) xs xs)
    (cs : List Constructor) (ss : List ADTSort) :
    ResAll O P (.ClosureV ps b (.Env tys vs)) xs (Inox.Simplified.OfTy cs ss (baseTy U)) := by
  have hB : erase (erase U) = baseTy U := by
    rw [erase_erase, erase_baseTy]
    revert hIB
    cases baseTy U <;> simp [intOrBool, erase]
  refine resAll_type_of_tr hO hgt hU hag hE hxs fun _ r h => ?_
  rw [hB] at h
  exact ofTy_of_tr hIB h cs ss

end

/-! ## Values of the types of integers, Booleans and sorts without type parameters -/

theorem esubst_mono (σ : Id → Option Ty) : ∀ {T : Ty}, monoTy T = true → esubst σ T = T
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .ADTType _ [], _ => rfl

theorem erase_mono : ∀ {T : Ty}, monoTy T = true → erase T = T
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .ADTType _ [], _ => rfl

mutual
/-- Where the sorts have no type parameters and fields of the integer, the Boolean or such sorts
(`MonoSorts`), a value of the shape of such a type (`valTy`) is a value of that type. -/
theorem ofTy_of_valTy {cs : List Constructor} {ss : List ADTSort} (hM : MonoSorts cs ss) :
    ∀ {T : Ty} {v : Value}, monoTy T = true → valTy cs ss T v = true →
      Inox.Simplified.OfTy cs ss T v
  | .IntegerType, v, _, h | .BooleanType, v, _, h => by
    cases v <;> simp [valTy, baseV] at h; constructor
  | .ADTType s [], .ADTV c t xs, _, h => by
    simp only [valTy, Bool.and_eq_true] at h
    obtain ⟨ht, h⟩ := h
    have ht : t = [] := by simpa using ht
    subst ht
    split at h
    · rename_i Fs heq
      unfold ctorTys at heq
      split at heq
      · rename_i c' s' fs nm tparams inv eq hc hs
        split at heq
        · rename_i hss
          simp only [Option.some.injEq] at heq
          subst heq
          have hss : s' = s := by simpa using hss
          subst hss
          obtain ⟨-, k0, fs0, hk⟩ := Inox.Simplified.lookup_ctor_mem hc
          cases hk
          obtain ⟨hfm, hsm⟩ := hM _ _ _ _ hc
          have htp := hsm _ _ _ _ hs
          subst htp
          have hnm := lookup_sort_name hs
          subst hnm
          refine .adt hc hs rfl ?_
          rw [List.zip_nil_left, Inox.Simplified.substParams_nil]
          exact ofTys_of_valTys hM hfm (by simpa only [List.zip_nil_left] using h)
        · cases heq
      · cases heq
    · simp at h
  | .ADTType _ [], .IntV _, _, h | .ADTType _ [], .BoolV _, _, h | .ADTType _ [], .UnitV, _, h
  | .ADTType _ [], .CharV _, _, h | .ADTType _ [], .RealV _ _, _, h
  | .ADTType _ [], .StringV _, _, h | .ADTType _ [], .BVV _ _ _, _, h
  | .ADTType _ [], .FPV _ _ _, _, h | .ADTType _ [], .RoundingModeV _, _, h
  | .ADTType _ [], .TupleV _, _, h | .ADTType _ [], .ClosureV _ _ _, _, h
  | .ADTType _ [], .SetV _ _, _, h | .ADTType _ [], .BagV _ _, _, h
  | .ADTType _ [], .MapV _ _ _ _, _, h | .ADTType _ [], .PropV _ _, _, h => by
    simp [valTy, baseV] at h
/-- `ofTy_of_valTy` of the fields of a constructor. -/
theorem ofTys_of_valTys {cs : List Constructor} {ss : List ADTSort} (hM : MonoSorts cs ss) :
    ∀ {fs : List Param} {xs : List Value}, (∀ f T, Param.Param f T ∈ fs → monoTy T = true) →
      valTys cs ss (erase_all ((param_types fs).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) xs
        = true → Inox.Simplified.OfTys cs ss fs xs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp [param_types, valTys] at h
  | .Param _ _ :: _, [], _, h => by simp [param_types, valTys] at h
  | .Param f T :: fs, x :: xs, hm, h => by
    simp only [param_types, List.map_cons, erase_all_cons, valTys, Bool.and_eq_true] at h
    have hT := hm f T List.mem_cons_self
    rw [esubst_mono _ hT, erase_mono hT] at h
    exact .cons (ofTy_of_valTy hM hT h.1)
      (ofTys_of_valTys hM (fun g U hg => hm g U (List.mem_cons_of_mem _ hg)) h.2)
end

section
variable {O : Oracle} {P : Program}

/-- `resAll_valTy` at a type of `monoTy`, up to its refinements, where the sorts are of
`MonoSorts`: the values of the closure are values of that type. -/
theorem resAll_ofTy_mono (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    (hM : MonoSorts (pCs P) (pSs P)) {sub ctx : List Param} {ps : List Param} {ts : List Ty}
    {b : Expr} {U : Ty}
    (hU : type_of P gt sub (append_params (zip_params (param_ids ps) ts) ctx) b = some (erase U))
    (hmono : monoTy (baseTy U) = true) {tys : List TypeBinding} {vs : List Binding}
    (hag : TyAgree (ctxL sub) tys)
    (hE : ∀ qa, O.ConsistentC qa → TypedWith O P qa ctx vs) {xs : List Value}
    (hxs : ∀ qa, O.ConsistentC qa → TRL (O.withAnswers qa) P (erase_all ts) xs xs) :
    ResAll O P (.ClosureV ps b (.Env tys vs)) xs
      (Inox.Simplified.OfTy (pCs P) (pSs P) (baseTy U)) := by
  have hB : erase (erase U) = baseTy U := by
    rw [erase_erase, erase_baseTy, erase_mono hmono]
  refine resAll_type_of_tr hO hgt hU hag hE hxs fun _ r h => ?_
  rw [hB] at h
  exact ofTy_of_valTy hM hmono (tr_valTy h)

end

/-! ## Function values of `fnTyOk`

`funTyped_of_has_type` lives here rather than in `Read.lean` so its `ctorsShape`/`fieldShape`
branch can obtain result typing from `tcv_of_admissible` and `apply_with_tr` using syntactic type preservation. -/

theorem erase_fieldShape {ss : List ADTSort} : ∀ {T : Ty}, fieldShape ss T = true →
    erase T = baseTy T
  | .IntegerType, _ | .BooleanType, _ | .ADTType _ [], _ => rfl
  | .RefinementType _ U _, h => by
    simp only [fieldShape] at h
    simp only [erase, baseTy]
    exact erase_fieldShape h

theorem esubst_fieldShape (σ : Id → Option Ty) {ss : List ADTSort} {T : Ty}
    (h : fieldShape ss T = true) : esubst σ T = baseTy T := by
  unfold esubst
  rw [erase_fieldShape h]
  rcases fieldShape_base h with he | he | ⟨_, he, _⟩ <;> rw [he] <;> rfl

theorem tcvl_fields_of {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    {vs : List Value}
    (ih : ∀ (v : Value) (T : Ty), v ∈ vs → fieldShape ss T = true →
      Inox.Simplified.OfTy cs ss T v → TCV O P (erase T) v) :
    ∀ (fs : List Param),
      (∀ f T, Param.Param f T ∈ fs → fieldShape ss T = true) →
      Inox.Simplified.OfTys cs ss fs vs →
      TCVL O P (erase_all ((param_types fs).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) vs := by
  induction vs with
  | nil =>
    intro fs _ h
    cases h
    exact .nil
  | cons v vs ihv =>
    intro fs hf h
    cases h with
    | cons h1 hr =>
      simp only [param_types, List.map_cons, erase_all_cons]
      have hT := hf _ _ (.head _)
      rw [esubst_fieldShape _ hT, ← erase_baseTy]
      exact .cons (ih v _ (.head _) hT h1)
        (ihv (fun w U hw => ih w U (.tail _ hw)) _ (fun f U hq => hf f U (.tail _ hq)) hr)

/-- A value of a type of `fieldShape`, as `OfTy` types it, is a value of `TCV` at its erasure. -/
theorem tcv_ofTy {O : Oracle} {R : InputRead} (hC : ctorsShape R.ctors R.sorts = true) :
    ∀ (k : Nat) (v : Value) (T : Ty), sizeOf v < k → fieldShape R.sorts T = true →
      Inox.Simplified.OfTy R.ctors R.sorts T v → TCV O R.program (erase T) v
  | 0, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, T, hk, hT, h => by
    have hb := ofTy_baseTy h
    rw [erase_fieldShape hT]
    rcases fieldShape_base hT with he | he | ⟨s, he, hs⟩ <;> rw [he] at hb ⊢
    · cases hb; exact .base rfl
    · cases hb; exact .base rfl
    · cases hb with
      | @adt c _ _ fs vs tparams _ _ hc hsl _ hvs _ hev =>
      cases tparams with
      | cons => simp [sortShape, hsl] at hs
      | nil =>
      subst hev
      have hfs : ∀ f T, Param.Param f T ∈ fs → fieldShape R.sorts T = true := by
        have hm := (Inox.Simplified.lookup_ctor_mem hc).1
        have := List.all_eq_true.mp hC _ hm
        simp only [hs, Bool.not_true, Bool.false_or, List.all_eq_true] at this
        intro f T hp
        exact this _ hp
      refine .adt (s := s) (tps := []) (c := c) (t := []) (xs := vs)
        (Fs := (param_types fs).map (esubst fun x => ([] : List (Id × Ty)).lookup x))
        (by simp [ctorTys, InputRead.program, pCs, pSs, hc, hsl]) ?_ rfl
      simp only [List.zip_nil_left, Inox.Simplified.substParams_nil] at hvs
      refine tcvl_fields_of (fun w U hw hU hwt => tcv_ofTy hC k w U ?_ hU hwt) fs hfs hvs
      have := List.sizeOf_lt_of_mem hw
      simp only [Value.ADTV.sizeOf_spec] at hk
      omega

theorem tcvl_ofTy {O : Oracle} {R : InputRead} (hC : ctorsShape R.ctors R.sorts = true) :
    ∀ {xs : List Value} {Ts : List Ty},
      List.Forall₂ (fun x T => Inox.Simplified.OfTy R.ctors R.sorts T x) xs Ts →
      (∀ T ∈ Ts, fieldShape R.sorts T = true) →
      TCVL O R.program (erase_all Ts) xs
  | [], [], .nil, _ => .nil
  | _ :: _, T :: _Ts, .cons h hs, hT =>
    .cons (tcv_ofTy hC _ _ T (Nat.lt_succ_self _) (hT T List.mem_cons_self) h)
      (tcvl_ofTy hC hs fun U hU => hT U (List.mem_cons_of_mem _ hU))

/-- The fields of a constructor, of types of `G` where the type parameters of `σ` are their types,
are values of `TCV` at the types without refinements of the fields. -/
theorem tcvl_params {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    {G : Ty → Prop} {σ : List (Id × Ty)} {vs : List Value}
    (ih : ∀ (v : Value) (T : Ty), v ∈ vs → G T → Inox.Simplified.OfTy cs ss T v → TCV O P T v) :
    ∀ (fs : List Param),
      (∀ f T, Param.Param f T ∈ fs → G (Inox.Simplified.substTy σ T) ∧
        erase (esubst (fun x => σ.lookup x) T) = Inox.Simplified.substTy σ T) →
      Inox.Simplified.OfTys cs ss (Inox.Simplified.substParams σ fs) vs →
      TCVL O P (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) vs := by
  induction vs with
  | nil =>
    intro fs _ h
    cases fs with
    | nil => exact .nil
    | cons p fs => cases p; simp only [Inox.Simplified.substParams] at h; cases h
  | cons v vs ihv =>
    intro fs hf h
    cases fs with
    | nil => simp only [Inox.Simplified.substParams] at h; cases h
    | cons p fs =>
    cases p with
    | Param f T =>
    simp only [Inox.Simplified.substParams] at h
    cases h with
    | cons h1 hr =>
    obtain ⟨hG, he⟩ := hf f T (.head _)
    simp only [param_types, List.map_cons, erase_all_cons]
    rw [he]
    exact .cons (ih v _ (.head _) hG h1)
      (ihv (fun w U hw => ih w U (.tail _ hw)) fs (fun g U hq => hf g U (.tail _ hq)) hr)

/-- The types of a class `G` of integers, Booleans and datatypes without refinements whose fields
are of `G` in turn: a value of one, as `OfTy` types it, is a value of `TCV` at it. -/
theorem tcv_ofTy_closed {O : Oracle} {R : InputRead} {G : Ty → Prop}
    (hG : ∀ T, G T → T = .IntegerType ∨ T = .BooleanType ∨ ∃ s tps, T = .ADTType s tps ∧
      erase_all tps = tps ∧ ∀ c fs tparams inv eq,  lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        lookup_sort R.sorts s = .Ok (.Sort s tparams inv eq) → tparams.length = tps.length →
        ∀ f U, Param.Param f U ∈ fs → G (Inox.Simplified.substTy (tparams.zip tps) U) ∧
          erase (esubst (fun x => (tparams.zip tps).lookup x) U) =
            Inox.Simplified.substTy (tparams.zip tps) U) :
    ∀ (k : Nat) (v : Value) (T : Ty), sizeOf v < k → G T →
      Inox.Simplified.OfTy R.ctors R.sorts T v → TCV O R.program T v
  | 0, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, T, hk, hT, h => by
    rcases hG T hT with rfl | rfl | ⟨s, tps, rfl, he, hf⟩
    · cases h; exact .base rfl
    · cases h; exact .base rfl
    · cases h with
      | @adt c _ _ fs vs tparams inv eq hc hs hl hvs vtps hev =>
      subst hev
      refine .adt (Fs := (param_types fs).map (esubst fun x => (tparams.zip tps).lookup x))
        (by simp [ctorTys, InputRead.program, pCs, pSs, hc, hs]) ?_ he
      refine tcvl_params (fun w U hw hU hwt => tcv_ofTy_closed hG k w U ?_ hU hwt) fs
        (hf c fs tparams inv eq hc hs hl) hvs
      have := List.sizeOf_lt_of_mem hw
      simp only [Value.ADTV.sizeOf_spec] at hk
      omega

theorem lookup_groundsOk {ss : List ADTSort} {a : Id} : ∀ {tps : List Id} {Gs : List Ty},
    tps.length = Gs.length → groundsOk ss Gs = true → a ∈ tps →
    ∃ G, (tps.zip Gs).lookup a = some G ∧ groundOk ss G = true
  | [], _, _, _, hm => by simp at hm
  | b :: tps, [], hl, _, _ => by simp at hl
  | b :: tps, G :: Gs, hl, hG, hm => by
    simp only [groundsOk, Bool.and_eq_true] at hG
    by_cases hab : a = b
    · subst hab; exact ⟨G, by simp, hG.1⟩
    · obtain ⟨G', h1, h2⟩ := lookup_groundsOk (tps := tps) (by simpa using hl) hG.2
        (by simpa [hab] using hm)
      have : (a == b) = false := by simpa using hab
      exact ⟨G', by simp [List.lookup, this, h1], h2⟩

mutual
/-- A type of a field of `fieldOk`, where the type parameters are types of `groundOk`, is one, and
`ctorTys` instantiates it as `OfTy` does. -/
theorem substTy_groundOk {ss : List ADTSort} {tps : List Id} {Gs : List Ty}
    (hl : tps.length = Gs.length) (hG : groundsOk ss Gs = true) :
    ∀ {F : Ty}, fieldOk ss tps F = true →
      groundOk ss (Inox.Simplified.substTy (tps.zip Gs) F) = true ∧
      esubst (fun x => (tps.zip Gs).lookup x) F = Inox.Simplified.substTy (tps.zip Gs) F
  | .IntegerType, _ | .BooleanType, _ => ⟨rfl, rfl⟩
  | .TypeParameter a, h => by
    simp only [fieldOk, decide_eq_true_eq] at h
    obtain ⟨G, h1, h2⟩ := lookup_groundsOk hl hG h
    simp [Inox.Simplified.substTy, esubst, erase, Inox.Local.tsubst, h1, h2]
  | .ADTType s args, h => by
    simp only [fieldOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := substTys_groundsOk hl hG h.2
    simp only [Inox.Simplified.substTy, groundOk, esubst, erase, Inox.Local.tsubst,
      Bool.and_eq_true, h3, h.1, h1, h2, and_self]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [fieldOk] at h
theorem substTys_groundsOk {ss : List ADTSort} {tps : List Id} {Gs : List Ty}
    (hl : tps.length = Gs.length) (hG : groundsOk ss Gs = true) :
    ∀ {Fs : List Ty}, fieldsOk ss tps Fs = true →
      groundsOk ss (Inox.Simplified.substTys (tps.zip Gs) Fs) = true ∧
      Inox.Local.tsubsts (fun x => (tps.zip Gs).lookup x) (erase_all Fs) =
        Inox.Simplified.substTys (tps.zip Gs) Fs ∧
      (Inox.Simplified.substTys (tps.zip Gs) Fs).length = Fs.length
  | [], _ => ⟨rfl, rfl, rfl⟩
  | F :: Fs, h => by
    simp only [fieldsOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := substTy_groundOk hl hG h.1
    obtain ⟨h3, h4, h5⟩ := substTys_groundsOk hl hG h.2
    simp only [esubst] at h2
    simp only [Inox.Simplified.substTys, groundsOk, erase_all, Inox.Local.tsubsts, h1, h2, h3, h4,
      List.length_cons, h5, Bool.and_self, and_self]
end

theorem tcv_groundOk {O : Oracle} {R : InputRead} (hC : ctorsPlainG R.ctors R.sorts = true)
    {v : Value} {T : Ty} (hT : groundOk R.sorts T = true)
    (h : Inox.Simplified.OfTy R.ctors R.sorts T v) : TCV O R.program T v := by
  refine tcv_ofTy_closed (G := fun T => groundOk R.sorts T = true) (fun T hT => ?_) _ v T
    (Nat.lt_succ_self _) hT h
  cases T with
  | IntegerType => exact .inl rfl
  | BooleanType => exact .inr (.inl rfl)
  | ADTType s tps =>
    simp only [groundOk, Bool.and_eq_true] at hT
    refine .inr (.inr ⟨s, tps, rfl, erase_all_ground _ _ hT.2, ?_⟩)
    intro c fs tparams inv eq hc hs hl f U hU
    have hf : fieldOk R.sorts tparams U = true := by
      have := List.all_eq_true.mp hC _ (Inox.Simplified.lookup_ctor_mem hc).1
      have hi := hT.1
      simp only [sortPlainG, hs] at hi
      split at hi <;> try cases hi
      next heq =>
      cases heq
      simp only [hs, List.all_eq_true] at this
      exact this _ hU
    obtain ⟨h1, h2⟩ := substTy_groundOk hl hT.2 hf
    exact ⟨h1, by rw [h2, erase_ground _ _ h1]⟩
  | _ => simp [groundOk] at hT

theorem tcv_fieldPlain {O : Oracle} {R : InputRead} (hC : ctorsPlain R.ctors R.sorts = true)
    {v : Value} {T : Ty} (hT : fieldPlain R.sorts T = true)
    (h : Inox.Simplified.OfTy R.ctors R.sorts T v) : TCV O R.program T v := by
  refine tcv_ofTy_closed (G := fun T => fieldPlain R.sorts T = true) (fun T hT => ?_) _ v T
    (Nat.lt_succ_self _) hT h
  cases T with
  | IntegerType => exact .inl rfl
  | BooleanType => exact .inr (.inl rfl)
  | ADTType s tps =>
    cases tps with
    | cons => simp [fieldPlain] at hT
    | nil =>
    simp only [fieldPlain] at hT
    refine .inr (.inr ⟨s, [], rfl, rfl, ?_⟩)
    intro c fs tparams inv eq hc hs hl f U hU
    have hf : fieldPlain R.sorts U = true := by
      have := List.all_eq_true.mp hC _ (Inox.Simplified.lookup_ctor_mem hc).1
      simp only [hT, Bool.not_true, Bool.false_or, List.all_eq_true] at this
      exact this _ hU
    rw [List.zip_nil_right, Inox.Simplified.substTy_nil]
    refine ⟨hf, ?_⟩
    cases U with
    | IntegerType | BooleanType => rfl
    | ADTType s' as =>
      cases as with
      | nil => rfl
      | cons => simp [fieldPlain] at hf
    | _ => simp [fieldPlain] at hf
  | _ => simp [fieldPlain] at hT

theorem tcv_argTyOk0 {O : Oracle} {R : InputRead} {v : Value} {T : Ty}
    (hT : argTyOk0 R.ctors R.sorts T = true)
    (h : Inox.Simplified.OfTy R.ctors R.sorts T v) : TCV O R.program T v := by
  cases T with
  | ADTType s tps =>
    cases tps with
    | nil =>
      simp only [argTyOk0, Bool.and_eq_true] at hT
      exact tcv_fieldPlain hT.2 (by simp [fieldPlain, hT.1]) h
    | cons a as =>
      simp only [argTyOk0, Bool.and_eq_true] at hT
      exact tcv_groundOk hT.2 hT.1 h
  | IntegerType | BooleanType | TypeParameter _ | RealType | CharType | UnitType | FPType _ _
  | RoundingModeType | StringType | BVType _ _ => cases h; exact .base (by simp [baseV])
  | _ => simp [argTyOk0] at hT

theorem tcvl_argTyOk0 {O : Oracle} {R : InputRead} : ∀ {vs : List Value} {Ts : List Ty},
    (∀ T ∈ Ts, argTyOk0 R.ctors R.sorts T = true) →
    Inox.Simplified.OfTys R.ctors R.sorts (Ts.map (Param.Param "")) vs → TCVL O R.program Ts vs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, T :: _, hT, h => by
    cases h with
    | cons h hr =>
    exact .cons (tcv_argTyOk0 (hT T List.mem_cons_self) h)
      (tcvl_argTyOk0 (fun U hU => hT U (List.mem_cons_of_mem _ hU)) hr)

theorem tcv_argTyOk {O : Oracle} {R : InputRead} {v : Value} {T : Ty}
    (hT : argTyOk R.ctors R.sorts T = true)
    (h : Inox.Simplified.OfTy R.ctors R.sorts T v) : TCV O R.program T v := by
  cases T with
  | TupleType Ts =>
    simp only [argTyOk, List.all_eq_true] at hT
    cases h with
    | tuple h => exact .tuple (tcvl_argTyOk0 hT h)
  | _ => exact tcv_argTyOk0 (by simpa [argTyOk] using hT) h

/-- An argument of a type of `argShapeOk`, as `ArgOf` gives it, is a value of `TCV` at the erasure
of the type. -/
theorem tcv_argOf {O : Oracle} (hO : O.SoundRest) {R : InputRead} {v : Value} {T : Ty}
    (hT : argShapeOk R.ctors R.sorts T = true) (h : ArgOf O R v T) :
    TCV O R.program (erase T) v := by
  by_cases hf : isFnTy T = true
  · obtain ⟨_, _, ht⟩ := tcv_of_admissible hO (h.2 hf).2
    rwa [erase_erase] at ht
  simp only [argShapeOk, Bool.or_eq_true, Bool.and_eq_true] at hT
  rcases hT with (hT | hT) | ⟨hC, hT⟩
  · have h1 := h.1
    cases T with
    | RefinementType y T0 q =>
      simp only [argTyOkR] at hT
      cases h1 with
      | refine h0 =>
      rw [erase, erase_arg hT]
      exact tcv_argTyOk hT h0
    | _ =>
      simp only [argTyOkR] at hT
      rw [erase_arg hT]
      exact tcv_argTyOk hT h1
  · exact absurd hT hf
  · exact tcv_ofTy hC _ v T (Nat.lt_succ_self _) hT h.1

theorem tcvl_argOf {O : Oracle} (hO : O.SoundRest) {R : InputRead} :
    ∀ {xs : List Value} {Ts : List Ty}, List.Forall₂ (ArgOf O R) xs Ts →
      (∀ T ∈ Ts, argShapeOk R.ctors R.sorts T = true) → TCVL O R.program (erase_all Ts) xs
  | [], [], .nil, _ => .nil
  | _ :: _, T :: _, .cons h hs, hT =>
    .cons (tcv_argOf hO (hT T List.mem_cons_self) h)
      (tcvl_argOf hO hs fun U hU => hT U (List.mem_cons_of_mem _ hU))

/-- `ofTy_of_tr` at the erasure of a type of `resTyOkS`. -/
theorem ofTy_of_trS {O : Oracle} {P : Program} {U : Ty} (hU : resTyOkS U = true) {v : Value}
    (h : TR O P (erase U) v v) (cs : List Constructor) (ss : List ADTSort) :
    Inox.Simplified.OfTy cs ss (baseTy U) v := by
  have hv := tr_valTy h
  rw [erase_baseTy] at hv
  unfold resTyOkS at hU
  split at hU
  · next he =>
    rw [he] at hv ⊢; cases v <;> simp [erase, valTy, baseV] at hv; exact .int _
  · next he =>
    rw [he] at hv ⊢; cases v <;> simp [erase, valTy, baseV] at hv; exact .bool _
  · next he =>
    rw [he] at hv ⊢; cases v <;> simp [erase, valTy, baseV] at hv; exact .fn
  · next he =>
    rw [he] at hv ⊢; cases v <;> simp [erase, valTy, baseV] at hv; exact .tparam _ _
  · cases hU

/-- A closure that type checks at the erasure of a type of function values of parameters `Ts` of
`argShapeOk` and a result `U` of `resTyOkS` has, on arguments of `ArgOf`, values of `U` as `OfTy`
types them, whether the functions of the input are partial or total. -/
theorem ofTy_apply_of_admissible {O : Oracle} (hO : O.Sound) {R : InputRead} {T : Ty}
    {Ts : List Ty} {U : Ty} {v : Value} (he : erase T = .FunctionType (erase_all Ts) (erase U))
    (hTs : ∀ A ∈ Ts, argShapeOk R.ctors R.sorts A = true) (hU : resTyOkS U = true)
    (hadm : admissible O R.program T v = true) {xs : List Value}
    (hxs : List.Forall₂ (ArgOf O R) xs Ts) {qa : Question → Bool} {n : Int} {r : Value}
    (ha : apply_with O qa R.program true n v xs = .Ok r) :
    Inox.Simplified.OfTy R.ctors R.sorts (baseTy U) r := by
  obtain ⟨_, _, htcv⟩ := tcv_of_admissible hO.toSoundRest hadm
  rw [he] at htcv
  exact ofTy_of_trS hU (apply_with_tr hO qa (tcv_tr (tcv_oracle htcv))
    (tcvl_tr (tcvl_oracle (tcvl_argOf hO.toSoundRest hxs hTs))) ha) _ _

/-- A function value that Inox gives a type of `fnTyOk` is of it as `FunTyped` types it. -/
theorem funTyped_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {T : Ty} {v : Value}
    (hT : fnTyOk R.total R.ctors R.sorts T = true) {E : List Binding}
    (h : O.has_type R.program (Env.Env [] E) v T = true) :
    FunTypedE O R E T v := by
  cases T <;> simp only [fnTyOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hT <;>
    try (cases hT; done)
  · next Ts U =>
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -, hadm⟩ := h
      simp only [env_types, Inox.Bridge.resolve_empty hO] at hadm
      rw [hTW.admitted] at hadm
      refine ⟨hadm, ⟨ps, b, e, rfl, hps⟩, fun xs hxs qa hqa n r ha => ?_⟩
      have F := fht_with hO hTW hf hqa ha
      simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO,
        Inox.Bridge.resolve_empty hO] at F
      rcases hT with (⟨hTs, hU⟩ | ⟨hTs, hU⟩) | ⟨⟨hM, hTs⟩, hU⟩
      · exact ⟨ofTy_resE hO hTW hU (F.1 (have_types_argOf hO hTW hxs hTs)),
          fun hht => F.2 hht⟩
      · exact ⟨ofTy_apply_of_admissible hO (by simp only [erase]) hTs hU hadm hxs ha,
          fun hht => F.2 hht⟩
      · have hr := F.1 (have_types_argOf hO hTW hxs hTs)
        rw [erase_baseTy] at hr
        refine ⟨?_, fun hht => F.2 hht⟩
        have he : erase (baseTy U) = baseTy U := erase_monoTy hU
        rw [he] at hr
        exact ofTy_of_has_type hO hTW (monoSorts_of hM) (sizeOf r + 1) r _ _ (by omega) hU hr
    | _ => simp at h
  · next qs U =>
    obtain ⟨hTs, hU⟩ := hT
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -, hadm⟩ := h
      simp only [env_types, Inox.Bridge.resolve_empty hO] at hadm
      rw [hTW.admitted] at hadm
      refine ⟨hadm, ⟨ps, b, e, rfl, hps⟩, fun xs hxs qa hqa n r ha => ?_⟩
      obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) xs (by
        rw [Inox.Simplified.param_ids_length, ← param_types_len, hxs.length_eq])
      exact ⟨ofTy_apply_of_admissible hO (by simp only [erase, erase_params_types]) hTs hU hadm hxs ha, fun hpt => ⟨bs, hbs, by
        have := (pht_with hO hTW hf hqa hbs ha).2 hpt
        simpa only [env_types, env_vars] using this⟩⟩
    | _ => simp at h

/-- The function values of the variables of the input, of their types as Inox types them, are of
them as `FunTyped` types them, where the types are of `fnTyOk` (`funTysOk`). -/
theorem funTyped_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : R.funTysOk = true) {E : Ty → List Binding} :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (Inox.Simplified.OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (E T)) v T = true ∧ isFnTy T = true)) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => (Inox.Simplified.OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] []) v T = true ∧ isFnTy T = false) ∨
      FunTypedE O R (E T) T v) vs
      (ps.map fun p => R.tyOf p.1 p.2)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (funTyped_vars hO hTW hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hR).1).2 (x, T)
      (hm (x, T) (by simp))
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hx
    rcases h with h | ⟨ht, hf⟩
    · exact .inl h
    · exact .inr (funTyped_of_has_type hO hTW (hx.resolve_left (by simp [hf])) ht)

end Inox.Joined
