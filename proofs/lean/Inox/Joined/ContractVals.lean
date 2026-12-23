/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.AppResults
import Inox.Joined.LamTyped

/-!
# The functions of the input that have values, under total functions

Under total functions, the contracts of the input say that its functions have values at arguments of
the types of their parameters (`InputRead.ContractsHold`), recursive ones too: `contractVals` gives
them with these types, for the expressions that call them (`valuedIn`, `contractVals_ok`), and
`contractTys` with the types of their results, function values too, which the contracts say that the
values are of (`typedAs`, `contractTys_ok`). So does
the typing of a function value for its applications (`funs_of_typed`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Classes Inox.TypedTerms Inox.Extensional

/-- The types of parameters whose values Inox types as the closures that type check are typed: their
values hold no function values (`typed_of_tcv`). -/
def valTys (R : InputRead) (Ts : List Ty) : Bool :=
  ebeqs (erase_all Ts) Ts && Ts.all fun T => typedTy R.ctors R.sorts T && noFun T

/-- The functions of the input without type parameters that have values at arguments of the types
of their parameters, by their contracts, with these types. -/
def contractVals (R : InputRead) : List (Id × List Ty × List Ty) :=
  if R.total then R.contracts.filterMap fun d =>
    if d.tparams.isEmpty && valTys R (param_types d.ps) && contractOk R d [] then
      some (d.f, [], param_types d.ps)
    else none
  else []

/-- The functions of `contractVals` whose results are of types that mention no variables, with these
types. -/
def contractTys (R : InputRead) : List (Id × List Ty × List Ty × Ty) :=
  if R.total then R.contracts.filterMap fun d =>
    if d.tparams.isEmpty && valTys R (param_types d.ps) && contractOk R d [] &&
        sameClosed [] d.U d.U then
      some (d.f, [], param_types d.ps, d.U)
    else none
  else []

section
variable {O : Oracle} {R : InputRead}

theorem paramsTyped_of_valTys (hO : O.Sound) (hTW : O.TypingWF R.program) {ps : List Param}
    (h : valTys R (param_types ps) = true) {vs : List Value} (hvs : TCVL O R.program (param_types ps) vs)
    (E : List Binding) : ParamsTyped O R.program (.Env [] E) vs ps := by
  simp only [valTys, Bool.and_eq_true] at h
  exact paramsTyped_of_tcv hO hTW ⟨_, rfl⟩ hvs (fun _ hT => erased_mem (ebeqs_sound h.1) hT) h.2

/-- The value of a call of a function of `contractVals` at arguments of its types. -/
theorem contractVals_call [FunTyping] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hC : R.InterpsTyped O) (htot : R.total = true) {d : Contract} (hd : d ∈ R.contracts)
    (htp : d.tparams = []) (hps : valTys R (param_types d.ps) = true) (hok : contractOk R d [] = true)
    {tps : List Ty} {tys : List TypeBinding} (hθ : erase_all (Intended.resolveA tys tps) = [])
    {xs : List Value} (hxs : TCVL O R.program (param_types d.ps) xs) :
    ∃ n a, call O R.program true n d.f tps tys xs = .Ok a ∧
      O.has_type R.program (.Env [] (bindArgs d.ps xs [])) a d.U = true := by
  obtain rfl : tps = [] := by
    cases tps with
    | nil => rfl
    | cons => simp [Intended.resolveA, erase_all] at hθ
  obtain ⟨n, a, bs, hbs, hev, hty⟩ := contract_call hO hTW hC htot hd hok
    (by rw [htp]; exact paramsTyped_of_valTys hO hTW hps hxs [])
  have hnd : (param_ids d.ps).Nodup := by
    simp only [contractOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  rw [eval, eval_list_vars (bind_lookups hnd hbs)] at hev
  have hb : ∀ (ids : List Id) (E : List TypeBinding), bind_types ids [] E = [] := fun ids E => by
    cases ids <;> rfl
  refine ⟨n, a, ?_, by rw [hb] at hty; exact hty⟩
  simp only [call, hb] at hev ⊢
  exact hev

/-- The functions of `contractVals` have values at arguments of its types. -/
theorem contractVals_ok [FunTyping] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hC : R.InterpsTyped O) : CallsV O R.program (contractVals R) := by
  intro q hq tps tys hθ xs hxs
  unfold contractVals at hq
  split at hq
  swap
  · cases hq
  next htot =>
  obtain ⟨d, hd, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next hc =>
  cases hq
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
  obtain ⟨n, a, h, -⟩ := contractVals_call hO hTW hC htot hd hc.1.1 hc.1.2 hc.2 hθ hxs
  exact ⟨n, a, h⟩

/-- The calls of the functions of `contractTys` have values of its types only. -/
theorem contractTys_ok [FunTyping] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hC : R.InterpsTyped O) : CallsT O R.program (contractTys R) := by
  intro q hq tps tys hθ xs hxs n r hr E
  unfold contractTys at hq
  split at hq
  swap
  · cases hq
  next htot =>
  obtain ⟨d, hd, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next hc =>
  cases hq
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
  obtain ⟨m, a, h, ht⟩ := contractVals_call hO hTW hC htot hd hc.1.1.1 hc.1.1.2 hc.1.2 hθ hxs
  have h1 := (call_mono_all hO (Int.le_max_left n m) d.f tps tys xs).ok hr
  have h2 := (call_mono_all hO (Int.le_max_right n m) d.f tps tys xs).ok h
  rw [h1] at h2
  cases h2
  rw [has_type_sameClosed hTW hc.2 _ E] at ht
  exact hTW.true_detC _ (by simp [Question.IsExt]) ht

/-- Under total functions, a function value of a type of functions has a value at the arguments of
the types of its parameters. -/
theorem funs_of_typed (hO : O.Sound) (hTW : O.TypingWF R.program) (htot : R.total = true)
    {Ts : List Ty} {U : Ty} (hTs : valTys R Ts = true)
    (hn : (Ts.all fun T => !(fvT T).contains "") = true) {E : List Binding} {f : Value}
    (hf : O.has_type R.program (.Env [] E) f (.FunctionType Ts U) = true) {xs : List Value}
    (hxs : TCVL O R.program Ts xs) : ∃ r, Has O R.program f xs r := by
  have he : param_types (Ts.map (.Param "")) = Ts := by
    clear hTs hn hf hxs
    induction Ts with
    | nil => rfl
    | cons T Ts ih => simp only [List.map_cons, param_types, ih]
  obtain ⟨n, a, ha⟩ := has_of_parts hO hTW ⟨_, _, _, _, _, by rw [InputRead.program, htot]; rfl⟩
    (ps := Ts.map (.Param "")) (U := U) (dep := false) (by simp only [fnParts, hn, ite_true]) hf
    (paramsTyped_of_valTys hO hTW (by rwa [he]) (by rwa [he]) E)
  exact ⟨a, n, ha⟩

end

end Inox.Joined
