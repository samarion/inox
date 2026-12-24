/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AppResults
public import Inox.Joined.LamTyped
public import Inox.Joined.OpenTyping
public import Inox.Joined.PerKnown
public import Inox.Joined.ByResults
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The functions of the input that have values, under total functions

Under total functions, the contracts of the input say that its functions have values at arguments of
the types of their parameters (`InputRead.ContractsHold`), recursive ones too: `contractVals` gives
them with these types, for the expressions that call them (`valuedIn`, `contractVals_ok`), and
`contractTys` with the types of their results, function values too, which the contracts say that the
values are of (`typedAs`, `contractTys_ok`). So does
the typing of a function value for its applications (`funs_of_typed`), also where it is an argument of a
lambda (`parTF_ok`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.TypedTerms

/-- The types of parameters whose values Inox types as the closures that type check are typed: their
values hold no function values (`typed_of_tcv`). -/
def dataTys (R : InputRead) (Ts : List Ty) : Bool :=
  ebeqs (erase_all Ts) Ts && Ts.all fun T => totalTy R.ctors R.sorts T

/-- The type `T` where the type parameters stand for the types of `tenv`, without its refinements. -/
def atTy (tenv : List TypeBinding) (T : Ty) : Ty := erase (Intended.resolveT tenv T)

/-- The contract `d` says that its function has values at arguments of the types of its parameters, at
the type arguments `θ`: they hold no function values, and mention no other type parameters. -/
def contractAtOk (R : InputRead) (d : Contract) (θ : List Ty) : Bool :=
  let tenv := bind_types d.tparams θ []
  let Ts := (param_types d.ps).map (atTy tenv)
  ((param_types d.ps).all fun T => sameClosed tenv T (atTy tenv T)) &&
    (ebeqs (erase_all Ts) Ts && Ts.all fun T => totalTy R.ctors R.sorts T) &&
    decide (d.tparams.length = θ.length) && contractOk R d θ

/-- The uninterpreted functions of the input without type parameters that have values at arguments of the
types of their parameters, as a total function has at arguments whose types say so (`unintTy`), with these
types. -/
def unintVals (R : InputRead) : List (Callee × List Ty × List Ty) :=
  R.unintTys.filterMap fun
    | (f, [], T) => match erase T with
      | .FunctionType Ts _ => if (unintTy R f Ts).isSome then some (.UninterpretedFun f, [], Ts) else none
      | _ => none
    | _ => none

/-- The functions of the input that have values at arguments of the types of their parameters, by their
contracts, with their type arguments, those of `insts`, and these types, and its uninterpreted functions
that do (`unintVals`). -/
def contractVals (R : InputRead) (insts : Id → List (List Ty)) : List (Callee × List Ty × List Ty) :=
  (if R.total then R.contracts.flatMap fun d => (insts d.f).filterMap fun θ =>
    if contractAtOk R d θ then
      some (.DefinedFun d.f, θ, (param_types d.ps).map (atTy (bind_types d.tparams θ [])))
    else none
  else []) ++ unintVals R

/-- The functions of `contractVals` whose results are of types without refinements that mention no
variables, with these types. -/
def contractTys (R : InputRead) (insts : Id → List (List Ty)) : List (Id × List Ty × List Ty × Ty) :=
  if R.total then R.contracts.flatMap fun d => (insts d.f).filterMap fun θ =>
    let tenv := bind_types d.tparams θ []
    if contractAtOk R d θ && sameClosed tenv d.U (atTy tenv d.U) then
      some (d.f, θ, (param_types d.ps).map (atTy tenv), atTy tenv d.U)
    else none
  else []

section
variable {O : Oracle} {R : InputRead}

theorem paramsTyped_of_dataTys [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) {ps : List Param}
    (h : dataTys R (param_types ps) = true) {vs : List Value} (hvs : TCVL O R.program (param_types ps) vs)
    (E : List Binding) : ParamsTyped O R.program (.Env [] E) vs ps := by
  simp only [dataTys, Bool.and_eq_true] at h
  exact paramsTyped_of_tcv hO hTW ⟨_, rfl⟩ hvs (fun _ hT => erased_mem (ebeqs_sound h.1) hT) h.2

theorem paramsTyped_at [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) {tenv : List TypeBinding} :
    ∀ {ps : List Param} {vs : List Value} {bs : List Binding},
      (∀ T ∈ param_types ps, sameClosed tenv T (atTy tenv T) = true) →
      (∀ T ∈ param_types ps, erase (atTy tenv T) = atTy tenv T ∧
        totalTy R.ctors R.sorts (atTy tenv T) = true) →
      TCVL O R.program ((param_types ps).map (atTy tenv)) vs →
        ParamsTyped O R.program (.Env tenv bs) vs ps
  | [], _, _, _, _, h => by cases h; trivial
  | .Param x T :: ps, _, bs, hs, ha, h => by
    simp only [param_types, List.map_cons] at hs ha h
    cases h with
    | cons h ht =>
      obtain ⟨h1, h2⟩ := ha T (.head _)
      refine ⟨?_, paramsTyped_at hO hTW (fun U hU => hs U (.tail _ hU)) (fun U hU => ha U (.tail _ hU)) ht⟩
      rw [has_type_sameClosed hTW (hs T (.head _)) bs []]
      exact hTW.detC _ _ (typed_of_tcv hO hTW _ (.inr h2) h1 [] h)

/-- The value of a call of a function at arguments of the types of its contract. -/
theorem contractAt_call [FunTyping] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hC : R.InterpsTyped O) (htot : R.total = true) {d : Contract} (hd : d ∈ R.contracts)
    {θ : List Ty} (hc : contractAtOk R d θ = true) {xs : List Value}
    (hxs : TCVL O R.program ((param_types d.ps).map (atTy (bind_types d.tparams θ []))) xs) :
    ∃ n a, call O R.program true n d.f θ [] xs = .Ok a ∧
      O.has_type R.program (.Env (bind_types d.tparams θ []) (bindArgs d.ps xs [])) a d.U = true := by
  simp only [contractAtOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hs, he, ha⟩, -⟩, hok⟩ := hc
  obtain ⟨n, a, bs, hbs, hev, hty⟩ := contract_call hO hTW hC htot hd hok
    (paramsTyped_at hO hTW hs (fun T hT => ⟨erased_mem (ebeqs_sound he) (List.mem_map_of_mem hT),
      ha _ (List.mem_map_of_mem hT)⟩) hxs)
  have hnd : (param_ids d.ps).Nodup := by
    simp only [contractOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.1.2
  rw [eval, eval_list_vars (bind_lookups hnd hbs)] at hev
  exact ⟨n, a, hev, hty⟩

/-- `unintSem` is `callInterp` without type arguments. -/
theorem unintSem_eq (hO : O.Sound) {P : Program} {n : Int} {f : Id} {vs : List Value} :
    unintSem O P n f vs = callInterp O P true n f [] [] vs := by
  obtain ⟨_, _, _, is, _, _⟩ := P
  unfold unintSem callInterp
  simp only [hO.resolve_all, erase_all]
  split
  · rfl
  cases lookup_interpretation is f [] with
  | Ok i => obtain ⟨_, _, ps, _, _, _⟩ := i; dsimp only; cases bind_all ps vs <;> rfl
  | _ => rfl

/-- The uninterpreted functions of `unintVals` have values at arguments of its types. -/
theorem unintVals_ok [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) (hC : R.InterpsTyped O) :
    CallsV O R.program (unintVals R) := by
  intro q hq xs hxs
  obtain ⟨⟨f, tps, T⟩, -, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next f' T' he =>
  cases he
  split at hq
  swap
  · cases hq
  next Ts U hT =>
  split at hq
  swap
  · cases hq
  next hs =>
  cases hq
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨n, v, hv, -⟩ := unint_tcv hO hTW hC hV hxs
  refine ⟨n, v, ?_⟩
  simp only [calleeCall]
  exact unintSem_eq hO ▸ hv

/-- The functions of `contractVals` have values at arguments of its types. -/
theorem contractVals_ok [FunTyping] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hC : R.InterpsTyped O) (insts : Id → List (List Ty)) :
    CallsV O R.program (contractVals R insts) := by
  refine callsV_append (fun q hq xs hxs => ?_) (unintVals_ok hO hTW hC)
  split at hq
  swap
  · cases hq
  next htot =>
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨θ, -, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next hc =>
  cases hq
  obtain ⟨n, a, h, -⟩ := contractAt_call hO hTW hC htot hd hc hxs
  exact ⟨n, a, h⟩

/-- The calls of the functions of `contractTys` have values of its types only. -/
theorem contractTys_ok [FunTyping] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hC : R.InterpsTyped O) (insts : Id → List (List Ty)) :
    CallsT O R.program (contractTys R insts) := by
  intro q hq xs hxs n r hr E
  unfold contractTys at hq
  split at hq
  swap
  · cases hq
  next htot =>
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨θ, -, hq⟩ := List.mem_filterMap.mp hq
  dsimp only at hq
  split at hq
  swap
  · cases hq
  next hc =>
  cases hq
  rw [Bool.and_eq_true] at hc
  obtain ⟨m, a, h, ht⟩ := contractAt_call hO hTW hC htot hd hc.1 hxs
  have h1 := (call_mono_all hO (Int.le_max_left n m) d.f θ [] xs).ok hr
  have h2 := (call_mono_all hO (Int.le_max_right n m) d.f θ [] xs).ok h
  rw [h1] at h2
  cases h2
  rw [has_type_sameClosed hTW hc.2 _ E] at ht
  exact hTW.true_detC _ (by simp [Question.IsExt]) ht

/-- Under total functions, a function value of a type of functions has a value at the arguments of
the types of its parameters. -/
theorem funs_of_typed [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program) (htot : R.total = true)
    {Ts : List Ty} {U : Ty} (hTs : dataTys R Ts = true)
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
    (paramsTyped_of_dataTys hO hTW (by rwa [he]) (by rwa [he]) E)
  exact ⟨a, n, ha⟩

/-- The types of parameters of the types of functions whose values, as arguments of a lambda, have values
at every argument (`parTF_ok`): under total functions, those whose typings are determined. -/
def parTF [ByResults] (R : InputRead) : Ty → Option (List Ty)
  | .FunctionType Ts U =>
    if ByResults.on && R.total && knR R.ctors R.sorts (.FunctionType Ts U) && dataTys R Ts then some Ts else none
  | _ => none

omit R in
/-- Where functions are total, a function value that is determined to terminate has a value at arguments
of the types of its parameters. -/
theorem value_of_terminates {P : Program} (hTW : O.Answered)
    (htot : ∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions) {env : Env} {f : Value}
    {Ts : List Ty} (h : O.DetC QEquiv.SQ (.function_terminates P env f Ts) true) {vs : List Value}
    (hvs : O.have_types P env vs Ts = true) : ∃ n a, apply O P true n f vs = .Ok a := by
  have hr := h.rhs hTW.consistentC
  obtain ⟨fs, cs, ss, is, eq, rfl⟩ := htot
  simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
  have := hr vs
  simp only [show O.answer (.have_types _ env vs Ts) = true from hvs, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at this
  obtain ⟨n, a, ha⟩ := this
  exact ⟨n, a, by rwa [apply_with_answer'] at ha⟩

/-- Under total functions, a function value that Inox may type has a value at every argument of the types
of its parameters, where the typings of the closures that the oracle admits are determined. -/
theorem parTF_ok [ByResults] [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hD : ByResults.on → TypesDetR O R.program) : ParsOk O R.program (parTF R) := by
  intro T Us hT E w hw ho xs hxs
  unfold parTF at hT
  split at hT
  swap
  · cases hT
  next Ts U =>
  split at hT
  swap
  · cases hT
  next hc =>
  cases hT
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨on, htot⟩, hk⟩, hd⟩ := hc
  have hk : KnR R.program (.FunctionType Us U) := hk
  obtain ⟨β, hβ⟩ := ((hD on).fn (E := E) hk (admitted_of_tcv (knR_erase _ hk) hw)).2.1
  have hxs' : O.have_types R.program (.Env [] E) xs Us = true := hTW.detC _ _
    (detC_types_of_tcvl hTW (fun T hT x hx => by
      simp only [dataTys, Bool.and_eq_true, List.all_eq_true] at hd
      exact typed_of_tcv hO hTW T (.inr (hd.2 T hT)) (erased_mem (ebeqs_sound hd.1) hT) E hx) hxs)
  have hβ := hβ.detC QEquiv.sq_equivalence hTW.rhs_sq
  have ho := open_type hTW.toAnswered ho
  cases w <;> simp only [Oracle.rhsWith, Bool.and_eq_true, Bool.false_eq_true] at ho
  obtain ⟨-, ⟨ht, -⟩, -⟩ := ho
  rw [(openAns_consistent hTW.toAnswered).2 _ _ hβ] at ht
  subst ht
  obtain ⟨n, a, ha⟩ := value_of_terminates hTW.toAnswered
    ⟨_, _, _, _, _, by rw [InputRead.program, htot]; rfl⟩ hβ hxs'
  exact ⟨a, n, ha⟩

end

end Inox.Joined
