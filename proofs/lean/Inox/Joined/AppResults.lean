/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.AppValues
import Inox.TypedTerms.Witness

/-!
# The typing of the results of function values in the query

Where the script has the application of a function value that a typed term holds, to terms that hold
values of the types of the parameters, the application holds a value of the type of the result, unless
it has none (`appStep`, `appStep_ok`): for the function values of a type of any parameters and of any
result that the link has, dependent or not, in either reading of the query, where they are codes that
a function of the query applies or function values that a dispatcher does. The clauses of the typings
of the query (`typedAppsX`) follow these applications as they follow the parts of values.

The calls of the uninterpreted functions of the input are such applications, of the codes of their
interpretations (`codeRefs`): their results are of the types of the results of the functions, of any
parameters and of any result, where the arguments are of the types of the parameters, and under total
functions whatever the refinements of the parameters (`codeResults`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- The conditions under which the function value of the term `z` may not be of the type `T`, at the
kind `k`: none where one of the terms `known` is `z` and of the type, and that it has arguments where
it fails where one of `ws` names them, for parameters of types of `openTy`. -/
def fnWays (R : InputRead) (r : TermSteps) (L : Link) (known : List TRef) (ws : List ArgWit) :
    Alts → Alts := fun _ _ tenv _ z k T A =>
  (known.filterMap fun t =>
    if t.z = z ∧ (t.tenv.isEmpty && tyBeq t.A A && sameClosed tenv T t.T &&
        linkKindTo R r L [] t.T t.k k) = true then some [] else none).take 1 ++
  (ws.filterMap fun w =>
    if w.t.z = z ∧ (tyBeq w.t.A A && sameClosed tenv T w.T &&
        openPs R.ctors R.sorts (fkOf false R.program) w.T &&
        linkKindTo R r L [] (erase w.T) w.t.k k) = true then some [w.con] else none).take altCap

/-- The conditions under which the term `z` may not be of the type `T`, a refinement whose predicate
applies function values: those of its base, given by `rec`, the predicates of which one holds where
that of the refinement doesn't (`negsA`), and those of the applications `A` that the predicate has. -/
def refWays (R : InputRead) (r : TermSteps) (L : Link) (A : List AppTerm) : Alts → Alts :=
  fun rec _ tenv ctx z k T B => match T with
  | .RefinementType y U p =>
    let ctx' := ⟨y, k, U, B, z⟩ :: ctx
    match appVals R r L A tenv ctx' [] [] (appsIn p) with
    | ([], _) => []
    | (V, G) =>
      match (negsA tenv.isEmpty R.funs (fkOf false R.program) V 32 (ctxK tenv ctx') p).bind
          (allSome fun q => ((linkPredEval R r L tenv ctx' q).head?.map ([·]))) with
      | some ts => (rec true tenv ctx z k U B).map (· ++ (ts ++ G))
      | none => []
  | _ => []

/-- The conditions under which terms may not hold values of the types of parameters: those of `build`,
those of `fnWays` for the function values in them, and those of `refWays` for the refinements. -/
def linkArgs (R : InputRead) (r : TermSteps) (L : Link) (known : List TRef) (ws : List ArgWit)
    (A : List AppTerm) : Alts :=
  buildX (linkBuild R r L) (fun rec full tenv ctx z k T B =>
    fnWays R r L known ws rec full tenv ctx z k T B ++ refWays R r L A rec full tenv ctx z k T B) 12

/-- The typings of the applications `A` of the function value of the term `t`, of parameters `ps` and
of a result of the type `U`, which has the parameters bound to the arguments if `dep` says so, where
the terms `known` hold values of their types, and the arguments are of theirs unless the conditions
of `b` hold. -/
def appStepAt (R : InputRead) (r : TermSteps) (L : Link) (b : Alts) (known : List TRef) (A : List AppTerm)
    (t : TRef) (ps : List Param) (U : Ty) (dep : Bool) : List (List SmtTerm × TRef) :=
  A.flatMap fun a =>
    if a.z = t.z ∧ linkKindTo R r L t.tenv t.T t.k t.k = true then
      match (appHead (dataOf r) a.s a.us.length t.k).bind (L.sig R).apps, a.s.params.map Prod.snd with
      | some (ks, k), A0 :: As => if tyBeq A0 t.A then
          (argAlts b (linkKindTo R r L) known t.tenv t.ctx ps As ks a.us).map
            fun (G, ctx') => (a.G ++ G, ⟨t.tenv, if dep then ctx' else t.ctx, a.c, k, U, a.s.ret⟩)
        else []
      | _, _ => []
    else []

/-- The typings of the applications `A` of the function value of the term `t`, where the terms
`known` hold values of their types. -/
def appStep (R : InputRead) (r : TermSteps) (L : Link) (b : Alts) (known : List TRef) (A : List AppTerm)
    (t : TRef) : List (List SmtTerm × TRef) :=
  match fnParts t.T with
  | none => []
  | some (ps, U, dep) => appStepAt R r L b known A t ps U dep

/-- The codes of the interpretations of the uninterpreted functions: the constants of the query that
the lowerings of their calls apply, function values of the types of the functions. Those of a
function at type arguments, which may have no interpretation, are such where one of the applications
`A` of the constant has a value. -/
def codeRefs (R : InputRead) (r : TermSteps) (L : Link) (A : List AppTerm) :
    List (List SmtTerm × TRef) :=
  L.υ.flatMap fun (f, c) =>
    match R.unintTys.find? (·.1 == L.fn f), L.ψ.lookup f,
      (sigsR r).find? fun s => decide (s.name = c) && s.params.isEmpty && !s.prop with
    | some (_, tps, T), some g, some s =>
      let t : TRef := ⟨[], [], .UConst (nm s.name) (s.toDef (dataOf r)).ty, .code g,
        tyAt (tps.zip ((L.θs.lookup f).getD [])) T, .IntegerType⟩
      if (L.θs.lookup f).isNone then [([], t)]
      else (A.filter fun a => decide (a.z = t.z) && decide (a.s.name = g) && !a.s.app &&
        ((a.s.params.map Prod.snd).head? matches some .IntegerType)).map fun a => (a.G, t)
    | _, _, _ => []

/-- The parameters of the type `T` of function values without their refinements. -/
def bareParams : Ty → Ty
  | .FunctionType Ts U => .FunctionType (Ts.map erase) U
  | .PiType ps U => .PiType (ps.map fun | .Param x T => .Param x (erase T)) U
  | T => T

/-- The typings of the calls `A` of the uninterpreted functions: under total functions, their results
are of the types of the results of the functions whatever the refinements of the parameters
(`ResultsRefined`); the steps of `appStep` from the codes give the others. -/
def codeResults (R : InputRead) (r : TermSteps) (L : Link) (b : Alts) (known : List TRef)
    (A : List AppTerm) :
    List (List SmtTerm × TRef) :=
  if R.total then (codeRefs R r L A).flatMap fun (G, t) => match fnParts (bareParams t.T) with
    | none => []
    | some (ps, U, dep) => (appStepAt R r L b known A t ps U dep).map fun (G', t') => (G ++ G', t')
  else []

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- What `linkArgs` gives is sound where the terms `known` hold values of their types and the model
takes the arguments of `ws`. -/
theorem linkArgs_ok (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.opn R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {ws : List ArgWit}
    (hws : ∀ w ∈ ws, WitOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w)
    {A : List AppTerm} (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) :
    RecOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (linkArgs R r L known ws A) := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  have hkt := linkKindTo_ok (r := r) (L := L) (C := codesT O R.program (linkCd O R.program))
    (CT := linkCT O (linkCd O R.program) R L) hO hTW
  refine buildX_ok (c := linkBuild R r L) hTW hO hty hw hD (fkOf_ok false _) hpr (cmpTy_ok hO hTW)
    (linkBuild_key hO hTW hL.typed.inj.1) hL.typed.syms hG fnCodes_le hL.consts (hM.1 1)
    (fun rec hrec => ?_) 12
  intro full tenv ctx bs z k T B G' hc hz hG'
  rcases List.mem_append.mp hG' with hG' | hG'
  swap
  · -- a refinement
    unfold refWays at hG'
    split at hG'
    swap
    · cases hG'
    next y U p _ =>
    simp only at hG'
    split at hG'
    · cases hG'
    next V Gs _ hVG =>
    split at hG'
    swap
    · cases hG'
    next ts hts =>
    obtain ⟨qs, hqs, hts⟩ := Option.bind_eq_some_iff.mp hts
    obtain ⟨G1, hG1, rfl⟩ := List.mem_map.mp hG'
    rcases hrec _ _ _ _ _ _ _ _ _ hc hz hG1 with ⟨g, hg, hgt⟩ | ⟨v, w, he, hf, hT, hr⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
    have hc' : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) M tenv (⟨y, k, U, B, z⟩ :: ctx) (.Binding y v :: bs) :=
      ⟨rfl, ⟨w, he, (hf rfl).1, ⟨hT, hr⟩, (hf rfl).2⟩, hc⟩
    have hVs := appVals_ok hO hRsp hTW hty hS hP hL hM.1 hpr hA hc' (es := appsIn p) (V := []) (G' := [])
      (.inr fun _ h => absurd h List.not_mem_nil)
    rw [hVG] at hVs
    rcases hVs with ⟨g, hg, hgt⟩ | hV
    · exact .inl ⟨g, List.mem_append_right _ (List.mem_append_right _ hg), hgt⟩
    rcases negsA_ok hO (fkOf_ok false _) hV (ctxK_ok hO hTW hc')
        (fun h => by simpa [env_types] using h) 32 hqs with ⟨m, hm⟩ | ⟨q, hq, m, hm⟩
    · exact .inr ⟨v, w, he, fun _ => hf rfl,
        (has_type_ref hO hTW).mpr ⟨hT, holds_of_feval hO hTW hm⟩, hr⟩
    · obtain ⟨l, hl, hsub⟩ := allSome_spec hts q hq
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact .inl ⟨t, List.mem_append_right _
          (List.mem_append_left _ (hsub (List.mem_singleton_self _))),
        hpr tenv _ _ _ hc' ⟨m, Inox.FMono.ftruth_of_bool hm⟩ t (List.mem_of_mem_head? ht)⟩
  -- a value of the type at which the function value is known is one of `T`
  have got : ∀ {T0 : Ty} {v w : Value}, sameClosed tenv T T0 = true →
      __smtx_model_eval M z = trV (dataOf r) w → HasV (dataOf r) w B →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v w
        (linkCT O (linkCd O R.program) R L) →
      O.has_type R.program (.Env [] []) v T0 = true →
      Got (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) M full (.Env tenv bs) z k T B :=
    fun {T0 v w} hs he hA hv ht => ⟨v, w, he, fun _ => ⟨hA, hv⟩,
      (has_type_sameClosed hTW hs bs [] v).trans ht, vk_all hv⟩
  rcases List.mem_append.mp hG' with hG' | hG'
  · obtain ⟨t, ht, h⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hG')
    split at h
    swap
    · cases h
    next hc =>
    cases h
    obtain ⟨rfl, hc⟩ := hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨⟨⟨hte, hA⟩, hT⟩, hkk⟩ := hc
    have hA := tyBeq_eq _ _ hA
    subst hA
    obtain ⟨E, -, v, w, he, hwA, ⟨hvT, -⟩, hvk⟩ := hk t ht
    rw [hte] at hvT
    have h0 : O.has_type R.program (.Env [] []) v t.T = true :=
      (has_type_sameClosed hTW hT bs [] v).symm.trans ((has_type_sameClosed hTW hT bs E v).trans hvT)
    exact .inr (got hT he hwA (hkt _ _ _ _ hkk _ v w h0 hvk).2 h0)
  · obtain ⟨w, hwm, h⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hG')
    split at h
    swap
    · cases h
    next hc =>
    cases h
    obtain ⟨rfl, hc⟩ := hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hA, hT⟩, hop⟩, hkk⟩ := hc
    have hA := tyBeq_eq _ _ hA
    subst hA
    obtain ⟨f, f', ⟨he, hwA, ⟨hfT, -⟩, hvk⟩, ⟨-, -, ho⟩ | ⟨hc, -⟩⟩ := hws w hwm
    · exact .inr (got hT he hwA (hkt _ _ _ _ hkk _ f f' hfT hvk).2 (ho hop))
    · exact .inl ⟨_, List.mem_singleton_self _, hc⟩

/-- The typings that `appStepAt` gives of a term `t` hold where the term holds a value `v` of its type,
and where the results of `v` at arguments of the types of the parameters `ps` are of the type `U`. -/
theorem appStepAt_ok (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {b : Alts}
    (hb : RecOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M b) {t : TRef}
    {bs : List Binding}
    (hctx : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M t.tenv t.ctx bs) {v w : Value}
    (ht : HoldsAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (.Env t.tenv bs) t.z t.k t.T t.A v w)
    {ps : List Param} {U : Ty} {dep : Bool}
    (hres : ∀ s n g ks k, appHead (dataOf r) s n t.k = some g → (L.sig R).apps g = some (ks, k) →
      ∀ vs, ParamsTyped O R.program (.Env t.tenv bs) vs ps →
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) → ∀ m q,
          apply O R.program true m v vs = .Ok q →
            O.has_type R.program (.Env t.tenv (if dep then bindArgs ps vs bs else bs)) q U = true) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (appStepAt R r L b known A t ps U dep) := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  intro G' t' hG'
  unfold appStepAt at hG'
  obtain ⟨a, ha, hG'⟩ := List.mem_flatMap.mp hG'
  obtain ⟨has, hac, hcall⟩ := hA a ha
  split at hG'
  swap
  · cases hG'
  next hz =>
  obtain ⟨hz, hkt⟩ := hz
  split at hG'
  swap
  · cases hG'
  next ks k A0 As hhd hps =>
  split at hG'
  swap
  · cases hG'
  next hA0 =>
  obtain ⟨⟨G1, ctx'⟩, hG1, he⟩ := List.mem_map.mp hG'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨g, hg, hgk⟩ := Option.bind_eq_some_iff.mp hhd
  rcases hcall with ⟨x, hx, h⟩ | hcall
  · exact .inl ⟨x, List.mem_append_left _ hx, h⟩
  rw [hac] at hcall
  obtain ⟨hzv, hwA, ⟨hvT, -⟩, hvk⟩ := ht
  have hwA0 : HasV (dataOf r) w A0 := tyBeq_eq _ _ hA0 ▸ hwA
  obtain ⟨hvh, hvk⟩ := linkKindTo_ok (r := r) hO hTW _ _ _ _ hkt bs v w hvT hvk
  -- the arguments have values of the types of the parameters of the function of the query
  obtain ⟨ws0, hws0, hus0⟩ := called_args hS has hps hcall
  rcases argAlts_ok (c := linkBuild R r L) hTW hb (linkKindTo_ok (r := r) hO hTW) hk hctx hws0 hus0
    hG1 with ⟨x, hx, h⟩ | ⟨vs, ws, hvs, hws, hus, hvh', hvks, hctx'⟩
  · exact .inl ⟨x, List.mem_append_right _ hx, h⟩
  refine .inr ?_
  obtain ⟨n, v', w', hv', hev, hw', hvk'⟩ :=
    app_value hO hty hS hP hL hM.1 has hps hcall hg hgk (hz ▸ hzv) hwA0 hvh hvk hus hws hvh' hvks
  have hres' := hres _ _ _ _ _ hg hgk vs hvs hvh' n v' hv'
  refine ⟨if dep then bindArgs ps vs bs else bs, ?_, v', w', hac ▸ hev, hw', ⟨hres', vk_all hvk'⟩, hvk'⟩
  cases dep
  · exact hctx
  · exact hctx'

/-- The typings that `appStep` gives of a term hold where the term holds a value of its type. -/
theorem appStep_ok (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {b : Alts}
    (hb : RecOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M b) {t : TRef}
    (ht : RefHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M t) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (appStep R r L b known A t) := by
  obtain ⟨bs, hctx, v, w, hv⟩ := ht
  unfold appStep
  split
  · exact fun _ _ h => absurd h List.not_mem_nil
  · next hparts =>
    exact appStepAt_ok hO hTW hty hsrc hP hL hM hw hk hA hb hctx hv
      fun _ _ _ _ _ _ _ _ hvs _ _ _ ha => has_type_result hO hTW hparts hv.2.2.1.1 hvs ha

/-- The constants of `codeRefs` hold function values of the types of the uninterpreted functions,
whose results, under total functions, are of the type of the result whatever the refinements of the
parameters, unless one of the conditions holds. -/
theorem codeRefs_ok (hL : LinkTruth O R r L G) {M : SmtModel}
    (hc : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hS : SigOk (dataOf r) (sigsR r)) {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A)
    {Gs : List SmtTerm} {t : TRef} (ht : (Gs, t) ∈ codeRefs R r L A) :
    t.tenv = [] ∧ t.ctx = [] ∧ ((∃ g ∈ Gs, __smtx_model_eval M g = .Boolean true) ∨
      ∃ v w, HoldsAt (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
          (linkCT O (linkCd O R.program) R L) M (.Env [] []) t.z t.k t.T t.A v w ∧
        ∃ g, t.k = .code g ∧ (R.total = true → ∀ ks k, (L.sig R).apps g = some (ks, k) → ∀ vs,
          Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) → ∀ n q,
            apply O R.program true n v vs = .Ok q → ResultAt O R t.T vs q)) := by
  obtain ⟨⟨f, c⟩, hm, ht⟩ := List.mem_flatMap.mp ht
  simp only at ht
  split at ht
  swap
  · cases ht
  next f' tps T g s hfd hg hs =>
  have hsm := List.mem_of_find?_eq_some hs
  have hsc := List.find?_some hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Bool.not_eq_true'] at hsc
  obtain ⟨⟨rfl, hsp⟩, hpr⟩ := hsc
  obtain ⟨gc, j, hgc, hj, hcase⟩ := hL.codes f _ g hm hg f' tps T hfd
  have hz : __smtx_model_eval M (.UConst (nm s.name) (s.toDef (dataOf r)).ty) =
      .Numeral j := by
    have h := (hc 1).1 s hsm hpr [] [] (.IntV j) (by rw [hsp]; exact .nil)
      (by rw [fcall_graph hgc (by decide)]; exact hj)
    simpa only [List.map_nil, applyAll, trV] using h
  have hint : HasV (dataOf r) (.IntV j) .IntegerType := by simp [HasV]
  split at ht
  · next hθ =>
    rw [List.mem_singleton] at ht
    cases ht
    refine ⟨rfl, rfl, .inr ?_⟩
    rcases hcase with ⟨w, B, hcd, hjB, hB, hT, hr⟩ | ⟨hn, -⟩
    · obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hcd
      have hvk := vk_code_of (K := (L.sig R).cmap) hjB hB
      exact ⟨_, .IntV j, ⟨hz, hint, ⟨hT, vk_all hvk⟩, hvk⟩, g, rfl, hr⟩
    · exact absurd (Option.isNone_iff_eq_none.mp hθ) hn
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp ht
    cases he
    refine ⟨rfl, rfl, ?_⟩
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ha
    obtain ⟨ham, ⟨⟨haz, hag⟩, haa⟩, hap⟩ := ha
    rcases hcase with ⟨w, B, hcd, hjB, hB, hT, hr⟩ | ⟨-, hst⟩
    · obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hcd
      have hvk := vk_code_of (K := (L.sig R).cmap) hjB hB
      exact .inr ⟨_, .IntV j, ⟨hz, hint, ⟨hT, vk_all hvk⟩, hvk⟩, g, rfl, hr⟩
    -- without an interpretation, the application has no value
    obtain ⟨has, hac, hcall⟩ := hA a ham
    rcases hcall with h | hcall
    · exact .inl h
    exfalso
    rw [hac] at hcall
    obtain ⟨s', hs', us', vs', hl, hus', hvs', n, q, hres⟩ := hcall
    have hhead := congrArg smtHead hl
    have hargs := congrArg smtArgs hl
    simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
    have hss := sig_eq_of_name hS.nodup has hs' (nm_inj (uconst_inj hhead))
    subst hss hargs
    rcases hres with ⟨-, hf⟩ | ⟨h, -⟩
    swap
    · rw [haa] at h; cases h
    cases hps : a.s.params.map Prod.snd with
    | nil => rw [hps] at hap; simp at hap
    | cons A0 As =>
      rw [hps] at hap hvs'
      have hA0 : A0 = .IntegerType := by
        cases A0 <;> simp at hap ⊢
      subst hA0
      obtain ⟨f0, vs1, hf0, -, rfl⟩ := List.forall₂_cons_right_iff.mp hvs'
      obtain ⟨i, rfl⟩ := hasV_int hf0
      simp only [List.map_cons, List.cons.injEq, haz, hz, trV, SmtValue.Numeral.injEq] at hus'
      obtain ⟨gg, hgg, hstk⟩ := hst vs1
      have hn : ¬ n ≤ 0 := by
        intro h0; rw [fcallA, dite_eq_left h0] at hf; cases hf
      rw [hag, fcall_graph hgg hn, ← hus'.1, hstk] at hf
      cases hf

omit [FunTyping] in
theorem param_ids_bare : ∀ ps : List Param,
    param_ids (ps.map fun | .Param x T => .Param x (erase T)) = param_ids ps
  | [] => rfl
  | .Param _ _ :: ps => by simp only [List.map_cons, param_ids, param_ids_bare ps]

/-- What `ResultAt` says of the result at arguments of the types of the parameters of `bareParams`. -/
theorem resultAt_bare (hO : O.Sound) (hTW : O.TypingWF R.program) {T : Ty} {ps : List Param} {U : Ty}
    {dep : Bool} (h : fnParts (bareParams T) = some (ps, U, dep)) {vs : List Value} {q : Value}
    (hvs : ParamsTyped O R.program (.Env [] []) vs ps) (hr : ResultAt O R T vs q) :
    O.has_type R.program (.Env [] (if dep then bindArgs ps vs [] else [])) q U = true := by
  cases T <;> simp only [bareParams, fnParts, reduceCtorEq] at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact hr
    · cases h
  · split at h
    · next hn =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [decide_eq_true_eq] at hn
      obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids _) vs (by
        rw [Inox.Simplified.param_ids_length]
        exact Inox.Typing.params_have_types_length hO _ _ (params_have_types_of hTW hvs))
      refine (has_type_agree hTW fun z _ => (lookup_bindArgs hn hbs).symm).trans (hr bs ?_)
      rw [← param_ids_bare]
      exact hbs
    · cases h

/-- The typings of `codeResults` hold. -/
theorem codeResults_ok (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {b : Alts}
    (hb : RecOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M b) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (codeResults R r L b known A) := by
  intro G' t' hG'
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hS := sigOk_of_check (dataOk_of_check hsrc'.1.1.1.1) (foData_of_source hsrc) hsrc'.1.1.1.2
  unfold codeResults at hG'
  split at hG'
  swap
  · cases hG'
  next htot =>
  obtain ⟨⟨G1, t⟩, ht, hG'⟩ := List.mem_flatMap.mp hG'
  simp only at hG'
  split at hG'
  · cases hG'
  next ps U dep hparts =>
  obtain ⟨⟨G2, t2⟩, hG2, he⟩ := List.mem_map.mp hG'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨hte, hct, ⟨x, hx, h⟩ | ⟨v, w, hv, g, hkg, hr⟩⟩ := codeRefs_ok hL hM.1 hS hA ht
  · exact .inl ⟨x, List.mem_append_left _ hx, h⟩
  refine (appStepAt_ok hO hTW hty hsrc hP hL hM hw hk hA hb (t := t) (bs := []) (by
    rw [hct]; trivial) (by rw [hte]; exact hv) (fun s n g' ks k hg' hk' vs hvs hHas m q ha => ?_)
    G2 t2 hG2).imp_left fun ⟨x, hx, h⟩ => ⟨x, List.mem_append_right _ hx, h⟩
  rw [hte] at hvs ⊢
  rcases appHead_spec hg' with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hkg] at h <;> cases h
  exact resultAt_bare hO hTW hparts hvs (hr htot ks k hk' vs hHas m q ha)

/-! ## The applications where function values fail -/

mutual
/-- The values of the type are of its erasure too, where `tot` says that functions are total. -/
def upErase (tot : Bool) : Ty → Bool
  | .RefinementType _ U _ => upErase tot U
  | .TupleType Ts => upErases tot Ts
  | .FunctionType Ts U => !tot || totalFnTy (.FunctionType Ts U)
  | .PiType ps U => !tot || totalFnTy (.PiType ps U)
  | T => sameClosed [] T (erase T)
/-- `upErase` of each type. -/
def upErases (tot : Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => upErase tot T && upErases tot Ts
end

omit [FunTyping] in
mutual
theorem upErase_sound (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) :
    ∀ {T : Ty}, upErase R.total T = true → ∀ {E : List Binding} (E' : List Binding) {v : Value},
      O.has_type R.program (.Env [] E) v T = true →
      O.has_type R.program (.Env [] E') v (erase T) = true
  | .RefinementType x U p, h, E, E', v, hv => by
    rw [upErase] at h
    rw [erase]
    (rw [(hTW.so hO).has_type] at hv <;> try twf)
    simp only [Bool.and_eq_true] at hv
    exact upErase_sound hO hTW h E' hv.1
  | .TupleType Ts, h, E, E', v, hv => by
    rw [upErase] at h
    rw [erase]
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hv
    exact (has_type_tuple hO hTW).mpr ⟨vs, rfl, upErases_sound hO hTW h E' hvs⟩
  | .FunctionType Ts U, h, E, E', v, hv => by
    rw [upErase, Bool.or_eq_true, Bool.not_eq_true'] at h
    exact has_type_erase_isFn hO hTW rfl (fun ht => h.resolve_left (by simp [ht])) hv E'
  | .PiType ps U, h, E, E', v, hv => by
    rw [upErase, Bool.or_eq_true, Bool.not_eq_true'] at h
    exact has_type_erase_isFn hO hTW rfl (fun ht => h.resolve_left (by simp [ht])) hv E'
  | .IntegerType, h, E, E', v, hv | .BooleanType, h, E, E', v, hv | .UnitType, h, E, E', v, hv
  | .CharType, h, E, E', v, hv | .RealType, h, E, E', v, hv | .StringType, h, E, E', v, hv
  | .BVType _ _, h, E, E', v, hv | .FPType _ _, h, E, E', v, hv | .RoundingModeType, h, E, E', v, hv
  | .TypeParameter _, h, E, E', v, hv | .SetType _, h, E, E', v, hv | .BagType _, h, E, E', v, hv
  | .MapType _ _, h, E, E', v, hv | .ADTType _ _, h, E, E', v, hv | .PropType, h, E, E', v, hv
  | .SigmaType _ _, h, E, E', v, hv => by
    rw [upErase] at h
    · exact (has_type_sameClosed hTW h E E' v).symm.trans hv
    all_goals simp
theorem upErases_sound (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) :
    ∀ {Ts : List Ty}, upErases R.total Ts = true → ∀ {E : List Binding} (E' : List Binding)
      {vs : List Value}, List.Forall₂ (fun v t => O.has_type R.program (.Env [] E) v t = true) vs Ts →
      List.Forall₂ (fun v t => O.has_type R.program (.Env [] E') v t = true) vs (erase_all Ts)
  | [], _, _, _, _, .nil => by rw [erase_all]; exact .nil
  | T :: Ts, h, E, E', v :: vs, .cons hv hvs => by
    rw [upErases, Bool.and_eq_true] at h
    rw [erase_all_cons]
    exact .cons (upErase_sound hO hTW h.1 E' hv) (upErases_sound hO hTW h.2 E' hvs)
end

omit [FunTyping] in
/-- The erasure of a type of function values is the type of its erased parts. -/
theorem erase_fnParts {T : Ty} {ps : List Param} {U : Ty} {dep : Bool}
    (hT : fnParts T = some (ps, U, dep)) :
    erase T = .FunctionType (erase_all (param_types ps)) (erase U) := by
  cases T <;> simp only [fnParts, reduceCtorEq] at hT
  · next Ts W =>
    split at hT
    swap
    · cases hT
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    have : param_types (Ts.map (.Param "")) = Ts := by
      induction Ts with
      | nil => rfl
      | cons T Ts ih => simp_all [param_types]
    rw [erase, this]
  · next qs W =>
    split at hT
    swap
    · cases hT
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    have : ∀ ps : List Param, erase_params ps = erase_all (param_types ps) := by
      intro ps
      induction ps with
      | nil => simp [erase_params, param_types]
      | cons p ps ih => cases p; simp [erase_params, param_types, ih]
    rw [erase, this]

/-- The value of an application of a function value of the erasure of a type is of the erasure of the
type of the results, at arguments of the erasures of the types of the parameters. -/
theorem has_type_result_erase (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {T : Ty} {ps : List Param} {U : Ty} {dep : Bool} (hT : fnParts T = some (ps, U, dep))
    {E : List Binding} {f : Value} (hf : O.has_type P (.Env [] E) f (erase T) = true)
    {vs : List Value} (hvs : List.Forall₂ (fun v t => O.has_type P (.Env [] E) v t = true) vs
      (erase_all (param_types ps))) {n : Int} {r : Value} (ha : apply O P true n f vs = .Ok r)
    (E' : List Binding) : O.has_type P (.Env [] E') r (erase U) = true := by
  rw [erase_fnParts hT] at hf
  obtain ⟨qs, b, e, rfl, -, hf, -⟩ := (has_type_fn hO hTW).mp hf
  rw [← apply_with_answer'] at ha
  exact has_type_erase_env hTW
    ((fht_with hO hTW hf hTW.consistentC ha).2 ((have_types_iff hO hTW).mpr hvs))

/-- The constants `xs` are lowerings of values of the types of `ps`, of the kinds `ks`, of the types
`As` of the query. -/
def argsFit (tot : Bool) (kt : KindTo) : List Param → List LK → List Ty → List ArgConst → Bool
  | [], [], [], [] => true
  | .Param _ T :: ps, k :: ks, A :: As, (_, k0, B) :: xs =>
    kt [] T k0 k && tyBeq A B && upErase tot T && argsFit tot kt ps ks As xs
  | _, _, _, _ => false

/-- The terms of the constants `xs`. -/
def argTerms (D : List Data) (xs : List ArgConst) : List SmtTerm :=
  xs.map fun x => .UConst x.1 (trT D x.2.2)

/-- The values that the constants of the arguments hold are those that the function value is applied
to. -/
theorem argsFit_sound (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {D : List Data}
    {K : CMap} {C : Codes} {CT : DCodes} {N : Id → List Ty → Option (Id × List LK)}
    {Cd : Id → Value → Prop} {kt : KindTo} (hkt : KindToOk O R.program K C CT N Cd kt) {M : SmtModel} :
    ∀ {ps : List Param} {ks : List LK} {As : List Ty} {xs : List ArgConst} {ctx : List CVar}
      {vs : List Value} {E : List Binding}, argsFit R.total kt ps ks As xs = true →
      vs.length = ps.length → CtxOk D O R.program K C CT M [] (argCtx D ctx ps xs) (bindArgs ps vs E) →
      CtxOk D O R.program K C CT M [] ctx E ∧
      List.Forall₂ (fun v t => O.has_type R.program (.Env [] []) v t = true) vs
        (erase_all (param_types ps)) ∧
      ∃ ws, List.Forall₂ (HasV D) ws As ∧
        (argTerms D xs).map (__smtx_model_eval M) = ws.map (trV D) ∧
        Has N Cd (.tuple ks) (.TupleV vs) ∧ VKs K C ks vs ws CT
  | [], [], [], [], _, [], _, _, _, hc => by
    refine ⟨hc, by simp [param_types], [], .nil, rfl, .tupleNil, ?_⟩
    simp [VKs]
  | [], [], [], [], _, _ :: _, _, _, hl, _ => by simp at hl
  | .Param _ _ :: _, _ :: _, _ :: _, (_, _, _) :: _, _, [], _, _, hl, _ => by simp at hl
  | .Param x T :: ps, k :: ks, A :: As, (a, k0, B) :: xs, ctx, v :: vs, E, h, hl, hc => by
    simp only [argsFit, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hk, hA⟩, hT⟩, h⟩ := h
    have hA := tyBeq_eq _ _ hA
    subst hA
    obtain ⟨⟨-, ⟨w, he, hw, ⟨hv, -⟩, hvk⟩, hc⟩, hvs, ws, h1, h2, h3, h4⟩ :=
      argsFit_sound hO hTW hkt h (by simpa using hl) hc
    obtain ⟨hh, hvk⟩ := hkt _ _ _ _ hk _ v w hv hvk
    refine ⟨hc, ?_, w :: ws, .cons hw h1, ?_, .tupleCons hh h3, ?_⟩
    · rw [param_types, erase_all_cons]
      exact .cons (upErase_sound hO hTW hT [] hv) hvs
    · simp only [argTerms, List.map_cons, List.cons.injEq] at h2 ⊢
      exact ⟨he, h2⟩
    · simp only [VKs]; exact ⟨hvk, h4⟩
  | [], _ :: _, _, _, _, _, _, h, _, _ | [], [], _ :: _, _, _, _, _, h, _, _
  | [], [], [], _ :: _, _, _, _, h, _, _ | _ :: _, [], _, _, _, _, _, h, _, _
  | _ :: _, _ :: _, [], _, _, _, _, h, _, _ | _ :: _, _ :: _, _ :: _, [], _, _, _, h, _, _ => by
    simp [argsFit] at h

/-- The values of the type `U` of the kind `k` that are lowered to the same value of the type `A` of
the query are the same. -/
def resultApart (R : InputRead) (r : TermSteps) (L : Link) (U : Ty) (k : LK) (A : Ty) : Bool :=
  let P := linkPred R r L
  eqKindT (L.sig R).eqSorts k && hasK P.atomH P.depth [] U k &&
    hasK P.atomH P.depth [] (erase U) k && plainQField (plainDatas (dataOf r)) A &&
    (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r)))

/-- The applications of `A` to the arguments `w` where a function value isn't of its type: these have
no value of the type of the results, whose typing at the term of the application, where they had
one, one of the conditions of `linkBuild` contradicts. -/
def appFails (R : InputRead) (r : TermSteps) (L : Link) (A : List AppTerm) (w : ArgWit) :
    List SmtTerm :=
  let D := dataOf r
  (A.flatMap fun a =>
    if (fnParts w.T).isSome = true ∧ a.z = w.t.z ∧ a.us = argTerms D w.xs ∧
        linkKindTo R r L [] (erase w.T) w.t.k w.t.k = true then
      match (appHead D a.s a.us.length w.t.k).bind (L.sig R).apps, a.s.params.map Prod.snd with
      | some (ks, k), A0 :: As =>
        if tyBeq A0 w.t.A && argsFit R.total (linkKindTo R r L) w.ps ks As w.xs then
          ((if sameClosed [] w.U (erase w.U) then [[]] else []) ++
            if resultApart R r L w.U k a.s.ret then
              build (linkBuild R r L) 12 true [] (if w.dep then argCtx D [] w.ps w.xs else []) a.c
                k w.U a.s.ret
            else []).map fun G => Inox.TypedTerms.orAll (a.G ++ G) (.not w.con)
        else []
      | _, _ => []
    else []).filter fun c => decide (__smtx_typeof c = .Bool)

/-- What `appFails` says holds where the model takes the arguments of `w`. -/
theorem appFails_hold (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.opn R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {w : ArgWit}
    (h : WitOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w) :
    ∀ c ∈ appFails R r L A w, __smtx_model_eval M c = .Boolean true := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  intro c hc
  obtain ⟨hc, htb⟩ := List.mem_filter.mp hc
  rw [decide_eq_true_eq] at htb
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨has, hac, hcall⟩ := hA a ha
  split at hc
  swap
  · cases hc
  next hz =>
  obtain ⟨hT, hz, hus, hkt⟩ := hz
  have hT := ArgWit.parts hT
  split at hc
  swap
  · cases hc
  next ks k A0 As hhd hps =>
  split at hc
  swap
  · cases hc
  next hfit =>
  rw [Bool.and_eq_true] at hfit
  obtain ⟨hA0, hfit⟩ := hfit
  obtain ⟨G1, hG1, rfl⟩ := List.mem_map.mp hc
  refine Inox.TypedTerms.orAll_true hty hw htb ?_
  obtain ⟨g, hg, hgk⟩ := Option.bind_eq_some_iff.mp hhd
  rcases hcall with ⟨x, hx, h⟩ | hcall
  · exact .inl ⟨x, List.mem_append_left _ hx, h⟩
  rw [hac] at hcall
  obtain ⟨f, f', ⟨hzv, hwA, ⟨hfT, -⟩, hfk⟩, ⟨h0, -⟩ | ⟨-, vs, hlen, hctx, hfail⟩⟩ := h
  · right
    simp only [__smtx_model_eval, ArgWit.con] at h0 ⊢
    rw [h0]; rfl
  have hwA0 : HasV (dataOf r) f' A0 := tyBeq_eq _ _ hA0 ▸ hwA
  obtain ⟨hvh, hvk⟩ := linkKindTo_ok (r := r) hO hTW _ _ _ _ hkt [] f f' hfT hfk
  obtain ⟨-, hvs, ws, hws, hev, hvh', hvks⟩ :=
    argsFit_sound hO hTW (linkKindTo_ok (r := r) hO hTW) hfit hlen hctx
  obtain ⟨n, v', w', hv', hev, hw', hvk'⟩ :=
    app_value hO hty hS hP hL hM.1 has hps hcall hg hgk (hz ▸ hzv) hwA0 hvh hvk (hus ▸ hev) hws
      hvh' hvks
  have hre := fun E' => has_type_result_erase hO hTW hT hfT hvs hv' E'
  have hno := hfail n v' hv'
  rcases List.mem_append.mp hG1 with hG1 | hG1
  · -- the type of the results is its erasure
    split at hG1
    swap
    · cases hG1
    next hsame => exact absurd ((has_type_sameClosed hTW hsame _ [] v').trans (hre [])) hno
  split at hG1
  swap
  · cases hG1
  next hap =>
  simp only [resultApart, Bool.and_eq_true] at hap
  obtain ⟨⟨⟨⟨heq, hk1⟩, hk2⟩, hqf⟩, hpd⟩ := hap
  have hb := build_ok (c := linkBuild R r L) hO hTW hty hw hD (fkOf_ok false _) hpr (cmpTy_ok hO hTW)
    (linkBuild_key hO hTW hL.typed.inj.1) hL.typed.syms hG fnCodes_le hL.consts
    (hM.1 1) 12
  have hctx' : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M []
      (if w.dep then argCtx (dataOf r) [] w.ps w.xs else [])
      (if w.dep then bindArgs w.ps vs [] else []) := by
    cases w.dep
    · exact trivial
    · exact hctx
  rcases hb _ _ _ _ _ _ _ _ _ hctx' ⟨w', hw', hac ▸ hev⟩ hG1 with ⟨x, hx, h⟩ | ⟨v0, w0, he0, hw0, hv0, hr0⟩
  · exact .inl ⟨x, List.mem_append_right _ hx, h⟩
  refine absurd ?_ hno
  have hww : w' = w0 := trV_inj_plain hD hpd _ _ _ hqf hw' (hw0 rfl).1
    (hev.symm.trans ((congrArg (__smtx_model_eval M) hac).symm.trans he0))
  subst hww
  have hAt := atomsOk_link (r := r) (L := L) (C := codesT O R.program (linkCd O R.program))
    (CT := linkCT O (linkCd O R.program) R L) hO hTW
    (Cd := CodeTy O R L) fun g T v h1 h2 h3 => codeTy_of_typed h1 h2 h3
  have hh : ∀ {T : Ty} {E : List Binding} {v : Value},
      hasK (linkPred R r L).atomH (linkPred R r L).depth [] T k = true →
      O.has_type R.program (.Env [] E) v T = true → Has (L.sig R).kinds (CodeTy O R L) k v :=
    fun h hv => hasK_sound (m := sizeOf _ + 1) hO hTW
      (fun tenv T k h bs v _ hv => hAt.has tenv T k h bs v hv) _ h (Nat.lt_succ_self _) hv
  have := Inox.Lowered.vk_inj_eq hL.typed.inj.1 hL.typed.inj.2.1 hL.typed.inj.2.2 (hh hk2 (hre [])) heq (hh hk1 hv0)
    hvk' hr0
  exact this ▸ hv0

end Sound

/-- The calls of typing symbols that the definitions of the script name. -/
def symCalls (r : TermSteps) : List SmtTerm :=
  ((r.typingCalls.map __eo_to_smt).filterMap fun
    | .eq _ (.Apply h z) => some (.Apply h z)
    | _ => none).eraseDups

/-- The call `c` is one of a function of the query that applies function values, to all its
arguments. -/
def appCall (R : InputRead) (r : TermSteps) (L : Link) (c : SmtTerm) : Bool :=
  (sigsR r).any fun s => decide (smtHead c = .UConst (nm s.name) (s.toDef (dataOf r)).ty) &&
    decide ((smtArgs c).length = s.params.length) && (s.app || ((L.sig R).apps s.name).isSome)

/-- The typings of the terms of the query that those of the variables of the input, of the terms `ls`,
of the terms of the typing symbols (`symRefs`) and of the uninterpreted functions and their results
(`codeRefs`, `codeResults`) give, through the parts of values and through the applications of function
values among the calls of `J` and among `B` (`appStep`); and those of the arguments `ws` where
function values aren't of their types (`witRefs`). -/
def typedAll (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm))
    (B : List AppTerm) (ls : List TRef) (ws : List ArgWit) :
    List (List SmtTerm × TRef) :=
  let D := dataOf r
  let A := appTermsOf D (sigsR r) J ++ B
  let sc := typedScan R r L
  let rs := typedRefs R r L ++ ls
  let b := linkArgs R r L rs ws A
  let cs := codeRefs R r L A ++ symRefs (linkBuild R r L) (symCalls r)
  let front := rs.map (fun t => ([], t)) ++ (cs ++ codeResults R r L b rs A) ++ ws.flatMap (witRefs D)
  close (fun t => steps D R.ctors R.sorts (L.sig R).cmap sc t ++ appStep R r L b rs A t)
    (typedDepth sc (rs ++ cs.map Prod.snd) + A.length) front front

/-- The term `t` of function values at the erasure of their type, where the typing gives it: always
under partial functions, and where the parameters have no refinements under total ones
(`has_type_erase_isFn`). -/
def eraseRef (R : InputRead) (t : TRef) : Option TRef :=
  if t.tenv.isEmpty && isFnTy t.T && (!R.total || totalFnTy t.T) then
    some { t with T := erase t.T } else none

/-- The calls of the typing symbols of `tys` that hold of the term `t` of function values, at the
erasure of its type: Inox types a function value whose results are refined at the types without the
refinements too. -/
def erasedLeaf (R : InputRead) (r : TermSteps) (tys : List (Id × LK × Ty)) (ok : Ty → LK → Bool) :
    Leaf := fun t =>
  ((eraseRef R t).map (typingLeaf (dataOf r) (sigsR r) tys ok)).getD []

/-- The clauses that the typings of the terms of the query give (`typedAll`): the calls of the
typing symbols, the predicates of the refinements and the invariants of the datatypes; and those that
the arguments `ws` where function values aren't of their types give. -/
def typedAppsX (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm))
    (B : List AppTerm) (ls : List TRef) (ws : List ArgWit) : List SmtTerm :=
  leafClauses
    (fun t => typingLeaf (dataOf r) (sigsR r) L.tys (L.fnKindOk R) t ++
      (erasedLeaf R r L.tys (L.fnKindOk R) t ++
        (predLeaf (linkPredEval R r L) t ++ invLeaf R.sorts (linkPredEval R r L) t)))
    (dropRefuted (typedAll R r L J B ls ws)) ++ chosenClauses (typedScan R r L) ++
    ws.flatMap fun w => witTyping (dataOf r) (sigsR r) (L.openTys R) (L.fnKindOk R) w ++
      appFails R r L (appTermsOf (dataOf r) (sigsR r) J ++ B) w

section
variable (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)

theorem linkPred_interps : linkPred { R with interps := is } r L = linkPred R r L := by
  unfold linkPred
  rw [refs_interps]
  rfl

theorem linkKindTo_interps : linkKindTo { R with interps := is } r L = linkKindTo R r L := by
  unfold linkKindTo
  rw [linkPred_interps]
  rfl

theorem linkBuild_interps : linkBuild { R with interps := is } r L = linkBuild R r L := by
  unfold linkBuild
  rw [linkPredEval_interps]
  rfl

theorem fkOf_interps : fkOf false { R with interps := is }.program = fkOf false R.program := rfl

theorem appArgVal_interps : appArgVal { R with interps := is } r L = appArgVal R r L := by
  funext V tenv ctx e u k B
  unfold appArgVal
  rw [linkKindTo_interps, linkPredEval_interps, fkOf_interps]

theorem appArgVals_interps : appArgVals { R with interps := is } r L = appArgVals R r L := by
  funext V tenv ctx es
  induction es with
  | nil => funext us ks As; cases us <;> cases ks <;> cases As <;> rfl
  | cons e es ih =>
    funext us ks As
    cases us <;> cases ks <;> cases As <;> simp only [appArgVals, appArgVal_interps, ih]

theorem appVal_interps : appVal { R with interps := is } r L = appVal R r L := by
  funext A V tenv ctx e
  unfold appVal
  rw [linkKindTo_interps, appArgVals_interps, sig_interps]

theorem appVals_interps : appVals { R with interps := is } r L = appVals R r L := by
  funext A tenv ctx V G es
  induction es generalizing V G with
  | nil => rfl
  | cons e es ih => simp only [appVals, appVal_interps, ih]

theorem linkArgs_interps (known : List TRef) (ws : List ArgWit) (A : List AppTerm) :
    linkArgs { R with interps := is } r L known ws A = linkArgs R r L known ws A := by
  unfold linkArgs fnWays refWays
  rw [linkKindTo_interps, linkBuild_interps, linkPredEval_interps, appVals_interps, fkOf_interps]

theorem appStep_interps (b : Alts) (known : List TRef) (A : List AppTerm) (t : TRef) :
    appStep { R with interps := is } r L b known A t = appStep R r L b known A t := by
  unfold appStep appStepAt
  rw [linkKindTo_interps]
  rfl

theorem codeResults_interps (b : Alts) (known : List TRef) (A : List AppTerm) :
    codeResults { R with interps := is } r L b known A = codeResults R r L b known A := by
  unfold codeResults appStepAt
  rw [linkKindTo_interps]
  rfl

theorem appFails_interps (A : List AppTerm) (w : ArgWit) :
    appFails { R with interps := is } r L A w = appFails R r L A w := by
  unfold appFails resultApart
  rw [linkKindTo_interps, linkBuild_interps, linkPred_interps]
  rfl

theorem typedAll_interps (J : List (SmtTerm × SmtTerm)) (B : List AppTerm) (ls : List TRef)
    (ws : List ArgWit) :
    typedAll { R with interps := is } r L J B ls ws = typedAll R r L J B ls ws := by
  unfold typedAll
  simp only [linkBuild_interps, linkArgs_interps, appStep_interps, codeResults_interps]
  rfl

end

theorem typedAppsX_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) (B : List AppTerm) (ls : List TRef) (ws : List ArgWit) :
    typedAppsX { R with interps := is } r L J B ls ws = typedAppsX R r L J B ls ws := by
  unfold typedAppsX
  simp only [linkPredEval_interps, typedAll_interps, appFails_interps]
  rfl

theorem appCall_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    appCall { R with interps := is } r L = appCall R r L := rfl

/-- The calls of `J` that `appTermsOf` reads have values where the guards of `J` hold. -/
theorem appTermsOf_ok [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {M : SmtModel} {J : List (SmtTerm × SmtTerm)} (hty : LogosTyping) (hw : model_wf M)
    (hJ : Inv G O P D S M J) : AppTermsOk G O P D S M (appTermsOf D S J) := by
  intro a ha
  obtain ⟨⟨g, c⟩, hm, h⟩ := List.mem_filterMap.mp ha
  simp only at h
  split at h
  · next s z us hs hus =>
    split at h
    · next hsp =>
      obtain ⟨hsp, hgb⟩ := hsp
      cases h
      have hsm := List.mem_of_find?_eq_some hs
      have hhd := List.find?_some hs
      simp only [decide_eq_true_eq] at hhd
      refine ⟨hsm, by rw [← hsp, hhd, hus], ?_⟩
      by_cases hg : g = .Boolean true
      · exact .inr (hJ _ hm (by rw [hg]; simp [__smtx_model_eval]))
      · obtain ⟨b, hb⟩ := Inox.Extend.eval_bool hty hw (hgb.resolve_left hg)
        cases b with
        | true => exact .inr (hJ _ hm hb)
        | false =>
          exact .inl ⟨.not g, by simp [hg], 
            by simp only [__smtx_model_eval, hb]; rfl⟩
    · cases h
  · cases h

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- The typings of `typedAll` hold in the models of the base clauses and definitions of the script
that agree with the evaluation, where the graph interprets the typing symbols by `typingGS`, the
query holds where the input does (`LinkTruth`), the variables are lowerings of values of their
types, and the calls of `J` have values where their guards hold. -/
theorem typedAll_ok (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.opn R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) {B : List AppTerm}
    (hB : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M B) {ls : List TRef}
    (hls : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M ls)
    {ws : List ArgWit}
    (hws : ∀ w ∈ ws, WitOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (typedAll R r L J B ls ws) := by
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hrs := queryRefs_hold (tot := R.total) hO hTW
    (fun h => by simp [partialFns, h]) hV hM.2.1
    ((r.typingCalls.map __eo_to_smt).filterMap fun
      | .eq _ (.Apply _ t) => some t
      | _ => none).eraseDups
  have hrs : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
      (typedRefs R r L ++ ls) := fun t ht =>
    (List.mem_append.mp ht).elim (hrs t) (hls t)
  have hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M
      (appTermsOf (dataOf r) (sigsR r) J ++ B) := fun a ha =>
    (List.mem_append.mp ha).elim (appTermsOf_ok hty hsat.1 hJ a) (hB a)
  have hS := sigOk_of_check hD (foData_of_source hsrc') hsrc.1.1.1.2
  have hb := linkArgs_ok hO hRsp hTW hty hsrc' hP hG hL hM hsat.1 hrs hws hA
  have h0 : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M ((typedRefs R r L ++ ls).map (fun t => ([], t)) ++
        ((codeRefs R r L (appTermsOf (dataOf r) (sigsR r) J ++ B) ++
            symRefs (linkBuild R r L) (symCalls r)) ++
          codeResults R r L (linkArgs R r L (typedRefs R r L ++ ls) ws
            (appTermsOf (dataOf r) (sigsR r) J ++ B))
            (typedRefs R r L ++ ls) (appTermsOf (dataOf r) (sigsR r) J ++ B)) ++
        ws.flatMap (witRefs (dataOf r))) := by
    intro G r' hm
    rcases List.mem_append.mp hm with hm | hm
    swap
    · obtain ⟨w, hw, hm⟩ := List.mem_flatMap.mp hm
      exact witRefs_hold (hws w hw) G r' hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨r'', hr', heq⟩ := List.mem_map.mp hm
      cases heq
      exact .inr (hrs _ hr')
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      swap
      · exact symRefs_ok (c := linkBuild R r L) hO hTW hty hsat.1 hS (anyFields_link L R) hG fnCodes_le (hM.1 1) _ _ _ hm
      obtain ⟨hte, hct, h | ⟨v, w, hv, -⟩⟩ := codeRefs_ok hL hM.1 hS hA hm
      · exact .inl h
      · exact .inr ⟨[], by rw [hct]; trivial, v, w, by rw [hte]; exact hv⟩
    · exact codeResults_ok hO hTW hty hsrc' hP hL hM hsat.1 hrs hA hb _ _ hm
  refine close_sound (fun t ht G' t' hm => ?_) _ _ _ h0 h0
  rcases List.mem_append.mp hm with hm | hm
  · refine steps_sound hO hTW hD hK hty hsat.1 (constDefs_ok hty hsat.1 fun c hc => ?_)
      (fun _ h => absurd h List.not_mem_nil) (foCtors_plain (plainSorts_ok L R)) (anyFields_link L R) ht G' t' hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact hsat.2 t ht
  · exact appStep_ok hO hTW hty hsrc' hP hL hM hsat.1 hrs
      hA hb ht G' t' hm

/-- What `erasedLeaf` gives of a term holds where it holds a function value of its type. -/
theorem erasedLeaf_ok (hO : O.Sound) (hTW : O.TypingWF R.program) {D : List Data}
    {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel} {tys : List (Id × LK × Ty)}
    {ok : Ty → LK → Bool}
    (h : LeafOk D O R.program K C CT M (typingLeaf (dataOf r) (sigsR r) tys ok)) :
    LeafOk D O R.program K C CT M (erasedLeaf R r tys ok) := by
  intro t ht c hc
  unfold erasedLeaf eraseRef at hc
  split at hc
  swap
  · cases hc
  next hcond =>
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, Bool.not_eq_true'] at hcond
  obtain ⟨⟨hte, hT⟩, htot⟩ := hcond
  refine h { t with T := erase t.T } ?_ c hc
  obtain ⟨bs, hctx, v, w, hz, hw, ⟨hvT, hall⟩, hvk⟩ := ht
  rw [hte] at hvT
  refine ⟨bs, hctx, v, w, hz, hw, ⟨?_, hall⟩, hvk⟩
  simp only [hte]
  exact has_type_erase_isFn hO hTW hT (fun h => htot.resolve_left (by simp [h])) hvT bs

/-- The clauses of `typedAppsX` hold in the models of the base clauses and definitions of the script
that agree with the evaluation, where the graph interprets the typing symbols by `typingGS`, the
query holds where the input does (`LinkTruth`), the variables are lowerings of values of their
types, as the terms `ls` hold values of theirs, the calls of `J` have values where their guards hold,
and the applications `B` where their conditions don't,
and the model takes the arguments of `ws` (`WitOk`). -/
theorem typedAppsX_hold (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.opn R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) {B : List AppTerm}
    (hB : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M B) {ls : List TRef}
    (hls : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M ls)
    {ws : List ArgWit}
    (hws : ∀ w ∈ ws, WitOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w) :
    ∀ c ∈ typedAppsX R r L J B ls ws, __smtx_model_eval M c = SmtValue.Boolean true := by
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hpr := linkPredEval_holds hO hRsp hTW hty hsrc' hP hL hM hsat.1
  have hS := sigOk_of_check hD (foData_of_source hsrc') hsrc.1.1.1.2
  have hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M
      (appTermsOf (dataOf r) (sigsR r) J ++ B) := fun a ha =>
    (List.mem_append.mp ha).elim (appTermsOf_ok hty hsat.1 hJ a) (hB a)
  have ht := typingLeaf_ok (S := sigsR r) (CT := linkCT O (linkCd O R.program) R L) hTW
    (codesAtTy_link hO hTW) (fun g g0 k T h => ⟨_, hG g g0 k T h, fun _ hv => typingGB_of hv⟩) (hM.1 1)
  have hl := LeafOk.append ht (.append (erasedLeaf_ok hO hTW ht)
    (.append (predLeaf_ok hO hTW hpr) (invLeaf_ok hO hTW hpr)))
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  swap
  · obtain ⟨w, hw, hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp hc with hc | hc
    · exact witTyping_hold hty hsat.1 (codesAtTy_link hO hTW) fnCodes_erase
        (fun g g0 k T h => ⟨_, by
          rw [hG g g0 k T (openTys_find h).1, (openTys_find h).2, typingGB_open],
          fun _ hv => typingGS_of_open hv⟩) (hM.1 1) (hws w hw)
        c hc
    · exact appFails_hold hO hTW hty hsrc' hP hG hL hM hsat.1 hA
        (hws w hw) c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact leafClauses_sound hty hsat.1 hl
      (dropRefuted_ok hty hsat.1 (typedAll_ok hO hRsp hTW hty hsrc' hK hP hG hL hV hM hsat hJ hB hls hws)) c hc
  · exact chosenClauses_sound hty hsat.1 _ c hc

end Sound

end Inox.Joined
