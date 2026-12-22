/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.CallArgs
import Inox.Joined.DiffInput
import Inox.Joined.PostTyped
import Inox.TypedTerms.Results
import Inox.TypedTerms.Symbols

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

The contracts of the functions of the input hold (`InputRead.ContractsHold`): their calls at arguments
of the types of the parameters are of the types of the results, refinements included, those of the
parts of the result too, such as the elements of a set. Under total functions, these calls have values
in the input, whose lowerings the calls of the query hold (`contractResults`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- An application `c`, by the function `s` of the query, of the term `z` of a function value to the
terms `us`, which has a value unless one of the conditions `G` holds. -/
structure AppTerm where
  c : SmtTerm
  s : Sig
  z : SmtTerm
  us : List SmtTerm
  G : List SmtTerm

/-- The applications among the calls of `J`, which have values where their guards hold. -/
def appTermsOf (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) : List AppTerm :=
  J.filterMap fun (g, c) =>
    match S.find? fun s => decide (smtHead c = .UConst (nm s.name) (s.toDef D).ty), smtArgs c with
    | some s, z :: us => if spine (smtHead c) (smtArgs c) = c ∧
          (g = .Boolean true ∨ __smtx_typeof g = .Bool) then
        some ⟨c, s, z, us, if g = .Boolean true then [] else [.not g]⟩ else none
    | _, _ => none

/-- A function value of the type `T`, up to its refinements, is one of those of the type of the
function `g` of the link. -/
def fnKindOk (R : InputRead) (L : Link) (tenv : List TypeBinding) (T : Ty) (g : Id) : Bool :=
  match L.appTy R g with
  | some (.FunctionType Ts U) => tenv.isEmpty && isFnTy T && (!R.total || totalFnTy T) &&
      tyEq 100 (erase T) (erase (.FunctionType Ts U))
  | _ => false

/-- The kinds of the values of the types of the input that the link takes function values to. -/
def linkKindTo (R : InputRead) (r : TermSteps) (L : Link) : KindTo := fun tenv T k0 k =>
  (hasK (linkPred R r L).atomH (linkPred R r L).depth tenv T k &&
    (LK.eqB k0 k || relK (linkPred R r L).atomR ((linkPred R r L).depth + 1) k0 k)) ||
  (LK.eqB k0 k && match k with
    | .code g | .fn g _ => fnKindOk R L tenv T g
    | _ => false)

/-- The function of the link that the application by `s` of a function value of the kind `k` to `n`
arguments calls. -/
def appHead (D : List Data) (s : Sig) (n : Nat) : LK → Option Id
  | .code g => if !s.app && decide (s.name = g) &&
      (plainDatas D).all (plainData D (plainDatas D)) &&
      (match s.params.map Prod.snd with
        | .IntegerType :: As => As.all (qArg (plainDatas D))
        | _ => false) then some g else none
  | .fn g m => if s.app && decide (m = n) then some g else none
  | _ => none

/-- The typings of the applications `A` of the function value of the term `t`, of parameters `ps` and
of a result of the type `U`, which has the parameters bound to the arguments if `dep` says so, where
the terms `known` hold values of their types. -/
def appStepAt (R : InputRead) (r : TermSteps) (L : Link) (known : List TRef) (A : List AppTerm)
    (t : TRef) (ps : List Param) (U : Ty) (dep : Bool) : List (List SmtTerm × TRef) :=
  A.flatMap fun a =>
    if a.z = t.z ∧ linkKindTo R r L t.tenv t.T t.k t.k = true then
      match (appHead (dataOf r) a.s a.us.length t.k).bind (L.sig R).apps, a.s.params.map Prod.snd with
      | some (ks, k), A0 :: As => if tyBeq A0 t.A then
          (argAlts (linkBuild R r L) (linkKindTo R r L) known t.tenv t.ctx ps As ks a.us).map
            fun (G, ctx') => (a.G ++ G, ⟨t.tenv, if dep then ctx' else t.ctx, a.c, k, U, a.s.ret⟩)
        else []
      | _, _ => []
    else []

/-- The typings of the applications `A` of the function value of the term `t`, where the terms
`known` hold values of their types. -/
def appStep (R : InputRead) (r : TermSteps) (L : Link) (known : List TRef) (A : List AppTerm)
    (t : TRef) : List (List SmtTerm × TRef) :=
  match fnParts t.T with
  | none => []
  | some (ps, U, dep) => appStepAt R r L known A t ps U dep

/-- The codes of the interpretations of the uninterpreted functions: the constants of the query that
the lowerings of their calls apply, function values of the types of the functions. Those of a
function at type arguments, which may have no interpretation, are such where one of the applications
`A` of the constant has a value. -/
def codeRefs (R : InputRead) (r : TermSteps) (L : Link) (A : List AppTerm) :
    List (List SmtTerm × TRef) :=
  L.υ.flatMap fun (f, c) =>
    match R.unintTys.find? (·.1 == f), L.ψ.lookup f,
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
def codeResults (R : InputRead) (r : TermSteps) (L : Link) (known : List TRef) (A : List AppTerm) :
    List (List SmtTerm × TRef) :=
  if R.total then (codeRefs R r L A).flatMap fun (G, t) => match fnParts (bareParams t.T) with
    | none => []
    | some (ps, U, dep) => (appStepAt R r L known A t ps U dep).map fun (G', t') => (G ++ G', t')
  else []

/-- The typing of the call `c` of the function of the query of the signature `s`, that the function of
the contract `d` is lowered to at the type arguments `θ`, of the kinds `ks` and `k`: where the
arguments are of the types of the parameters, the call holds a value of the type of the result. -/
def contractAt (R : InputRead) (r : TermSteps) (L : Link) (known : List TRef) (s : Sig)
    (d : Contract) (θ : List Ty) (ks : List LK) (k : LK) (c : SmtTerm) :
    List (List SmtTerm × TRef) :=
  if spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (smtArgs c) = c ∧
      argsTyped (dataOf r) (smtArgs c) (s.params.map Prod.snd) = true then
    (argAlts (linkBuild R r L) (linkKindTo R r L) known (bind_types d.tparams θ []) [] d.ps
      (s.params.map Prod.snd) ks (smtArgs c)).map
        fun (G, ctx') => (G, ⟨bind_types d.tparams θ [], ctx', c, k, d.U, s.ret⟩)
  else []

/-- The function of the contract `d` in the input has its body with the checks of the refinements of
its result, which have values where the refinements hold (`postTy`). -/
def contractOk (R : InputRead) (d : Contract) (θ : List Ty) : Bool :=
  (match lookup_fun R.funs d.f with
    | .Ok (.FunDef g tps ps _ _ b) => decide (g = d.f) && decide (tps = d.tparams) &&
        decide (ps = param_ids d.ps) && exprEq 1000 b (postBody d.U d.body)
    | _ => false) &&
  decide (param_ids d.ps).Nodup && (tenvOk R.sorts 32 (bind_types d.tparams θ []) &&
      hasTyFieldsB R.program && postTy R (bind_types d.tparams θ [])
        (paramsT R.sorts (bind_types d.tparams θ []) d.ps []) d.U) &&
    decide (d.tparams.length = θ.length) && θ.all atomTy

/-- The typings of the calls among `C` of the functions of the input whose results are of refined
types, by their contracts (`InputRead.ContractsHold`), under total functions, where these calls have
values in the input. -/
def contractResults (R : InputRead) (r : TermSteps) (L : Link) (known : List TRef)
    (C : List SmtTerm) : List (List SmtTerm × TRef) :=
  if R.total && realFreeB (dataOf r) then R.contracts.flatMap fun d =>
    let θ := (L.θs.lookup d.f).getD []
    match (L.sig R).funs d.f with
    | some (g, ks, k) =>
      match (sigsR r).find? fun s => decide (s.name = g) && !s.prop with
      | some s => if contractOk R d θ then C.flatMap (contractAt R r L known s d θ ks k) else []
      | none => []
    | none => []
  else []

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- `CodeTy` of the values of a type that `fnKindOk` accepts. -/
theorem fnKindOk_sound (hO : O.Sound) (hTW : O.TypingWF R.program) {tenv : List TypeBinding}
    {T : Ty} {g : Id} (h : fnKindOk R L tenv T g = true) {bs : List Binding} {v : Value}
    (hv : O.has_type R.program (.Env tenv bs) v T = true) : CodeTy O R L g v := by
  unfold fnKindOk at h
  split at h
  · next Ts U hg =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨rfl, hT⟩, htot⟩, he⟩ := h
    have ht : ∀ E, O.has_type R.program (.Env [] E) v (erase (.FunctionType Ts U)) = true := by
      intro E
      rw [← Inox.Lowered.tyEq_eq _ _ _ he]
      exact has_type_erase_isFn hO hTW hT (fun h => htot.resolve_left (by simp [h])) hv E
    exact codeTy_of_typed hg (funPlain_at hO hTW (by simp only [erase, isArrow]) (ht []) rfl
      (erase_erase _).symm) ht
  · cases h

theorem linkKindTo_ok (hO : O.Sound) (hTW : O.TypingWF R.program) {C : Codes} {CT : DCodes} :
    KindToOk O R.program (L.sig R).ctors C CT (L.sig R).kinds (CodeTy O R L) (linkKindTo R r L) := by
  intro tenv T k0 k h bs v w hv hw
  have hA := atomsOk_link (r := r) (L := L) (C := C) (CT := CT) hO hTW
    (Cd := CodeTy O R L) fun g T v h1 h2 h3 => codeTy_of_typed h1 h2 h3
  simp only [linkKindTo, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hh := hasK_sound hO hTW (m := sizeOf v + 1)
      (fun tenv T k h bs v _ hv => hA.has tenv T k h bs v hv) _ h1 (Nat.lt_succ_self _) hv
    refine ⟨hh, ?_⟩
    rcases h2 with h2 | h2
    · exact LK.eqB_eq _ _ h2 ▸ hw
    · exact relK_sound hA _ h2 hh hw
  · have := LK.eqB_eq _ _ h1
    subst this
    refine ⟨?_, hw⟩
    cases k0 <;> simp only [Bool.false_eq_true] at h2
    · exact .code (fnKindOk_sound hO hTW h2 hv)
    · exact .fn (fnKindOk_sound hO hTW h2 hv)

/-- What the applications of `A` say: they are calls of functions of the query, which have values
where their conditions don't hold. -/
def AppTermsOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (M : SmtModel)
    (A : List AppTerm) : Prop :=
  ∀ a ∈ A, a.s ∈ S ∧ a.c = spine (.UConst (nm a.s.name) (a.s.toDef D).ty) (a.z :: a.us) ∧
    ((∃ g ∈ a.G, __smtx_model_eval M g = .Boolean true) ∨ Called G O P D S M a.c)

omit [FunTyping] in
/-- The function that `appHead` gives, as the kind of the function value and the function of the
query say. -/
theorem appHead_spec {D : List Data} {s : Sig} {n : Nat} {k : LK} {g : Id}
    (h : appHead D s n k = some g) :
    (k = .code g ∧ s.app = false ∧ s.name = g ∧
      (plainDatas D).all (plainData D (plainDatas D)) = true ∧
      ∃ As, s.params.map Prod.snd = .IntegerType :: As ∧ ∀ A ∈ As, qArg (plainDatas D) A = true) ∨
    k = .fn g n ∧ s.app = true := by
  unfold appHead at h
  split at h
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩ := h
    split at h4
    · next As hA => exact .inl ⟨rfl, h1, h2, h3, As, hA, List.all_eq_true.mp h4⟩
    · cases h4
  · split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact .inr ⟨by rw [hc.2], hc.1⟩
    · cases h
  · cases h

/-- The application of the function value `v`, whose lowering the term `a.z` holds, to the values
`vs`, whose lowerings the terms `a.us` hold, has a value, whose lowering the term `a.c` holds, where
`a.c` is a call that has a value. -/
theorem app_value (hO : O.Sound) (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) (hL : LinkTruth O R r L G)
    {M : SmtModel} (hc : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    {s : Sig} (hs : s ∈ sigsR r) {z : SmtTerm} {us : List SmtTerm} {A0 : Ty} {As : List Ty}
    (hps : s.params.map Prod.snd = A0 :: As)
    (hcall : Called G O (linkProgram R r L) (dataOf r) (sigsR r) M
      (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (z :: us)))
    {k0 : LK} {g : Id} (hg : appHead (dataOf r) s us.length k0 = some g) {ks : List LK} {k : LK}
    (hk : (L.sig R).apps g = some (ks, k)) {v w : Value}
    (hz : __smtx_model_eval M z = trV (dataOf r) w) (hw : HasV (dataOf r) w A0)
    (hv : Has (L.sig R).kinds (CodeTy O R L) k0 v)
    (hvk : VK (L.sig R).ctors (codesT O R.program (linkCd O R.program)) k0 v w
      (linkCT O (linkCd O R.program) R L)) {vs ws : List Value}
    (hus : us.map (__smtx_model_eval M) = ws.map (trV (dataOf r)))
    (hws : List.Forall₂ (HasV (dataOf r)) ws As)
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs))
    (hvks : VKs (L.sig R).ctors (codesT O R.program (linkCd O R.program)) ks vs ws
      (linkCT O (linkCd O R.program) R L)) :
    ∃ n v' w', apply O R.program true n v vs = .Ok v' ∧
      __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (z :: us)) =
        trV (dataOf r) w' ∧ HasV (dataOf r) w' s.ret ∧
      VK (L.sig R).ctors (codesT O R.program (linkCd O R.program)) k v' w' (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨s', hs', us', vs', hl, hus', hvs', n, q, hres⟩ := hcall
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  have hss : s = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss hargs
  have hvs0 := hvs'
  rw [hps] at hvs0
  obtain ⟨f0, vs1, hf0, hvs1, rfl⟩ := List.forall₂_cons_right_iff.mp hvs0
  simp only [List.map_cons, List.cons.injEq] at hus'
  have htf : trV (dataOf r) f0 = trV (dataOf r) w := hus'.1.symm.trans hz
  have hta : vs1.map (trV (dataOf r)) = ws.map (trV (dataOf r)) := hus'.2.symm.trans hus
  have hev : ∀ x, applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef (dataOf r)).ty))
      ((f0 :: vs1).map (trV (dataOf r))) = x →
      __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (z :: us)) = x := by
    intro x hx
    rw [eval_spine _ _ _ rfl]
    simp only [List.map_cons] at hx ⊢
    rw [hus'.1, hus'.2]
    exact hx
  have hct := call_ty' hO hty hS hP n
  rcases appHead_spec hg with ⟨rfl, happ, rfl, hpd, As', hps', hqa⟩ | ⟨rfl, happ⟩
  · -- a function of the query applies the code
    rw [hps] at hps'
    cases hps'
    rcases hres with ⟨hp, hf⟩ | ⟨ha, -⟩
    swap
    · rw [happ] at ha; cases ha
    have hcv : CodeTy O R L s.name v := by cases hv with | code h => exact h
    obtain ⟨ps, b, e, rfl⟩ : ∃ ps b e, v = Value.ClosureV ps b e :=
      codeTy_clo hcv
    obtain ⟨j, B, rfl, hj, hb⟩ := vk_code_clo hvk
    obtain ⟨i, rfl⟩ := hasV_int hf0
    simp only [trV, SmtValue.Numeral.injEq] at htf
    subst htf
    obtain ⟨gg, hgg, hcong, hex⟩ := hL.apps _ _ _ hk _ hcv _ _ hj hb _ _ hvs hvks
    have hn : ¬ n ≤ 0 := by
      intro h0; rw [fcallA, dite_eq_left h0] at hf; cases hf
    have hf' := hf
    rw [fcall_graph hgg hn] at hf'
    have hsd : DataOk (dataOf r) := hS.data
    have hse := trVs_canonDs hsd hpd vs1 ws As hqa (hasVs_iff.mpr hvs1) (hasVs_iff.mpr hws) hta
    rw [hcong _ (.IntV i :: ws) (by simp only [canonDs, hse])] at hf'
    obtain ⟨m, v', hv', hvk'⟩ := hex _ hf'
    exact ⟨m, v', q, hv', hev _ ((hc n).1 s hs hp [] _ _ hvs' hf), hct.1 s hs hp [] _ _ hvs' hf, hvk'⟩
  · -- a dispatcher applies the function value
    obtain ⟨ha, f, xs, he, hf⟩ : s.app = true ∧ ∃ f xs, f0 :: vs1 = f :: xs ∧
        fapply G O (linkProgram R r L) n f xs = .Ok q := by
      rcases sres_cases hP hs hres with ⟨h, -⟩ | ⟨-, h⟩
      · rw [happ] at h; cases h
      · exact ⟨happ, h⟩
    cases he
    have hcv : CodeTy O R L g v := by cases hv with | fn h => exact h
    obtain ⟨j, ps, hvr, rfl, hnd, hlen⟩ := hvk
    have hAS := hP.app hs happ
    have hws' : List.Forall₂ (HasV (dataOf r)) (mkClo g ps j :: ws) (s.params.map Prod.snd) := by
      rw [hps]; exact .cons hw hws
    obtain ⟨m, q', hq', htq⟩ := hAS.2.2.2.2.1 n _ _ q _ ws hvs' hws'
      (by simp only [List.map_cons, htf, hta]) hf
    obtain ⟨ps', b, e, rfl⟩ := codeTy_clo hcv
    obtain ⟨B, hj, hb⟩ : ∃ B, codesAt (linkCT O (linkCd O R.program) R L) g
        (codesT O R.program (linkCd O R.program)) j = some B ∧ B (.ClosureV ps' b e) := by
      cases hvr with
      | code hj hb => exact ⟨_, hj, hb⟩
    obtain ⟨gg, hgg, -, hex⟩ := hL.apps _ _ _ hk _ hcv _ _ hj hb _ _ hvs hvks
    have hm := fapply_mkClo_fuel hq'
    have hq2 := hq'
    rw [fapply_mkClo hgg hnd _ (by
      rw [hlen, ← List.length_map (f := __smtx_model_eval M), hus, List.length_map]) hm] at hq2
    obtain ⟨m', v', hv', hvk'⟩ := hex _ hq2
    refine ⟨m', v', q', hv', ?_, hAS.2.2.2.1 m _ _ q' hws' hq', hvk'⟩
    rw [← htq]
    exact hev _ ((hc n).2.1 s hs happ _ _ _ hvs' hf)

/-- The typings that `appStepAt` gives of a term `t` hold where the term holds a value `v` of its type,
and where the results of `v` at arguments of the types of the parameters `ps` are of the type `U`. -/
theorem appStepAt_ok (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).ctors
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).ctors
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {t : TRef}
    {bs : List Binding}
    (hctx : CtxOk (dataOf r) O R.program (L.sig R).ctors (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M t.tenv t.ctx bs) {v w : Value}
    (ht : HoldsAt (dataOf r) O R.program (L.sig R).ctors (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (.Env t.tenv bs) t.z t.k t.T t.A v w)
    {ps : List Param} {U : Ty} {dep : Bool}
    (hres : ∀ s n g ks k, appHead (dataOf r) s n t.k = some g → (L.sig R).apps g = some (ks, k) →
      ∀ vs, ParamsTyped O R.program (.Env t.tenv bs) vs ps →
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) → ∀ m q,
          apply O R.program true m v vs = .Ok q →
            O.has_type R.program (.Env t.tenv (if dep then bindArgs ps vs bs else bs)) q U = true) :
    GHold (dataOf r) O R.program (L.sig R).ctors (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (appStepAt R r L known A t ps U dep) := by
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
  obtain ⟨ws0, hws0, hus0⟩ : ∃ ws0, List.Forall₂ (HasV (dataOf r)) ws0 As ∧
      a.us.map (__smtx_model_eval M) = ws0.map (trV (dataOf r)) := by
    obtain ⟨s', hs', us', vs', hl, hus', hvs', -⟩ := hcall
    have hhead := congrArg smtHead hl
    have hargs := congrArg smtArgs hl
    simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
    have hss := sig_eq_of_name hS.nodup has hs' (nm_inj (uconst_inj hhead))
    subst hss hargs
    rw [hps] at hvs'
    obtain ⟨f0, vs1, -, hvs1, rfl⟩ := List.forall₂_cons_right_iff.mp hvs'
    simp only [List.map_cons, List.cons.injEq] at hus'
    exact ⟨vs1, hvs1, hus'.2⟩
  have hb : ∀ n, RecOk (dataOf r) O R.program (L.sig R).ctors (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (build (linkBuild R r L) n) :=
    build_ok (c := linkBuild R r L) hO hTW hty hw hD (fkOf_ok false _) hpr hG fnCodes_le (hM.1 2)
      (fun _ _ h => absurd h List.not_mem_nil) hL.consts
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
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).ctors
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).ctors
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {t : TRef}
    (ht : RefHold (dataOf r) O R.program (L.sig R).ctors (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M t) :
    GHold (dataOf r) O R.program (L.sig R).ctors (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (appStep R r L known A t) := by
  obtain ⟨bs, hctx, v, w, hv⟩ := ht
  unfold appStep
  split
  · exact fun _ _ h => absurd h List.not_mem_nil
  · next hparts =>
    exact appStepAt_ok hO hTW hty hsrc hP hG hL hM hw hk hA hctx hv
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
      ∃ v w, HoldsAt (dataOf r) O R.program (L.sig R).ctors (codesT O R.program (linkCd O R.program))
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
      have hvk := vk_code_of (K := (L.sig R).ctors) hjB hB
      exact ⟨_, .IntV j, ⟨hz, hint, ⟨hT, vk_all hvk⟩, hvk⟩, g, rfl, hr⟩
    · exact absurd (Option.isNone_iff_eq_none.mp hθ) hn
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp ht
    cases he
    refine ⟨rfl, rfl, ?_⟩
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ha
    obtain ⟨ham, ⟨⟨haz, hag⟩, haa⟩, hap⟩ := ha
    rcases hcase with ⟨w, B, hcd, hjB, hB, hT, hr⟩ | ⟨-, hst⟩
    · obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hcd
      have hvk := vk_code_of (K := (L.sig R).ctors) hjB hB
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
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).ctors
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).ctors
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) :
    GHold (dataOf r) O R.program (L.sig R).ctors (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (codeResults R r L known A) := by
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
  refine (appStepAt_ok hO hTW hty hsrc hP hG hL hM hw hk hA (t := t) (bs := []) (by
    rw [hct]; trivial) (by rw [hte]; exact hv) (fun s n g' ks k hg' hk' vs hvs hHas m q ha => ?_)
    G2 t2 hG2).imp_left fun ⟨x, hx, h⟩ => ⟨x, List.mem_append_right _ hx, h⟩
  rw [hte] at hvs ⊢
  rcases appHead_spec hg' with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hkg] at h <;> cases h
  exact resultAt_bare hO hTW hparts hvs (hr htot ks k hk' vs hHas m q ha)

/-- Where the call of a function of the input has a value, at values bound to the names `ids`, the call
of the function `g` of the query that it is lowered to has the lowering of this value at the lowerings
of the arguments. -/
theorem def_call (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hL : LinkTruth O R r L G) {f g : Id} {ks : List LK} {k : LK}
    (hf : (L.sig R).funs f = some (g, ks, k)) {θ : List Ty}
    (hθ : ∀ θ', (L.sig R).finst f = some θ' → TysAt [] θ θ') {ids : List Id} (hnd : ids.Nodup)
    (hidl : ids.length = ks.length) {vs ws : List Value} {bs : List Binding}
    (hbs : bind_all ids vs = .Ok bs) (hlen : ids.length = ws.length)
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs))
    (hvks : VKs (L.sig R).ctors (codesT O R.program (linkCd O R.program)) ks vs ws
      (linkCT O (linkCd O R.program) R L)) {n : Int} {a : Value}
    (ha : eval O R.program true n (.Env [] bs) (.FunctionInvocation f θ (ids.map .Variable)) =
      .Ok a) :
    ∃ m q, fcall G O (linkProgram R r L) m g [] [] ws = .Ok q ∧
      VK (L.sig R).ctors (codesT O R.program (linkCd O R.program)) k a q
        (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨bs', hbs'⟩ := bind_all_ok' (ids := ids) (vs := ws) hlen
  let Γ : Id → Option (Expr × LK) := fun x => ((ids.zip ks).lookup x).map fun k => (.Variable x, k)
  have hc : ((L.accepted R r).sig R).ctors = (L.sig R).ctors ∧
      ((L.accepted R r).sig R).kinds = (L.sig R).kinds ∧
      ((L.accepted R r).sig R).finst = (L.sig R).finst := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl⟩
  have hf' : ((L.accepted R r).sig R).funs f = some (g, ks, k) := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> exact hf
  have hlow : Lowers (((L.accepted R r).sig R).at []) Γ
      (.FunctionInvocation f θ (ids.map .Variable))
      (.FunctionInvocation g [] (ids.map .Variable)) k :=
    .call hf' (fun θ' h => hθ θ' (by rw [← hc.2.2]; exact h))
      (lowers_vars (forall2_imp_mem (lookup_zip_kinds hnd hidl) fun x k' _ h => by
        simp only [Γ, h, Option.map_some]))
  have hEnv : EnvOk G O (linkProgram R r L) ((L.accepted R r).sig R).ctors
      (codesT O R.program (linkCd O R.program)) ((L.accepted R r).sig R).kinds (CodeTy O R L) 0 Γ
      (.Env [] bs) (.Env [] bs') (linkCT O (linkCd O R.program) R L) := by
    rw [hc.1, hc.2.1]
    intro x y k' hx
    obtain ⟨k1, hk1, he⟩ := Option.map_eq_some_iff.mp hx
    cases he
    obtain ⟨v1, w1, h1, h2, h3, h4⟩ := lookup_kinds hbs hbs' hvs hvks x k' hk1
    exact ⟨v1, by simpa [env_vars] using h1, h3, w1, h4,
      fun _ _ => by rw [fevalA]; simpa [env_vars] using h2⟩
  obtain ⟨-, q, hq, m, hm⟩ := hL.truth.value [] Γ _ _ k hlow 0 _ _ hEnv (tyOk_nil _ _) n a
    (Inox.Complete.feval_of_eval hO hRsp hTW ha)
  have hq' := hm m le_rfl
  rw [fevalA] at hq'
  have hl := Inox.Lowered.feval_list_vars (G := G) (O := O) (P := linkProgram R r L) (n := m)
    (env := .Env [] bs') (forall2_imp_mem (bind_lookups hnd hbs') fun x _ _ h => by
      simpa [env_vars] using h)
  simp only [hl] at hq'
  rw [hc.1] at hq
  exact ⟨m, q, hq', hq⟩

omit [FunTyping] in
/-- The type arguments `θ` that are integers or Booleans are themselves, whatever the type parameters
in scope. -/
theorem tysAt_self {Θ : List (Id × Ty)} : ∀ {θ : List Ty}, θ.all atomTy = true → TysAt Θ θ θ
  | [], _ => trivial
  | _ :: _, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨⟨h.1, .inl rfl⟩, tysAt_self h.2⟩

/-- Where the contract of a function holds and the arguments are of the types of the parameters, its
call has a value in the input, of the type of the result, under total functions. -/
theorem contract_call (hO : O.Sound) (hTW : O.TypingWF R.program) (hC : R.InterpsTyped O)
    (htot : R.total = true) {d : Contract} (hd : d ∈ R.contracts) {θ : List Ty}
    (hok : contractOk R d θ = true) {vs : List Value}
    (hvs : ParamsTyped O R.program (.Env (bind_types d.tparams θ []) []) vs d.ps) :
    ∃ n a bs, bind_all (param_ids d.ps) vs = .Ok bs ∧
      eval O R.program true n (.Env [] bs)
        (.FunctionInvocation d.f θ ((param_ids d.ps).map .Variable)) = .Ok a ∧
      O.has_type R.program (.Env (bind_types d.tparams θ []) (bindArgs d.ps vs [])) a d.U = true := by
  simp only [contractOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hfd, hnd⟩, ⟨hE, hF⟩, hpo⟩, hlθ⟩, -⟩ := hok
  split at hfd
  swap
  · cases hfd
  next g tps ps pts rt b hlk =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfd
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩ := hfd
  have hb := exprEq_eq _ _ _ hb
  subst hb
  have hdt := hC.1 d hd θ hlθ
  simp only at hdt
  have hparts : fnParts (.PiType d.ps d.U) = some (d.ps, d.U, true) := by simp [fnParts, hnd]
  obtain ⟨n, a, ha⟩ := has_of_parts hO hTW
    ⟨_, _, _, _, _, by rw [InputRead.program, htot]; rfl⟩ hparts hdt hvs
  have hres := has_type_result hO hTW hparts hdt hvs ha
  obtain ⟨n', bs, hbs, hev⟩ : ∃ n' bs, bind_all (param_ids d.ps) vs = .Ok bs ∧
      eval O R.program true n' (.Env (bind_types d.tparams θ []) bs) d.body = .Ok a := by
    rw [apply] at ha
    split at ha
    · cases ha
    · split at ha
      · next bs hbs =>
        simp only [append_env_nil] at ha
        exact ⟨_, bs, hbs, ha⟩
      · cases ha
      · cases ha
  have hres' : O.has_type R.program (.Env (bind_types d.tparams θ []) bs) a d.U = true := by
    have h : ∀ z, lookup_var bs z = lookup_var (bindArgs d.ps vs []) z := fun z => by
      rw [← lookup_bindArgs (E := []) hnd hbs, append_env_nil]
    rw [← hres]
    exact has_type_agree hTW fun z _ => h z
  have hF := hasTyFieldsB_ok hF
  have hE := tenvOk_sound 32 hE
  have hEs : EnvT O R.program (paramsT R.sorts (bind_types d.tparams θ []) d.ps []) bs := by
    intro x T hx
    obtain ⟨v, hv, ht⟩ := paramsT_ok hO hTW hF hE envT_nil hvs x T hx
    exact ⟨v, by rw [← hv, ← lookup_bindArgs (E := []) hnd hbs, append_env_nil], ht⟩
  obtain ⟨m, hm⟩ := eval_postBody hO hTW hev (postTy_ok hO hTW hC hF hE hEs d.U hpo hres') hres'
  refine ⟨max m 0 + 1, a, bs, hbs, ?_, hres⟩
  have hl : eval_list O R.program true (max m 0 + 1) (.Env [] bs) ((param_ids d.ps).map .Variable) =
      .Ok vs := eval_list_vars (bind_lookups hnd hbs)
  rw [eval, hl]
  simp only [env_types]
  rw [call]
  have hlk' : lookup_fun R.funs d.f = .Ok (.FunDef d.f d.tparams (param_ids d.ps) pts rt
      (postBody d.U d.body)) := hlk
  simp only [show ¬ max m 0 + 1 ≤ 0 by omega, dite_false, InputRead.program, hlk', hbs]
  exact (eval_mono_all hO (by omega) _ _).ok hm

/-- The typings of `contractResults` hold: the calls of the functions of the input that have a value
of their declared type, at arguments of the types of the parameters, hold its lowering. -/
theorem contractResults_ok (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).ctors
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).ctors
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    (C : List SmtTerm) :
    GHold (dataOf r) O R.program (L.sig R).ctors (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (contractResults R r L known C) := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  intro G' t' hG'
  unfold contractResults at hG'
  split at hG'
  swap
  · cases hG'
  next hc =>
  simp only [Bool.and_eq_true] at hc
  obtain ⟨htot, hrf⟩ := hc
  obtain ⟨d, hd, hG'⟩ := List.mem_flatMap.mp hG'
  simp only at hG'
  split at hG'
  swap
  · cases hG'
  next g ks k hf =>
  split at hG'
  swap
  · cases hG'
  next s hs =>
  split at hG'
  swap
  · cases hG'
  next hok =>
  obtain ⟨c, -, hG'⟩ := List.mem_flatMap.mp hG'
  unfold contractAt at hG'
  split at hG'
  swap
  · cases hG'
  next hcs =>
  obtain ⟨hsp, hat⟩ := hcs
  obtain ⟨⟨G1, ctx'⟩, hG1, he⟩ := List.mem_map.mp hG'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hsm := List.mem_of_find?_eq_some hs
  have hsc := List.find?_some hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsc
  obtain ⟨rfl, hpp⟩ := hsc
  obtain ⟨ws0, hus0, hws0⟩ := argsTyped_ok hty hD hrf hw hat (hS.params s hsm)
  have hb : ∀ n, RecOk (dataOf r) O R.program (L.sig R).ctors (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (build (linkBuild R r L) n) :=
    build_ok (c := linkBuild R r L) hO hTW hty hw hD (fkOf_ok false _) hpr hG fnCodes_le (hM.1 2)
      (fun _ _ h => absurd h List.not_mem_nil) hL.consts
  rcases argAlts_ok (c := linkBuild R r L) hTW hb (linkKindTo_ok (r := r) hO hTW) hk
    (bs := []) (ctx := []) trivial hws0 hus0 hG1 with h | ⟨vs, ws, hvs, hws, hus, hvh, hvks, hctx'⟩
  · exact .inl h
  refine .inr ?_
  obtain ⟨n, a, bs0, hbs0, hev, hres⟩ := contract_call hO hTW hL.interps htot hd hok hvs
  simp only [contractOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨-, hnd⟩, -⟩, -⟩, hat⟩ := hok
  have hidl := bind_all_length hbs0
  have hlen := Inox.Lowered.vks_length hvks
  obtain ⟨m, q, hq, hvk⟩ := def_call hO hRsp hTW hL hf (θ := (L.θs.lookup d.f).getD [])
    (fun θ' h => by
      have h' : L.θs.lookup d.f = some θ' := h
      rw [h', Option.getD_some] at hat ⊢
      exact tysAt_self hat) hnd (hidl.symm.trans hlen.2.symm) hbs0
    (hidl.symm.trans hlen.1) hvh hvks hev
  have hqv : HasV (dataOf r) q s.ret := (call_ty' hO hty hS hP m).1 s hsm hpp [] _ _ hws hq
  have hcv : __smtx_model_eval M c = trV (dataOf r) q := by
    rw [← hsp, eval_spine _ _ _ rfl, hus]
    exact (hM.1 m).1 s hsm hpp [] _ _ hws hq
  exact ⟨bindArgs d.ps vs [], hctx', a, q, hcv, hqv, ⟨hres, vk_all hvk⟩, hvk⟩

end Sound

/-- The calls of typing symbols that the definitions of the script name. -/
def symCalls (r : TermSteps) : List SmtTerm :=
  ((r.typingCalls.map __eo_to_smt).filterMap fun
    | .eq _ (.Apply h z) => some (.Apply h z)
    | _ => none).eraseDups

/-- The terms whose typings the definitions of the script name. -/
def typedArgs (r : TermSteps) : List SmtTerm :=
  ((r.typingCalls.map __eo_to_smt).filterMap fun
    | .eq _ (.Apply _ t) => some t
    | _ => none).eraseDups

/-- The call `c` is one of a function of the query that applies function values, to all its
arguments. -/
def appCall (R : InputRead) (r : TermSteps) (L : Link) (c : SmtTerm) : Bool :=
  (sigsR r).any fun s => decide (smtHead c = .UConst (nm s.name) (s.toDef (dataOf r)).ty) &&
    decide ((smtArgs c).length = s.params.length) && (s.app || ((L.sig R).apps s.name).isSome)

/-- The typings of the terms of the query that those of the variables of the input, of the terms of
the typing symbols (`symRefs`), of the uninterpreted functions and their results (`codeRefs`,
`codeResults`) and of the results of the functions of the input (`contractResults`) give, through the parts of values and through the applications of function values among
the calls of `J` (`appStep`). -/
def typedAll (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) :
    List (List SmtTerm × TRef) :=
  let D := dataOf r
  let A := appTermsOf D (sigsR r) J
  let sc := typedScan r
  let rs := typedRefs R r L
  let cs := codeRefs R r L A ++ symRefs (linkBuild R r L) (symCalls r) ++
    contractResults R r L rs (J.map Prod.snd ++ typedArgs r).eraseDups
  let front := rs.map (fun t => ([], t)) ++ (cs ++ codeResults R r L rs A)
  close (fun t => steps D R.ctors R.sorts (L.sig R).ctors sc t ++ appStep R r L rs A t)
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
typing symbols, the predicates of the refinements and the invariants of the datatypes. -/
def typedAppsX (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) :
    List SmtTerm :=
  leafClauses
    (fun t => typingLeaf (dataOf r) (sigsR r) L.tys (L.fnKindOk R) t ++
      (erasedLeaf R r L.tys (L.fnKindOk R) t ++
        (predLeaf (linkPredEval R r L) t ++ invLeaf R.sorts (linkPredEval R r L) t)))
    (typedAll R r L J) ++ chosenClauses (typedScan r)

theorem contractOk_interps (R : InputRead) (is : List Interpretation) (d : Contract) (θ : List Ty) :
    contractOk { R with interps := is } d θ = contractOk R d θ := by
  unfold contractOk
  rw [postTy_interps]
  rfl

theorem contractResults_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (known : List TRef) (C : List SmtTerm) :
    contractResults { R with interps := is } r L known C = contractResults R r L known C := by
  unfold contractResults contractAt linkBuild
  simp only [linkPredEval_interps, contractOk_interps]
  rfl

theorem typedAll_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) :
    typedAll { R with interps := is } r L J = typedAll R r L J := by
  unfold typedAll codeResults appStep appStepAt linkBuild
  simp only [linkPredEval_interps, contractResults_interps]
  rfl

theorem typedAppsX_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) :
    typedAppsX { R with interps := is } r L J = typedAppsX R r L J := by
  unfold typedAppsX
  rw [linkPredEval_interps, typedAll_interps]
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
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).ctors
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).ctors
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) :
    GHold (dataOf r) O R.program (L.sig R).ctors (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (typedAll R r L J) := by
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hrs := queryRefs_hold (tot := R.total) hO hTW
    (fun h => by simp [partialFns, h]) hV hM.2.1
    ((r.typingCalls.map __eo_to_smt).filterMap fun
      | .eq _ (.Apply _ t) => some t
      | _ => none).eraseDups
  have hA := appTermsOf_ok hty hsat.1 hJ
  have hS := sigOk_of_check hD (foData_of_source hsrc') hsrc.1.1.1.2
  have h0 : GHold (dataOf r) O R.program (L.sig R).ctors (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M ((typedRefs R r L).map (fun t => ([], t)) ++
        ((codeRefs R r L (appTermsOf (dataOf r) (sigsR r) J) ++
            symRefs (linkBuild R r L) (symCalls r) ++
            contractResults R r L (typedRefs R r L)
              (J.map Prod.snd ++ typedArgs r).eraseDups) ++
          codeResults R r L (typedRefs R r L) (appTermsOf (dataOf r) (sigsR r) J))) := by
    intro G r' hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨r'', hr', heq⟩ := List.mem_map.mp hm
      cases heq
      exact .inr (hrs _ hr')
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      swap
      · exact contractResults_ok hO hRsp hTW hty hsrc' hP hG hL hM hsat.1 hrs _ _ _ hm
      rcases List.mem_append.mp hm with hm | hm
      swap
      · exact symRefs_ok (c := linkBuild R r L) hO hTW hty hsat.1 hS hG fnCodes_le (hM.1 1) _ _ _ hm
      obtain ⟨hte, hct, h | ⟨v, w, hv, -⟩⟩ := codeRefs_ok hL hM.1 hS hA hm
      · exact .inl h
      · exact .inr ⟨[], by rw [hct]; trivial, v, w, by rw [hte]; exact hv⟩
    · exact codeResults_ok hO hTW hty hsrc' hP hG hL hM hsat.1 hrs hA _ _ hm
  refine close_sound (fun t ht G' t' hm => ?_) _ _ _ h0 h0
  rcases List.mem_append.mp hm with hm | hm
  · refine steps_sound hO hTW hD hty hsat.1 (constDefs_ok hty hsat.1 fun c hc => ?_)
      (fun _ h => absurd h List.not_mem_nil) ht G' t' hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact hsat.2 t ht
  · exact appStep_ok hO hTW hty hsrc' hP hG hL hM hsat.1 hrs
      hA ht G' t' hm

/-- What `erasedLeaf` gives of a term holds where it holds a function value of its type. -/
theorem erasedLeaf_ok (hO : O.Sound) (hTW : O.TypingWF R.program) {D : List Data}
    {K : Id → Option Id} {C : Codes} {CT : DCodes} {M : SmtModel} {tys : List (Id × LK × Ty)}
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
types, and the calls of `J` have values where their guards hold. -/
theorem typedAppsX_hold (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).ctors
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).ctors
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) :
    ∀ c ∈ typedAppsX R r L J, __smtx_model_eval M c = SmtValue.Boolean true := by
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hpr := linkPredEval_holds hO hRsp hTW hty hsrc' hP hL hM hsat.1
  have ht := typingLeaf_ok (S := sigsR r) (CT := linkCT O (linkCd O R.program) R L) hTW
    (codesAtTy_link hO hTW) (fun g g0 k T h => ⟨_, hG g g0 k T h, fun _ hv => typingGS_of hv⟩) (hM.1 1)
  have hl := LeafOk.append ht (.append (erasedLeaf_ok hO hTW ht)
    (.append (predLeaf_ok hO hTW hpr) (invLeaf_ok hO hTW hpr)))
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact leafClauses_sound hty hsat.1 hl
      (typedAll_ok hO hRsp hTW hty hsrc' hP hG hL hV hM hsat hJ) c hc
  · exact chosenClauses_sound hty hsat.1 _ c hc

end Sound

end Inox.Joined
