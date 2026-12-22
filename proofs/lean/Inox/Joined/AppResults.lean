/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Applications
import Inox.TypedTerms.Results

/-!
# The typing of the results of function values in the query

Where the script has the application of a function value that a typed term holds, to terms that hold
values of the types of the parameters, the application holds a value of the type of the result, unless
it has none (`appStep`, `appStep_ok`): for the function values of a type of any parameters and of any
result that the link has, dependent or not, in either reading of the query, where they are codes that
a function of the query applies or function values that a dispatcher does. The clauses of the typings
of the query (`typedAppsX`) follow these applications as they follow the parts of values.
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

/-- The typings of the applications `A` of the function value of the term `t`, where the terms
`known` hold values of their types. -/
def appStep (R : InputRead) (r : TermSteps) (L : Link) (known : List TRef) (A : List AppTerm)
    (t : TRef) : List (List SmtTerm × TRef) :=
  match fnParts t.T with
  | none => []
  | some (ps, U, dep) => A.flatMap fun a =>
    if a.z = t.z ∧ linkKindTo R r L t.tenv t.T t.k t.k = true then
      match (appHead (dataOf r) a.s a.us.length t.k).bind (L.sig R).apps, a.s.params.map Prod.snd with
      | some (ks, k), A0 :: As => if tyBeq A0 t.A then
          (argAlts (linkBuild R r L) (linkKindTo R r L) known t.tenv t.ctx ps As ks a.us).map
            fun (G, ctx') => (a.G ++ G, ⟨t.tenv, if dep then ctx' else t.ctx, a.c, k, U, a.s.ret⟩)
        else []
      | _, _ => []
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
    KindToOk O R.program (L.sig R).cmap C CT (L.sig R).kinds (CodeTy O R L) (linkKindTo R r L) := by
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
    (hvk : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k0 v w
      (linkCT O (linkCd O R.program) R L)) {vs ws : List Value}
    (hus : us.map (__smtx_model_eval M) = ws.map (trV (dataOf r)))
    (hws : List.Forall₂ (HasV (dataOf r)) ws As)
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs))
    (hvks : VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
      (linkCT O (linkCd O R.program) R L)) :
    ∃ n v' w', apply O R.program true n v vs = .Ok v' ∧
      __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (z :: us)) =
        trV (dataOf r) w' ∧ HasV (dataOf r) w' s.ret ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v' w' (linkCT O (linkCd O R.program) R L) := by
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
    obtain ⟨ps, b, e, j, B, rfl, rfl, hj, hb⟩ := vk_code_clo hvk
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
      | mk hj hb => exact ⟨_, hj, hb⟩
    obtain ⟨gg, hgg, -, hex⟩ := hL.apps _ _ _ hk _ hcv _ _ hj hb _ _ hvs hvks
    have hm := fapply_mkClo_fuel hq'
    have hq2 := hq'
    rw [fapply_mkClo hgg hnd _ (by
      rw [hlen, ← List.length_map (f := __smtx_model_eval M), hus, List.length_map]) hm] at hq2
    obtain ⟨m', v', hv', hvk'⟩ := hex _ hq2
    refine ⟨m', v', q', hv', ?_, hAS.2.2.2.1 m _ _ q' hws' hq', hvk'⟩
    rw [← htq]
    exact hev _ ((hc n).2.1 s hs happ _ _ _ hvs' hf)

/-- The typings that `appStep` gives of a term hold where the term holds a value of its type. -/
theorem appStep_ok (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {known : List TRef} (hk : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M known)
    {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A) {t : TRef}
    (ht : RefHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M t) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (appStep R r L known A t) := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  intro G' t' hG'
  unfold appStep at hG'
  split at hG'
  · cases hG'
  next ps U dep hparts =>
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
  obtain ⟨bs, hctx, v, w, hzv, hwA, ⟨hvT, -⟩, hvk⟩ := ht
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
  have hb : ∀ n, RecOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (build (linkBuild R r L) n) :=
    build_ok (c := linkBuild R r L) hO hTW hty hw hD (fkOf_ok false _) hpr hG fnCodes_le (hM.1 1)
  rcases argAlts_ok (c := linkBuild R r L) hTW hb (linkKindTo_ok (r := r) hO hTW) hk hctx hws0 hus0
    hG1 with ⟨x, hx, h⟩ | ⟨vs, ws, hvs, hws, hus, hvh', hvks, hctx'⟩
  · exact .inl ⟨x, List.mem_append_right _ hx, h⟩
  refine .inr ?_
  obtain ⟨n, v', w', hv', hev, hw', hvk'⟩ :=
    app_value hO hty hS hP hL hM.1 has hps hcall hg hgk (hz ▸ hzv) hwA0 hvh hvk hus hws hvh' hvks
  have hres := has_type_result hO hTW hparts hvT hvs hv'
  refine ⟨if dep then bindArgs ps vs bs else bs, ?_, v', w', hac ▸ hev, hw', ⟨hres, vk_all hvk'⟩, hvk'⟩
  cases dep
  · exact hctx
  · exact hctx'

end Sound

/-- The clauses that the types of the variables of the input give of the terms of the query
(`Inox.TypedTerms.typingClauses`), through the parts of values and through the applications of
function values among the calls of `J` (`appStep`): the calls of the typing symbols, the predicates
of the refinements and the invariants of the datatypes. -/
def typedAppsX (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) :
    List SmtTerm :=
  let D := dataOf r
  let A := appTermsOf D (sigsR r) J
  let sc := typedScan R r L
  let rs := typedRefs R r L
  let front := rs.map fun t => ([], t)
  leafClauses
    (fun t => typingLeaf D (sigsR r) L.tys (L.fnKindOk R) t ++
      (predLeaf (linkPredTr R r L) t ++ invLeaf R.sorts (linkPredTr R r L) t))
    (close (fun t => steps D R.ctors R.sorts (L.sig R).cmap sc t ++ appStep R r L rs A t)
      (typedDepth sc rs + A.length) front front) ++ chosenClauses sc

theorem typedAppsX_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) :
    typedAppsX { R with interps := is } r L J = typedAppsX R r L J := by
  unfold typedAppsX appStep linkBuild
  rw [linkPredTr_interps, linkPredEval_interps]
  rfl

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

/-- The clauses of `typedAppsX` hold in the models of the base clauses and definitions of the script
that agree with the evaluation, where the graph interprets the typing symbols by `typingGS`, the
query holds where the input does (`LinkTruth`), the variables are lowerings of values of their
types, and the calls of `J` have values where their guards hold. -/
theorem typedAppsX_hold (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).cmap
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
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) :
    ∀ c ∈ typedAppsX R r L J, __smtx_model_eval M c = SmtValue.Boolean true := by
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hpr := linkPredTr_ok hO hRsp hTW hty hsrc' hP hL hM hsat.1
  have hrs := queryRefs_hold hO hTW hV hM.2.1
    ((r.typingCalls.map __eo_to_smt).filterMap fun
      | .eq _ (.Apply _ t) => some t
      | _ => none).eraseDups
  have hl := LeafOk.append (typingLeaf_ok (S := sigsR r) hTW (codesAtTy_link hO hTW) (fun g g0 k T h => ⟨_, hG g g0 k T h,
      fun _ hv => typingGS_of hv⟩) (hM.1 1))
    (.append (predLeaf_ok hO hTW hpr) (invLeaf_ok hO hTW hpr))
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · have h0 : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) M ((typedRefs R r L).map fun t => ([], t)) := by
      intro G r hm
      obtain ⟨r', hr', heq⟩ := List.mem_map.mp hm
      cases heq
      exact .inr (hrs _ hr')
    refine leafClauses_sound hty hsat.1 hl (close_sound (fun t ht G' t' hm => ?_) _ _ _ h0 h0) c hc
    rcases List.mem_append.mp hm with hm | hm
    · refine steps_sound hO hTW hD hK hty hsat.1 (constDefs_ok hty hsat.1 fun c hc => ?_)
        (fun _ h => absurd h List.not_mem_nil) (foCtors_plain (plainSorts_ok L R)) ht G' t' hm
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      exact hsat.2 t ht
    · exact appStep_ok hO hTW hty hsrc' hP hG hL hM hsat.1 hrs
        (appTermsOf_ok hty hsat.1 hJ) ht G' t' hm
  · exact chosenClauses_sound hty hsat.1 _ c hc

end Sound

end Inox.Joined
