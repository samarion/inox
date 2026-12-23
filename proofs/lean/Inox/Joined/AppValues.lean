/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamRuns
import Inox.Joined.Valued
import Inox.TypedTerms.Refuted
import Inox.TypedTerms.Results
import Inox.TypedTerms.Symbols
import Inox.TypedTerms.ValuedPreds

/-!
# The values of the applications of function values in the query

An application of the script of a function value that a term holds, to terms that hold values of the
kinds of its parameters, holds the lowering of the value of the application in the semantics
(`app_value`). So the applications in a predicate of the input, of the variables whose values terms
hold, have values where the script has them and where they are called (`appVals`, `appVals_ok`): the
predicates of refinements may apply function values.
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

theorem anyFields_link (L : Link) (R : InputRead) : AnyFields (L.sig R).cmap := by
  intro c s tps ks h
  have h := sig_plain L R c s tps ks h
  clear * - h
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [SubAny, Bool.and_eq_true]
    refine ⟨?_, ih h.2⟩
    cases k <;> first | rfl | simp [LK.plain] at h

/-- The kind of the values of a kind of the link that are integers or Booleans. -/
def scalarK : LK → Option SK
  | .int => some .int
  | .bool => some .bool
  | _ => none

/-- The variable that stands for the term of an argument in `appArgVal`. -/
def argName : Id := "inox.arg"

/-- The value of `e`, an argument of an application in a predicate at the terms of `ctx`, is what
the term `u` holds, at the kind `k` and of the type `A` of the query: `e` is a variable of `ctx` of
this term, or an integer or Boolean that is translated to it. The expressions of `V` have values. -/
def appArgVal (R : InputRead) (r : TermSteps) (L : Link) (V : List (Expr × SK)) (tenv : List TypeBinding)
    (ctx : List CVar) (e : Expr) (u : SmtTerm) (k : LK) (A : Ty) : Bool :=
  (match e with
    | .Variable x => match ctx.find? fun v => decide (v.x = x) with
      | some v => decide (v.t = u) && tyBeq v.A A && linkKindTo R r L tenv v.T v.k k
      | none => false
    | _ => false) ||
  match scalarK k with
  | some sk => tyBeq A (if sk = .int then .IntegerType else .BooleanType) &&
      decide (valA (fkOf false R.program) V (ctxK tenv ctx) e = some sk) &&
      !occurs_free argName e &&
      decide (linkPredEval R r L tenv (⟨argName, k, A, A, u⟩ :: ctx)
        (.Not (.Equals (.Variable argName) e)) = [.not (.eq u u)])
  | none => false

/-- `appArgVal` of each argument. -/
def appArgVals (R : InputRead) (r : TermSteps) (L : Link) (V : List (Expr × SK))
    (tenv : List TypeBinding) (ctx : List CVar) :
    List Expr → List SmtTerm → List LK → List Ty → Bool
  | [], [], [], [] => true
  | e :: es, u :: us, k :: ks, A :: As =>
    appArgVal R r L V tenv ctx e u k A && appArgVals R r L V tenv ctx es us ks As
  | _, _, _, _ => false

/-- The kind of the value of the application `e` of a variable of `ctx`, in a predicate at the terms
of `ctx`, where one of the applications `A` of the script is it, and the conditions unless which it
has a value. -/
def appVal (R : InputRead) (r : TermSteps) (L : Link) (A : List AppTerm) (V : List (Expr × SK))
    (tenv : List TypeBinding) (ctx : List CVar) : Expr → Option (List SmtTerm × SK)
  | .Application (.Variable x) es =>
    match ctx.find? fun v => decide (v.x = x) with
    | some v => A.findSome? fun a =>
      if a.z = v.t ∧ linkKindTo R r L tenv v.T v.k v.k = true then
        match (appHead (dataOf r) a.s a.us.length v.k).bind (L.sig R).apps, a.s.params.map Prod.snd with
        | some (ks, k), A0 :: As =>
          if tyBeq A0 v.A && appArgVals R r L V tenv ctx es a.us ks As then
            (scalarK k).map (a.G, ·)
          else none
        | _, _ => none
      else none
    | none => none
  | _ => none

/-- Those of the applications `es` that have values unless one of the conditions holds, each with the
kind of its value, after those of `V` with the conditions `G`. The arguments of an application may
have the applications before it. -/
def appVals (R : InputRead) (r : TermSteps) (L : Link) (A : List AppTerm) (tenv : List TypeBinding)
    (ctx : List CVar) : List (Expr × SK) → List SmtTerm → List Expr → List (Expr × SK) × List SmtTerm
  | V, G, [] => (V, G)
  | V, G, e :: es => match appVal R r L A V tenv ctx e with
    | some (G', k) => appVals R r L A tenv ctx ((e, k) :: V) (G ++ G') es
    | none => appVals R r L A tenv ctx V G es

mutual
/-- The applications in the predicate `e`, those in the arguments of another before it. -/
def appsIn : Expr → List Expr
  | .Application f es => appsInL es ++ [.Application f es]
  | .Not a => appsIn a
  | .Equals a b | .Implies a b | .LessThan a b | .LessEquals a b | .GreaterThan a b
  | .GreaterEquals a b | .Plus a b | .Minus a b | .Times a b | .Assume a b => appsIn a ++ appsIn b
  | .And es | .Or es => appsInL es
  | _ => []
/-- `appsIn` of each expression. -/
def appsInL : List Expr → List Expr
  | [] => []
  | e :: es => appsIn e ++ appsInL es
end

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

/-- The arguments of a call of a function of the query are values of the types of its parameters. -/
theorem called_args {P : Program} {D : List Data} {S : List Sig} {M : SmtModel} (hS : SigOk D S)
    {s : Sig} (hs : s ∈ S) {z : SmtTerm} {us : List SmtTerm} {A0 : Ty} {As : List Ty}
    (hps : s.params.map Prod.snd = A0 :: As)
    (hcall : Called G O P D S M (spine (.UConst (nm s.name) (s.toDef D).ty) (z :: us))) :
    ∃ ws, List.Forall₂ (HasV D) ws As ∧ us.map (__smtx_model_eval M) = ws.map (trV D) := by
  obtain ⟨s', hs', us', vs', hl, hus', hvs', -⟩ := hcall
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  have hss := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss hargs
  rw [hps] at hvs'
  obtain ⟨f0, vs1, -, hvs1, rfl⟩ := List.forall₂_cons_right_iff.mp hvs'
  simp only [List.map_cons, List.cons.injEq] at hus'
  exact ⟨vs1, hvs1, hus'.2⟩

/-- A variable of a context has the value that its term holds. -/
theorem ctx_find {D : List Data} {P : Program} {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel}
    {tenv : List TypeBinding} {x : Id} {u : CVar} : ∀ {ctx : List CVar} {bs : List Binding},
      CtxOk D O P K C CT M tenv ctx bs → (ctx.find? fun v => decide (v.x = x)) = some u →
      ∃ bs' v w, lookup_var bs x = .Ok v ∧ HoldsAt D O P K C CT M (.Env tenv bs') u.t u.k u.T u.A v w
  | [], _, _, h => by cases h
  | _ :: _, [], h, _ => by simp [CtxOk] at h
  | c :: ctx, .Binding y v :: bs, ⟨hy, ⟨w, hw⟩, hr⟩, h => by
    subst hy
    rw [List.find?_cons] at h
    split at h
    · next hx =>
      cases h
      rw [decide_eq_true_eq] at hx
      exact ⟨bs, v, w, by simp [lookup_var, hx], hw⟩
    · next hx =>
      obtain ⟨bs', v', w', h1, h2⟩ := ctx_find hr h
      have hx : ¬ c.x = x := by simpa using hx
      exact ⟨bs', v', w', by simpa [lookup_var, hx, Ne.symm hx, eq_comm] using h1, h2⟩

/-- What the argument `e` has as its value is what the term `u` holds. -/
theorem appArgVal_ok (hO : O.Sound) (hTW : O.TypingWF R.program) {M : SmtModel}
    (hpr : PredEvalOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (linkPredEval R r L))
    {V : List (Expr × SK)} {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding}
    (hV : Valued O R.program (.Env tenv bs) V)
    (hc : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M tenv ctx bs) {e : Expr} {u : SmtTerm} {k : LK} {A : Ty}
    (h : appArgVal R r L V tenv ctx e u k A = true) {w0 : Value} (hw0 : HasV (dataOf r) w0 A)
    (hu : __smtx_model_eval M u = trV (dataOf r) w0) :
    ∃ v w, Evs O R.program (.Env tenv bs) e v ∧ Has (L.sig R).kinds (CodeTy O R L) k v ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v w
        (linkCT O (linkCd O R.program) R L) ∧
      HasV (dataOf r) w A ∧ __smtx_model_eval M u = trV (dataOf r) w := by
  unfold appArgVal at h
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · split at h
    swap
    · cases h
    split at h
    swap
    · cases h
    next x _ cv hf =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hA⟩, hk⟩ := h
    have hA := tyBeq_eq _ _ hA
    subst hA
    obtain ⟨bs', v, w, hl, he, hwA, ⟨hT, -⟩, hvk⟩ := ctx_find hc hf
    obtain ⟨h1, h2⟩ := linkKindTo_ok (r := r) hO hTW _ _ _ _ hk bs' v w hT hvk
    exact ⟨v, w, ⟨0, evs_var (E := .Env tenv bs) hl 0⟩, h1, h2, hwA, he⟩
  · split at h
    swap
    · cases h
    next sk hsk =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hA, hval⟩, hof⟩, hq⟩ := h
    have hA := tyBeq_eq _ _ hA
    obtain ⟨v, ⟨n, hv⟩, hsv⟩ := valA_ok hO (fkOf_ok false _) hV (ctxK_ok hO hTW hc) e hval
    -- the value `w0` of the term is an integer or a Boolean
    have hk0 : sk.has w0 ∧ O.has_type R.program (.Env tenv bs) w0 A = true ∧
        Has (L.sig R).kinds (CodeTy O R L) k w0 ∧
        VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k w0 w0
          (linkCT O (linkCd O R.program) R L) := by
      cases k <;> simp only [scalarK, reduceCtorEq, Option.some.injEq] at hsk <;> subst hsk
      · simp only [ite_true] at hA
        subst hA
        obtain ⟨i, rfl⟩ := hasV_int hw0
        exact ⟨⟨i, rfl⟩, (has_type_prim hO hTW (by simp)).mpr (by simp), .int i,
          by simp [VK]⟩
      · simp only [reduceCtorEq, ite_false] at hA
        subst hA
        obtain ⟨b, rfl⟩ : ∃ b, w0 = .BoolV b := by
          cases w0 <;> simp [HasV] at hw0 ⊢
        exact ⟨⟨b, rfl⟩, (has_type_prim hO hTW (by simp)).mpr (by simp), .bool b,
          by simp [VK]⟩
    obtain ⟨hs0, hT0, hh0, hvk0⟩ := hk0
    refine ⟨w0, w0, ?_, hh0, hvk0, hw0, hu⟩
    by_cases hne : w0 = v
    · exact ⟨n, hne ▸ hv⟩
    exfalso
    have hc' : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) M tenv (⟨argName, k, A, A, u⟩ :: ctx)
        (.Binding argName w0 :: bs) := ⟨rfl, ⟨w0, hu, hw0, ⟨hT0, vk_all hvk0⟩, hvk0⟩, hc⟩
    have hv' : feval noGraph O R.program n (.Env tenv (.Binding argName w0 :: bs)) e = .Ok v := by
      rw [← hv]
      refine Inox.FLocal.feval_local (fun y hy => ?_) n
      have : argName ≠ y := by rintro rfl; rw [hof] at hy; cases hy
      simp [lookup_var, Ne.symm this]
    have ht := hpr tenv _ _ (.Not (.Equals (.Variable argName) e)) hc' ⟨n, Inox.FMono.ftruth_of_bool (by
      show fevalA _ _ _ _ _ _ _ = _
      have h0 : fevalA (asmC noGraph O R.program) noGraph O R.program n
          (.Env tenv (.Binding argName w0 :: bs)) (.Variable argName) = .Ok w0 :=
        evs_var (by simp [env_vars, lookup_var]) n
      have hv' : fevalA (asmC noGraph O R.program) noGraph O R.program n
          (.Env tenv (.Binding argName w0 :: bs)) e = .Ok v := hv'
      rw [fevalA, feval_boolA, fevalA, h0, hv']
      cases sk
      · obtain ⟨i, rfl⟩ := hs0
        obtain ⟨j, rfl⟩ := hsv
        simp at hne
        simp only
        rw [hO.value_eq]
        simp [hne]
      · obtain ⟨i, rfl⟩ := hs0
        obtain ⟨j, rfl⟩ := hsv
        simp at hne
        simp only
        rw [hO.value_eq]
        simp [hne])⟩ (.not (.eq u u)) (by rw [show linkPredEval R r L tenv _ _ = _ from hq]; exact .head _)
    cases sk
    · obtain ⟨i, rfl⟩ := hs0
      simp [__smtx_model_eval, hu, trV, __smtx_model_eval_eq, native_veq, __smtx_model_eval_not,
        native_not] at ht
    · obtain ⟨i, rfl⟩ := hs0
      simp [__smtx_model_eval, hu, trV, __smtx_model_eval_eq, native_veq, __smtx_model_eval_not,
        native_not] at ht

/-- The arguments have the values that the terms hold. -/
theorem appArgVals_ok (hO : O.Sound) (hTW : O.TypingWF R.program) {M : SmtModel}
    (hpr : PredEvalOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (linkPredEval R r L))
    {V : List (Expr × SK)} {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding}
    (hV : Valued O R.program (.Env tenv bs) V)
    (hc : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M tenv ctx bs) :
    ∀ {es : List Expr} {us : List SmtTerm} {ks : List LK} {As : List Ty} {ws0 : List Value},
      appArgVals R r L V tenv ctx es us ks As = true → List.Forall₂ (HasV (dataOf r)) ws0 As →
      us.map (__smtx_model_eval M) = ws0.map (trV (dataOf r)) →
      ∃ n vs ws, feval_listA (asmC noGraph O R.program) noGraph O R.program n (.Env tenv bs) es = .Ok vs ∧
        us.map (__smtx_model_eval M) = ws.map (trV (dataOf r)) ∧
        List.Forall₂ (HasV (dataOf r)) ws As ∧
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) ∧
        VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
          (linkCT O (linkCd O R.program) R L)
  | [], [], [], [], _, _, .nil, _ =>
    ⟨0, [], [], by rw [feval_listA], rfl, .nil, .tupleNil, by simp [VKs]⟩
  | e :: es, u :: us, k :: ks, A :: As, w0 :: ws0, h, .cons h0 hs, hu => by
    rw [appArgVals, Bool.and_eq_true] at h
    simp only [List.map_cons, List.cons.injEq] at hu
    obtain ⟨v, w, ⟨n, hv⟩, h1, h2, h3, h4⟩ := appArgVal_ok hO hTW hpr hV hc h.1 h0 hu.1
    obtain ⟨m, vs, ws, hvs, h5, h6, h7, h8⟩ := appArgVals_ok hO hTW hpr hV hc h.2 hs hu.2
    refine ⟨max n m, v :: vs, w :: ws, ?_, by simp only [List.map_cons, h4, h5], .cons h3 h6,
      .tupleCons h1 h7, by simp only [VKs]; exact ⟨h2, h8⟩⟩
    have hv : fevalA (asmC noGraph O R.program) noGraph O R.program (max n m) (.Env tenv bs) e = _ :=
      evs_mono hO (Int.le_max_left n m) hv
    have hvs : feval_listA (asmC noGraph O R.program) noGraph O R.program (max n m) (.Env tenv bs) es =
      _ := feval_list_le hO (Int.le_max_right n m) hvs
    rw [feval_listA, hv, hvs]
  | [], _ :: _, _, _, _, h, _, _ | [], [], _ :: _, _, _, h, _, _ | [], [], [], _ :: _, _, h, _, _
  | _ :: _, [], _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, h, _, _
  | _ :: _, _ :: _, _ :: _, [], _, h, _, _ => by simp [appArgVals] at h

/-- The applications of `appVal` have values of their kinds, unless one of the conditions holds. -/
theorem appVal_ok (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hL : LinkTruth O R r L G) {M : SmtModel}
    (hcl : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hpr : PredEvalOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (linkPredEval R r L)) {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A)
    {V : List (Expr × SK)} {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding}
    (hV : Valued O R.program (.Env tenv bs) V)
    (hc : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M tenv ctx bs) {e : Expr} {G' : List SmtTerm} {sk : SK}
    (h : appVal R r L A V tenv ctx e = some (G', sk)) :
    (∃ g ∈ G', __smtx_model_eval M g = .Boolean true) ∨
      ∃ v, Evs O R.program (.Env tenv bs) e v ∧ sk.has v := by
  unfold appVal at h
  split at h
  swap
  · cases h
  next x es =>
  split at h
  swap
  · cases h
  next cv hf =>
  obtain ⟨a, ha, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  swap
  · cases h
  next hz =>
  obtain ⟨hz, hkt⟩ := hz
  split at h
  swap
  · cases h
  next ks k A0 As hhd hps =>
  split at h
  swap
  · cases h
  next hfit =>
  obtain ⟨sk', hsk, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  rw [Bool.and_eq_true] at hfit
  obtain ⟨g, hg, hgk⟩ := Option.bind_eq_some_iff.mp hhd
  obtain ⟨has, hac, hcall⟩ := hA a ha
  rcases hcall with h | hcall
  · exact .inl h
  rw [hac] at hcall
  obtain ⟨bs', f, f', hl, hzv, hwA, ⟨hvT, -⟩, hvk⟩ := ctx_find hc hf
  have hwA0 : HasV (dataOf r) f' A0 := tyBeq_eq _ _ hfit.1 ▸ hwA
  obtain ⟨hvh, hvk⟩ := linkKindTo_ok (r := r) hO hTW _ _ _ _ hkt bs' f f' hvT hvk
  obtain ⟨ws0, hws0, hus0⟩ := called_args hS has hps hcall
  obtain ⟨m, vs, ws, hvs, hev, hws, hvh', hvks⟩ := appArgVals_ok hO hTW hpr hV hc hfit.2 hws0 hus0
  obtain ⟨n, v', w', hv', -, -, hvk'⟩ :=
    app_value hO hty hS hP hL hcl has hps hcall hg hgk (hz ▸ hzv) hwA0 hvh hvk hev hws hvh' hvks
  refine .inr ⟨v', ⟨max m n, ?_⟩, ?_⟩
  · have ha := (Inox.FMono.fapply_mono_all hO (Int.le_max_right m n) f vs).ok
      (fapply_of_apply hO (decides hO hRsp hTW R.program) hv')
    have hvs := feval_list_le hO (Int.le_max_left m n) hvs
    have h0 : fevalA (asmC noGraph O R.program) noGraph O R.program (max m n) (.Env tenv bs)
        (.Variable x) = .Ok f := evs_var (E := .Env tenv bs) hl _
    show fevalA _ _ _ _ _ _ _ = _
    rw [fevalA, h0]
    simp only
    rw [hvs]
    exact ha
  · cases k <;> simp only [scalarK, reduceCtorEq, Option.some.injEq] at hsk <;> subst hsk
    · simp only [VK] at hvk'; exact hvk'.1
    · simp only [VK] at hvk'; exact hvk'.1

/-- The applications of `appVals` have values of their kinds, unless one of the conditions holds. -/
theorem appVals_ok (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hL : LinkTruth O R r L G) {M : SmtModel}
    (hcl : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hpr : PredEvalOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (linkPredEval R r L)) {A : List AppTerm}
    (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A)
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding}
    (hc : CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M tenv ctx bs) :
    ∀ {es : List Expr} {V : List (Expr × SK)} {G' : List SmtTerm},
      ((∃ g ∈ G', __smtx_model_eval M g = .Boolean true) ∨ Valued O R.program (.Env tenv bs) V) →
      (∃ g ∈ (appVals R r L A tenv ctx V G' es).2, __smtx_model_eval M g = .Boolean true) ∨
        Valued O R.program (.Env tenv bs) (appVals R r L A tenv ctx V G' es).1
  | [], _, _, h => h
  | e :: es, V, G', h => by
    rw [appVals]
    split
    · next G1 k he =>
      refine appVals_ok hO hRsp hTW hty hS hP hL hcl hpr hA hc ?_
      rcases h with ⟨g, hg, h⟩ | hV
      · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
      rcases appVal_ok hO hRsp hTW hty hS hP hL hcl hpr hA hV hc he with ⟨g, hg, h⟩ | hv
      · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
      · refine .inr fun p hp => ?_
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hv
        · exact hV p hp
    · exact appVals_ok hO hRsp hTW hty hS hP hL hcl hpr hA hc h

end Sound

end Inox.Joined
