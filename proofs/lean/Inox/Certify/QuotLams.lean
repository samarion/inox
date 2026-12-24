/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Lambdas
public import Inox.Joined.BuiltFacts
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The lambdas of the query next to quotients

The query of an input with quotients names lambdas of the input by constants (`Link.lc`), and states
the applications of each by an equation (`lamEqs`). `quotLamTab` has those of these equations whose
body is the lowering of the body of the lambda, with results that SMT compares as the input does. The
graph of the query answers the applications of a code as the input applies the function value, and the
body has an equal value where the chosen members of the classes are read (`QuotBase.lamRuns`), so the
applications of these codes run the bodies of the equations (`quotLamTab_means`), and the rules
about lambdas hold of them.
-/

namespace Inox.Certify
open Eo SmtEval Smtm Logos Inox.Semantics Inox.Bridge Inox.Joined Inox.Extend Inox.Lowered
open Inox.Rules (LamCode LamTab LamHead)

/-- The variables that the lambda of the parameters `ps` and the body `b` captures, as the query has
them, but those of the names of `xs`. -/
def quotCapCtx (R : InputRead) (L : Link) (ps : List Param) (b : Expr) (xs : List Id) :
    Id → Option (Expr × LK) := fun z =>
  if occurs_free z (.Lambda ps b) then
    match L.ctx R z with
    | some (.Variable y, k) => if y ∈ xs then none else some (.Variable y, k)
    | _ => none
  else none

/-- Whether the equation `e` is that of a lambda of `Link.lc`, whose body is lowered to that of `e`, with
results of a kind whose equality is kept, for the instances `es`, of a type that SMT compares. -/
def quotLamOk (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) (e : Equation) : Bool :=
  match (sigOf e).params with
  | (c, .IntegerType) :: xs => match L.lc.lookup c with
    | some (ps, b, h) => match (L.sig R).apps h with
      | some (ks, k) =>
        decide ((sigOf e).name = h) && ((queryVars r).lookup c matches some .IntegerType) &&
          decide (xs.map Prod.fst).Nodup && eqTyCheck (dataOf r) (sigOf e).ret &&
          repKind (comparedSorts es.contains (L.sig R).clSorts) k && keysIn (L.sig R).eqSorts k &&
          lamLowersB (L.sig R) (lamBodyCtx (quotCapCtx R L ps b (xs.map Prod.fst)) (param_ids ps)
            (xs.map Prod.fst) ks) b (Inox.Bridge.bodyOf e) k
      | none => false
    | none => false
  | _ => false

/-- The codes of the lambdas of `Link.lc` whose equations `quotLamOk` accepts. -/
def quotLamCodes (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : List LamCode :=
  ((lamEqs r).filter (quotLamOk R r L es)).filterMap (lamCode? (dataOf r) (queryVars r) (.Boolean true))

/-- What the rules know of the lambdas of an input with quotients: the applications that run bodies. -/
def quotLamTab (R : InputRead) (r : TermSteps) (L : Link) (es : List Id) : LamTab :=
  ⟨quotLamCodes R r L es, [], fun _ _ => false⟩

section
variable {Gs G : Graph} [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs]
  {C : Inox.Lowered.Codes} {Cd : Vals} {CT : DCodes}

/-- `LinkLowers.expr`, in environments that bind no type parameters. -/
theorem _root_.Inox.Joined.LinkLowers.expr0 [G.Reads] [S.Selects Gs] (H : LinkLowers Gs G O Ps P S C Cd CT)
    (hO : O.Sound) (hTW : O.TypingWF Ps) (hsrc : Source Gs G O Ps P S C Cd CT) (hAp : AppsOk Gs G O Ps S C Cd CT)
    {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK} (h : Lowers S Γ e e' k) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hT : env_types env = []) {n : Int} {v : Value}
    (hv : feval Gs O Ps n env e = .Ok v) :
    Has S.kinds Cd k v ∧ ∃ v' B', VK S.cmap C k v v' CT ∧
      ∀ m, B' ≤ m → feval G O P m env' e' = .Ok v' := by
  have hS := H.first
  obtain ⟨h0, v', h1, B', -, h2⟩ := lowers_eval0 hO hTW H.funs H.ctors H.none hsrc
    hAp.ok
    (fun f _ _ h => by rw [hS.unints] at h; cases h)
    (fun f _ _ _ h => by rw [hS.unintsT] at h; cases h)
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨H.lam,
      fun t k h => (by rw [hS.valKinds] at h; cases h), fun t h => (by rw [hS.typs] at h; cases h)⟩
    H.inl
    hS.refsOk
    ⟨H.merges, H.constOk,
      fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    (fun h => absurd hS.urefs h)
    (fun hp => ⟨H.part hp, hAp.stuck,
      fun f _ _ h => (by rw [hS.unints] at h; cases h),
      fun f _ _ _ h => (by rw [hS.unintsT] at h; cases h),
      fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h)⟩)
    (hS.tyOk0 hO) n.toNat h B env env' hE hT n (Int.self_le_toNat n) v hv
  exact ⟨h0, v', max n B', h1, fun m hm => h2 m hm⟩

end

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- **The applications of a lambda that `quotLamOk` accepts run its body**, in the graph of the query
of an input with quotients. -/
theorem quotLam_runs {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph E O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L)) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel}
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) {e : Equation} (he : quotLamOk R r L es e = true)
    {q : LamCode} (hq : lamCode? (dataOf r) (queryVars r) (.Boolean true) e = some q) :
    q.Runs (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M := by
  have := H.applies
  have := H.selects
  unfold quotLamOk at he
  unfold lamCode? at hq
  split at he
  swap
  · cases he
  next c xs hpar =>
  rw [hpar] at hq
  cases hq
  split at he
  swap
  · cases he
  next ps b h hlc =>
  split at he
  swap
  · cases he
  next ks k hap =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨hname, hc⟩, hnd⟩, hret⟩, hrk⟩, hkeys⟩, hlow⟩ := he
  replace hc : (queryVars r).lookup c = some .IntegerType := by
    split at hc
    · assumption
    · cases hc
  obtain ⟨bs, bs1, hb1, hE, -, hlam⟩ := H.vars
  cases hb1.symm.trans hbs
  obtain ⟨-, hcap, j, hcj, hj⟩ := hlam c ps b h hlc
  have hcode := hV c _ hc _ hcj
  intro _
  refine ⟨[], bs', ⟨hEnv, fun z T hz => ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hz))
    exact ⟨v, hv, by simpa only [LamCode.term, lamCodeOf, List.lookup_nil] using hV z T hz v hv⟩
  intro c0 C0 xs0 s hh f ws n a hf hfc hws hres
  have hpe := hh.params.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  -- the function value is the code of the closure
  obtain ⟨i, rfl⟩ : ∃ i, f = .IntV i := by
    cases f <;> simp [HasV] at hf
    exact ⟨_, rfl⟩
  have hi : i = j := by
    rw [show (lamCodeOf (dataOf r) (queryVars r) (.Boolean true) e c0 .IntegerType).code =
      .UConst (nm c0) (trT (dataOf r) .IntegerType) from rfl, hcode] at hfc
    simpa [trV] using hfc
  subst hi
  have haT : HasV (dataOf r) a (sigOf e).ret := by
    rw [show (sigOf e).ret = s.ret from hh.ret.symm]
    exact Inox.Rules.sres_hasV hO hty hS hP hh.mem
      (by rw [hh.tys]; exact .cons hf (List.forall₂_map_right_iff.mpr hws)) hres
  have hsn : s.name = h := hh.name.trans hname
  -- the graph answers the application
  obtain ⟨gg, hgg⟩ : ∃ gg, linkGraph E O R r L Q es F h = some gg := H.answers h _ hap
  have hans : gg (.IntV i :: ws) = .Ok a := by
    rcases hres with ⟨-, hres⟩ | ⟨-, f, xs', he, hres⟩
    · by_cases hn : n ≤ 0
      · rw [fcall_zero hn] at hres; cases hres
      · rw [fcall_graph (hsn ▸ hgg) hn] at hres
        exact hres
    · cases he
      rw [fapplyA_other (by intros; simp)] at hres
      cases hres
  obtain ⟨us, u, hus, hvks, hu, hua, hlen, hbody⟩ := H.lamRuns c0 ps b h hlc ks k hap bs hcap i hj gg hgg ws a hans
  -- the body has a value there, which is lowered to that of the body of the equation
  obtain ⟨b1, hb1⟩ := bind_all_ok (ids := param_ids ps) (vs := us) (by rw [param_ids_length, hlen])
  obtain ⟨b2, hb2⟩ := bind_all_ok (ids := xs0.map Prod.fst) (vs := ws) (by simpa using hws.length_eq.symm)
  obtain ⟨m, u2, hev, hveq⟩ := hbody b1 [] (sort_bindings (trim_vars (.Lambda ps b) [] bs)) hb1 (by simp only [capture])
  have hEc : EnvOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (L.sig R).cmap
      (linkCodes E O R.program (linkCd O R.program)) (L.sig R).kinds (quotVals E O R L es F) 0
      (quotCapCtx R L ps b (xs0.map Prod.fst))
      (.Env [] (sort_bindings (trim_vars (.Lambda ps b) [] bs))) (.Env [] bs')
      (linkCT O (linkCd O R.program) R L) := by
    intro z e' k' hz
    unfold quotCapCtx at hz
    split at hz
    swap
    · cases hz
    next hoc =>
    split at hz
    swap
    · cases hz
    next y k'' hctx =>
    split at hz
    · cases hz
    cases hz
    obtain ⟨v, h1, h2⟩ := hE z _ _ hctx
    exact ⟨v, (Inox.Canon.lookup_sort_trim hoc bs).trans h1, h2⟩
  have hE' := envOk_lamBody hEc (ps := param_ids ps) (ys := xs0.map Prod.fst) (by
    intro z e' k' _ hz
    unfold quotCapCtx at hz
    split at hz
    swap
    · cases hz
    split at hz
    swap
    · cases hz
    split at hz
    · cases hz
    next hy =>
    cases hz
    exact ⟨_, rfl, hy⟩) hnd hus hvks hb1 hb2
  obtain ⟨hu2, v', B', hv', hB'⟩ := (lamLowersB_sound hlow).elim
    (fun h => H.lowers.expr0 hO hTW H.source H.apps h hE' rfl hev)
    (fun h => H.lowers.expr0 hO hTW H.source H.apps h (envOk_sbvView hE') rfl hev)
  have hDk := dataOk_of_check (by simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)
  have hvT : HasV (dataOf r) v' (sigOf e).ret :=
    (ev hO hty hS hP.data (call_ty' hO hty hS hP B') hh.body _ v'
      (envTy_bounds hEnv hws hb2) (hB' _ (Int.le_refl _))).1
  exact ⟨ws, b2, B', v', ⟨hws, rfl, hb2⟩, hB' _ (Int.le_refl _),
    (lowered_same H.hyps hkeys hrk hu hu2 hua hv' hveq (eqTy_of_check hDk hret) haT hvT).symm⟩

/-- **The rules about lambdas hold of those of `quotLamTab`**, in the models of the query that have the
values of its variables. -/
theorem quotLamTab_means {E : Bool → Id → Bool} {Q : Quots} {es : List Id} {F : Value → Prop}
    {Own : Value → Ty → Prop} {vs' : List Value} (H : QuotCtx E O R r L Q es F Own vs')
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph E O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L)) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs')
    (hEnv : EnvTy (dataOf r) (queryVars r) (.Env [] bs')) {M : SmtModel}
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs') M) :
    (quotLamTab R r L es).Means (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) M where
  runs q hq := by
    obtain ⟨e, he, hq⟩ := List.mem_filterMap.mp hq
    exact quotLam_runs H hO hTW hty hsrc hS hP hbs hEnv hV (List.mem_filter.mp he).2 hq
  fails _ h := by cases h
  same _ _ _ _ h := by cases h

end

end Inox.Certify
