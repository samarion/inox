/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.AppResults
import Inox.Joined.TotalPred

/-!
# Refinements by predicates that have a value

`Inox.TypedTerms.build` concludes that a term is of a refinement where the predicate holds, from the
negations of the predicate (`Inox.TypedTerms.negs`), which it only has for predicates of integers and
Booleans that call no uninterpreted functions: such a call may have no value, and then neither the
predicate nor its negation holds. Expressions of every type have values by `Inox.Joined.typeU_ok`:
where the functions of the input are total, also those that call uninterpreted functions at arguments
of the types of their parameters. `buildU` is `build` with the refinements by the predicates that
have a Boolean value so (`boolT`), and `typsX` has the clauses that conclude the typings of the query
from it.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-! ## The conclusions of typings -/

/-- The conditions of a value of a refinement whose predicate has a Boolean value by `kd`: that its
negation holds. -/
def predAlts (c : BuildSig) (kd : List TypeBinding → List CVar → Expr → Bool) (rec : Alts) : Alts :=
  fun k _ tenv ctx z T A => match T with
  | .RefinementType y U p => match boundK k with
    | some k' =>
      let ctx' := ⟨y, k', U, A, z⟩ :: ctx
      if kd tenv ctx' p then match (c.pr tenv ctx' (.Not p)).head? with
        | some t => (rec k true tenv ctx z U A).map (· ++ [t])
        | none => []
      else []
    | none => []
  | _ => []

/-- `buildStep`, with `predAlts` where it has nothing. -/
def buildStepU (c : BuildSig) (kd : List TypeBinding → List CVar → Expr → Bool) (rec : Alts) : Alts :=
  fun k full tenv ctx z T A => match buildStep c rec k full tenv ctx z T A with
  | [] => predAlts c kd rec k full tenv ctx z T A
  | l => l

/-- `build`, with the steps of `buildStepU`. -/
def buildU (c : BuildSig) (kd : List TypeBinding → List CVar → Expr → Bool) : Nat → Alts
  | 0 => fun _ _ _ _ _ _ _ => []
  | n + 1 => fun k full tenv ctx z T A =>
    knownAlts c k tenv z T A ++ ((if full then [] else symAlts c k tenv z T A) ++
      buildStepU c kd (buildU c kd n) k full tenv ctx z T A)

section Build
variable [FunTyping] {c : BuildSig} {O : Oracle} {P : Program} {C : Codes} {CT : DCodes}
  {M : SmtModel}

/-- The predicates that `kd` accepts have a Boolean value, where the variables of the context have
values of their types. -/
def BoolsOk (D : List Data) (O : Oracle) (P : Program) (K : Id → Option Id) (C : Codes) (CT : DCodes)
    (M : SmtModel) (kd : List TypeBinding → List CVar → Expr → Bool) : Prop :=
  ∀ tenv ctx bs p, kd tenv ctx p = true → CtxOk D O P K C CT M tenv ctx bs →
    ∃ b, Evs O P (.Env tenv bs) p (.BoolV b)

/-- The conditions of `predAlts` are sound where those under them are. -/
theorem predAlts_ok (hO : O.Sound) (hTW : O.TypingWF P)
    (hpr : PredEvalOk c.data O P c.names C CT M c.pr) {kd : List TypeBinding → List CVar → Expr → Bool}
    (hkd : BoolsOk c.data O P c.names C CT M kd) {rec : Alts} (hrec : RecOk c.data O P c.names C CT M rec) :
    RecOk c.data O P c.names C CT M (predAlts c kd rec) := by
  intro k full tenv ctx bs z T A L hc hz hL
  unfold predAlts at hL
  split at hL
  swap
  · cases hL
  next y U p =>
  split at hL
  swap
  · cases hL
  next k' hk' =>
  simp only at hL
  split at hL
  swap
  · cases hL
  next hk =>
  split at hL
  swap
  · cases hL
  next t ht =>
  obtain ⟨L1, hL1, rfl⟩ := List.mem_map.mp hL
  rcases hrec _ _ _ _ _ _ _ _ _ hc hz hL1 with ⟨g, hg, hgt⟩ | ⟨v, w, he, hf, hT, hr⟩
  · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
  have hr' := boundK_ok (CT := CT) hk' hr
  have hc' : CtxOk c.data O P c.names C CT M tenv
      (⟨y, k', U, A, z⟩ :: ctx) (.Binding y v :: bs) :=
    ⟨rfl, ⟨w, he, hf rfl, ⟨hT, hr'.1⟩, hr'.2⟩, hc⟩
  obtain ⟨b, m, hm⟩ := hkd _ _ _ _ hk hc'
  cases b with
  | true =>
    exact .inr ⟨v, w, he, fun _ => hf rfl,
      (has_type_ref hO hTW).mpr ⟨hT, holds_of_feval hO hTW hm⟩, hr⟩
  | false =>
    obtain ⟨m, hm⟩ := evs_not ⟨m, hm⟩
    exact .inl ⟨t, List.mem_append_right _ (List.mem_singleton_self _),
      hpr tenv _ _ _ hc' ⟨m, Inox.FMono.ftruth_of_bool hm⟩ t (List.mem_of_mem_head? ht)⟩

variable {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}

/-- What `buildU` gives is sound at every depth. -/
theorem buildU_ok (hO : O.Sound)
    (hTW : O.TypingWF (.Program c.funs c.ctors c.sorts is fe ft)) (hty : LogosTyping)
    (hwf : model_wf M) (hD : DataOk c.data)
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    {kd : List TypeBinding → List CVar → Expr → Bool}
    (hkd : BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M kd) {Pq : Program} {G : Graph}
    {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names (CF T)
        (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C) (hcalls : CallsOk G O Pq c.data c.sigs 2 M)
    (hknown : GHold c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.known)
    (hcs : ∀ g, c.consts g = true → ConstOk G O Pq g) : ∀ n,
    RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (buildU c kd n) ∧
    RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
      (buildStepU c kd (buildU c kd n)) := by
  have hstep : ∀ {rec}, RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M rec →
      RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (buildStepU c kd rec) := by
    intro rec hrec k full tenv ctx bs z T A L hc hz hL
    unfold buildStepU at hL
    split at hL
    · exact predAlts_ok hO hTW hpr hkd hrec _ _ _ _ _ _ _ _ _ hc hz hL
    · exact buildStep_ok hO hTW hty hwf hD hfk hpr hG hcalls hcs hrec _ _ _ _ _ _ _ _ _ hc hz hL
  intro n
  induction n with
  | zero =>
    have h0 : RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (buildU c kd 0) := fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h
    exact ⟨h0, hstep h0⟩
  | succ n ih =>
    have h1 : RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (buildU c kd (n + 1)) := by
      intro k full tenv ctx bs z T A L hc hz hL0
      rcases List.mem_append.mp hL0 with hL | hL0
      · exact knownAlts_ok hO hTW hknown hL
      rcases List.mem_append.mp hL0 with hL | hL
      · split at hL
        · cases hL
        · next hf =>
          rw [Bool.not_eq_true] at hf
          subst hf
          exact symAlts_ok hO hTW hG hle hcalls hz hL
      · exact ih.2 _ _ _ _ _ _ _ _ _ hc hz hL
    exact ⟨h1, hstep h1⟩

end Build

/-- What the conclusions of the typings of the query read (`linkBuild`), with the terms that hold values
of their types where the calls of `J` have values, the applications `B` have some or fail, and the
terms `ls` hold values of theirs (`typedAll`). -/
def typBuild (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm))
    (B : List AppTerm) (ls : List TRef) : BuildSig :=
  { linkBuild R r L with known := typedAll R r L J B ls [] }

/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols of the
query, from what `typBuild` gives: those of `Inox.TypedTerms.build`, and those of the refinements whose
predicates have a value by `boolT`. -/
def typsX (R : InputRead) (c : BuildSig) (ks : List SmtTerm) : List SmtTerm :=
  altsClauses c (buildStepU c (boolT R) (buildU c (boolT R) 12)) ks

/-- The clauses of `typsX` hold in the models of the base clauses and definitions of the script that
agree with the evaluation, where the graph interprets the typing symbols by `typingGS`, the variables
are lowerings of values of their types, the calls of `J` have values where their guards hold, the
applications of `B` where their conditions don't, and the terms `ls` hold values of theirs. -/
theorem typsX_hold [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (hty : LogosTyping) (hsrc : sourceCheck r = true)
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
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh)) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) {B : List AppTerm}
    (hB : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M B) {ls : List TRef}
    (hls : RefsHold (dataOf r) O R.program (L.sig R).ctors
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M ls)
    (ks : List SmtTerm) :
    ∀ c ∈ typsX R (typBuild R r L J B ls) ks, __smtx_model_eval M c = SmtValue.Boolean true := by
  unfold typsX
  have hknown := typedAll_ok hO hRsp hTW hty hsrc hP hG hL hV hM hsat hJ hB hls
    (ws := []) (fun _ h => absurd h List.not_mem_nil)
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hsat.1
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hS := sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2
  have hkd : BoolsOk (dataOf r) O R.program (typBuild R r L J B ls).names
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M (boolT R) :=
    fun _ _ _ _ h hc => boolT_ok hO hRsp hTW hit h hc
  exact altsClauses_sound (c := typBuild R r L J B ls) hty hsat.1 hS
    (buildU_ok (c := typBuild R r L J B ls) hO hTW hty hsat.1 hS.data (fkOf_ok false _) hpr hkd hG
      fnCodes_le (hM.1 2) hknown hL.consts 12).2 hknown hG (fun _ h => fnCodes_none h) (hM.1 2) ks

theorem typBuild_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) (B : List AppTerm) (ls : List TRef) :
    typBuild { R with interps := is } r L J B ls = typBuild R r L J B ls := by
  have hb : linkBuild { R with interps := is } r L = linkBuild R r L := by
    unfold linkBuild
    rw [linkPredEval_interps]
    rfl
  simp only [typBuild, hb, typedAll_interps]

theorem typsX_interps (R : InputRead) (is : List Interpretation) :
    typsX { R with interps := is } = typsX R := by
  have hk : boolT { R with interps := is } = boolT R := boolT_interps R is
  funext c ks
  simp only [typsX, hk]

end Inox.Joined
