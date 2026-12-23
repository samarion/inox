/- Copyright 2009-2026 EPFL, Lausanne -/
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
  fun _ tenv ctx z k T A => match T with
  | .RefinementType y U p =>
    let ctx' := ⟨y, k, U, A, z⟩ :: ctx
    if kd tenv ctx' p then match (c.pr tenv ctx' (.Not p)).head? with
      | some t => (rec true tenv ctx z k U A).map (· ++ [t])
      | none => []
    else []
  | _ => []

/-- `buildStep`, with `predAlts` where it has nothing. -/
def buildStepU (c : BuildSig) (kd : List TypeBinding → List CVar → Expr → Bool) (rec : Alts) : Alts :=
  fun full tenv ctx z k T A => match buildStep c rec full tenv ctx z k T A with
  | [] => predAlts c kd rec full tenv ctx z k T A
  | l => l

/-- `build`, with the steps of `buildStepU`. -/
def buildU (c : BuildSig) (kd : List TypeBinding → List CVar → Expr → Bool) : Nat → Alts
  | 0 => fun _ _ _ _ _ _ _ => []
  | n + 1 => fun full tenv ctx z k T A =>
    symAlts c full tenv z k T A ++
      buildStepU c kd (buildU c kd n) full tenv ctx z k T A

section Build
variable [FunTyping] {c : BuildSig} {O : Oracle} {P : Program} {C : Codes} {CT : DCodes}
  {M : SmtModel}

/-- The predicates that `kd` accepts have a Boolean value, where the variables of the context have
values of their types. -/
def BoolKindsOk (D : List Data) (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (M : SmtModel) (kd : List TypeBinding → List CVar → Expr → Bool) : Prop :=
  ∀ tenv ctx bs p, kd tenv ctx p = true → CtxOk D O P K C CT M tenv ctx bs →
    ∃ b, Evs O P (.Env tenv bs) p (.BoolV b)

/-- The conditions of `predAlts` are sound where those under them are. -/
theorem predAlts_ok (hO : O.Sound) (hTW : O.TypingWF P)
    (hpr : PredEvalOk c.data O P c.names C CT M c.pr) {kd : List TypeBinding → List CVar → Expr → Bool}
    (hkd : BoolKindsOk c.data O P c.names C CT M kd) {rec : Alts} (hrec : RecOk c.data O P c.names C CT M rec) :
    RecOk c.data O P c.names C CT M (predAlts c kd rec) := by
  intro full tenv ctx bs z k T A L hc hz hL
  unfold predAlts at hL
  split at hL
  swap
  · cases hL
  next y U p =>
  simp only at hL
  split at hL
  swap
  · cases hL
  next hkb =>
  split at hL
  swap
  · cases hL
  next t ht =>
  obtain ⟨L1, hL1, rfl⟩ := List.mem_map.mp hL
  rcases hrec _ _ _ _ _ _ _ _ _ hc hz hL1 with ⟨g, hg, hgt⟩ | ⟨v, w, he, hf, hT, hr⟩
  · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
  have hc' : CtxOk c.data O P c.names C CT M tenv
      (⟨y, k, U, A, z⟩ :: ctx) (.Binding y v :: bs) :=
    ⟨rfl, ⟨w, he, (hf rfl).1, ⟨hT, hr⟩, (hf rfl).2⟩, hc⟩
  obtain ⟨b, m, hm⟩ := hkd _ _ _ _ hkb hc'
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
    (hkd : BoolKindsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M kd)
    (hcmp : CmpOk O (.Program c.funs c.ctors c.sorts is fe ft) c.cmp)
    (hkey : KeyOk O (.Program c.funs c.ctors c.sorts is fe ft) c.names C c.key)
    (hup : Inox.TypedTerms.UpOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT c.up) {Pq : Program} {G : Graph}
    (hvals : ValsOk c.data M c.vals)
    {CF : Ty → Codes}
    {opn : Id → Inox.Joined.Mng}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (opn g) c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names (CF T)
        (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C)
    (hsy : Inox.TypedTerms.KnownOk c O (.Program c.funs c.ctors c.sorts is fe ft) C CT CF opn M)
    (hcst : ∀ g K V, c.consts g = some (K, V) → G g = some (constG K V))
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) : ∀ n,
    RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (buildU c kd n) ∧
    RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
      (buildStepU c kd (buildU c kd n)) := by
  have hstep : ∀ {rec}, RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M rec →
      RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (buildStepU c kd rec) := by
    intro rec hrec full tenv ctx bs z k T A L hc hz hL
    unfold buildStepU at hL
    split at hL
    · exact predAlts_ok hO hTW hpr hkd hrec _ _ _ _ _ _ _ _ _ hc hz hL
    · exact buildStep_ok hO hTW hty hwf hD hfk hpr hcmp hkey hup hvals hG hle hcst hcalls hrec
        _ _ _ _ _ _ _ _ _ hc hz hL
  intro n
  induction n with
  | zero =>
    have h0 : RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (buildU c kd 0) := fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h
    exact ⟨h0, hstep h0⟩
  | succ n ih =>
    have h1 : RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (buildU c kd (n + 1)) := by
      intro full tenv ctx bs z k T A L hc hz hL0
      rcases List.mem_append.mp hL0 with hL | hL
      · exact symAlts_ok hO hTW hD hG hle hcmp hup hsy hcalls hz hL
      · exact ih.2 _ _ _ _ _ _ _ _ _ hc hz hL
    exact ⟨h1, hstep h1⟩

end Build

/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols of the
query: those of `Inox.TypedTerms.buildClauses`, and those of the refinements whose predicates have a value by
`boolT`, where the terms of `kn` hold values of their types unless one of their conditions holds. -/
def typsX (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (kn : List (List SmtTerm × TRef))
    (ks : List SmtTerm) : List SmtTerm :=
  let c := linkBuildW R r L V kn
  altsClauses c (buildStepU c (boolT R) (buildU c (boolT R) 12)) ks

/-- The clauses of `typsX` hold in the models that agree with the evaluation, where the graph
interprets the typing symbols by `typingGS`. -/
theorem typsX_hold [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mng R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals)
    {kn : List (List SmtTerm × TRef)} (hkn : GHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M kn)
    (ks : List SmtTerm) :
    ∀ c ∈ typsX R r L V kn ks, __smtx_model_eval M c = SmtValue.Boolean true := by
  unfold typsX
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hS := sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2
  have hkd : BoolKindsOk (dataOf r) O R.program (linkBuildW R r L V kn).names
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M (boolT R) :=
    fun _ _ _ _ h hc => boolT_ok hO hRsp hTW hit h hc
  exact altsClauses_sound (c := linkBuildW R r L V kn) hty hw hvals
    (buildU_ok (c := linkBuildW R r L V kn) hO hTW hty hw hS.data (fkOf_ok false _) hpr hkd (cmpTy_ok hO hTW)
      (linkBuild_key (r := r) (V := V) hO hTW hL.typed.inj.1) hL.typed.syms hvals hG fnCodes_le
      (linkBuild_known (V := V) hO hTW hkn) hL.consts
      (hM.1 1) 12).2 hG (fun _ h => fnCodes_none h)
    (fun _ _ _ _ _ => mng_ty) (hM.1 1) ks

theorem typsX_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) (V : ValSig) :
    typsX { R with interps := is } r L V = typsX R r L V := by
  funext kn ks
  have hk : boolT { R with interps := is } = boolT R := boolT_interps R is
  have hb : linkBuild { R with interps := is } r L V = linkBuild R r L V := by
    unfold linkBuild
    rw [linkPredEval_interps]
    rfl
  simp only [typsX, linkBuildW, hb, hk]

end Inox.Joined
