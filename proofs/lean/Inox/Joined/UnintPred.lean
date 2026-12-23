/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.AppResults

/-!
# The conclusions of the typings of the query

`Inox.TypedTerms.build` concludes that a term is of a refinement where the predicate holds, from the
negations of the predicate (`Inox.TypedTerms.negs`), which it only has for predicates of integers and
Booleans that call no uninterpreted functions: such a call may have no value, and then neither the
predicate nor its negation holds. Expressions of every type have values by `Inox.Joined.typeU_ok`:
where the functions of the input are total, also those that call uninterpreted functions at arguments
of the types of their parameters. `typBuild` has the predicates that have a Boolean value so
(`boolT`), and the terms that hold values of their types (`typedAll`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- What the conclusions of the typings of the query read (`linkBuild`), with the terms that hold values
of their types where the calls of `J` have values, the applications `B` have some or fail, and the
terms `ls` hold values of theirs (`typedAll`). -/
def typBuild (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm))
    (B : List AppTerm) (ls : List TRef) : BuildSig :=
  { linkBuild R r L with known := typedAll R r L J B ls [], bools := boolT R }

/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols of the
query, where the conditions of `Inox.TypedTerms.build` don't hold. -/
def typsX (c : BuildSig) (ks : List SmtTerm) : List SmtTerm :=
  altsClauses c (buildStep c (build c 12)) ks

/-- The clauses of `typsX` hold in the models of the base clauses and definitions of the script that
agree with the evaluation, where the graph interprets the typing symbols by `typingGS`, the variables
are lowerings of values of their types, the calls of `J` have values where their guards hold, the
applications of `B` where their conditions don't, and the terms `ls` hold values of theirs. -/
theorem typsX_hold [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hK : ∀ c d c', (L.sig R).cmap.name c = some c' → (L.sig R).cmap.name d = some c' → c = d)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mng R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query
      (witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)))
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh)) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) {B : List AppTerm}
    (hB : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M B) {ls : List TRef}
    (hls : RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M ls)
    (ks : List SmtTerm) :
    ∀ c ∈ typsX (typBuild R r L J B ls) ks, __smtx_model_eval M c = SmtValue.Boolean true := by
  unfold typsX
  have hknown := typedAll_ok hO hRsp hTW hty hsrc hK hP hG hL hV hM hsat hit hJ hB hls
    (ws := []) (fun _ h => absurd h List.not_mem_nil)
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hsat.1
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hS := sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2
  have hbl : Inox.TypedTerms.BoolsOk (dataOf r) O R.program (typBuild R r L J B ls).names
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
      (typBuild R r L J B ls).bools := fun _ _ _ _ h hc => boolT_ok hO hRsp hTW hit h hc
  have hkey := linkBuild_key (r := r) (C := codesT O R.program (linkCd O R.program)) hO hTW hL.typed.inj.1
  exact altsClauses_sound (c := typBuild R r L J B ls) hty hsat.1 hS
    (buildStep_ok hO hTW hty hsat.1 hS.data (fkOf_ok false _) hpr hbl (cmpTy_ok hO hTW) hkey hL.typed.syms hG
      fnCodes_le hL.consts (hM.1 1)
      (build_ok hO hTW hty hsat.1 hS.data (fkOf_ok false _) hpr hbl (cmpTy_ok hO hTW) hkey hL.typed.syms hG
        fnCodes_le hL.consts (hM.1 1) hknown 12)) hknown hG (fun _ h => fnCodes_none h)
    (fun _ _ _ _ _ => mng_ty) (hM.1 1) ks

theorem typBuild_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) (B : List AppTerm) (ls : List TRef) :
    typBuild { R with interps := is } r L J B ls = typBuild R r L J B ls := by
  have hb : linkBuild { R with interps := is } r L = linkBuild R r L := by
    unfold linkBuild
    rw [linkPredEval_interps]
    rfl
  simp only [typBuild, hb, typedAll_interps, boolT_interps]

end Inox.Joined
