/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Sources.Sound

/-!
# The lemmas of the kinds that read the paths, in the intended model

The lemmas of `Inox/Reached/Sound.lean` (`unreach_sound`, `guardedEq_sound`, `assumed_sound`, …)
are about any model where the paths `p` have their meanings (`Ctx`) and the activation literals
`J` imply that their calls give values (`Inv`). In the intended model, a target of an `Enables`
step means that the calls of the instances that it starts give values, or that one of its blockers
holds (`StartMeans`).

The paths of that model are those of `Inox/Rules/Enables.lean` for these meanings (`pathsI`,
`ctx_sem`): the definitions of the steps, the calls of the query, and the blockers of the targets
that mean them, and, as `J`, the calls that the starts of the others and the paths give values to (`callsI`). With them, these lemmas hold in the
intended models as they are (`ctx_intended`, `inv_callsI`), and so do the clauses of the kinds
that they decide (`reachedI`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

/-- The clauses that the lemmas of the paths decide in the intended model: a failure of an
application that evaluation goes through doesn't hold (`Unreachable`), an instance of a defining
equation whose guard guards its call, an assumption of a call that its guard reaches. -/
def reachedI (r : TermSteps) (t : Term) : Bool :=
  let p := pathsI r
  let J := callsI r
  let φ := __eo_to_smt t
  p.unreach (dataOf r) (sigsR r) J φ || guardedEq p.eqs J φ || p.assumed (dataOf r) (sigsR r) J φ

/-- The clauses that the lemmas of the query decide in the intended model: instances of the
quantifiers that the query assumes (`instQuery`) and the assumptions of the query under paths
that reach them (`assumedQuery`), in the program without refinements. -/
def queryI (r : TermSteps) (t : Term) : Bool :=
  let p := pathsI r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  p.instQuery (dataOf r) (sigsR r) Γ (queryEv r) (r.query.flatMap Inox.Instantiate.foralls) []
      false t ||
    p.assumedQuery (dataOf r) (sigsR r) Γ (queryEv r) true (__eo_to_smt t)

/-- Of the facts: how many `reachedI` accepts, and how many of those `sourceFacts` doesn't. -/
def reachedIStats (r : TermSteps) : Nat × Nat :=
  let src := Std.HashSet.ofList (Sources.sourceFacts r)
  let ok := r.facts.filter (reachedI r)
  (ok.length, (ok.filter fun t => !src.contains t).length)

/-- `reachedI`, from the paths `p`, the calls `J`, the datatypes `D` and the signatures `S` of
the certificate, which a check of all the facts reads once. -/
def reachedIP (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (t : Term) : Bool :=
  let φ := __eo_to_smt t
  p.unreach D S J φ || guardedEq p.eqs J φ || p.assumed D S J φ

theorem reachedI_eq_P (r : TermSteps) (t : Term) :
    reachedI r t = reachedIP (pathsI r) (callsI r) (dataOf r) (sigsR r) t := rfl

/-- `queryI`, from the paths `p`, the datatypes `D`, the signatures `S`, the variables `Γ`, the
expressions `qs` (`queryEv`) and the quantifiers `Qs` of the query of the certificate, which a
check of all the facts reads once. -/
def queryIP (p : Paths) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (qs : List Expr)
    (Qs : List Term) (t : Term) : Bool :=
  p.instQuery D S Γ qs Qs [] false t || p.assumedQuery D S Γ qs true (__eo_to_smt t)

theorem queryI_eq_P (r : TermSteps) (t : Term) :
    queryI r t = queryIP (pathsI r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryEv r)
      (r.query.flatMap Inox.Instantiate.foralls) t := rfl

section Sound
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The paths of the intended model have their meanings in the intended models of the clauses of
the steps. -/
theorem ctx_intended (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {M : SmtModel}
    (hM : Intended G O P D S Γ env r M) (hnd : (targetsOf r.fresh).Nodup) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true) :
    Ctx G O P D S Γ env (pathsI r) M :=
  { ctx_sem (all := r.fresh) (cands := startCands r) hM.1
      (fun _st hst _t ht => hsub (clause_mem_extend hst ht)) hsat hnd (fun _ h => h)
      hM.2 hbase hE halls with
    known := kSound_baseLits hty hsat.1 fun t ht => hsat.2 t (hsub ht) }

/-- The guards of `callsI` imply that their calls give values, in the intended models. -/
theorem inv_callsI (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e) {M : SmtModel} (hM : Intended G O P D S Γ env r M)
    (hC : Ctx G O P D S Γ env (pathsI r) M) : Inv G O P D S M (callsI r) :=
  inv_guardedCallsOn hO hTW hty hS hP hEnv hDr hSr hEB hC (inv_startsI hM)

end Sound

end Inox.Rules
