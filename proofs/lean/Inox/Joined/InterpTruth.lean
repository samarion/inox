/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpAgree
public import Inox.Joined.GenericCheck
public import Inox.FEq
public import Inox.QEquiv
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The truth of queries agrees across programs that differ only in their interpretations

A query that is typed through its propositions (`tcQ`) has the same truth (`ftruth`) in two
programs that differ only in their interpretations (`ftruth_interps_iff`), under the hypotheses of
`eval_interps_iff` for the oracles with any answers, where nothing is assumed, and where the
oracle determines the types of the parameters of its quantifiers alike in both programs
(`ParamsAgree`).

`tcQ` types the leaves of a proposition, the expressions that `ftruth` evaluates, as Booleans
without lambdas, and the bodies of its quantifiers under their parameters. It takes no comparisons
of functions (`ExtEquals`, `ExtElementOfSet`, `ExtSubsetOf`).
-/

namespace Inox.Joined
open Inox.Semantics

/-- The context of the body of a quantifier of the parameters `ps` under the context `Γ`. -/
def forallCtx (ps : List Param) (Γ : List (Id × Ty)) : List (Id × Ty) :=
  (param_ids ps).zip (erase_all ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x)))
    ++ Γ

mutual
/-- The proposition `e` is typed in the context `Γ` through its propositions: its leaves are
Booleans without lambdas, and its quantifiers have parameters that `pok` takes and typed bodies. -/
def tcQ (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (pok : List Param → Bool) (Γ : List (Id × Ty)) : Expr → Bool
  | .PropAnd es | .PropOr es => tcQs cs ss GT pok Γ es
  | .PropImplies a b | .PropEquals a b => tcQ cs ss GT pok Γ a && tcQ cs ss GT pok Γ b
  | .PropNot a => tcQ cs ss GT pok Γ a
  | .PropIf c t f => tcQ cs ss GT pok Γ c && tcQ cs ss GT pok Γ t && tcQ cs ss GT pok Γ f
  | .Forall ps b => pok ps && tcQ cs ss GT pok (forallCtx ps Γ) b
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => false
  | e => isTy .BooleanType (tcE cs ss GT [] Γ e) && !hasLam 1000000 e

def tcQs (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (pok : List Param → Bool) (Γ : List (Id × Ty)) : List Expr → Bool
  | [] => true
  | e :: es => tcQ cs ss GT pok Γ e && tcQs cs ss GT pok Γ es
end

/-- `p` holds of the leaves of the proposition `e`, the expressions that `ftruth` evaluates. -/
def QLeaves (p : Expr → Prop) : Expr → Prop
  | .PropAnd es | .PropOr es => ∀ a, (h : a ∈ es) → QLeaves p a
  | .PropImplies a b | .PropEquals a b => QLeaves p a ∧ QLeaves p b
  | .PropNot a => QLeaves p a
  | .PropIf c t f => QLeaves p c ∧ QLeaves p t ∧ QLeaves p f
  | .Forall _ b => QLeaves p b
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => True
  | e => p e
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | (simp_wf; have := List.sizeOf_lt_of_mem h; omega)
    | (simp_wf; omega)
    | simp_wf

/-- The oracle determines alike in `P` and `P'` whether values have the types of parameters that
`pok` takes, in environments of no type bindings; and the values that it doesn't determine to be of
other types in `P` are values of `TCVA A P` at their types. -/
structure ParamsAgree (A : Ask) (O : Oracle) (P P' : Program) (pok : List Param → Bool) : Prop where
  det : ∀ vars vs ps β, pok ps = true →
    (O.DetC QEquiv.SQ (.params_have_types P (.Env [] vars) vs ps) β ↔
      O.DetC QEquiv.SQ (.params_have_types P' (.Env [] vars) vs ps) β)
  typed : ∀ vars vs ps, pok ps = true →
    (O.WFC (.params_have_types P (.Env [] vars) vs ps) →
      O.params_have_types P (.Env [] vars) vs ps = true) →
    TCVLA A P (erase_all ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) vs

section
variable {A : Ask} {O : Oracle} {P P' : Program} {pok : List Param → Bool}

/-- **The truth of queries agrees across interpretations.** Where `P'` differs from `P` only in
its interpretations, which have the same results as those of `P` at arguments of their types,
the oracles with any answers compare values of `TCVA A P` alike in both, nothing is assumed, and
the oracle determines the types of the parameters of quantifiers alike, a query that `tcQ`
types, in an environment of such values, has the same truth in both programs, maybe with
different fuels: it holds in one where it holds in the other, fails where it fails, and gets
stuck where it gets stuck. -/
theorem ftruth_interps_iff [EvalAdmits A P] [DataFree A] (hO : O.Sound) (hTW : O.Answered)
    (hP : AlikeBut P P') (hC : ∀ qa, CollsOk A (O.withAnswers qa) P)
    (hM : ∀ qa, CallMono (O.withAnswers qa) P)
    (hops : ∀ qa qa', OpsAgree A P (fun _ => False) (O.withAnswers qa) P (O.withAnswers qa') P')
    (hops' : ∀ qa qa', OpsAgree A P (fun _ => False) (O.withAnswers qa') P' (O.withAnswers qa) P)
    (hI : ∀ qa qa', InterpsAgree A P (O.withAnswers qa) P (O.withAnswers qa') P')
    (hI' : ∀ qa qa', InterpsAgree A P (O.withAnswers qa') P' (O.withAnswers qa) P)
    (hQ : AsmsIn A P (fun _ => False)) (hpa : ParamsAgree A O P P' pok)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
    {q : Expr} (hq : tcQ (pCs P) (pSs P) GT pok Γ q = true)
    (hl : QLeaves (AsmsOk (fun _ => False)) q) {bs : List Binding} (hE : CtxVA A P Γ bs)
    (hB : CtxBound Γ bs q) (r : Result Bool) (hr : r ≠ .OutOfFuel) :
    (∃ n, ftruth noGraph O P n (.Env [] bs) q = r) ↔ ∃ n, ftruth noGraph O P' n (.Env [] bs) q = r := by
  sorry

end

end Inox.Joined
