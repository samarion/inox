/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SetTypings.Check

/-!
# The theorem on the terms where the members of the sets satisfy their typings

The theorems on the terms (`Inox/Reached/Theorem.lean`) are about all the values of the sorts of
the query's variables: the typings of the source, `((as typing!k T) "free" x)`, are `true` there
(`Inox.typingsTrue`). `no_solution_of_reachedTrAtLS_nf` is `no_solution_of_reachedTrAtL_nf` of the
values whose sets of refined integers, those that the source types as `(Set (! Int :var y :restrict p))`
(`srcSetQs`), have members that satisfy `p` (`Joined.SetBsOk`), as Inox types them: the facts
that follow from these predicates through the clauses of the sets
(`Inox.SetRefs.setJustCovered`) are then not trusted, for any such sets `qs` of the query. The
theorem on the typed solutions (`Inox.TypedSolutions.no_typed_solution_tr`) is its instance at the
sets of the input, which their typings give.
-/

namespace Inox.SetTypings

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined

set_option linter.unusedSectionVars false

variable {fe : FunctionEquality}

/-- In a model that agrees with values whose sets of `qs`, of sets of integers in `Γ`, have
members that satisfy their predicates (`Joined.SetBsOk`), the sets of their constants
(`setZsOf`) do too. -/
theorem setPredsHold_of_qs {D : List Data} {Γ : List (Id × Ty)} {bs : List Binding} {M : SmtModel}
    {qs : List (Id × Id × Expr)} (hV : VarsOk D Γ (Env.Env [] bs) M)
    (hΓ : ∀ q y e, (q, y, e) ∈ qs → Γ.lookup q = some (.SetType .IntegerType))
    (hset : SetBsOk bs qs) : Inox.SetRefs.SetPredsHold M (setZsOf qs) := by
  intro z y e hz
  obtain ⟨⟨q, y', e'⟩, hm, heq⟩ := List.mem_map.mp hz
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  obtain ⟨ws, hl, hws⟩ := hset q y' e' hm
  have hv := hV q _ (hΓ q y' e' hm) _ (by simpa only [env_vars] using hl)
  simp only [trT, trV] at hv
  refine ⟨_, hv, fun d hd => ?_⟩
  have hcan : ∀ w ∈ trVl D ws, __smtx_value_canonical (fun _ => ∅) w = true := by
    intro w hw
    rw [trVl_eq] at hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    obtain ⟨⟨i, rfl⟩, -⟩ := hws u hu
    simp [trV, __smtx_value_canonical]
  rw [Inox.Bridge.setOf_lookup _ _ _ _ hcan] at hd
  simp only [SmtValue.Boolean.injEq, decide_eq_true_eq, trVl_eq] at hd
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
  obtain ⟨⟨i, rfl⟩, hp⟩ := hws u hu
  exact ⟨.IntV i, by simp [trV], hp⟩

/-- `no_solution_of_reachedTrAtL_nf` where the members of the sets `qs` of refined integers of the
query satisfy their predicates, so that the facts that follow from them need no trust. -/
theorem no_solution_of_reachedTrAtLS_nf {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool}
    {qs : List (Id × Id × Expr)}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hRf : propsOk r Rf = true)
    (hqs : ∀ q y e, (q, y, e) ∈ qs → (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup q =
      some (.SetType .IntegerType))
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (hLk : CodesFresh (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r Lc) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
        O.DetC QEquiv.SQ (.has_type
          (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T) true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ q ∈ lamEnvs (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Lc,
          LamCore (dataOf r) (sigsR r) q.2.1 q.2.2 q.1 ∧ LamCap q.2.2 q.1) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → SetOk (Env.Env [] bs) qs) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (Inox.Rules.RulesGood G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          (Inox.SetRefs.setJustCovered r (setZsOf qs)
          (Inox.Rules.coveredMix r (reachedCoveredT r Rf Rr typed Ra Ls Lc wit)))
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs h1 h2 h3 h4 h5 h6 h7 hS h8 =>
    no_solution_of_reachedTrAtL_nf sound hO hTW hty hAccept hr hcheck htrust hsrc hapart hRf hG hU hRr hNA hX hLk
      vs h1 h2 h3 h4 h5 h6 h7 fun bs hbs => Inox.SetRefs.factsHold_of_setJustified hty
        (fun _ hA _ => setPredsHold_of_qs hA.2.1 hqs (hS bs hbs)) (h8 bs hbs)

end Inox.SetTypings
