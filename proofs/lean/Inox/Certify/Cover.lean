/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.NestedSets
import Inox.Rules.CxVacuous
import Inox.Rules.Typed

/-!
# The coverage of the facts of a certificate, once

A certificate is accepted where each of its facts holds in the models that the theorem is about,
given the clauses of its steps and the facts before it. Each fact may hold for its own reason: a
rule of the program covers it (`cov`), or it follows from the facts before it

- where the counterexamples of the quantifiers of the query are ones (`cxsOk`), or
- from the predicates of the members of the sets of the input, nested at any depth (`setRefsOf`).

The last two read nothing of the program, and hold whatever the models that `cov` is about, so
`coverAll` takes `cov` and `coverAll_sound` takes the models `Good`. A new reason of this kind is
one more disjunct of `follows`, and not one more theorem for each of its combinations with the
others.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
  Inox.SetTypings Inox.Justified

/-! ## The facts that follow from those before them -/

/-- Whether `t` follows from the clauses of the steps and the facts `P`, of which `c` is the cache:
where the counterexamples are ones, if `cx`, or from the predicates of the members of the sets
`zs`. -/
def follows (r : TermSteps) (cx : Bool) (zs : List NRef) (c : Thunk Refute.RCache) (P : List Term)
    (t : Term) : Bool :=
  (cx && cxCoversI r c.get t) || setCoveredByN zs (extend r.base r.fresh ++ P) t

/-- Whether `cov` covers each fact of the list, or it follows (`follows`) from the facts `P`, of
which `c` is the cache, and the facts before it. It stops at the first that doesn't. -/
def coverFrom (r : TermSteps) (cx : Bool) (zs : List NRef) (cov : Term → Bool) :
    Thunk Refute.RCache → List Term → List Term → Bool
  | _, _, [] => true
  | c, P, t :: ts =>
    (cov t || follows r cx zs c P t) &&
      coverFrom r cx zs cov (Thunk.mk fun _ => addFact c.get t) (P ++ [t]) ts

/-- Whether `cov` covers each fact of `r`, or it follows from those before it (`follows`). -/
def coverAll (r : TermSteps) (cx : Bool) (zs : List NRef) (cov : Term → Bool) : Bool :=
  coverFrom r cx zs cov (Thunk.mk fun _ => baseCache r) [] r.facts

theorem coverFrom_sound (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps} {cx : Bool}
    {zs : List NRef} {cov : Term → Bool}
    (hcx : cx = true → ∀ M, Good M → Satisfies M (extend r.base r.fresh) → CxOk r M)
    (hzs : ∀ M, Good M → model_wf M → NHold M zs) :
    ∀ (ts : List Term) {c : Thunk Refute.RCache} {P : List Term}, c.get = accOf r P →
      coverFrom r cx zs cov c P ts = true →
      FactsHoldExcept Good cov (extend r.base r.fresh ++ P) ts
  | [], _, _, _, _ => trivial
  | t :: ts, c, P, hc, h => by
    simp only [coverFrom, follows, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨ht, hts⟩ := h
    refine ⟨?_, ?_⟩
    · rcases ht with ht | ⟨hx, ht⟩ | ht
      · exact .inl ht
      · refine .inr fun M hM hsat => cxCoversI_sound hty hsat.1
          (hcx hx M hM ⟨hsat.1, fun a ha => hsat.2 a (List.mem_append_left _ ha)⟩) hsat.2 ?_
        rwa [hc] at ht
      · exact .inr fun M hM hsat => setCoveredByN_sound hty hsat.1 (hzs M hM hsat.1) hsat.2 ht
    · rw [List.append_assoc]
      refine coverFrom_sound hty hcx hzs ts ?_ hts
      show addFact c.get t = _
      rw [hc]
      simp only [accOf, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The coverage theorem.** Where `coverAll` holds, every fact that `cov` doesn't cover holds in
the models `Good`, given the clauses of the steps and the facts before it, if the counterexamples
of the query are ones there, where `cx` says so, and the members of the sets `zs` satisfy their
predicates. -/
theorem coverAll_sound (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps} {cx : Bool}
    {zs : List NRef} {cov : Term → Bool}
    (hcx : cx = true → ∀ M, Good M → Satisfies M (extend r.base r.fresh) → CxOk r M)
    (hzs : ∀ M, Good M → model_wf M → NHold M zs) (h : coverAll r cx zs cov = true) :
    FactsHoldExcept Good cov (extend r.base r.fresh) r.facts := by
  simpa using coverFrom_sound hty hcx hzs r.facts (P := []) rfl h

/-! ## What the input gives of them -/

/-- Whether the counterexamples of the quantifiers of the query are ones: there are none, or each
is at a variable that the link gives any value (`cxCheck`), or the base clauses make its instance
hold only where its quantifier does (`cxVacCheck`). -/
def cxsOk (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  r.skolems.isEmpty || cxCheck R r L || cxVacCheck r

theorem cxOk_of_cxsOk [Inox.Bridge.FunTyping] (hty : LogosTyping) {G : Graph} {O : Oracle}
    {P : Program} {R : InputRead} {r : TermSteps} {L : Link} {bs : List Binding}
    (h : cxsOk R r L = true) (hfree : SkolemsFree G O P R r L bs) {M : SmtModel}
    (hA : Agrees G O P (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M)
    (hsat : Satisfies M r.base) : CxOk r M := by
  simp only [cxsOk, Bool.or_eq_true, List.isEmpty_iff] at h
  rcases h with (h | h) | h
  · intro c k q ψ hm
    rw [h] at hm
    cases hm
  · exact cxOk_of_free hty h hfree hsat.1 hA
  · exact cxOk_of_vac hty hsat.1 h hsat.2

/-- The sets of the input that the link matches with variables of the query, with their depths and
the predicates of their members. -/
def setRefsOf (R : InputRead) (r : TermSteps) (L : Link) : List NRef :=
  nestZsOf (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L)

theorem nHold_setRefsOf [Inox.Bridge.FunTyping] [FunCodes] {R : InputRead} {r : TermSteps}
    {L : Link} {env : Env} {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hset : SetOkN env
      (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L)) :
    NHold M (setRefsOf R r L) :=
  Inox.Rules.nHold_of_qs_env hV (fun _ _ _ _ hq => setNestQs_Γ hq) hset

/-! ## The facts of the paths -/

/-- Whether each fact of `r` is covered where the calls that evaluation goes through have values
(`reachedCoveredT`), is a cyclic fact of `Enables` (`coveredMix`), or follows from the facts
before it. -/
def pathsCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  coverAll r (cxsOk R r L) (setRefsOf R r L)
    (Inox.Rules.coveredMix r (reachedCoveredT r (L.refinements R) (resultRefsOf R r L)
      L.fnT.isEmpty (appRefsOf R r L) [] [] (witFlag R r L) (typedVarsX R r L)))

/-- `pathsCheck`, reading the certificate once rather than once for each fact. -/
def pathsCheckOnce (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  let cover := coverT r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty (appRefsOf R r L) []
    [] (witFlag R r L) (typedVarsX R r L)
  let ec := Inox.Rules.enablesCheck r
  let cands := callCands r
  let cyc := cycTargets r
  let p := Inox.Rules.pathsSemP (pathsOf r) cyc r.fresh
  let J := Inox.Rules.candsOf cands cyc r.fresh
  coverAll r (cxsOk R r L) (setRefsOf R r L) fun t =>
    cover.covers t || (ec && Inox.Rules.cyclicFactQ r p J cands cyc t)

@[csimp] theorem pathsCheck_eq_once : @pathsCheck = @pathsCheckOnce := by
  funext R r L
  simp only [pathsCheck, pathsCheckOnce, reachedCoveredT_eq_cover]
  rfl

theorem pathsCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    pathsCheck { R with interps := is } r L = pathsCheck R r L := by
  simp only [pathsCheck, refs_interps, witFlag_interps, typedVarsX_interps, setRefsOf,
    setNestQs_interps]
  rfl

/-- Where the input is linked with the query (`linkCheck`) and each fact is covered by the paths of
the evaluation or follows from those before it (`pathsCheck`), the input has no solution, whatever
the interpretations of its uninterpreted functions. -/
theorem no_input_solution_paths {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true) (hfacts : pathsCheck R r L = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW vs0 hsol
  let _ : FunTyping := mkTyping (linkHs { R with interps := is } r L)
  obtain ⟨bs0, hbs0, _⟩ := hsol.2.2
  have hlink' : linkCheck { R with interps := is } r L = true := by
    rw [linkCheck_interps_aux]; exact hlink
  have htyped' : typedCheck { R with interps := is } r L = true := by
    rw [typedCheck_interps_aux]; exact htyped
  have hfnT' : fnTCheck { R with interps := is } r L = true := by
    rw [fnTCheck_interps]; exact hfnT
  have hTQ' : O.TypingWF (linkProgram { R with interps := is } r L) := by
    rw [lp_interps]; exact hTQ
  have hfacts' : pathsCheck { R with interps := is } r L = true := by
    rw [pathsCheck_interps]; exact hfacts
  have hft' : { R with interps := is }.funTysOk = true := hft
  have ⟨G, vs', hbase, hnestLink⟩ := input_link_model_base_nest hO hEC hRsp hty hsrc hplain
    hlink' htyped' hft hfnT' rfl hit hTW hTQ' vs0 hsol
  have ⟨hG, hU, hRr, hGd, hNA, hT, hRa, hWvs, ⟨_, _, _, hTysG, hTVs⟩, hSks, hSolQ⟩ := hbase
  refine no_solutionQ_of_reachedTrAtL_nfX (Ls := []) (Lc := [])
    (X := typedVarsX { R with interps := is } r L) sound hO hTQ' hty hAccept hr hcheck htrust hsrc hapart
    (by simp [propsOk, hplain]) hG hU hRr hNA (fun h => (h (by simp [lamEqClauses])).elim) codesFresh_nil
    (fun env => guardsOk_mono (hGd env) hgL) vs'
    (fun ht => (hT ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) hRa
    (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun _ _ _ h => by simp [lamEnvs, lamEnvsFrom] at h) hWvs
    (fun bs hbs M hM => typedVarsX_hold hO hTW (dataOk_of_check (by
      simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hTysG (hTVs bs hbs)
      (hM.1 1) hM.2.1)
    (fun bs hbs => ?_) hSolQ
  exact coverAll_sound hty
    (fun hx M hM hsat => cxOk_of_cxsOk hty hx (hSks bs hbs).1 hM.1
      ⟨hsat.1, fun a ha => hsat.2 a (base_subset_extend _ _ ha)⟩)
    (fun M hM _ => nHold_setRefsOf hM.1.2.1
      (setOkN_of_input_same hO hTW hft' hsol hbs0 (hnestLink bs0 bs hbs0 hbs)))
    hfacts'

end Inox.Certify
