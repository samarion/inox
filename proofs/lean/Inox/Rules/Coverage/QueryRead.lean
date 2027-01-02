/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.DeclChecks
public import Inox.Sources.ReadBackEq
public import Inox.Sources.ReadBackPreds
public import Inox.Joined.LinkPreds
import all Inox.Semantics

@[expose] public section

/-!
# Query reading converse and `pcondsE` / `propBaseB` completeness

Part 5 of [What a certificate passes](../../../doc/accepted-checks.md) checks `sourceCheck r` and
`predsCheckP (linkQuants R r L) r`.

This module gathers and extends the query-reading converse theorems across all printable query
forms:

- **Assumption condition preservation (`pconjs`, `pcondsE`, `assumeOf`, `assumeEach`)**:
  proves that `assumeOf` and `assumeEach` preserve assumed propositions and their conjuncts in
  `pcondsE` — both for quantifier-free assumptions (where `assumeEach` folds `PropAssume` without
  splitting quantifiers) and for quantified assumptions.
- **`propBaseB` and `propBaseQ` for assumed propositions**: `propBaseB_of_pcond`,
  `propBaseB_of_tr`, `propBaseQ_of_pcond`, and `propBaseQ_of_tr`.
- **Extended `predsCheckP` and `baseCheck` converses**: `baseCheck_of_prints_all` and
  `predsCheckP_of_prints_all`, accepting base clauses that translate either a printed query term
  (of `QTy` or a proposition), a `condsE` condition, or a `pcondsE` proposition of its reading
  (when the reading passes `propQueryB`).
- **Unified `sourceCheck` converse**: `sourceCheck_of_prints` combining `sourceCheck_of`,
  `readsBack_of`, `eqCheckP_of` (whose `safeB` step is discharged directly by `safeB_reads`), and
  `baseCheck_of_prints_all`.
- **Round-trip query reading API**: `query_read_bool`, `query_read_q`, and `query_read_prop`.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Model Inox.Semantics Inox.Fresh Inox.Bridge Inox.Joined

/-! ## Preservation of `pconjs` and `pcondsE` across `assumeOf` and `assumeEach` -/

theorem mem_pconjs_self (e : Expr) : e ∈ pconjs e := by
  cases e <;> simp [pconjs]

theorem mem_pcondsE_propAssume_left {p b : Expr} : p ∈ pcondsE (.PropAssume p b) := by
  simp only [pcondsE, List.mem_append]
  exact .inl (mem_pconjs_self p)

theorem mem_pcondsE_propAssume_right {p b q : Expr} (h : q ∈ pcondsE b) :
    q ∈ pcondsE (.PropAssume p b) := by
  simp only [pcondsE, List.mem_append]
  exact .inr h

/-- `assumeOf` preserves `pcondsE` of the body whenever it produces a `PropAssume`. -/
theorem mem_pcondsE_assumeOf_body {al : BackHints} {p b q : Expr}
    (hp : (forallOf p).isSome = true ∨ (al.propE p || al.propE b) = true)
    (hq : q ∈ pcondsE b) : q ∈ pcondsE (assumeOf al p b) := by
  unfold assumeOf
  cases hf : forallOf p with
  | some q0 => exact mem_pcondsE_propAssume_right hq
  | none =>
    simp only [hf, Option.isSome_none, Bool.false_eq_true, false_or] at hp
    simp only [hp, ite_true]
    exact mem_pcondsE_propAssume_right hq

/-- `assumeOf` places the assumed proposition `p` (or its quantifier `q` from `forallOf`) into
`pcondsE` whenever `al.propE p || al.propE b = true`. -/
theorem mem_pcondsE_assumeOf_prop {al : BackHints} {p b : Expr}
    (hnone : forallOf p = none) (hp : (al.propE p || al.propE b) = true) :
    p ∈ pcondsE (assumeOf al p b) := by
  simp only [assumeOf, hnone, hp, ite_true]
  exact mem_pcondsE_propAssume_left

/-- `assumeOf` places `q` into `pcondsE` when `forallOf p = some q`. -/
theorem mem_pcondsE_assumeOf_forall {al : BackHints} {p b q : Expr}
    (hf : forallOf p = some q) : q ∈ pcondsE (assumeOf al p b) := by
  simp only [assumeOf, hf]
  exact mem_pcondsE_propAssume_left

/-- When no conjunct in `ps` is a quantifier (`forallOf`), `assumeEach` wraps every conjunct in
`PropAssume` around `b`, keeping every conjunct and all of `pcondsE b` inside `pcondsE`. -/
theorem mem_pcondsE_assumeEach_noForall {al : BackHints} :
    ∀ {ps : List Expr} {b : Expr},
      (∀ p ∈ ps, forallOf p = none) →
      (∀ p ∈ ps, p ∈ pcondsE (assumeEach al ps b)) ∧
        (∀ q ∈ pcondsE b, q ∈ pcondsE (assumeEach al ps b))
  | [], _, _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => h⟩
  | p :: ps, b, hn => by
    have hp := hn p List.mem_cons_self
    have hps := fun x hx => hn x (List.mem_cons_of_mem _ hx)
    obtain ⟨ih1, ih2⟩ := mem_pcondsE_assumeEach_noForall (al := al) (b := b) hps
    refine ⟨fun x hx => ?_, fun q hq => ?_⟩
    · simp only [assumeEach, hp]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mem_pcondsE_propAssume_left
      · exact mem_pcondsE_propAssume_right (ih1 x hx)
    · simp only [assumeEach, hp]
      exact mem_pcondsE_propAssume_right (ih2 q hq)

/-- `assumeEach` always keeps any quantifier `q` whose conjunct `p` precedes any earlier
quantifier inside `pcondsE`. -/
theorem pcondsE_assumeEach_cons_forall {al : BackHints} {p q b : Expr} {ps : List Expr}
    (hf : forallOf p = some q) :
    q ∈ pcondsE (assumeEach al (p :: ps) b) := by
  simp only [assumeEach, hf]
  exact mem_pcondsE_propAssume_left

/-! ## `propBaseB` and `propBaseQ` for assumed propositions (`pcondsE`) -/

section BaseChecks

variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {ok : List Param → Bool}

/-- A base clause that translates a proposition `p ∈ pcondsE` of the reading of a query term `s`
(accepted by `pinfer`) passes `propBaseB`. -/
theorem propBaseB_of_pcond {query : List Term} {s t : Term} {p : Expr}
    (hs : s ∈ query)
    (hi : pinfer D S true Γ (back tl al (__eo_to_smt s)) = true)
    (hp : p ∈ pcondsE (back tl al (__eo_to_smt s)))
    (hip : pinfer D S true Γ p = true)
    (ht : __eo_to_smt t = tr D S Γ p) :
    propBaseB tl al D S Γ query t = true := by
  simp only [propBaseB, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨s, hs, hi, .inr ⟨p, hp, hip, ht⟩⟩

/-- A base clause that translates the reading of a query term `s` (accepted by `pinfer`) passes
`propBaseB`. -/
theorem propBaseB_of_tr {query : List Term} {s t : Term}
    (hs : s ∈ query)
    (hi : pinfer D S true Γ (back tl al (__eo_to_smt s)) = true)
    (ht : __eo_to_smt t = tr D S Γ (back tl al (__eo_to_smt s))) :
    propBaseB tl al D S Γ query t = true := by
  simp only [propBaseB, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨s, hs, hi, .inl ht⟩

/-- A base clause that translates a `pcondsE` proposition of a query term accepted by `propQueryB`
passes `propBaseQ`. -/
theorem propBaseQ_of_pcond {r : TermSteps} {s t : Term} {p : Expr}
    (hs : s ∈ r.query)
    (hq : propQueryB ok r (back r.tuples (appIds r) (__eo_to_smt s)) = true)
    (hp : p ∈ pcondsE (back r.tuples (appIds r) (__eo_to_smt s)))
    (hip : pinfer (dataOf r) (sigsR r) true
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p = true)
    (ht : __eo_to_smt t = tr (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p) :
    propBaseQ ok r t = true := by
  have hi : pinfer (dataOf r) (sigsR r) true
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (back r.tuples (appIds r) (__eo_to_smt s)) = true := by
    simp only [propQueryB, Bool.and_eq_true] at hq
    exact hq.1.1.1.2
  simp only [propBaseQ, List.any_eq_true, Bool.and_eq_true]
  exact ⟨s, hs, hq, propBaseB_of_pcond List.mem_cons_self hi hp hip ht⟩

/-- Predicate describing a base clause that translates either a printed query expression of `QTy`
(or its `condsE` condition), a printed proposition of the query, or a proposition in `pcondsE` of
a printed proposition whose reading passes `propQueryB`. -/
def BaseClauseOk [FunTyping] [FunCodes] (r : TermSteps) (ok : List Param → Bool) (t : Term) : Prop :=
  let tl := r.tuples
  let al := appIds r
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  (∃ s ∈ r.query, ∃ e, PrintsQ tl al D S Γ s e ∧ BaseOf D S Γ t e) ∨
  (∃ s ∈ r.query, ∃ e, PrintsP tl al D S Γ ok s e ∧ __eo_to_smt t = tr D S Γ e) ∨
  (∃ s ∈ r.query, propQueryB ok r (back tl al (__eo_to_smt s)) = true ∧
    ∃ p ∈ pcondsE (back tl al (__eo_to_smt s)),
      pinfer D S true Γ p = true ∧ __eo_to_smt t = tr D S Γ p)

variable [FunTyping] [FunCodes]

/-- **Extended converse of `predsCheckP`**: accepts certificates whose query terms are printed
`QTy` expressions or propositions, and whose base clauses translate any of those terms, their
`condsE` conditions, or their `pcondsE` assumed propositions (under `propQueryB`). -/
theorem predsCheckP_of_prints_all {r : TermSteps} (hT : r.tuples = tl) (hA : appIds r = al)
    (hD : dataOf r = D) (hS : sigsR r = S)
    (hG : varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query = Γ)
    (hR : ReadsBack tl al D S Γ)
    (heq : ∀ e ∈ r.equations, (sigOf e).prop = true → quantsB ok (bodyOf e) = true)
    (hq : ∀ s ∈ r.query, (∃ e, PrintsQ tl al D S Γ s e) ∨ ∃ e, PrintsP tl al D S Γ ok s e)
    (hb : ∀ t ∈ r.base, BaseClauseOk r ok t) :
    predsCheckP ok r = true := by
  subst hT hA hD hS hG
  simp only [predsCheckP, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨fun e he => ?_, fun q hq' => ?_⟩, fun t ht => ?_⟩
  · by_cases h : (sigOf e).prop = true
    · simp [h, heq e he h]
    · simp [h]
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq'
    rcases hq s hs with ⟨e, he⟩ | ⟨e, he⟩
    · exact .inl (inferQ_back_of hR he)
    · rcases (printsP_reads hR (sigsR_propFail r) he).1 with h | h
      · exact .inl h
      · exact .inr (by simpa only [propQueryB] using h)
  · rcases hb t ht with ⟨s, hs, e, he, hbt⟩ | ⟨s, hs, e, he, htr⟩ |
      ⟨s, hs, hqp, p, hp, hip, htp⟩
    · exact .inl (plainBaseB_of hR hs he hbt)
    · obtain ⟨h1, h2⟩ := printsP_reads hR (sigsR_propFail r) he
      rcases h1 with h | h
      · left
        simp only [plainBaseB, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq]
        exact ⟨s, hs, h, .inl (by rw [htr, h2])⟩
      · right
        simp only [Bool.and_eq_true] at h
        simp only [propBaseQ, propQueryB, propBaseB, List.any_eq_true,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_cons, List.any_nil,
          Bool.or_false]
        exact ⟨s, hs, h, h.1.1.1.2, .inl (by rw [htr, h2])⟩
    · exact .inr (propBaseQ_of_pcond hs hqp hp hip htp)

/-- **Extended converse of `baseCheck`**: accepts base clauses translating either a printed `QTy`
expression (or its `condsE` condition), a printed proposition (`PrintsPr`), or a `pcondsE` assumed
proposition of its reading. -/
theorem baseCheck_of_prints_all (hR : ReadsBack tl al D S Γ) {base query : List Term}
    (hq : ∀ s ∈ query, (∃ e, PrintsQ tl al D S Γ s e) ∨ ∃ e, PrintsPr tl al D S Γ s e)
    (hb : ∀ t ∈ base,
      (∃ s ∈ query, ∃ e, PrintsQ tl al D S Γ s e ∧ BaseOf D S Γ t e) ∨
      (∃ s ∈ query, ∃ e, PrintsPr tl al D S Γ s e ∧
        (__eo_to_smt t = tr D S Γ e ∨
         ∃ p ∈ pcondsE (back tl al (__eo_to_smt s)),
           pinfer D S true Γ p = true ∧ __eo_to_smt t = tr D S Γ p))) :
    baseCheck tl al D S Γ base query = true := by
  have hr : ∀ {s e}, PrintsPr tl al D S Γ s e →
      pinfer D S true Γ (back tl al (__eo_to_smt s)) = true ∧
        tr D S Γ (back tl al (__eo_to_smt s)) = tr D S Γ e := fun {s e} h => by
    rw [h.1]; exact pinferReads hR h.2.1 h.2.2
  refine baseCheck_of hR (fun s hs => ?_) (fun t ht => ?_)
  · rcases hq s hs with h | ⟨e, he⟩
    · exact .inl h
    · exact .inr (hr he).1
  · rcases hb t ht with h | ⟨s, hs, e, he, htr | ⟨p, hp, hip, htp⟩⟩
    · exact .inl h
    · right
      simp only [propBaseB, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨s, hs, (hr he).1, .inl (by rw [htr, (hr he).2])⟩
    · right
      exact propBaseB_of_pcond hs (hr he).1 hp hip htp

/-- **Unified `sourceCheck` converse**: combines `sourceCheck_of`, `readsBack_of`, `eqCheckP_of`
(with `safeB_reads` already discharged inside `ReadBackEq`), and `baseCheck_of_prints_all`. -/
theorem sourceCheck_of_prints {r : TermSteps}
    (hD : DataOk (dataOf r)) (hF : FoData (dataOf r)) (hS : SigOk (dataOf r) (sigsR r))
    (hvars : ∀ x T, (appIds r).vars.lookup x = some T →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T ∧
        findSig (sigsR r) x = none)
    (htn : ∀ d ∈ dataOf r, r.tuples.contains (nm d.name) = d.tuple)
    (hV : ∀ p ∈ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query,
      FragTy (dataOf r) p.2 ∧ ∀ s ∈ sigsR r, p.1 ≠ s.name)
    (hE : ∀ e ∈ r.equations, ∃ (s : Sig) (b : Expr),
      ReadsBack e.tuples (eqHints (sigsR r) e) (dataOf r) (sigsR r) s.params ∧
      PrintsEq (dataOf r) (sigsR r) e s b ∧
      PrintedBody e.tuples (eqHints (sigsR r) e) (dataOf r) (sigsR r) e s b ∧
      (e.safe = true → (e.refs.isEmpty || e.bare) = true ∧
        safeB (dataOf r) (sigsR r) s.params b = true))
    (hq : ∀ s ∈ r.query,
      (∃ e, PrintsQ r.tuples (appIds r) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) s e) ∨
      ∃ e, PrintsPr r.tuples (appIds r) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) s e)
    (hb : ∀ t ∈ r.base,
      (∃ s ∈ r.query, ∃ e, PrintsQ r.tuples (appIds r) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) s e ∧
        BaseOf (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) t e) ∨
      (∃ s ∈ r.query, ∃ e, PrintsPr r.tuples (appIds r) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) s e ∧
        (__eo_to_smt t = tr (dataOf r) (sigsR r)
            (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e ∨
         ∃ p ∈ pcondsE (back r.tuples (appIds r) (__eo_to_smt s)),
           pinfer (dataOf r) (sigsR r) true
             (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p = true ∧
           __eo_to_smt t = tr (dataOf r) (sigsR r)
             (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p))) :
    sourceCheck r = true := by
  have hR := readsBack_of hS hF hvars htn
  refine sourceCheck_of hD hF hS (fun e he => ?_) hV (baseCheck_of_prints_all hR hq hb)
  obtain ⟨s, b, hRe, hPe, hBe, hsafe⟩ := hE e he
  exact eqCheckP_of hRe hPe hBe hsafe

/-! ## Unified round-trip theorems for reading query expressions back -/

/-- Round-trip for a printed expression of the fragment (`Printable`): `back` reads it back at
its unsigned kind with the exact same translation `tr`. -/
theorem query_read_bool (hR : ReadsBack tl al D S Γ) {e : Expr}
    (hp : Printable tl al D S Γ [] e) {k : K} (hi : infer D S Γ e = some k) :
    infer D S Γ (back tl al (trM D S Γ e)) = some k.unsign ∧
      tr D S Γ (back tl al (trM D S Γ e)) = tr D S Γ e :=
  readBack hR hp hi

/-- Round-trip for a printed `QTy` query expression (`QPrintable`): `back` reads it back as a
`QTy` expression with the same translation and matching `condsE` conditions. -/
theorem query_read_q (hR : ReadsBack tl al D S Γ) {e : Expr}
    (hp : QPrintable tl al D S Γ e) :
    QReadsAs al D S Γ e (back tl al (trM D S Γ e)) :=
  qReads hR hp

/-- Round-trip for a printed proposition (`PPrintable`): `back` reads it back as a proposition
accepted by `pinfer` with the exact same translation `tr`. -/
theorem query_read_prop (hR : ReadsBack tl al D S Γ) {e : Expr}
    (hp : PPrintable tl al D S Γ e) {pc : Bool} (hi : pinfer D S pc Γ e = true) :
    pinfer D S pc Γ (back tl al (trM D S Γ e)) = true ∧
      tr D S Γ (back tl al (trM D S Γ e)) = tr D S Γ e :=
  pinferReads hR hp hi

end BaseChecks

end Inox.Rules.Coverage
