/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.BuiltLink
import Inox.Certify.QuotientRules
import Inox.Certify.ReadForm
import Inox.Joined.QuotClasses
import Inox.Joined.QuotChoose

/-!
# The check of a certificate of an input with quotients

`no_input_solution_quotients`: an input with quotients has no solution where the checks of its link
(`quotLinkCheck`, `firstOrderCheck`, `quotTypesCheck`) and of the rules of the steps of the
certificate (`queryRulesCheck`) hold, under what the solver assumes of the quotients
(`InputRead.QuotientsOk`). The clauses `X` that the steps use of the quotients are any that hold in
the intended models of a query whose quotients have `ClassOk`.
-/

namespace Inox.Certify
open Eo SmtEval Smtm Logos Inox.Semantics Inox.Bridge Inox.Joined Inox.Extend
open Inox.Quotient (HasQuotients Decls allCtors fieldTysB ctors sorts)

/-- The checks of the input `R` with the quotients `Q`, whose equality the link `L` keeps for the
instances `es`, and of the steps `r`, whose facts are ones of the clauses `X` or follow by rules. The input
may have variables of functions. -/
def quotCheckFns (R : InputRead) (r : TermSteps) (L : Link) (Q : Inox.Lowered.Quots)
    (es : List Semantics.Id) (X : OfCalls SmtTerm) (V : OfCalls (SmtTerm × SmtTerm)) : Bool :=
  sourceCheck r && plainCheck r && quotLinkCheck R r L Q es && firstOrderCheck R r L &&
    typedCheck R r L && R.funTysOk && quotTypesCheck R L es && queryRulesCheck R r L X V

/-- The checks of an input without variables of functions (`quotCheckFns`). -/
def quotCheck (R : InputRead) (r : TermSteps) (L : Link) (Q : Inox.Lowered.Quots)
    (es : List Semantics.Id) (X : OfCalls SmtTerm) (V : OfCalls (SmtTerm × SmtTerm)) : Bool :=
  !R.hasFns && quotCheckFns R r L Q es X V

/-- What the clauses `X` and the calls `V` of the quotients `qs` and of the functions `Bs` need of a
query: they hold, and have values, in the intended models of the steps `r`, given calls that have
values, where the quotients have `ClassOk`, the functions have `BuiltOk` and the values of the variables
of the datatypes of quotients are their own classes. -/
def ClausesHold (R : InputRead) (r : TermSteps) (L : Link) (qs : List ClassSig)
    (Bs : List BuiltSig) (X : OfCalls SmtTerm) (V : OfCalls (SmtTerm × SmtTerm)) : Prop :=
  ∀ [FunTyping] {O : Oracle} {G : Graph} {vs' : List Value} {bs : List Binding},
    O.Sound → O.TypingWF (linkProgram R r L) →
    FreeOk G O (linkProgram R r L) (dataOf r) (sigsR r) (freeSigs r) →
    List.Forall₂ (fun v T => O.has_type (linkProgram R r L) (Env.Env [] []) v T = true) vs'
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) →
    List.Forall₂ (HasV (dataOf r)) vs'
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) →
    (∀ q ∈ qs, ClassOk G O (linkProgram R r L) (dataOf r) q) →
    (SigOk (dataOf r) (sigsR r) → ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
      ∀ b ∈ Bs, BuiltOk G O (linkProgram R r L) (dataOf r) (sigsR r) b) →
    bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
    (∀ q ∈ qs, ∀ y v, (y, Ty.ADTType q.d []) ∈ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query →
      lookup_var bs y = .Ok v → HasV (dataOf r) v (.ADTType q.d []) →
        ClassOf G O (linkProgram R r L) q v v) →
    SigOk (dataOf r) (sigsR r) → ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
    ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      ∀ J, Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J →
        (∀ c ∈ X J, __smtx_model_eval M c = SmtValue.Boolean true) ∧
          Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (V J)

/-- The clauses that the solver states of the classes of the terms of the steps `r` (`quotX`) and those of
the calls of the functions `Bs` on them (`builtX`), given the calls that have values. -/
def quotXs (r : TermSteps) (qs : List ClassSig) (Bs : List BuiltSig) : OfCalls SmtTerm :=
  fun J => quotX r qs ++ builtX r Bs J

/-- The clauses `quotXs` hold, and the calls of the class functions and of the equivalences (`quotCalls`)
have values, where the functions `Bs` read the quotients `qs`. -/
theorem quotX_clausesHold (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link}
    {qs : List ClassSig} {Bs : List BuiltSig} (hB : ∀ b ∈ Bs, ∀ rd ∈ b.reads, rd.2 ∈ qs) :
    ClausesHold R r L qs Bs (quotXs r qs Bs) (fun _ => quotCalls r qs) := by
  intro _ O G vs' bs hO _ _ _ hvs hok hBs hbs hvars hS hP M hM hsat J hJ
  have hvars' : ∀ q ∈ qs, ∀ x,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x =
        some (.ADTType q.d []) →
      ∃ v, lookup_var (env_vars (.Env [] bs)) x = .Ok v ∧ HasV (dataOf r) v (.ADTType q.d []) ∧
        ClassOf G O (linkProgram R r L) q v v := fun q hq x hx => by
    obtain ⟨v, hv, hT⟩ := bind_lookup_typed _ vs' bs hbs hvs x _ hx
    exact ⟨v, hv, hT, hvars q hq x v (Inox.Lowered.mem_of_lookup hx) hv hT⟩
  refine ⟨fun c hc => (List.mem_append.mp hc).elim (quotX_holds hty hok hvars' M hM hsat c) fun hc => ?_,
    inv_quotCalls hty hok hsat.1⟩
  unfold builtX at hc
  split at hc
  · cases hc
  · exact builtClausesWith_hold hO hty hS hP (hBs hS hP) (fun b hb rd h => hok _ (hB b hb rd h))
      (fun b hb rd h => hvars' _ (hB b hb rd h)) hsat.1 hM.1.1 hM.1.2.1 hJ c hc

/-- **An input with quotients whose certificate the checks accept has no solution whose function values
are congruent**, under what the solver assumes of the quotients. The oracle has to respect the
equivalence of values where the input has variables of functions. -/
theorem no_congruent_solution_quotients {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) (hTW : ∀ P, O.TypingWF P) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    (hassums : ∃ cmds, parseProof checked.proof = .ok (r.assums, cmds))
    (htrust : r.TrustedHold) {R : InputRead} {L : Link} {Q : Inox.Lowered.Quots}
    {es : List Semantics.Id} (hQ : L.quots = some Q) {X : OfCalls SmtTerm}
    {V : OfCalls (SmtTerm × SmtTerm)}
    (hX : ClausesHold R r L (quotClasses R r L Q es) (quotBuilts R r L Q es) X V) (h : quotCheckFns R r L Q es X V = true)
    (hA : HasQuotients R.program → R.QuotientsOk O) (hR : R.hasFns = true → O.Respects) :
    ∀ vs, (∀ v ∈ vs, R.Congruent O v) → ¬ InputSolution O R vs := by
  intro vs hI hS
  let _ : FunTyping := mkTyping (linkHs R r L)
  simp only [quotCheckFns, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hsrc, hplain⟩, hq⟩, hfo⟩, htyped⟩, hft⟩, hqt⟩, hrules⟩ := h
  obtain ⟨vs', H, h1, h2, h3, h4⟩ := quot_model_checked hO hty (hTW _) (hTW _) hsrc hQ hq hfo htyped hft hqt
    rfl hA hR hS hI
  have hh : heldOk R.funs R.sorts = true := by
    simp only [firstOrderCheck, Bool.and_eq_true] at hfo
    obtain ⟨⟨⟨⟨⟨⟨⟨hl, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hfo
    unfold linkCheckWith at hl
    simp only [Bool.and_eq_true] at hl
    exact hl.1.2.1
  exact no_solutionQ_rules sound hO hty hAccept hassums htrust hsrc L hplain hrules (hTW _) h1 h2 h3
    (fun hbs => hX hO (hTW _) h2 h3 h4.1 (fun q hq => quotClasses_ok hO (hTW _) hqt H hh hq)
      (quotBuilts_ok hO hty (hTW _) hqt (hA (hasQuotients_of_check hqt)) H) hbs
      fun q hq _ _ hy hv hT => quotClasses_vars H hq hbs hy hv hT) h4

/-- **An input with quotients whose certificate the checks accept has no solution**, under what the
solver assumes of the quotients, if it has no variables of functions. -/
theorem no_input_solution_quotients {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) (hTW : ∀ P, O.TypingWF P) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    (hassums : ∃ cmds, parseProof checked.proof = .ok (r.assums, cmds))
    (htrust : r.TrustedHold) {R : InputRead} {L : Link} {Q : Inox.Lowered.Quots}
    {es : List Semantics.Id} (hQ : L.quots = some Q) {X : OfCalls SmtTerm}
    {V : OfCalls (SmtTerm × SmtTerm)}
    (hX : ClausesHold R r L (quotClasses R r L Q es) (quotBuilts R r L Q es) X V) (h : quotCheck R r L Q es X V = true)
    (hA : HasQuotients R.program → R.QuotientsOk O) :
    ∀ vs, ¬ InputSolution O R vs := by
  simp only [quotCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact fun vs => no_congruent_solution_quotients sound hO hty hTW hAccept hassums htrust hQ hX h.2 hA
    (fun h' => by rw [h.1] at h'; cases h') vs fun v _ => InputRead.congruent_of_none h.1 v

/-! ## The interpretations of the uninterpreted functions -/

section
variable (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) (Q : Inox.Lowered.Quots)
  (es : List Semantics.Id)

theorem quotLinkCheck_interps :
    quotLinkCheck { R with interps := is } r L Q es = quotLinkCheck R r L Q es := by
  unfold quotLinkCheck
  rw [lp_interps, sig_interps]
  rfl

theorem firstOrderCheck_interps :
    firstOrderCheck { R with interps := is } r L = firstOrderCheck R r L := by
  unfold firstOrderCheck firstOrderArm linkCheckWith
  simp only [sig_interps, ctx_interps, wkeys_interps, dlc_interps, lp_interps, fb_interps,
    final_interps, refs_interps, app_interps, instFields_interps, unints_interps, fieldKind_interps,
    rapp_interps, gt_interps, wa_interps, lamFree_interps]
  rfl

theorem typedCheck_interps : typedCheck { R with interps := is } r L = typedCheck R r L := by
  unfold typedCheck
  simp only [sig_interps, refs_interps, invLowFn_interps, invLowFnA_interps]

theorem cmpRound_interps (E : Id → Bool) (b : Bool) : ∀ n S,
    cmpRound ({ R with interps := is } : InputRead).program E b n S = cmpRound R.program E b n S
  | 0, _ => rfl
  | n + 1, S => by
    have h1 : allCtors ({ R with interps := is } : InputRead).program = allCtors R.program := rfl
    have h2 : sort_equality ({ R with interps := is } : InputRead).program = sort_equality R.program := rfl
    have h3 : ctors ({ R with interps := is } : InputRead).program = ctors R.program := rfl
    simp only [cmpRound, h1, h2, h3, cmpRound_interps E b n]

theorem cmpDecls_interps : cmpDecls ({ R with interps := is } : InputRead).program = cmpDecls R.program := by
  have h : sortNames ({ R with interps := is } : InputRead).program = sortNames R.program := rfl
  simp only [cmpDecls, h, cmpRound_interps]

theorem flatInst_interps : Joined.flatInst ({ R with interps := is } : InputRead).program =
    Joined.flatInst R.program := by
  have h1 : allCtors ({ R with interps := is } : InputRead).program = allCtors R.program := rfl
  have h2 : fieldTysB ({ R with interps := is } : InputRead).program = fieldTysB R.program := rfl
  have h3 : ctors ({ R with interps := is } : InputRead).program = ctors R.program := rfl
  have h4 : sorts ({ R with interps := is } : InputRead).program = sorts R.program := rfl
  have h6 : pSs ({ R with interps := is } : InputRead).program = pSs R.program := rfl
  funext W p
  simp only [Joined.flatInst, Decls.detOk, h1, h2, h3, h4, h6]

theorem collTyB_interps : collTyB ({ R with interps := is } : InputRead).program =
    collTyB R.program := by
  funext W T
  induction T using collTyB.induct with
  | case1 A ih => simp only [collTyB, ih]
  | case2 A B iha ihb => simp only [collTyB, iha, ihb]
  | case3 T h1 h2 => simp only [collTyB]; rfl

theorem quotTypesCheck_interps :
    quotTypesCheck { R with interps := is } L es = quotTypesCheck R L es := by
  unfold quotTypesCheck cmpSortsB cmpSorts
  simp only [flatInst_interps, cmpDecls_interps, collTyB_interps]
  rfl

theorem flatInsts_interps : ∀ n es, flatInsts { R with interps := is } r L n es = flatInsts R r L n es
  | 0, _ => rfl
  | n + 1, es => by
    have h : flatInstB { R with interps := is } r L = flatInstB R r L := rfl
    simp only [flatInsts, h, flatInsts_interps n]

theorem queryRulesCheck_interps (X : OfCalls SmtTerm) (V : OfCalls (SmtTerm × SmtTerm)) :
    queryRulesCheck { R with interps := is } r L X V = queryRulesCheck R r L X V := by
  unfold queryRulesCheck queryTe
  rw [refs_interps]

theorem quotCheck_interps (X : OfCalls SmtTerm) (V : OfCalls (SmtTerm × SmtTerm)) :
    quotCheck { R with interps := is } r L Q es X V = quotCheck R r L Q es X V := by
  unfold quotCheck quotCheckFns
  rw [quotLinkCheck_interps, firstOrderCheck_interps, typedCheck_interps, quotTypesCheck_interps,
    queryRulesCheck_interps]
  rfl

theorem classAt_interps (W : List Id) :
    classAt { R with interps := is } r L Q es W = classAt R r L Q es W := by
  funext e
  unfold classAt funTargs
  simp only [sig_interps, ctx_interps]
  rfl

theorem quotClasses_interps :
    quotClasses { R with interps := is } r L Q es = quotClasses R r L Q es := by
  have h1 : flatInstB { R with interps := is } r L = flatInstB R r L := rfl
  simp only [quotClasses, h1, classAt_interps, flatInsts_interps]

theorem quotBuilts_interps :
    quotBuilts { R with interps := is } r L Q es = quotBuilts R r L Q es := by
  have h1 : flatInstB { R with interps := is } r L = flatInstB R r L := rfl
  have h2 : ∀ W, readClass { R with interps := is } r L Q es W = readClass R r L Q es W := fun W => by
    funext g sd
    unfold readClass
    simp only [classAt_interps]
    rfl
  have h3 : ∀ W, builtReads { R with interps := is } r L Q es W = builtReads R r L Q es W := fun W => by
    funext xs ks calls
    simp only [builtReads, h2]
  have h4 : ({ R with interps := is } : InputRead).reached = R.reached := by
    simp only [InputRead.reached, final_interps]
  have h5 : ∀ W, builtAt { R with interps := is } r L Q es W = builtAt R r L Q es W := fun W => by
    funext g
    unfold builtAt cmpSorts
    simp only [sig_interps, h3, h4, cmpDecls_interps]
    rfl
  simp only [quotBuilts, h1, h5, flatInsts_interps]

end

end Inox.Certify
