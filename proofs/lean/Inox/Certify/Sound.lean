/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Check
public import Inox.Joined.Semantic
public import Inox.LamExt
public import Inox.LamSetMemSound
public import Inox.LamCloSound
public import Inox.BagInput.Sound
public import Inox.Intended
public import Inox.IntendedClass
public import Inox.Joined.NoAsmOracle
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The verdict is sound

`certify_sound`: where `certify` holds of a certificate, the input that it reads has no solution,
whatever the interpretations of its uninterpreted functions, given the soundness of Logos and an
oracle that gives the semantics. Its only other hypothesis is what the solver assumes of the
quotients of the input, where it has some (`InputRead.QuotientsAssumed`): each arm of `certify` is a
theorem whose computed hypotheses are the arm's checks (`linkedWhy_sound`, `bagsWhy_sound`,
`inputWhy_sound`, `quotientWhy_sound`), the readings of the script are any (`termsWhy_sound`, of any
hints), and the readings of the input other than the default one differ from it in their kinds
only, which a solution doesn't read.

The theorems below take the typing of the oracle (`Oracle.TypingWF`), which doesn't depend on the
program, once, for all programs. `certify_sound_intended` discharges the three hypotheses on the
oracle with the oracle of the semantics, `Oracle.intended`, so that only Logos is assumed.
-/

namespace Inox.Certify

open Inox Inox.Bridge Inox.Joined Inox.Semantics Logos

/-! ## Options and lists -/

theorem isSome_orElse {α : Type} {a b : Option α} (h : (a <|> b).isSome = true) :
    a.isSome = true ∨ b.isSome = true := by
  cases a <;> simp_all

theorem isSome_findSome? {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (l.findSome? f).isSome = true → ∃ x ∈ l, (f x).isSome = true
  | [], h => by simp at h
  | x :: l, h => by
    rw [List.findSome?_cons] at h
    cases hx : f x with
    | some _ => exact ⟨x, .head _, by simp [hx]⟩
    | none =>
      rw [hx] at h
      obtain ⟨y, hy, hfy⟩ := isSome_findSome? h
      exact ⟨y, .tail _ hy, hfy⟩

/-- An arm that holds with the functions that the certificate doesn't have (`withCalls`) holds of steps
with the same assumptions. -/
theorem withDispatchers_isSome {R : InputRead} {r : TermSteps} {L : Link}
    {f : TermSteps → Link → Option String} (h : (withDispatchers R r L f).isSome = true) :
    ∃ r', (r'.assums = r.assums ∧ r'.trusted = r.trusted) ∧ (f r' L).isSome = true := by
  rcases isSome_orElse h with h | h
  · exact ⟨r, ⟨rfl, rfl⟩, h⟩
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨r', hp, hs⟩ := Option.bind_eq_some_iff.mp hs
    exact ⟨r', Link.withDispatchers_same hp, by rw [hs]; rfl⟩

theorem withCalls_isSome {R : InputRead} {r : TermSteps} {L : Link}
    {f : TermSteps → Link → Option String} (h : (withCalls R r L f).isSome = true) :
    ∃ r' L', (r'.assums = r.assums ∧ r'.trusted = r.trusted) ∧
      (L'.dw = L.dw ∧ L'.parts = L.parts ∧ L'.outer = L.outer) ∧ (f r' L').isSome = true := by
  rcases isSome_orElse h with h | h
  · obtain ⟨r', h1, h⟩ := withDispatchers_isSome h
    exact ⟨r', L, h1, ⟨rfl, rfl, rfl⟩, h⟩
  · obtain ⟨_, _, h⟩ := isSome_findSome? h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨⟨r', L'⟩, hp, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨h1, h2⟩ := Link.withCalls_same hp
    obtain ⟨r'', h3, h⟩ := withDispatchers_isSome (f := f) (by rw [hs]; rfl)
    exact ⟨r'', L', ⟨h3.1.trans h1.1, h3.2.trans h1.2⟩, h2, h⟩

theorem arm_isSome {b : Bool} {why : String} (h : (arm b why).isSome = true) : b = true := by
  cases b <;> simp_all [arm]

/-! ## The readings of the input -/

/-- The default reading of the input is its reading with the default kinds. -/
theorem readInput_eq {certificate : Logos.Sexp} {R0 : InputRead} {sigsAt : SigsAt}
    {plain : List (Expr × List Simplified.Step)}
    (h : readInputKinds certificate = .ok (R0, sigsAt, plain)) : readInput certificate = .ok R0 := by
  unfold readInput
  rw [h]
  rfl

/-- The readings of the input other than the default one are those of `readInput`. -/
theorem inputReadings_read {certificate : Logos.Sexp} {R0 : InputRead} {sigsAt : SigsAt}
    {plain : List (Expr × List Simplified.Step)}
    (h : readInputKinds certificate = .ok (R0, sigsAt, plain)) {R : InputRead}
    (hR : R ∈ inputReadings R0 sigsAt plain) :
    ∃ sk gd ps, readInput certificate sk gd ps = .ok R ∧
      R = { R0 with sigs := R.sigs, simps := R.simps, reading := R.reading } := by
  rcases List.mem_cons.mp hR with rfl | hR
  · exact ⟨false, false, true, readInput_eq h, rfl⟩
  rcases List.mem_cons.mp hR with rfl | hR
  · refine ⟨false, false, false, ?_, rfl⟩
    unfold readInput
    rw [h]
    rfl
  · obtain ⟨⟨sk, gd⟩, hk, hR⟩ := List.mem_filterMap.mp hR
    simp only at hR
    cases hs : sigsAt sk gd with
    | error e => simp [hs] at hR
    | ok sigs =>
      simp only [hs, Option.some.injEq] at hR
      subst hR
      have hflag : (sk || gd) = true := by
        simp only [kindReadings, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hk
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      refine ⟨sk, gd, true, ?_, rfl⟩
      unfold readInput
      rw [h]
      simp only [bind, Except.bind, hflag, ite_true, hs]
      rfl

/-- A program that the input of the certificate gives, with any interpretations of its uninterpreted
functions: that of the input, or that of the input with its bags encoded. -/
def InputProgram (certificate : Logos.Sexp) (P : Program) : Prop :=
  ∃ (R : InputRead) (is : List Interpretation), (readInput certificate = .ok R ∨
    readInput (encodedInput certificate) = .ok R) ∧ P = { R with interps := is }.program

/-! ## The arms -/

/-- The check of the arm of the rules, after any other check `b`, refuses inputs of partial functions
where the classes go by results. -/
theorem rulesArm_total [ByResults] {r : TermSteps} {R : InputRead} {L : Link} {b : Bool} {why : String}
    (on : ByResults.on)
    (h : (if !(R.funTysOk && b) then none else
      arm ((choicesOf R r L).any fun r' => rulesCheck R r' L && linkedCheck R r' L &&
        r'.guards.all (L.guardSyms R r').contains) why).isSome = true) : R.total = true := by
  split at h
  · simp at h
  · obtain ⟨r', -, h⟩ := List.any_eq_true.mp (arm_isSome h)
    simp only [linkedCheck, Bool.and_eq_true] at h
    have hPL := h.1.2.2
    simp only [perLinkOk, on, ite_true, perLinkCheck, Bool.and_eq_true] at hPL
    exact hPL.1.1.1.1.1.1

section
variable {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping) (hO : O.Sound)
  (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P) [ByResults]
include sound hty hO hEC hRsp hTW

/-- The arm of the rules, of any input `R` and any link `L` of it with the steps, after any other
check `b`. -/
theorem rulesArm_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold) {R : InputRead} {L : Link}
    {b : Bool} {why : String}
    (h : (if !(R.funTysOk && b) then none else
      arm ((choicesOf R r L).any fun r' => rulesCheck R r' L && linkedCheck R r' L &&
        r'.guards.all (L.guardSyms R r').contains) why).isSome = true)
    (hRes : ByResults.on → ∀ is : List Interpretation, ResultsOk O { R with interps := is }.program) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program → ∀ vs, WitFIn O { R with interps := is } L vs →
        ¬ InputSolution O { R with interps := is } vs := by
  intro is hit _
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hc
    obtain ⟨r', hr', h⟩ := List.any_eq_true.mp (arm_isSome h)
    obtain ⟨hs1, hs2⟩ := choicesOf_same hr'
    simp only [linkedCheck, Bool.and_eq_true] at h
    obtain ⟨⟨hrules, ⟨⟨⟨⟨hsrc, hplain⟩, hlink⟩, htyped⟩, hfnT⟩, hPL⟩, hguards⟩ := h
    have hassums := termSteps_parse hr
    exact no_input_solution_rules sound hO hEC hRsp hty hAccept
      (by
        rw [hs1]
        simpa only [markSafe, markRound_fields] using hassums)
      (fun t ht => htrust t (by
        rw [hs2] at ht
        simpa only [markSafe, markRound_fields] using ht)) hsrc _
      hplain hrules hlink htyped hc.1 hfnT (hTW _)
      (fun g hg => List.contains_iff_mem.mp (List.all_eq_true.mp hguards g hg)) hRes
      hPL is hit (hTW _)

/-- The arm of an input linked with the query, which the link of any certificate `input` may give:
the one that Logos accepts, or the one of its input with the bags encoded. -/
theorem linkedWhy_sound {certificate input : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {n : Nat}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold) {R : InputRead}
    (hRes : ByResults.on → R.total = true →
      ∀ is : List Interpretation, ResultsOk O { R with interps := is }.program)
    (h : (linkedWhy n input checked r R).isSome = true) :
    n ≤ R.vars.length → ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      ∀ vs, InputRead.CallsTyped O { R with interps := is } n
          (InputRead.bindsOf { R with interps := is } vs) →
        ¬ InputSolution O { R with interps := is } vs := by
  intro hn is hit vs hcalls
  unfold linkedWhy at h
  simp only at h
  obtain ⟨hws, hEw⟩ := witDiffs_ok (R.addParts (chooseParts R r (Link.choose input checked R r))) r
    { (Link.choose input checked R r).addParts (chooseParts R r (Link.choose input checked R r)) with
      outer := n }
  -- which link it is doesn't matter
  generalize Link.choose input checked R r = L0 at h hws hEw
  have htot : ByResults.on → R.total = true := fun on => by
    obtain ⟨r1, L1, -, -, h⟩ := withCalls_isSome h
    have ht := rulesArm_total on h
    rwa [addVarsL_total, (addParts_same _ _).2.1] at ht
  replace hRes := fun on => hRes on (htot on)
  have hRes1 : ∀ ps, ByResults.on → ∀ is : List Interpretation,
      ResultsOk O { R.addParts ps with interps := is }.program := fun ps on is => by
    rw [← addParts_interps, (addParts_same ps _).1]; exact hRes on is
  have hRes2 : ∀ ps ds, ByResults.on → ∀ is : List Interpretation,
      ResultsOk O { (R.addParts ps).addVarsL ds with interps := is }.program := fun ps ds on is => by
    rw [← addVarsL_interps, addVarsL_program]; exact hRes1 ps on is
  refine no_solution_withParts hO hEC (L := { L0.addParts (chooseParts R r L0) with
      outer := n })
    (chooseParts_ok R r _) hws hEw rfl hn ?_ (fun on is _ _ => hRes1 _ on is) is hit (hTW _) vs hcalls
  intro is hit _
  obtain ⟨r1, L1, ⟨ha1, ht1⟩, ⟨hd1, hp1, ho1⟩, h⟩ := withCalls_isSome h
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hc
    obtain ⟨r', hr', h⟩ := List.any_eq_true.mp (arm_isSome h)
    obtain ⟨hs1, hs2⟩ := choicesOf_same hr'
    simp only [markSafe, markRound_fields] at hs1 hs2
    simp only [linkedCheck, Bool.and_eq_true] at h
    obtain ⟨⟨hrules, ⟨⟨⟨⟨hsrc, hplain⟩, hlink⟩, htyped⟩, hfnT⟩, hPL⟩, hguards⟩ := h
    have hassums := termSteps_parse hr
    exact fun vs hw => no_input_solution_rules sound hO hEC hRsp hty hAccept
      (by rw [hs1, ha1]; exact hassums)
      (fun t ht => htrust t (by rw [hs2, ht1] at ht; exact ht)) hsrc _
      hplain hrules hlink htyped hc.1 hfnT (hTW _)
      (fun g hg => List.contains_iff_mem.mp (List.all_eq_true.mp hguards g hg)) (hRes2 _ _)
      hPL is hit (hTW _) vs
      (fun bs hbs => by rw [hd1, hp1, ho1]; exact hw bs hbs)

/-- The arm of an input whose lambdas are named by variables. -/
theorem namedWhy_sound {certificate input : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold) {R : InputRead}
    (hRes : ByResults.on → R.total = true →
      ∀ is : List Interpretation, ResultsOk O { R with interps := is }.program)
    (h : (namedWhy input checked r R).isSome = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      ∀ vs, InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  unfold namedWhy at h
  generalize chooseNamed R (Link.choose input checked R r) = ds at h
  cases ds with
  | nil => simp at h
  | cons d ds =>
  dsimp only at h
  generalize d :: ds = ds at h
  split at h
  swap
  · simp at h
  next hd =>
  have hL := linkedWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust (fun on ht is => by
    rw [← nameLams_interps, (nameLams_program ds _).1]
    rw [(nameLams_program ds R).2] at ht
    exact hRes on ht is) h (nameLams_len ds R)
  exact no_solution_nameLams hO hRsp hTW ds hd le_rfl hL

/-- The arms of the input with bags. -/
theorem bagsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold)
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      Inox.Joined.totalFns P = true → ResultsOk O P) {R0 : InputRead}
    (h : (bagsWhy certificate checked r R0).isSome = true) :
    ∀ (is : List Interpretation), ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is vs hs
  unfold bagsWhy at h
  simp only at h
  split at h
  · next Re hRe =>
    have hRes' : ByResults.on → ({ Re with contracts := [] } : InputRead).total = true →
        ∀ is : List Interpretation,
          ResultsOk O { { Re with contracts := [] } with interps := is }.program :=
      fun on ht is => hRes on _ ⟨Re, is, .inr hRe, rfl⟩ ((totalFns_program _).trans ht)
    have hc : ({ Re with contracts := [] } : InputRead).contracts = [] := rfl
    generalize ({ Re with contracts := [] } : InputRead) = Re at h hc hRes'
    split at h
    · next hbags =>
      have hu := Inox.BagInput.unintTys_of_check hbags
      obtain ⟨vs', hs'⟩ := Inox.BagInput.solution_encoded hO (R0 := { R0 with interps := is })
        (hTW _) (hTW _) hbags hs
      exact linkedWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust hRes'
        (by simpa using h) (Nat.zero_le _) Re.interps
        ⟨fun c h => by simp [hc] at h, fun f T h => by simp [hu] at h,
          fun f tparams T h => by simp [hu] at h⟩ vs' (callsTyped_zero (R := { Re with interps := Re.interps }) hu _) hs'
    · simp at h
  · simp at h

/-- The arms of the terms that Logos reads from the certificate. -/
theorem termsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      Inox.Joined.totalFns P = true → ResultsOk O P)
    (h : (termsWhy certificate checked r).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      ∀ vs, InputRead.CallsChecked O { R0 with interps := is } vs →
        ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit
  unfold termsWhy at h
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hc
    have htrust : r.TrustedHold := trustOk_sound hty hc
    split at h
    · next R1 sigsAt plain hk =>
      have e0 : R1 = R0 := by
        have := readInput_eq hk
        rw [hR0] at this
        cases this
        rfl
      subst e0
      -- a reading with no solution is one of the input with other simplifications and kinds
      have key : ∀ R ∈ opReadings certificate (inputReadings R1 sigsAt plain),
          ((ByResults.on → R.total = true →
              ∀ is : List Interpretation, ResultsOk O { R with interps := is }.program) →
            ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
              ∀ vs, InputRead.CallsChecked O { R with interps := is } vs →
                ¬ InputSolution O { R with interps := is } vs) →
          ∀ vs, InputRead.CallsChecked O { R1 with interps := is } vs →
            ¬ InputSolution O { R1 with interps := is } vs := by
        intro R hmem hR vs hcalls hs
        obtain ⟨R2, hmem, hsimps⟩ := opReadings_read hmem
        obtain ⟨-, -, -, -, hsigs⟩ := inputReadings_read hk hmem
        have e : ({ R with interps := is } : InputRead) =
            { { R1 with interps := is } with
                sigs := R.sigs, simps := R.simps, reading := R.reading } := by
          rw [hsimps, hsigs]
        refine hR (fun on ht is => hRes on _ ⟨R1, is, .inl hR0, by rw [hsimps, hsigs]; rfl⟩
          ((totalFns_program _).trans ht)) is ?_ vs ?_ ?_
        · rw [e]; exact hit
        · rw [e]
          exact callsTyped_congr (R := { R1 with interps := is }) rfl rfl rfl rfl rfl rfl hcalls
        · rw [e]; exact hs
      rcases isSome_orElse h with h | h
      · rcases isSome_orElse h with h | h
        · obtain ⟨R, hmem, hR⟩ := isSome_findSome? h
          exact key R hmem fun hRes =>
            linkedWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust hRes hR le_rfl
        · obtain ⟨R, hmem, hR⟩ := isSome_findSome? h
          exact key R hmem fun hRes => namedWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust hRes hR
      · exact fun vs _ => bagsWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust hRes h is vs
    · simp at h

/-- The arms of a reading of the script, closing the typings of the counterexamples or not. -/
theorem foldsWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      Inox.Joined.totalFns P = true → ResultsOk O P)
    (h : (foldsWhy certificate checked tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      ∀ vs, InputRead.CallsChecked O { R0 with interps := is } vs →
        ¬ InputSolution O { R0 with interps := is } vs := by
  unfold foldsWhy at h
  split at h
  · next r hr =>
    rcases isSome_orElse h with h | h
    · exact termsWhy_sound sound hty hO hEC hRsp hTW hAccept hr hRes h hR0
    · split at h
      · simp at h
      · split at h
        · next r' hr' => exact termsWhy_sound sound hty hO hEC hRsp hTW hAccept hr' hRes h hR0
        · simp at h
  · simp at h

/-- The arms of a reading of the script with hints. -/
theorem hintedWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      Inox.Joined.totalFns P = true → ResultsOk O P)
    (h : (hintedWhy certificate checked tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      ∀ vs, InputRead.CallsChecked O { R0 with interps := is } vs →
        ¬ InputSolution O { R0 with interps := is } vs := by
  unfold hintedWhy at h
  rcases isSome_orElse h with h | h
  · exact foldsWhy_sound sound hty hO hEC hRsp hTW hAccept hRes h hR0
  · split at h
    · split at h
      · simp at h
      · exact foldsWhy_sound sound hty hO hEC hRsp hTW hAccept hRes h hR0
    · simp at h

end

/-- The arm of the outcomes of the functions of the input doesn't read its interpretations. -/
theorem cloOf_interps (R : InputRead) (is : List Interpretation) :
    Inox.LamInput.cloOf { R with interps := is } = Inox.LamInput.cloOf R := rfl

theorem cloSet_interps (R : InputRead) (is : List Interpretation) (s : Expr) :
    Inox.LamInput.cloSet { R with interps := is } s = Inox.LamInput.cloSet R s := by
  induction s using Inox.LamInput.cloSet.induct (R := R) <;>
    simp_all [Inox.LamInput.cloSet, cloOf_interps]

theorem lamCloCheck_interps (R : InputRead) (is : List Interpretation) :
    Inox.LamInput.lamCloCheck { R with interps := is } = Inox.LamInput.lamCloCheck R := by
  unfold Inox.LamInput.lamCloCheck Inox.LamInput.cloCmp
  simp only [cloOf_interps, cloSet_interps]

/-- The arms of the input alone. -/
theorem inputWhy_sound {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (h : (inputWhy certificate).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit
  unfold inputWhy at h
  rw [hR0] at h
  simp only at h
  rcases isSome_orElse h with h | h
  · exact no_input_solution_of_false hO hRsp (hTW _) (R := { R0 with interps := is })
      (stepGt_sub hO (hTW _) hit) (arm_isSome h)
  rcases isSome_orElse h with h | h
  · exact Inox.LamInput.no_input_solution_lamExt hO hEC (R := { R0 with interps := is }) (arm_isSome h)
  rcases isSome_orElse h with h | h
  · exact Inox.LamInput.no_input_solution_lamSetMem hO hEC (R := { R0 with interps := is }) (arm_isSome h)
  · exact Inox.LamInput.no_input_solution_lamClo hO hEC (R := { R0 with interps := is }) (by rw [lamCloCheck_interps]; exact arm_isSome h)

/-- The arm of a reading of an input with quotients, under what the solver assumes of these. -/
theorem quotLinkedWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P) {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {r : TermSteps} {checked' : Checked}
    (hassums : ∃ cmds, Eo.parseProof checked.proof = .ok (r.assums, cmds)) (htr : r.trusted = [])
    {R : InputRead} (h : (quotLinkedWhy certificate checked' r R).isSome = true)
    (is : List Interpretation) (hA : InputRead.QuotientsAssumed O { R with interps := is })
    (hit : InputRead.InterpsTyped O { R with interps := is }) :
    ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  intro vs hC hS
  have hA : Inox.Quotient.HasQuotients ({ R with interps := is } : InputRead).program →
      ({ R with interps := is } : InputRead).QuotientsOk O := by
    unfold InputRead.QuotientsAssumed at hA; exact hA
  have hC : Inox.Quotient.HasQuotients ({ R with interps := is } : InputRead).program →
      ∀ v ∈ vs, ({ R with interps := is } : InputRead).Congruent O v := by
    unfold InputRead.CongruentValues at hC; exact hC
  let _ : ByResults := ⟨false, []⟩
  unfold quotLinkedWhy at h
  dsimp only at h
  obtain ⟨r1, L1, ⟨ha1, ht1⟩, -, h⟩ := withCalls_isSome h
  split at h
  · next L es _ =>
    split at h
    · next Q hQ =>
      obtain ⟨r', hr', h⟩ := List.any_eq_true.mp (arm_isSome h)
      have hr1 : r'.assums = r.assums ∧ r'.trusted = r.trusted := by
        obtain ⟨hs1, hs2⟩ := choicesOf_same hr'
        simp only [markSafe, markRound_fields] at hs1 hs2
        rw [← ha1, ← ht1]
        exact ⟨hs1, hs2⟩
      rw [← hr1.1] at hassums
      have hnil : r'.trusted = [] := by rw [hr1.2, htr]
      rw [← quotCheck_interps R is, ← quotClasses_interps R is, ← nestClasses_interps R is,
        ← quotBuilts_interps R is, ← partVars_interps R is, ← linkX_interps R is, ← linkVs_interps R is] at h
      exact no_input_solution_quotients (fun h => by cases h) rfl sound hO hty hTW hAccept hassums
        (fun t ht => by rw [hnil] at ht; cases ht) hQ (linkX_clausesHold hty quotBuilts_reads) h hA
        hit hRsp vs hC hS
    · simp at h
  · simp at h

set_option maxHeartbeats 2000000 in
/-- The arms of the inputs with quotients, under what the solver assumes of these. -/
theorem quotientWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P) {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked)
    (h : (quotientWhy certificate checked).isSome = true) {R : InputRead}
    (hR : readInput certificate = .ok R) (is : List Interpretation)
    (hA : InputRead.QuotientsAssumed O { R with interps := is })
    (hit : InputRead.InterpsTyped O { R with interps := is }) :
    ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  unfold quotientWhy at h
  split at h
  · simp at h
  split at h
  · next R0 sigsAt plain hk =>
    cases (readInput_eq hk).symm.trans hR
    dsimp only at h
    split at h
    · next r hr =>
      split at h
      · simp at h
      next htr =>
      obtain ⟨R', hmem, h⟩ := isSome_findSome? h
      have hassums := termSteps_parse hr
      have hp : (quotientRead certificate checked).proof = checked.proof := by
        simp only [quotientRead, quotientReadWith]
        split <;> rfl
      rw [hp] at hassums
      have hs : ∃ sigs rd, R' = { R with sigs := sigs, reading := rd } := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact ⟨_, _, rfl⟩
        obtain ⟨⟨sk, gd⟩, -, hR'⟩ := List.mem_filterMap.mp hm
        dsimp only at hR'
        split at hR'
        · cases hR'
          exact ⟨_, _, rfl⟩
        · cases hR'
      obtain ⟨sigs, rd, rfl⟩ := hs
      -- a solution and the assumption don't read the kinds
      have hA' : InputRead.QuotientsAssumed O
          { ({ R with sigs := sigs, reading := rd } : InputRead) with interps := is } :=
        quotientsAssumed_kinds (R := { R with interps := is }) (sigs := sigs) (reading := rd) hA
      have htr : r.trusted = [] := by simpa using htr
      have := quotLinkedWhy_sound sound hty hO hRsp hTW hAccept hassums htr h is hA' hit
      exact fun vs hC => this vs (congruentValues_kinds hC)
    · simp at h
  · simp at h

/-! ## The theorem -/

/-- What the verdict says, with either classes of function values: where these go by results, the
semantics gives the types of functions to the values of the classes (`ResultsOk`). -/
theorem inputSolutionWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P) [ByResults]
    {certificate : Logos.Sexp}
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      Inox.Joined.totalFns P = true → ResultsOk O P)
    (h : (inputSolutionWhy certificate).isSome = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  intro is hi hA vs hC hc
  have hit := interpsTyped_of hO hi hc
  unfold inputSolutionWhy at h
  split at h
  · next checked hAccept =>
    rcases isSome_orElse h with h | h
    · exact quotientWhy_sound sound hty hO hRsp hTW hAccept h hR is hA hit vs hC
    rcases isSome_orElse h with h | h
    · obtain ⟨⟨tups, fns⟩, _, h⟩ := isSome_findSome? h
      exact hintedWhy_sound sound hty hO hEC hRsp hTW hAccept hRes h hR is hit vs hc
    · exact inputWhy_sound hO hEC hRsp hTW h hR is hit vs
  · exact inputWhy_sound hO hEC hRsp hTW h hR is hit vs

/-- `solutionWhyWith` is `inputSolutionWhy` with some types whose codes are all the integers. -/
theorem solutionWhyWith_some {on : Bool} {certificate : Logos.Sexp}
    (h : (solutionWhyWith on certificate).isSome = true) :
    ∃ Ts, (inputSolutionWhy (_inst := ⟨on, Ts⟩) certificate).isSome = true := by
  simp only [solutionWhyWith] at h
  generalize hT : fullsOf on certificate = Ts at h
  cases h1 : inputSolutionWhy (_inst := ⟨on, Ts⟩) certificate with
  | some s => exact ⟨Ts, by rw [h1]; rfl⟩
  | none =>
    rw [h1] at h
    cases hE : Ts.isEmpty with
    | true => simp [hE] at h
    | false => exact ⟨[], by simpa [hE] using h⟩

/-- The input that a certificate reads has no solution where `certify` holds of it: no values of
its variables, of their types, make its constraints hold in its program, whatever the
interpretations of its uninterpreted functions, of their types, where the solver's assumption of
its quotients holds, if it has some (`InputRead.QuotientsAssumed`). The function values of these values
are congruent, if the input has quotients (`InputRead.CongruentValues`). Its other hypotheses are the soundness
of Logos and that its evaluation preserves types, and that the oracle gives the semantics: it is
sound, answers extensional equalities as their definitions do, it respects the equality of values,
and it answers `true` only to the questions whose definitions determine their answers. Where functions
are total, as under `--assume-checked`, it also assumes of the solution that the front-end has checked
the calls of the input (`InputRead.CallsTyped`). -/
theorem certify_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  obtain ⟨Ts, h⟩ := solutionWhyWith_some (on := false) (certificate := shareTuples certificate) h
  let _ : ByResults := ⟨false, Ts⟩
  exact inputSolutionWhy_sound sound hty hO hEC hRsp hTW (fun on => by cases on) h
    ((readInput_shareTuples certificate _ _ _).trans hR)

/-- Values of the variables of the input, of their types as in `InputSolution`, that make each
constraint hold with its comparisons in positive positions read by `σ` (`Inox.Polarity.strengthen`),
where the constraint as it is read has a truth. -/
def StrengthenedSolution (O : Oracle) (R : InputRead) (σ : Expr → Expr) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => (Inox.Simplified.OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true)) vs
    (R.vars.map fun p => R.tyOf p.1 p.2) ∧
    ∃ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ R.query, (∃ n, ftruth noGraph O R.program n (Env.Env [] bs) (Inox.Polarity.strengthen σ q) = .Ok true) ∧
        ∃ m b, ftruth noGraph O R.program m (Env.Env [] bs) q = .Ok b

/-- A strengthened solution is a solution: each constraint that holds with its comparisons in
positive positions read by `σ`, whose truth implies theirs, holds where it has a truth
(`Inox.Polarity.posR_truth`). -/
theorem inputSolution_of_strengthened {O : Oracle} (hO : O.Sound) {R : InputRead} {σ : Expr → Expr}
    (hσ : Inox.Polarity.LeafUp (Inox.Polarity.ByS σ) O R.program) {vs : List Value}
    (h : StrengthenedSolution O R σ vs) : InputSolution O R vs := by
  obtain ⟨h1, bs, hbs, hq⟩ := h
  refine ⟨h1, bs, hbs, fun q hmem => ?_⟩
  obtain ⟨⟨n, hn⟩, m, b, hm⟩ := hq q hmem
  have hb := Inox.Polarity.posR_truth hO hσ (Inox.Polarity.posR_strengthen σ q) hn hm
  exact ⟨m, hb ▸ hm⟩

/-- **`certify_sound` under intensional equality.** Where the solver compares functions as they
are written (`function-equality intensional`), by a relation that implies their extensional
equality, the input reads its comparisons extensionally only where its constraints have them in
positive positions and the bodies of its functions have none (`Inox.Polarity.positiveOnly`), so
that `strengthen σ` reads each of them by `σ` (`Inox.Polarity.positiveOnly_strengthen`). Under the
hypotheses of `certify_sound`, for every reading `σ` of the comparisons whose truth implies theirs
(`Inox.Polarity.LeafUp`), no values of the variables make the constraints, with their comparisons
read by `σ`, hold, where the constraints as they are read have a truth. -/
theorem certify_sound_strengthened {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ∀ σ, Inox.Polarity.LeafUp (Inox.Polarity.ByS σ) O { R with interps := is }.program →
          ¬ StrengthenedSolution O { R with interps := is } σ vs :=
  fun is hi hA vs hC hc _ hσ hs =>
    certify_sound sound hty hO hEC hRsp hTW h hR is hi hA vs hC hc
      (inputSolution_of_strengthened hO hσ hs)

/-- `certify_sound` for `certifyTotal`, where the questions about the types of the closures that the
programs of the input, whose functions are total, may use are determined (`TypesDetR`), as they are where the program is
admissible: no oracle determines them for every program (a lambda whose termination depends on the
negation of itself has none). -/
theorem certifyTotal_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (hD : ∀ P, InputProgram (shareTuples certificate) P →
      Inox.Joined.totalFns P = true → TypesDetR O P)
    (h : certifyTotal certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  obtain ⟨Ts, h⟩ := solutionWhyWith_some (on := true) (certificate := shareTuples certificate) h
  let _ : ByResults := ⟨true, Ts⟩
  exact inputSolutionWhy_sound sound hty hO hEC hRsp hTW
    (fun on P hP ht => resultsOk_of_det hO (hTW P) on (hD P hP ht)) h
    ((readInput_shareTuples certificate _ _ _).trans hR)

/-- What the quantifiers of `certifyTotal_sound` range over: its hypotheses hold of the oracle
`noAsmOracle`, which admits exactly the closures that assume nothing, those whose evaluation comes
to no `PropAssume` and so reads no answers of the oracle, given the safe functions of the program
(`noAsmV (safeAll P)`, in a program whose functions are total). Every oracle that the typings
need admits these closures (`Oracle.TypingWF.admits`), and no oracle that admits all closures has
determined types (`not_all_admits_typesDet`). So, where `certifyTotal` holds of a certificate,
there are no interpretations of its uninterpreted functions and values of its variables, typed
with the closures that assume nothing, that make its constraints hold. -/
theorem certifyTotal_sound_noAsm (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} (h : certifyTotal certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes noAsmOracle { R with interps := is } →
      InputRead.QuotientsAssumed noAsmOracle { R with interps := is } →
      ∀ vs, InputRead.CongruentValues noAsmOracle { R with interps := is } vs →
        InputRead.CallsChecked noAsmOracle { R with interps := is } vs →
        ¬ InputSolution noAsmOracle { R with interps := is } vs :=
  certifyTotal_sound sound hty noAsmOracle_sound noAsmOracle_extCoherent noAsmOracle_respects
    noAsmOracle_typingWF (fun P _ ht => noAsmOracle_typesDetR (by
      obtain ⟨_, _, _, _, _, ft⟩ := P
      cases ft <;> simp_all [Joined.totalFns, progPartial])) h hR

/-- Semantic version of `certify_sound`: where `certify` holds of a certificate, no values of
its variables, of their types, make its decided constraints hold in its program (`DecidedSolution`,
with `PropAssume` guarded as in the semantics), whatever the interpretations of its uninterpreted
functions, of their types. -/
theorem certify_sound_sem {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ DecidedSolution O { R with interps := is } vs :=
  fun is hi hA vs hC hc hs => certify_sound sound hty hO hEC hRsp hTW h hR is hi hA vs hC hc
    ((inputSolution_iff hO (hTW R.program)).2 hs)

/-- `certify_sound` for the oracle of the semantics: its only hypotheses are on Logos. -/
theorem certify_sound_intended (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes Oracle.intended.extVariant { R with interps := is } →
      InputRead.QuotientsAssumed Oracle.intended.extVariant { R with interps := is } →
      ∀ vs, InputRead.CongruentValues Oracle.intended.extVariant { R with interps := is } vs →
        InputRead.CallsChecked Oracle.intended.extVariant { R with interps := is } vs →
        ¬ InputSolution Oracle.intended.extVariant { R with interps := is } vs :=
  certify_sound sound hty
    (Oracle.extVariant_sound Oracle.intended_sound (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_extCoherent (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_respects Oracle.intended_respects)
    (fun P => Oracle.extVariant_typingWF (Oracle.intended_typingWF P)) h hR

/-- `certify_sound_sem` for the oracle of the semantics: its only hypotheses are on Logos. -/
theorem certify_sound_intended_sem (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes Oracle.intended.extVariant { R with interps := is } →
      InputRead.QuotientsAssumed Oracle.intended.extVariant { R with interps := is } →
      ∀ vs, InputRead.CongruentValues Oracle.intended.extVariant { R with interps := is } vs →
        InputRead.CallsChecked Oracle.intended.extVariant { R with interps := is } vs →
        ¬ DecidedSolution Oracle.intended.extVariant { R with interps := is } vs :=
  certify_sound_sem sound hty
    (Oracle.extVariant_sound Oracle.intended_sound (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_extCoherent (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_respects Oracle.intended_respects)
    (fun P => Oracle.extVariant_typingWF (Oracle.intended_typingWF P)) h hR

end Inox.Certify
