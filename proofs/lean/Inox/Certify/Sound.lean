/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Check
public import Inox.Joined.CollDistinct
public import Inox.Joined.KeptAdmitted
public import Inox.Joined.ApplyLams
public import Inox.Joined.Semantic
public import Inox.LamExt
public import Inox.LamSetMemSound
public import Inox.LamCloSound
public import Inox.BagInput.CheckInput
public import Inox.Intended
public import Inox.IntendedClass
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The verdict is sound

`certify_sound`: where `certify` holds of a certificate, the input that it reads has no solution,
whatever the interpretations of its uninterpreted functions, given the soundness of Logos and an
oracle that gives the semantics. It has no other hypothesis: each arm of `certify` is a theorem
whose computed hypotheses are the arm's checks (`linkedWhy_sound`, `bagsWhy_sound`,
`varsWhy_sound`, `inputWhy_sound`), the readings of the script are any (`termsWhy_sound`, of any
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

/-! ## The interpretations of uninterpreted functions -/

/-- What the theorems take of the interpretations of an input besides that they are typed: one declaration of each
uninterpreted function gives their types at all type arguments (`SigsFit`), these are the types that the input
declares (`InterpsDeclared`), and their bodies are pure, without quantifiers (`InterpsPure`). -/
structure InterpsFit (R : InputRead) : Prop where
  sigs : R.SigsFit
  declared : Inox.BagInput.InterpsDeclared R
  pure : InterpsPure R.program

/-- Evaluation keeps closures admissible in the programs whose bodies type check generically, for an oracle that lists
their lambdas. -/
theorem keepsAdmitted_of_lists {O : Oracle} (hO : O.Sound) (hTW : ∀ P, O.TypingWF P)
    (hLL : ∀ P, LamsListed O P (genSig P)) {P : Program} (hG : GenericBodies P) (hcl : closedTC P = true)
    (hIP : InterpsPure P) : KeepsAdmitted O P :=
  keepsAdmitted_lamsListed hO (hTW P).toAnswered (hTW P).admitsChecked
    (noOpaque_of_admits (hTW P).admits).ev (hLL P) (genSig_spec hG) hcl hIP

/-! ## The arms -/

section
variable {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping) (hO : O.Sound)
  (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
include sound hty hO hEC hRsp hTW

omit sound hty hO hEC hRsp hTW in
/-- The arm of an input linked with the query takes that its bodies type check generically. -/
theorem linkedWhy_generic {input : Logos.Sexp} {checked : Checked} {r : TermSteps} {R : InputRead}
    (h : (linkedWhy input checked r R).isSome = true) : genericB R = true := by
  unfold linkedWhy at h
  split at h
  · simp at h
  · next hg => simpa using hg

/-- The arm of an input linked with the query, which the link of any certificate `input` may give:
the one that Logos accepts, or the one of its input with the bags encoded. -/
theorem linkedWhy_sound {certificate input : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold) {R : InputRead}
    (h : (linkedWhy input checked r R).isSome = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      KeepsAdmitted O ({ R with interps := is } : InputRead).program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hKA
  unfold linkedWhy at h
  split at h
  · simp at h
  simp only at h
  obtain ⟨hws, hEw⟩ := witDiffs_ok (R.addParts (chooseParts R r (Link.choose input checked R r))) r
    ((Link.choose input checked R r).addParts (chooseParts R r (Link.choose input checked R r)))
  refine no_solution_withParts hO hEC (L := (Link.choose input checked R r).addParts _)
    (chooseParts_ok R r _) hws hEw rfl ?_ is hit (hTW _) hKA
  intro is hit _ hK
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hc
    obtain ⟨r', hr', h⟩ := List.any_eq_true.mp (arm_isSome h)
    obtain ⟨starts, -, rfl⟩ := List.mem_map.mp hr'
    simp only [linkedCheck, Bool.and_eq_true] at h
    obtain ⟨hrules, ⟨⟨⟨hsrc, hplain⟩, hlink⟩, htyped⟩, hfnT⟩ := h
    have hassums := termSteps_parse hr
    exact no_input_solution_rules sound hO hEC hRsp hty hAccept
      (by
        rw [Inox.Rules.arranged_assums]
        simpa only [markSafe, markRound_fields] using hassums)
      (fun t ht => htrust t (by
        rw [Inox.Rules.arranged_trusted] at ht
        simpa only [markSafe, markRound_fields] using ht)) hsrc _
      hplain hrules hlink htyped hc.1 hfnT (hTW _) (fun _ h => h) is hit (hTW _) hK

variable (hLL : ∀ P, LamsListed O P (genSig P))
include hLL

/-- The arms of the input with bags. -/
theorem bagsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold)
    {R0 : InputRead}
    (h : (bagsWhy certificate checked r R0).isSome = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit _ vs hs
  unfold bagsWhy at h
  simp only at h
  split at h
  · next Re _ =>
    generalize ({ Re with contracts := Inox.BagInput.keptContracts certificate R0 Re } : InputRead) = Re at h
    split at h
    · next hbags =>
      simp only [Bool.and_eq_true] at hbags
      obtain ⟨⟨⟨hbags, hcc⟩, hty'⟩, hsig⟩ := hbags
      exact Inox.BagInput.no_solution_of_encoded hO hRsp (hTW _) hbags hcc hty' is hit.1
        (fun hit' =>
          have h : (linkedWhy _ checked r Re).isSome = true := by simpa using h
          have ⟨hG, hcl⟩ := genericB_ok
            (R := { Re with interps := Inox.BagInput.encodedInterps certificate R0 Re })
            ((genericB_interps _ _).trans (linkedWhy_generic h))
            (sigsFitB_ok hsig)
          linkedWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust h _ hit'
            (keepsAdmitted_of_lists hO hTW hLL hG hcl (Inox.BagInput.interpsPure_of_merges hty'))) vs hs
    · simp at h
  · simp at h

/-- The arms of the input with bags whose variables or uninterpreted functions may hold functions. -/
theorem varsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold)
    {R0 : InputRead}
    (h : (varsWhy certificate checked r R0).isSome = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit hfit
  unfold varsWhy at h
  simp only at h
  split at h
  · next Re _ =>
    generalize ({ Re with contracts := Inox.BagInput.varsContracts certificate R0 Re } : InputRead) = Re at h
    split at h
    · next L C hv =>
      split at h
      · next hK =>
        refine Inox.BagInput.no_solution_of_admCheck hO hRsp hEC hTW hLL hv hK is hfit.declared hfit.pure hfit.sigs hit
          fun O1 h1 h2 h3 h4 hKA hit1 _ => ?_
        exact linkedWhy_sound sound hty h1 h3 h2 h4 hAccept hr htrust (by simpa using h) _ hit1 hKA
      · simp at h
    · simp at h
  · simp at h

/-- The arms of the terms that Logos reads from the certificate. -/
theorem termsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (h : (termsWhy certificate checked r).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit hfit
  unfold termsWhy at h
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.isEmpty_iff] at hc
    have hnil := hc.1
    have htrust : r.TrustedHold := fun t ht => by rw [hnil] at ht; cases ht
    split at h
    · next R1 sigsAt plain hk =>
      have e0 : R1 = R0 := by
        have := readInput_eq hk
        rw [hR0] at this
        cases this
        rfl
      subst e0
      rcases isSome_orElse h with h | h
      · obtain ⟨R, hmem, hR⟩ := isSome_findSome? h
        obtain ⟨R2, hmem, hsimps⟩ := opReadings_read hmem
        obtain ⟨-, -, -, -, hsigs⟩ := inputReadings_read hk hmem
        have e : ({ R with interps := is } : InputRead) =
            { { R1 with interps := is } with
                sigs := R.sigs, simps := R.simps, reading := R.reading } := by
          rw [hsimps, hsigs]
        have hP : ({ R with interps := is } : InputRead).program = ({ R1 with interps := is } : InputRead).program := by
          rw [e]; rfl
        intro vs hs
        refine linkedWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust hR is ?_ ?_ vs ?_
        · rw [e]; exact hit
        · obtain ⟨hG, hcl⟩ := genericB_ok (R := { R with interps := is })
            ((genericB_interps _ _).trans (linkedWhy_generic hR))
            (by rw [e]; exact hfit.sigs)
          exact keepsAdmitted_of_lists hO hTW hLL hG hcl (hP ▸ hfit.pure)
        · rw [e]; exact hs
      rcases isSome_orElse h with h | h
      · exact bagsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr htrust h is hit hfit
      · exact varsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr htrust h is hit hfit
    · simp at h

/-- The arms of a reading of the script, closing the typings of the counterexamples or not. -/
theorem foldsWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (h : (foldsWhy certificate checked tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  unfold foldsWhy at h
  split at h
  · next r hr =>
    rcases isSome_orElse h with h | h
    · exact termsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr h hR0
    · split at h
      · simp at h
      · split at h
        · next r' hr' => exact termsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr' h hR0
        · simp at h
  · simp at h

/-- The arms of a reading of the script with hints. -/
theorem hintedWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (h : (hintedWhy certificate checked tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  unfold hintedWhy at h
  rcases isSome_orElse h with h | h
  · exact foldsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept h hR0
  · split at h
    · split at h
      · simp at h
      · exact foldsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept h hR0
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
theorem inputWhy_sound {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (h : (inputWhy certificate).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation) vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is
  unfold inputWhy at h
  rw [hR0] at h
  simp only at h
  rcases isSome_orElse h with h | h
  · have hT := hTW (InputRead.program { R0 with interps := is })
    exact no_input_solution_of_false hO hT hT.admitsConsts (R := { R0 with interps := is })
      (arm_isSome h)
  rcases isSome_orElse h with h | h
  · exact Inox.LamInput.no_input_solution_lamExt hO hEC (R := { R0 with interps := is }) (arm_isSome h)
  rcases isSome_orElse h with h | h
  · exact Inox.LamInput.no_input_solution_lamSetMem hO hEC (R := { R0 with interps := is }) (arm_isSome h)
  · exact Inox.LamInput.no_input_solution_lamClo hO hEC (R := { R0 with interps := is }) (by rw [lamCloCheck_interps]; exact arm_isSome h)

/-! ## The theorem -/

/-- The input that a certificate reads has no solution where `certify` holds of it: no values of
its variables, of their types, make its constraints hold in its program, whatever the
interpretations of its uninterpreted functions, of their types (`InterpsTyped`), which are those that
the input declares, and with pure bodies (`InterpsFit`). Its hypotheses are the soundness
of Logos and that its evaluation preserves types, and that the oracle gives the semantics: it is
sound, answers extensional equalities as their definitions do, it respects the equality of values,
it answers `true` only to the questions whose definitions determine their answers, and it lists the
lambdas of the functions of programs. -/
theorem certify_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      InterpsFit { R with interps := is } →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hfit
  replace hR := (readInput_shareTuples certificate _ _ _).trans hR
  unfold certify certifyWhy inputSolutionWhy at h
  split at h
  · next checked hAccept =>
    rcases isSome_orElse h with h | h
    · obtain ⟨⟨tups, fns⟩, _, h⟩ := isSome_findSome? h
      exact hintedWhy_sound sound hty hO hEC hRsp hTW hLL hAccept h hR is hit hfit
    · exact inputWhy_sound hO hEC hTW h hR is
  · exact inputWhy_sound hO hEC hTW h hR is

/-- Semantic version of `certify_sound`: where `certify` holds of a certificate, no values of
its variables, of their types, make its decided constraints hold in its program (`DecidedSolution`,
with `PropAssume` guarded as in the semantics), whatever the interpretations of its uninterpreted
functions, of their types. -/
theorem certify_sound_sem {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      InterpsFit { R with interps := is } →
      ∀ vs, ¬ DecidedSolution O { R with interps := is } vs :=
  fun is hit hfit =>
    no_decided_solution hO (hTW R.program) (certify_sound sound hty hO hEC hRsp hTW hLL h hR is hit hfit)

/-- `certify_sound` for the oracle of the semantics: its only hypotheses are on Logos. -/
theorem certify_sound_intended (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped Oracle.listing { R with interps := is } →
      InterpsFit { R with interps := is } →
      ∀ vs, ¬ InputSolution Oracle.listing { R with interps := is } vs :=
  certify_sound sound hty Oracle.listing_sound Oracle.listing_extCoherent Oracle.listing_respects
    Oracle.listing_typingWF lamsListed_listing h hR

/-- `certify_sound_sem` for the oracle of the semantics: its only hypotheses are on Logos. -/
theorem certify_sound_intended_sem (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped Oracle.listing { R with interps := is } →
      InterpsFit { R with interps := is } →
      ∀ vs, ¬ DecidedSolution Oracle.listing { R with interps := is } vs :=
  certify_sound_sem sound hty Oracle.listing_sound Oracle.listing_extCoherent Oracle.listing_respects
    Oracle.listing_typingWF lamsListed_listing h hR

end Inox.Certify
