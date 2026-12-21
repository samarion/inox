/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.Check
import Inox.Joined.Semantic
import Inox.LamExt
import Inox.LamSetMemSound
import Inox.LamCloSound
import Inox.BagInput.Sound
import Inox.Intended
import Inox.IntendedClass

/-!
# The verdict is sound

`certify_sound`: where `certify` holds of a certificate, the input that it reads has no solution,
whatever the interpretations of its uninterpreted functions, given the soundness of Logos and an
oracle that gives the semantics. It has no other hypothesis: each arm of `certify` is a theorem
whose computed hypotheses are the arm's checks (`linkedWhy_sound`, `bagsWhy_sound`,
`lamNeWhy_sound`, `inputWhy_sound`), the readings of the script are any (`termsWhy_sound`, of any
hints), and the readings of the input other than the default one differ from it in their kinds
only, which a solution doesn't read (`inputSolution_sigs`, `interpsTyped_sigs`).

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
    ∃ sk ms gd ps, readInput certificate sk ms gd ps = .ok R ∧
      R = { R0 with sigs := R.sigs, simps := R.simps, reading := R.reading } := by
  rcases List.mem_cons.mp hR with rfl | hR
  · exact ⟨false, false, false, true, readInput_eq h, rfl⟩
  rcases List.mem_cons.mp hR with rfl | hR
  · refine ⟨false, false, false, false, ?_, rfl⟩
    unfold readInput
    rw [h]
    rfl
  · obtain ⟨⟨sk, ms, gd⟩, hk, hR⟩ := List.mem_filterMap.mp hR
    simp only at hR
    cases hs : sigsAt sk ms gd with
    | error e => simp [hs] at hR
    | ok sigs =>
      simp only [hs, Option.some.injEq] at hR
      subst hR
      have hflag : (sk || ms || gd) = true := by
        simp only [kindReadings, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hk
        rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
      refine ⟨sk, ms, gd, true, ?_, rfl⟩
      unfold readInput
      rw [h]
      simp only [bind, Except.bind, hflag, ite_true, hs]
      rfl

/-- A solution doesn't read the kinds of the input, nor the steps of its simplifications. -/
theorem inputSolution_sigs {O : Oracle} {R : InputRead} {sigs : List (Id × List Inox.Lowered.LK × Inox.Lowered.LK)}
    {simps : List (Expr × List Simplified.Step)} {vs : List Value} :
    InputSolution O { R with sigs, simps } vs ↔ InputSolution O R vs := Iff.rfl

/-- Nor does the typing of the interpretations of its uninterpreted functions. -/
theorem interpsTyped_sigs {O : Oracle} {R : InputRead} {sigs : List (Id × List Inox.Lowered.LK × Inox.Lowered.LK)}
    {simps : List (Expr × List Simplified.Step)} :
    InputRead.InterpsTyped O { R with sigs, simps } ↔ R.InterpsTyped O := Iff.rfl

/-! ## The steps as the arms read them

The arms of `linkedWhy` run the check on the steps with the typing symbols of the link as their
guard symbols, and, for the intended model, arranged (`Inox.Rules.arranged`). The checks of the
query and of the link read neither. -/

section
variable (r : TermSteps) (gs : List String) (fs : List Step) (ts : List Term)
  (ks : List (String × Logos.Sexp)) (tg : List ClauseTag) (sk : List (Term × Term × Term × Term))
  (R : InputRead) (L : Link)

/-- `r` with other steps, facts, guard symbols and counterexamples. -/
abbrev reread : TermSteps :=
  { r with guards := gs, fresh := fs, facts := ts, kinds := ks, tags := tg, skolems := sk }

theorem check_guards : ({ r with guards := gs } : TermSteps).check = r.check := by cases r; rfl
theorem apart_guards :
    apart (dataOf { r with guards := gs }) (sigsR { r with guards := gs })
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR { r with guards := gs }) r.query)
      { r with guards := gs } =
    apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r := by
  cases r; rfl
theorem trustedHold_reread : (reread r gs fs ts ks tg sk).TrustedHold ↔ r.TrustedHold := by
  cases r; exact Iff.rfl
theorem sourceCheck_reread : sourceCheck (reread r gs fs ts ks tg sk) = sourceCheck r := by
  cases r; rfl
theorem plainCheck_reread : plainCheck (reread r gs fs ts ks tg sk) = plainCheck r := by cases r; rfl
theorem typedCheck_reread : typedCheck R (reread r gs fs ts ks tg sk) L = typedCheck R r L := by
  cases r; rfl
theorem fnTCheck_reread : fnTCheck R (reread r gs fs ts ks tg sk) L = fnTCheck R r L := by cases r; rfl
theorem linkCheckAt_reread : linkCheckAt R (reread r gs fs ts ks tg sk) L = linkCheckAt R r L := by
  cases r; rfl
theorem freeBodies_reread : freeBodies R (reread r gs fs ts ks tg sk) L = freeBodies R r L := by
  cases r; rfl
theorem rfreeOf_reread :
    ∀ n L, Link.rfreeOf R (reread r gs fs ts ks tg sk) n L = Link.rfreeOf R r n L
  | 0, _ => rfl
  | n + 1, L => by
    simp only [Link.rfreeOf, freeBodies_reread, rfreeOf_reread n]
    rfl
theorem linkCheck_reread : linkCheck R (reread r gs fs ts ks tg sk) L = linkCheck R r L := by
  unfold linkCheck Link.withRefs; simp only [linkCheckAt_reread, rfreeOf_reread]
end

/-! ## The arms -/

section
variable {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping) (hO : O.Sound)
  (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
include sound hty hO hEC hRsp hTW

/-- The arms of an input linked with the query, which the link of any certificate `input` may give:
the one that Logos accepts, or the one of its input with the bags encoded. -/
theorem linkedWhy_sound {certificate input : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold)
    (hsrc : sourceCheck r = true) {R : InputRead}
    (h : (linkedWhy input checked r R).isSome = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit
  unfold linkedWhy at h
  simp only at h
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨hplain, hlink⟩, htyped⟩, hft⟩, hfnT⟩ := hc
    let L := Link.choose input checked R r
    -- the arms are about `r` with other steps and guard symbols, which has the same other checks
    have htrust' : ∀ gs fs ts ks tg sk, (reread r gs fs ts ks tg sk).TrustedHold := fun gs fs ts ks tg sk =>
      (trustedHold_reread r gs fs ts ks tg sk).mpr htrust
    have hsrc' : ∀ gs fs ts ks tg sk, sourceCheck (reread r gs fs ts ks tg sk) = true :=
      fun gs fs ts ks tg sk => by rw [sourceCheck_reread]; exact hsrc
    have hplain' : ∀ gs fs ts ks tg sk, plainCheck (reread r gs fs ts ks tg sk) = true :=
      fun gs fs ts ks tg sk => by rw [plainCheck_reread]; exact hplain
    have hlink' : ∀ gs fs ts ks tg sk, linkCheck R (reread r gs fs ts ks tg sk) L = true :=
      fun gs fs ts ks tg sk => by rw [linkCheck_reread]; exact hlink
    have htyped' : ∀ gs fs ts ks tg sk, typedCheck R (reread r gs fs ts ks tg sk) L = true :=
      fun gs fs ts ks tg sk => by rw [typedCheck_reread]; exact htyped
    have hfnT' : ∀ gs fs ts ks tg sk, fnTCheck R (reread r gs fs ts ks tg sk) L = true :=
      fun gs fs ts ks tg sk => by rw [fnTCheck_reread]; exact hfnT
    rcases isSome_orElse h with h | h
    · have hp := arm_isSome h
      simp only [Bool.and_eq_true] at hp
      obtain ⟨⟨hcheck, hapart⟩, hpaths⟩ := hp
      exact no_input_solution_paths sound hO hEC hRsp hty hAccept
        (Inox.termSteps_withGuards hr (L.tys.map (·.1))) (by rw [check_guards]; exact hcheck)
        (htrust' _ _ _ _ _ _) (hsrc' _ _ _ _ _ _) L (by rw [apart_guards]; exact hapart)
        (hplain' _ _ _ _ _ _) hpaths (hlink' _ _ _ _ _ _) (htyped' _ _ _ _ _ _) hft (hfnT' _ _ _ _ _ _)
        (hTW _) (fun _ h => h) is hit (hTW _)
    · exact no_input_solution_rules sound hO hEC hRsp hty hAccept (termSteps_parse hr)
        (htrust' _ _ _ _ _ _) (hsrc' _ _ _ _ _ _) L (hplain' _ _ _ _ _ _) (arm_isSome h)
        (hlink' _ _ _ _ _ _) (htyped' _ _ _ _ _ _) hft (hfnT' _ _ _ _ _ _) (hTW _) (fun _ h => h) is hit
        (hTW _)

/-- The arms of the input with bags. -/
theorem bagsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold)
    (hsrc : sourceCheck r = true) {R0 : InputRead}
    (h : (bagsWhy certificate checked r R0).isSome = true) :
    ∀ (is : List Interpretation), ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is vs hs
  unfold bagsWhy at h
  simp only at h
  split at h
  · next Re _ =>
    split at h
    · next hbags =>
      have hu := Inox.BagInput.unintTys_of_check hbags
      obtain ⟨vs', hs'⟩ := Inox.BagInput.solution_encoded hO (R0 := { R0 with interps := is })
        (hTW _) (hTW _) hbags hs
      exact linkedWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust hsrc
        (by simpa using h) Re.interps
        ⟨fun f T h => by simp [hu] at h, fun f tparams T h => by simp [hu] at h⟩ vs' hs'
    · simp at h
  · simp at h

/-- The arms of the terms that Logos reads from the certificate. -/
theorem termsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (h : (termsWhy certificate checked r).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit
  unfold termsWhy at h
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨hnil, hsrc⟩ := hc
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
        obtain ⟨-, -, -, -, -, hsigs⟩ := inputReadings_read hk hmem
        have e : ({ R with interps := is } : InputRead) =
            { { R1 with interps := is } with
                sigs := R.sigs, simps := R.simps, reading := R.reading } := by
          rw [hsigs]
        intro vs hs
        refine linkedWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust hsrc hR is ?_ vs ?_
        · rw [e]; exact hit
        · rw [e]; exact hs
      · exact bagsWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust hsrc h is
    · simp at h

/-- The arms of a reading of the script, closing the typings of the counterexamples or not. -/
theorem foldsWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (h : (foldsWhy certificate checked tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  unfold foldsWhy at h
  split at h
  · next r hr =>
    rcases isSome_orElse h with h | h
    · exact termsWhy_sound sound hty hO hEC hRsp hTW hAccept hr h hR0
    · split at h
      · simp at h
      · split at h
        · next r' hr' => exact termsWhy_sound sound hty hO hEC hRsp hTW hAccept hr' h hR0
        · simp at h
  · simp at h

/-- The arms of a reading of the script with hints. -/
theorem hintedWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (h : (hintedWhy certificate checked tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  unfold hintedWhy at h
  rcases isSome_orElse h with h | h
  · exact foldsWhy_sound sound hty hO hEC hRsp hTW hAccept h hR0
  · split at h
    · split at h
      · simp at h
      · exact foldsWhy_sound sound hty hO hEC hRsp hTW hAccept h hR0
    · simp at h

omit hEC hRsp in
/-- The arm of two lambdas that the query says don't differ. -/
theorem lamNeWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked)
    (h : (lamNeWhy certificate checked).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation) vs, ¬ InputSolution O { R0 with interps := is } vs := by
  unfold lamNeWhy at h
  split at h
  · next r R hr hR =>
    rw [hR0] at hR
    cases hR
    have hc := arm_isSome h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨⟨⟨hnil, hcheck⟩, hsrc⟩, hne⟩ := hc
    have htrust : r.TrustedHold := fun t ht => by rw [hnil] at ht; cases ht
    exact Inox.LamInput.no_input_solution_lamNe sound hO (hTW R0.program) hty hAccept hr hcheck htrust hsrc hR0 hne
  · simp at h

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
  · exact no_input_solution_of_false hO (hTW _) (R := { R0 with interps := is }) (arm_isSome h)
  rcases isSome_orElse h with h | h
  · exact Inox.LamInput.no_input_solution_lamApp hO (hTW _) (R := { R0 with interps := is }) (arm_isSome h)
  rcases isSome_orElse h with h | h
  · exact Inox.LamInput.no_input_solution_lamExt hO hEC (R := { R0 with interps := is }) (arm_isSome h)
  rcases isSome_orElse h with h | h
  · exact Inox.LamInput.no_input_solution_lamSetMem hO hEC (R := { R0 with interps := is }) (arm_isSome h)
  · exact Inox.LamInput.no_input_solution_lamClo hO hEC (R := { R0 with interps := is }) (by rw [lamCloCheck_interps]; exact arm_isSome h)

/-! ## The theorem -/

/-- The input that a certificate reads has no solution where `certify` holds of it: no values of
its variables, of their types, make its constraints hold in its program, whatever the
interpretations of its uninterpreted functions, of their types. Its hypotheses are the soundness
of Logos and that its evaluation preserves types, and that the oracle gives the semantics: it is
sound, answers extensional equalities as their definitions do, it respects the equality of values,
and it answers `true` only to the questions whose definitions determine their answers. -/
theorem certify_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit
  unfold certify certifyWhy inputSolutionWhy at h
  split at h
  · next checked hAccept =>
    rcases isSome_orElse h with h | h
    · obtain ⟨⟨tups, fns⟩, _, h⟩ := isSome_findSome? h
      exact hintedWhy_sound sound hty hO hEC hRsp hTW hAccept h hR is hit
    · rcases isSome_orElse h with h | h
      · exact lamNeWhy_sound sound hty hO hTW hAccept h hR is
      · exact inputWhy_sound hO hEC hTW h hR is
  · exact inputWhy_sound hO hEC hTW h hR is

/-- Semantic version of `certify_sound`: where `certify` holds of a certificate, no values of
its variables, of their types, make its decided constraints hold in its program (`DecidedSolution`,
with `PropAssume` guarded as in the semantics), whatever the interpretations of its uninterpreted
functions, of their types. -/
theorem certify_sound_sem {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      ∀ vs, ¬ DecidedSolution O { R with interps := is } vs :=
  fun is hit =>
    no_decided_solution hO (hTW R.program) (certify_sound sound hty hO hEC hRsp hTW h hR is hit)

/-- `certify_sound` for the oracle of the semantics: its only hypotheses are on Logos. -/
theorem certify_sound_intended (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped Oracle.intended.extVariant { R with interps := is } →
      ∀ vs, ¬ InputSolution Oracle.intended.extVariant { R with interps := is } vs :=
  certify_sound sound hty
    (Oracle.extVariant_sound Oracle.intended_sound (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_extCoherent (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_respects Oracle.intended_respects)
    (fun P => Oracle.extVariant_typingWF (Oracle.intended_typingWF P)) h hR

/-- `certify_sound_sem` for the oracle of the semantics: its only hypotheses are on Logos. -/
theorem certify_sound_intended_sem (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped Oracle.intended.extVariant { R with interps := is } →
      ∀ vs, ¬ DecidedSolution Oracle.intended.extVariant { R with interps := is } vs :=
  certify_sound_sem sound hty
    (Oracle.extVariant_sound Oracle.intended_sound (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_extCoherent (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_respects Oracle.intended_respects)
    (fun P => Oracle.extVariant_typingWF (Oracle.intended_typingWF P)) h hR

end Inox.Certify
