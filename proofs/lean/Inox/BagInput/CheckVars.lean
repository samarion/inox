/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.UnintInterps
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
# The check of inputs with bags whose variables are functions

`checkVars` computes the hypotheses of `solution_vars` and of the typing of the interpretations of the
encoded input, and `no_solution_of_checkVars` gives that the input has no solution where the encoded input
has none.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- The computed hypotheses of `no_solution_of_checkVars`, each with its name. -/
def varsChecks (L : BagLink) (C : Coverage) (G0 : List Inst) (LC : LamsCert) (R0 Re : InputRead) :
    List (String × Bool) :=
  [("the encoded input is the encoding of the input", coverCheck L C R0 Re),
    ("the elements of bags are those of the coverage", sigOfCheck C),
    ("the definitions fit the coverage", fitCheckP C R0),
    ("the kinds of the types of functions are those of the coverage", fnsForwardCheck C),
    ("the types of functions are of types of the input", fnKindsDeclaredCheck C R0),
    ("the input doesn't use the datatype of the encoder", plainCheck C.names R0),
    ("the sorts have the type parameters of the coverage", sortArityCheck C R0),
    ("the input declares its types", declCheck R0),
    ("the encoder's functions on bags are as defined",
      bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program),
    ("the encoder's equality of bags is as defined",
      eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs),
    ("the definitions of the encoded input are encodings",
      progFitCheck C.names L.inv L.bi R0.program Re.program),
    ("the uninterpreted functions of the input are of types of functions of the coverage",
      unintDeclCheck C R0),
    ("the instances of the functions of the encoded input are typed", instsFitCheck C R0 Re G0),
    ("the instances of the functions that the lambdas of the input call are typed",
      relInstsOk R0.program (inSigs C R0) LC.inst),
    ("the instances of the functions that the lambdas of the encoded input call are typed",
      relInstsOk Re.program (encSigs C R0 Re) LC.instE),
    ("the values of the elements of functions are typed", ownCheck C R0 Re ownFuel),
    ("the values of the elements of quantifiers are typed", elemsCheck C R0 Re ownFuel),
    ("no quantifier ranges over functions", C.sig.fns.isEmpty),
    ("functions are total in both or neither", R0.total == Re.total),
    ("the programs differ", R0.ctors.length != Re.ctors.length),
    ("the interpretations of uninterpreted functions are typed", unintInterpsCheck C (dataSorts C R0.program Re.program) R0 Re),
    ("the lambdas of the input are pure where it has uninterpreted functions",
      C.sig.unint.isEmpty || LC.lams.all fun
        | .LambdaEntry _ b _ => pure_expr R0.sorts b),
    ("the functions of the signature are total", varSigCheck C R0.program),
    ("the functions of the variables have encodings", varFnsCheck C (dataSorts C R0.program Re.program)),
    ("the invariants and predicates of datatypes that hold functions have encodings", varSortsCheck C R0.program Re.program),
    ("the lambdas of the input have encodings",
      lamsEncCheck C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re (LC.insts C R0) (LC.instsE C R0 Re)
        LC.entries LC.certs),
    ("the lambdas of the input with type parameters have encodings",
      lamsPolyCheck C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re (LC.insts C R0) (LC.instsE C R0 Re)
        LC.entries LC.poly)]

/-- Whether the hypotheses of `no_solution_of_checkVars` that are computed hold. -/
def checkVars (L : BagLink) (C : Coverage) (G0 : List Inst) (LC : LamsCert) (R0 Re : InputRead) :
    Bool :=
  (varsChecks L C G0 LC R0 Re).all (·.2)

/-- **`checkVars` decides that the input, whose variables may be functions, has no solution where the
encoded input has none** under the oracles that admit every function. What is left is about evaluation and
the oracle, not about the certificate: the lambdas that the oracle lists for the input are those of
the certificate (`O.LamsIn`), the interpretations of the input are typed (`InterpsTyped`), of the types of its
uninterpreted functions (`InterpsDeclared`), the bodies of lambdas with type parameters keep their
types under substitutions (`LamsCert.Subst`), and evaluation keeps closures admissible in the encoded
program (`VarKeeps`, `KeepsAdmitted`). -/
theorem no_solution_of_checkVars (hO : O.Sound) (hR : O.Respects) (hE : O.ExtCoherent)
    (hTW : ∀ Q, O.TypingWF Q) (hok : C.Ok) (hi : Re.interps = allInterps C R0 Re)
    {G0 : List Inst} {LC : LamsCert} (h : checkVars L C G0 LC R0 Re = true)
    (hid : InterpsDeclared R0)
    (hL : O.LamsIn R0.program LC.lams) (hLS : LC.Subst C R0 Re) (hit : InputRead.InterpsTyped O R0) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re LC.entries) C R0 Re plain)
    [KeepsAdmitted (varOracle O C R0 Re LC.entries) Re.program]
    (hno : ∀ O1 : Oracle, O1.Sound → (∀ Q, O1.TypingWF Q) → O1.Respects → O1.ExtCoherent →
      InputRead.InterpsTyped O1 Re → ∀ vs, ¬ InputSolution O1 Re vs) :
    ∀ vs, ¬ InputSolution O R0 vs := by
  have hTA : O.Answered := (hTW R0.program).toAnswered
  simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.isEmpty_iff, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨h, hc, hfit, hfc, hfd, hpl, har, hdc, hb, hef, hpf, hud, hif, hli, hle, how, hel, hfns, htot, hlen, hm, hlp, hsc, hvc,
    hvs, hls, hlq⟩ := h
  have hne : R0.program ≠ Re.program := fun e => hlen (by
    simp only [InputRead.program, Program.Program.injEq] at e
    rw [e.2.1])
  have hi' := allInterps_merges hi
  have hP : C.sig.unint ≠ [] → O.LamsPure R0 := fun hu ps b ctx hl => by
    simp only [Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at hlp
    exact hlp.resolve_left hu _ (hL ps b ctx hl)
  have hat : unintsAtCheck C R0 = true := by
    have h := hm
    simp only [unintInterpsCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.2
  have hUD : UnintDecl C R0 := unintDecl_of hat hud hid
  have hfa : FitAll C R0 ∧ fitBase C R0 = true := ⟨fitAll_poly (by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.2) hfit hUD, fitBase_of_P hfit⟩
  have hEn := interpsEncodable_of hO h hfa hpl har hdc hUD hb hpf hef hm hit hP
  have hIF := instsFit_of hi hb hpf hef hdc hUD hEn hud hif
  have hmc : mergeSigsCheck C Re = true := by
    have h := hif
    simp only [instsFitCheck, Bool.and_eq_true] at h
    exact h.1.2
  have hGi := instsHold_of_rel (interped_in hud hid hEn) hli
  have hGe := instsHold_of_rel (interped_out hi hb hpf hef hdc hUD hEn hud hmc hIF) hle
  have hf : FnsForward O C R0 Re LC.entries := fnsForward_of_checksP hO (hTW _) hok h hi' hc hfc
    hfd hfit hpl har hdc hUD hIF hb hpf hef
    fun _ hgt => lamsEnc_of_checks hO hTA hok h hi' hc (plainCheck_sort hpl) hb hpf hef hGi hGe hls hlq hLS hL hgt
  have hW1 : ∀ Q, (varOracle O C R0 Re LC.entries).TypingWF Q := fun Q =>
    varOracle_typingWF hO hTA hR hne (hTW Q)
  have h1 : (varOracle O C R0 Re LC.entries).Sound := encOracle_sound hO hTA hR hne
  intro vs hs
  have hs' : Solves O R0 vs := by
    simp only [coverCheck, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨hty, hq⟩ := hs
    have e : R0.vars.map (fun p => R0.tyOf p.1 p.2) = R0.vars.map Prod.snd := by
      simp [InputRead.tyOf, h.1.1.1.1.2]
    rw [e] at hty
    exact ⟨hty.imp fun _ _ h => h.elim (·.2.1) (·.1), hq⟩
  have hU := unintsAt_of hO hTA hok h hi hc hfa hpl har hdc hUD hb hpf hef hm hit hP
  obtain ⟨vs', hs1⟩ := solution_vars hO hTA hR (hTW _) hok h hi' hc hU hne htot
    hfns hsc hvc hvs (sigOfCheck_sound hc).2.1 how hel hf hk hs'
  exact hno _ h1 hW1 (encOracle_respects hO hTA hR hne) (encOracle_extCoherent hO hR hne hE)
    (allInterps_typed hO hTA hR hTW hok h hi hc hfa hpl har hdc hUD hIF hb hpf hef hne htot hsc
      (sigOfCheck_sound hc).2.1 how hel hf hk
      (dataSorts_sound hO hTA hR (hTW _) hok h hi' hc hU hne htot hfns hsc hvs (sigOfCheck_sound hc).2.1
        how hel hf hk) hm hit hP) vs' hs1

end

end Inox.BagInput
