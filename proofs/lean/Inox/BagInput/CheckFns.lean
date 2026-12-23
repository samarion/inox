/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Refuted
import Inox.BagInput.LamsPoly

/-!
# The check of an input whose quantifiers range over functions next to bags

`checkFns` collects the computed hypotheses of `no_solution_fns`, for the coverage `C` that the
certificate gives, the names `L` of the encoder, the lambdas `lams` of the input and those `es` of the
encoded input, and the instances `G0` of the functions of the encoder that `progFitCheck` takes.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

/-- The fuel of the checks of the types of elements. -/
def ownFuel : Nat := 1000

/-- What the certificate gives for the lambdas of the input that `value-checks` lists: the entries
of the encoded program, each entry of the input with its encoding, those with type parameters apart with
these (`poly`), and the instances under which the bodies of the two programs type check. -/
structure LamsCert where
  entries : List LambdaEntry
  certs : List (LambdaEntry × LamCert)
  poly : List (LambdaEntry × List Id × LamCert)
  inst : List Instance
  instE : List Instance

/-- The entries of the input of a certificate. -/
def LamsCert.lams (LC : LamsCert) : List LambdaEntry := LC.certs.map Prod.fst ++ LC.poly.map Prod.fst

/-- What the encodings of the lambdas with type parameters ask of the typing of their bodies under
substitutions (`LamSubst`). -/
def LamsCert.Subst (LC : LamsCert) (N : Names) (Pi Pe : Program) : Prop :=
  ∀ ps b ctx xs c, (LambdaEntry.LambdaEntry ps b ctx, xs, c) ∈ LC.poly → LamSubst N Pi Pe LC.inst ps b ctx c

/-- The computed hypotheses of `no_solution_fns`, each with its name. -/
def fnsChecks (L : BagLink) (C : Coverage) (lams : List (List Param × Expr)) (es : List LamEntry)
    (G0 : List Instance) (LC : LamsCert) (R0 Re : InputRead) : List (String × Bool) :=
  [("the encoded input is the encoding of the input", coverCheck L C R0 Re),
    ("the elements of bags are those of the coverage", sigOfCheck C),
    ("the definitions fit the coverage", fitCheckP C R0),
    ("the compared functions are of types of the input", fnKindsDeclaredCheck C R0),
    ("the input doesn't use the datatype of the encoder", plainCheck C.names R0),
    ("the sorts have the type parameters of the coverage", sortArityCheck C R0),
    ("the input declares its types", declCheck R0),
    ("the encoder's functions on bags are as defined",
      bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program),
    ("the encoder's equality of bags is as defined",
      eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs),
    ("the definitions of the encoded input are encodings",
      progFitCheck C.names L.inv L.bi R0.program Re.program G0),
    ("the values of the elements of functions are typed", ownCheck C R0 Re ownFuel),
    ("the values of the elements of quantifiers are typed", elemsCheck C R0 Re ownFuel),
    ("the input has no uninterpreted functions", C.sig.unint.isEmpty),
    ("the variables that hold functions are of types of quantifiers", C.varFns.isEmpty),
    ("functions are total in both or neither", R0.total == Re.total),
    ("the programs differ", R0.ctors.length != Re.ctors.length),
    ("the interpretations of merges are typed", interpsTypedCheck Re (mergeInterps C.plain.sig Re)),
    ("the lambdas of the encoded input are encodings",
      fnsCheck R0.program C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) lams es),
    ("the sorts whose fields hold functions are encoded", fnSortsOk C R0 Re),
    ("the lambdas of the input have encodings",
      lamsEncCheck C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re LC.inst LC.instE LC.entries LC.certs),
    ("the lambdas of the input with type parameters have encodings",
      lamsPolyCheck C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re LC.inst LC.instE LC.entries LC.poly)]

/-- Whether the hypotheses of `no_solution_fns` that are computed hold. -/
def checkFns (L : BagLink) (C : Coverage) (lams : List (List Param × Expr)) (es : List LamEntry)
    (G0 : List Instance) (LC : LamsCert) (R0 Re : InputRead) : Bool := (fnsChecks L C lams es G0 LC R0 Re).all (·.2)

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {lams : List (List Param × Expr)}
  {es : List LamEntry} {G0 : List Instance} {LC : LamsCert} {R0 Re : InputRead}

/-- What `checkFns` shows, in the form that `no_solution_fns` takes. -/
structure FnsChecked (L : BagLink) (C : Coverage) (lams : List (List Param × Expr))
    (es : List LamEntry) (G0 : List Instance) (LC : LamsCert) (R0 Re : InputRead) : Prop where
  cover : coverCheck L C R0 Re = true
  sig : sigOfCheck C = true
  fit : fitCheckP C R0 = true
  fnDeclared : fnKindsDeclaredCheck C R0 = true
  plain : plainCheck C.names R0 = true
  arity : sortArityCheck C R0 = true
  declared : declCheck R0 = true
  bags : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true
  eqFns : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true
  prog : progFitCheck C.names L.inv L.bi R0.program Re.program G0 = true
  own : ownCheck C R0 Re ownFuel = true
  elems : elemsCheck C R0 Re ownFuel = true
  unint : C.sig.unint = []
  varFns : C.varFns = []
  total : R0.total = Re.total
  ne : R0.program ≠ Re.program
  merges : interpsTypedCheck Re (mergeInterps C.plain.sig Re) = true
  fns : fnsCheck R0.program C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) lams es = true
  fnSorts : fnSortsOk C R0 Re = true
  lams : lamsEncCheck C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re LC.inst LC.instE LC.entries
    LC.certs = true
  lamsPoly : lamsPolyCheck C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re LC.inst LC.instE LC.entries
    LC.poly = true

theorem checkFns_sound (h : checkFns L C lams es G0 LC R0 Re = true) : FnsChecked L C lams es G0 LC R0 Re := by
  simp only [checkFns, fnsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.isEmpty_iff, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨h1, h2, h3, hfd, hpl, har, hd, hb, hef, hpf, h4, h5, h6, hvf, h7, h8, h9, h10, hfs, hls, hlp⟩ := h
  refine ⟨h1, h2, h3, hfd, hpl, har, hd, hb, hef, hpf, h4, h5, h6, hvf, h7, fun e => h8 ?_, h9, h10, hfs, hls, hlp⟩
  simp only [InputRead.program, Program.Program.injEq] at e
  rw [e.2.1]

/-- **`checkFns` decides that the input has no solution where the encoded input has none.** What is
left is about evaluation and the oracle, not about the certificate: the lambdas that the oracle
lists for the input are those of the certificate (`O.LamsIn`), instances have the arity of their
functions (`ArityOk`), the bodies of lambdas with type parameters keep their types under substitutions
(`LamsCert.Subst`), evaluation keeps closures admissible
in the encoded program (`Keeps`), and the input admits its lambdas. -/
theorem no_solution_of_check (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hE : O.ExtCoherent) (hTW0 : O.TypingWF R0.program) (hTWF : O.TypingWF Re.program) (hok : C.Ok)
    (hi : Re.interps = mergeInterps C.plain.sig Re) (h : checkFns L C lams es G0 LC R0 Re = true)
    (hA : ArityOk C R0) (hL : O.LamsIn R0.program LC.lams)
    (hLS : LC.Subst C.names R0.program Re.program) (hQc : PolyQClosed C)
    {plain : Ty → Prop} (hk : Keeps (fnOracle O C R0 Re LC.entries) Re.program plain)
    (hp : ∀ Te tys tys', TysAt (fnOracle O C R0 Re LC.entries) C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys' → ∀ t k,
      FnsTy (sigOf C) C.names (TeOf Te) (fun A => ∀ i, TeOf Te i A →
        OwnedC (fnOracle O C R0 Re LC.entries) Re.program C.names (relAt (fnOracle O C R0 Re LC.entries) C R0 Re)
          (elemsAt C) i)
        (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) t k → erase t = t →
          plain (encTy C.names ((fnOracle O C R0 Re LC.entries).resolve tys t)))
    (hin : ∀ ps b ctx ps' b', (ps', b', ctx) ∈ es → (ps, b) ∈ lams → ∀ u, intOrBool u = true →
      (.FunctionType (param_types ps) u, .fn ((param_types ps).map ibKind) (ibKind u)) ∈ C.fnKinds →
      lamBodyTy R0.program ps b (capCtx C.names C.fnKinds (.Lambda ps b) ctx) = some (erase u) →
      capsWf ps b (capCtx C.names C.fnKinds (.Lambda ps b) ctx) = true → ∀ vars,
      (∀ x kx, (capKinds C.names C.fnKinds ctx).lookup x = some kx → occurs_free x (.Lambda ps b) = true →
        ∃ v, lookup_var vars x = .Ok v ∧ CapQ O R0.program C.names C.fnKinds ctx x v) →
      admitted O R0.program (.FunctionType (param_types ps) u) (.ClosureV ps b (.Env [] vars)) = true)
    (hno : ∀ O1 : Oracle, O1.Sound → O1.Answered → O1.Respects → O1.ExtCoherent →
      O1.AdmitsLams Re.program es → InputRead.InterpsTyped O1 Re → ∀ vs, ¬ InputSolution O1 Re vs) :
    ∀ vs, ¬ InputSolution O R0 vs := by
  have H := checkFns_sound h
  have hf : FnsForward O C R0 Re LC.entries := fnsForward_of_checksP hO hTW0 hok H.cover (.of_eq hi) H.sig
    (fnsCheck_sound H.fns).2.2.2.1 H.fnDeclared H.fit hA H.plain H.arity H.declared H.bags H.prog H.eqFns
    fun _ hgt => lamsEnc_of_checks hO hTW hok H.cover (.of_eq hi) H.sig (plainCheck_sort H.plain) H.bags H.prog H.eqFns H.lams H.lamsPoly hLS hL hgt
  exact no_solution_fns hO hTW hR hE hTW0 hTWF hok H.cover (.of_eq hi) (by rw [hi]; exact H.merges)
    (fitAll_poly (by
      have h := H.cover
      simp only [coverCheck, Bool.and_eq_true] at h
      exact h.1.1.1.1.1.1.1.1.1.2) H.fit hA) H.sig hQc
    (unintsAt_nil H.unint) H.ne H.total hf (sigOfCheck_sound H.sig).2.1 H.own H.elems hk hp H.fns H.fnSorts H.varFns hin hno

end

end Inox.BagInput
