/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.SolutionAt
public import Inox.FnInput
public import Inox.Rules.FRespectsGraph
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
# Inputs with bags whose quantifiers range over functions

The encoded program has functions that encode none of the input, so a solution of the input with
quantifiers over functions gives one of the encoded input for another oracle, the one that admits in the
encoded program the encodings of the functions of the input only (`encOracle`). It answers the
questions about the input as the given oracle does, so the solution of the input is one for it too
(`Solves.sameAt`), and the functions that quantifiers range over correspond (`Coverage.oneWay`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- The oracle of the encoded input, of the lambdas `L`, at `sigOf C`. -/
noncomputable def fnOracle (O : Oracle) (C : Coverage) (R0 Re : InputRead) (L : List LambdaEntry) :
    Oracle :=
  encOracle O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
    (elemsAt C) (sigOf C) C.fnKinds L

/-- What a solution of the encoded input takes of the elements of bags and of the functions of the input:
the elements that relate and type check are typed, and each function of the types that quantifiers range
over has an encoding that type checks. The encodings of functions have equal results at equal arguments
since the functions of the input do (`congr_fwd`). -/
structure FnsEncoded (O : Oracle) (C : Coverage) (R0 Re : InputRead) (plain : Ty → Prop) : Prop where
  keeps : Keeps O Re.program plain
  plain : ∀ Te tys tys', TysAt O C.names (TeOf Te) (elemsAt C) tys tys' → ∀ t k,
    FnsTy (sigOf C) C.names (TeOf Te) (fun A => ∀ i, TeOf Te i A →
      OwnedC O Re.program C.names (relAt O C R0 Re) (elemsAt C) i)
      (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) t k → erase t = t →
        plain (encTy C.names (O.resolve tys t))
  elems : ∀ i, (sigOf C).quant i = true → ∀ gt v v', relAt O C R0 Re i v v' →
    O.has_type R0.program (.Env [] []) v (elemsAt C i) = true →
    ValChecks O Re.program gt (encTy C.names (elemsAt C i)) v' →
      O.has_type Re.program (.Env [] []) v' (encTy C.names (elemsAt C i)) = true
  own : ∀ i ∈ C.own, OwnedC O Re.program C.names (relAt O C R0 Re) (elemsAt C) i

/-- Each function of the input of the types that quantifiers range over is equivalent to one that has
an encoding that type checks, at `sigOf C`: the encoding is that of the value that `admissible`
picks. -/
def FnsForward (O : Oracle) (C : Coverage) (R0 Re : InputRead) (L : List LambdaEntry) : Prop :=
  ∀ t k, (t, k) ∈ C.fnKinds → erase t = t → ∀ f, O.has_type R0.program (.Env [] []) f t = true →
    ∃ w f', equiv_value f w = true ∧ Encoded.Rel O Re.program C.names (relAt O C R0 Re)
      (fun _ => veq O R0.program) (elemsAt C) (sigOf C) k w f' ∧
        admissible O Re.program L (encTy C.names t) f' = true

/-- The elements of the coverage are elements of the signature, where the checks hold. -/
theorem cover_elems_lt (h : coverCheck L C R0 Re = true) (hc : sigOfCheck C = true) :
    ∀ p ∈ C.elems, p.1 < top C := by
  obtain ⟨hp, -, -, -, -, -⟩ := sigOfCheck_sound hc
  have h0 := h
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hel⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h0
  have e : C.sig.noPreds = C.sig := by unfold CSig.noPreds; rw [← hp]
  have hpl : C.plain = C := by simp only [Coverage.plain, e]
  rw [hpl] at hel
  exact fun p hp => elems_lt hel p.1 p.2 hp

/-- The types of the elements of the coverage are those of `elemsAt C`, where the checks hold. -/
theorem tysAt_cover (hO : O.Sound) (hTW : O.Answered) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true) : TysAt O C.names (TeOf C.elems) (elemsAt C) [] [] := by
  obtain ⟨-, hT, -⟩ := coverCheck_base hO hTW hok h hi
  exact tysAt_elemsAt (cover_elems_lt h hc) hT

/-- The sorts of the coverage whose fields hold functions are as `FnSorts` takes them, at the types of
the elements, the types of functions and the sorts without functions of the coverage
(`Inox.Input.fnSortsCheck`). -/
def fnSortsOk (C : Coverage) (R0 Re : InputRead) : Bool :=
  fnSortsCheck C.names C.sig (elemTy C.elems) C.elems C.own C.fnKinds C.fnSorts (foOf C.sig) R0.program
    Re.program

/-- Whether the types that quantifiers range over and that may hold functions hold them as `FnsData`
says, given the sorts without functions of the coverage. -/
def fnsFoCheck (C : Coverage) : Bool :=
  C.sig.fns.all fun (Te, k, t, _) =>
    dataCheck (foFnTyCheck C.names C.sig (elemTy C.elems) Te C.own C.fnKinds (foOf C.sig)) C.fnSorts t k

/-- A solution of the input with bags gives one of the encoded input for the oracle `fnOracle`, where the
checks hold. -/
theorem solution_fns (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total)
    (hpk : foKind (foOf C.sig) C.sig.paramKind = true)
    (hak : fnsFoCheck C = true)
    (hna : C.sig.asms = false ∨ Inox.AsmConverse.ftOf R0.program = .TotalFunctions)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain : Ty → Prop}
    (he : FnsEncoded (fnOracle O C R0 Re Ls) C R0 Re plain) (hfs : fnSortsOk C R0 Re = true)
    (hvf : C.varFns = []) {vs : List Value} (hs : Solves O R0 vs) : ∃ vs', InputSolution (fnOracle O C R0 Re Ls) Re vs' := by
  have hO1 : (fnOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (fnOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (fnOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (fnOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (fnOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (fnOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  obtain ⟨hp, -, -, hfa, hTe, hki⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB⟩ := coverCheck_sigOf hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) hF hU
  refine solution_at hO1 hT1 hok h hi hc hU ?_ (varsFwd_nil hvf) (hs.sameAt (encOracle_sameAt hO hTW hR hne))
  refine C.oneWay hok (sigOf_extends hfa) (fun L k t t' hm p hp => elemsAt_lt (hTe L k t t' hm p hp))
    hB hFn (Inox.Rules.fRespects_noGraph_answered hO1 hR1 hT1)
    (Inox.Rules.fRespects_noGraph_answered hO1 hR1 hT1) ?_ he.keeps he.plain he.elems
    he.own (coverCheck_fo_sigOf h hp).1 (coverCheck_fo_sigOf h hp).2 hpk
    (fun _ _ _ _ hm => List.all_eq_true.1 hak _ hm) hna (fun t k hm => ?_)
    (fun _ => ⟨tysAt_cover hO1 hT1 hok h hi hc, fun p hp => elemsAt_lt (cover_elems_lt h hc p hp)⟩)
    ((dataSortsCheck_sound hO1 (foFnTyCheck_sound he.own) hfs).move fun _ _ h => h.move (sigOf_extends hfa))
  · simp only [FnTyping.SameFns, InputRead.program, htot]
  · have := C.admits hok hO hTW hR hne hB.erased hf
      (fun i ⟨_, _, _, hm⟩ _ _ h => ⟨1, by
        simp only [stage]
        rw [κOf_lt (hki _ _ _ hm)]
        exact const_rel h⟩) (t := t) (k := k) hm
    rw [← hrel, ← hveq]
    exact this

end

end Inox.BagInput
