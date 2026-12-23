/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.SolutionAt
import Inox.FnInput
import Inox.Rules.FRespectsGraph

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
    (elemsAt C) (fun _ => False) (sigOf C) C.fnKinds L

/-- What a solution of the encoded input takes of the elements of bags and of the functions of the input:
the encodings of functions have equal results at equal arguments (`congr`), the elements that relate and
type check are typed, and each function of the types that quantifiers range over has an encoding that
type checks. -/
structure FnsEncoded (O : Oracle) (C : Coverage) (R0 Re : InputRead) (plain : Ty → Prop) : Prop where
  keeps : Keeps O Re.program plain
  plain : ∀ Te tys tys', TysAt O C.names (TeOf Te) (elemsAt C) tys tys' → ∀ t k,
    FnsTy (sigOf C) C.names (TeOf Te) (fun A => ∀ i, TeOf Te i A →
      OwnedC O Re.program C.names (relAt O C R0 Re) (elemsAt C) i)
      (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) t k → erase t = t →
        plain (encTy C.names (O.resolve tys t))
  elems : ∀ i, C.sig.sig.quant i = true → ∀ gt v v', relAt O C R0 Re i v v' →
    O.has_type R0.program (.Env [] []) v (elemsAt C i) = true →
    ValChecks O Re.program gt (encTy C.names (elemsAt C i)) v' →
      O.has_type Re.program (.Env [] []) v' (encTy C.names (elemsAt C i)) = true
  congr : ∀ t k, (t, k) ∈ C.fnKinds → CongrFwd O R0.program Re.program C.names (relAt O C R0 Re)
    (fun _ => veq O R0.program) (elemsAt C) (fun _ => False) (sigOf C) t k
  own : ∀ i ∈ C.own, OwnedC O Re.program C.names (relAt O C R0 Re) (elemsAt C) i
  /-- Where bodies may assume propositions, the extensional equalities of values that relate are
  determined alike in the input and in the encoded program. -/
  ext : C.sig.asms = true → ∀ {k : Kind}, CmpExt (sigOf C) k → ∀ {a a' b b' : Value},
    Encoded.Rel O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (fun _ => False) (sigOf C) k a a' →
    Encoded.Rel O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (fun _ => False) (sigOf C) k b b' →
      ∃ β, O.DetC QEquiv.SQ (.ext_equal R0.program a b) β ∧
        O.DetC QEquiv.SQ (.ext_equal Re.program a' b') β

/-- Each function of the input of the types that quantifiers range over has an encoding that type
checks, at `sigOf C`. -/
def FnsForward (O : Oracle) (C : Coverage) (R0 Re : InputRead) (L : List LambdaEntry) : Prop :=
  ∀ t k, (t, k) ∈ C.fnKinds → erase t = t → ∀ f, O.has_type R0.program (.Env [] []) f t = true →
    ∃ f', Encoded.Rel O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (fun _ => False) (sigOf C) k f f' ∧ admissible O Re.program L (encTy C.names t) f' = true

/-- A solution of the input with bags gives one of the encoded input for the oracle `fnOracle`, where the
checks hold. -/
theorem solution_fns (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hc : sigOfCheck C = true) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain : Ty → Prop}
    (he : FnsEncoded (fnOracle O C R0 Re Ls) C R0 Re plain)
    {vs : List Value} (hs : Solves O R0 vs) : ∃ vs', InputSolution (fnOracle O C R0 Re Ls) Re vs' := by
  have hO1 : (fnOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (fnOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (fnOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (fnOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (fnOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (fnOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  obtain ⟨hp, hbl, hfs, hfa, hTe, hki⟩ := sigOfCheck_sound hc
  obtain ⟨hF, -, -⟩ := coverCheck_base hO1 hT1 hok h
  have hB := coverCheck_base_sigOf hO1 hT1 hok h hp hbl hfs hfa
  have hu : C.sig.unint = [] := by
    have h0 := h
    simp only [coverCheck, programsCheck, funsCheck, Bool.and_eq_true, List.isEmpty_iff] at h0
    simpa [Coverage.plain, CSig.noPreds] using h0.1.1.1.1.1.1.1.1.1.1.2.2.1.2
  have hFn := funs_sigOf (O := fnOracle O C R0 Re Ls) (T0 := elemsAt C) hfs hfa hu
    (Coverage.funs hok hF).2.2.2
  refine solution_at hO1 hT1 hok h hc ?_ (hs.sameAt (encOracle_sameAt hO hTW hR hne))
  refine C.oneWay hok (sigOf_extends hfa) (fun L k t t' hm p hp => elemsAt_lt (hTe L k t t' hm p hp))
    hB hFn (Inox.Rules.fRespects_noGraph_answered hO1 hR1 hT1) ?_ he.keeps he.plain he.elems
    he.own (fun t k hm => ?_) he.ext
  · simp only [FnTyping.SameFns, InputRead.program, htot]
  · have := C.admits hok hO hTW hR hne hB.erased hf
      (fun i ⟨_, _, _, hm⟩ _ _ h => ⟨1, by
        simp only [stage]
        rw [κOf_lt (hki _ _ _ hm)]
        exact const_rel h⟩) (t := t) (k := k) hm
    exact ⟨he.congr t k hm.1, by rw [← hrel, ← hveq]; exact this⟩

end

end Inox.BagInput
