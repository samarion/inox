/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.CheckInput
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
# The interpretations of the encoded input are of the types that it declares

The encoded input `withInterps C R0 Re` interprets its uninterpreted functions by the merges of maps
(`mergeInterps`), by the functions that drop the keys of multiplicity 0 (`dropInterpsOf`), and by the
encodings of the interpretations of the input (`guardedInterps`). `InterpsDeclared` asks of each that the
encoded input declares its function, at the types of the interpretation.

The encoded input doesn't declare the functions that drop keys (`dropUndeclared`), so `InterpsDeclared`
holds only where there are none. `encDeclCheck` checks this, and that the encoded input declares the
function of merges at the types of each of its interpretations, and each uninterpreted function of the
coverage at the encodings of the types of the input. It reads no interpretations.

* `interpsDeclared_withInterps_of`: `InterpsDeclared` of `withInterps C R0 Re`, where `encDeclCheck` holds
  and the input has no interpretations of functions with type parameters to encode (`genInterps`);
* `interpsDeclared_withInterps`: the same for the inputs of a certificate that `varsOf` accepts, whatever the
  interpretations of the input.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- Whether the input `R` declares the uninterpreted function `f` at the type arguments `tps`, with parameters of
the types `pts` and a result of the type `r`, up to refinements. -/
def declaresAt (R : InputRead) (f : Id) (tps pts : List Ty) (r : Ty) : Bool :=
  R.unintTys.any fun (g, tparams, T) => g == f && tparams.length == tps.length &&
    tysEq (erase_all pts) (erase_all (paramTysOf (tyAt (tparams.zip tps) T))) &&
    tyEq (erase r) (erase (resTyOf (tyAt (tparams.zip tps) T)))

theorem declaresAt_spec {R : InputRead} {f : Id} {tps pts : List Ty} {r : Ty} (h : declaresAt R f tps pts r = true) :
    ∃ tparams T, (f, tparams, T) ∈ R.unintTys ∧ tparams.length = tps.length ∧
      erase_all pts = erase_all (paramTysOf (tyAt (tparams.zip tps) T)) ∧
      erase r = erase (resTyOf (tyAt (tparams.zip tps) T)) := by
  obtain ⟨⟨g, tparams, T⟩, hm, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, hl⟩, e1⟩, e2⟩ := h
  exact ⟨tparams, T, hm, hl, tysEq_eq e1, tyEq_eq e2⟩

/-- Whether the input `R` declares the function of the interpretation at its types (`declaresAt`). -/
def interpDeclared (R : InputRead) : Interpretation → Bool
  | .Interpretation f tps _ pts r _ => declaresAt R f tps pts r

/-- Whether the interpretations of the encoded input `Re` that the checker makes are of the types that `Re`
declares: those of merges, at the types of each; none of the functions that drop keys, which `Re` doesn't declare;
and those of the uninterpreted functions of the coverage, at the encodings of their types in the input `R0`. -/
def encDeclCheck (C : Coverage) (R0 Re : InputRead) : Bool :=
  (mergeInterps C.plain.sig Re).all (interpDeclared Re) && (dropInterpsOf C.names C.plain.sig).isEmpty &&
    C.sig.unint.all fun u => match unintTyOf R0 u.1 with
      | some T => declaresAt Re u.1 [] (encTys C.names (erase_all (paramTysOf T))) (encTy C.names (erase (resTyOf T)))
      | none => true

/-- Interpretations whose functions the input declares at their types (`interpDeclared`) are of its declared types. -/
theorem interpsDeclared_of_all {R : InputRead} {is : List Interpretation} (h : is.all (interpDeclared R) = true) :
    InterpsDeclared { R with interps := is } := fun _ _ _ _ _ _ hm =>
  declaresAt_spec (List.all_eq_true.1 h _ hm)

/-- `encDeclCheck` doesn't read the interpretations of the input. -/
theorem encDeclCheck_interps (C : Coverage) (R0 Re : InputRead) (js : List Interpretation) :
    encDeclCheck C { R0 with interps := js } Re = encDeclCheck C R0 Re := rfl

/-- **The interpretations of the encoded input are of the types that it declares**, where `encDeclCheck` holds and
the input has no interpretations of uninterpreted functions with type parameters to encode. -/
theorem interpsDeclared_withInterps_of {C : Coverage} {R0 Re : InputRead} (hg : genInterps C R0 = [])
    (hD : encDeclCheck C R0 Re = true) : InterpsDeclared (withInterps C R0 Re) := by
  simp only [encDeclCheck, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hD
  obtain ⟨⟨hmg, hdr⟩, hu⟩ := hD
  intro f tps ps pts r b hm
  change _ ∈ allInterps C R0 Re at hm
  simp only [allInterps, addedInterps, guardedInterps, hg, hdr, List.append_nil, List.mem_append] at hm
  rcases hm with hm | hm
  · exact declaresAt_spec (hmg _ hm)
  · obtain ⟨u, hu0, he⟩ := List.mem_filterMap.1 hm
    obtain ⟨g, tps', ps', pts', r', b', hen, hei⟩ := guardedInterp_spec he
    simp only [Interpretation.Interpretation.injEq] at hei
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hei
    obtain ⟨rfl, rfl, T, -, -, -, -, -, hT, -, rfl, rfl, -⟩ := encInterp_spec hen
    have h := hu u hu0
    rw [hT] at h
    exact declaresAt_spec h

/-- **The interpretations of the encoded input of a certificate that `varsOf` accepts are of the types that it
declares**, whatever the interpretations of the input, where `encDeclCheck` holds. -/
theorem interpsDeclared_withInterps {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hD : encDeclCheck C R0 Re = true) (js : List Interpretation) :
    InterpsDeclared (withInterps C { R0 with interps := js } Re) := by
  obtain ⟨-, hv⟩ := varsOf_sound h
  have hud : unintDeclCheck C R0 = true := by
    simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hv
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hud, -⟩ := hv
    exact hud
  exact interpsDeclared_withInterps_of (genInterps_nil_of (R0 := { R0 with interps := js }) hud)
    ((encDeclCheck_interps C R0 Re js).trans hD)

end Inox.BagInput
