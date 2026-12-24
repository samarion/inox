/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.Unints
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
# The uninterpreted functions with type parameters of a coverage at `sigOf C`

`unints_sigOf_fit` covers the uninterpreted functions without type parameters. Those with type
parameters are in the signature of the coverage at elements `is` that stand for their type
parameters, and the input interprets them at the types of these elements. `unints_sigOf_poly` gives
`UnintsAt` for these: the encoded input interprets the function at the encodings of these types as
what the encoder makes of the interpretation of the input (`encInterpAt`), and the check
`unintsAtCheckP` asks that the kinds of the entry be those of the type of the function, with the
types of the elements for its type parameters.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The type parameters and the type of the uninterpreted function `f` of the input. -/
def unintTyAt (R0 : InputRead) (f : Id) : Option (List Id × Ty) :=
  (R0.unintTys.find? fun u => u.1 == f).map (·.2)

/-- The type of a function of the type parameters `xs` and the type `T`, at the types of the elements
`is` of the coverage. -/
noncomputable def tyAtElems (C : Coverage) (xs : List Id) (T : Ty) (is : List Nat) : Ty :=
  subst_type (zip_params xs (is.map (elemsAt C))) T

/-- The uninterpreted functions of the coverage, at the elements `is` for their type parameters, aren't
flat, and have the kinds of the types of their parameters and of their results in the input, with the
types of the elements `is` for their type parameters. -/
def unintsAtCheckP (C : Coverage) (R0 : InputRead) : Bool :=
  C.sig.unint.all fun (f, is, ks, k) => is.all (fun i => decide (i < top C)) && !C.sig.flat.contains (f, is) &&
    match unintTyAt R0 f with
    | some (xs, T) =>
      let T' := subst_type (zip_params xs (is.map (elemTy C.elems))) T
      match pkinds C [] (erase_all (paramTysOf T')), pkind C [] (erase (resTyOf T')) with
      | some ks', some k' => kindsEq ks ks' && kindEq k k'
      | _, _ => false
    | none => false

/-- **The interpretations of the uninterpreted functions of the coverage are pure and typed**, at the
types of the elements of their entries. -/
def InterpsEncodableP (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ f is ks k, (f, is, ks, k) ∈ C.sig.unint → ∀ xs T, unintTyAt R0 f = some (xs, T) →
    ∃ ps pts r b gt, lookup_interpretation R0.interps f (is.map (elemsAt C)) =
        .Ok (.Interpretation f (is.map (elemsAt C)) ps pts r b) ∧
      InterpEncodable C R0 (tyAtElems C xs T is) ps b gt

/-- The interpretation of the uninterpreted function `f` at the elements `is` in the encoded input:
at the encodings of the types of the elements, what the encoder makes of its interpretation in the
input. -/
noncomputable def encInterpAt (C : Coverage) (R0 : InputRead) (f : Id) (is : List Nat) : Option Interpretation :=
  match lookup_interpretation R0.interps f (is.map (elemsAt C)), unintTyAt R0 f with
  | .Ok (.Interpretation _ _ ps _ _ b), some (xs, T) =>
    some (.Interpretation f (is.map fun i => encTy C.names (elemsAt C i)) ps
      (encTys C.names (erase_all (paramTysOf (tyAtElems C xs T is))))
      (encTy C.names (erase (resTyOf (tyAtElems C xs T is))))
      (enc C.names (K_of C) R0.program (interpInsts C R0 (tyAtElems C xs T is) ps b) []
        (interpCtx (tyAtElems C xs T is) ps) b))
  | _, _ => none

/-- The interpretations of the uninterpreted functions of the coverage in the encoded input, at the
elements of their entries. -/
noncomputable def encInterpsAt (C : Coverage) (R0 : InputRead) : List Interpretation :=
  C.sig.unint.filterMap fun u => encInterpAt C R0 u.1 u.2.1

theorem map_elemsAt_lt {C : Coverage} : ∀ {is : List Nat}, (is.all fun i => decide (i < top C)) = true →
    is.map (elemsAt C) = is.map (elemTy C.elems)
  | [], _ => rfl
  | i :: is, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, elemsAt, h.1, ↓reduceIte, map_elemsAt_lt h.2]

section
variable {O : Oracle} {C : Coverage} {R0 : InputRead}

/-- **What `Funs` assumes of the uninterpreted functions at `sigOf C`, with type parameters**, where
the checks hold, the interpretations of the input at the types of the elements are pure and typed
(`InterpsEncodableP`), and the encoded program `P` interprets the functions as `encInterpAt`. -/
theorem unints_sigOf_poly (hFA : FitAll C R0) (hc : unintsAtCheckP C R0 = true)
    (hE : InterpsEncodableP C R0) {P : Program}
    (hP : ∀ f is ps pts r b', (∃ u ∈ C.sig.unint, u.1 = f ∧ u.2.1 = is) →
      encInterpAt C R0 f is = some (.Interpretation f (is.map fun i => encTy C.names (elemsAt C i)) ps pts r b') →
      InterpIn f (is.map fun i => encTy C.names (elemsAt C i)) ps b' P)
    (hnp : ∀ f, unintTParams C f = none) :
    UnintsAt C R0.program P (elemsAt C) := by
  intro f is ks k hu
  rw [sigOf_unint_plain (hnp f)] at hu
  have hm : (f, is, ks, k) ∈ C.sig.unint := entryAt_mem hu
  have hck := List.all_eq_true.1 hc _ hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hck
  obtain ⟨⟨his, hfl⟩, hck⟩ := hck
  split at hck
  · next xs T hT =>
    rw [← map_elemsAt_lt his] at hck
    split at hck
    · next ks' k' hks hk =>
      simp only [Bool.and_eq_true] at hck
      obtain ⟨hks', hk'⟩ := hck
      cases kindsEq_eq hks'
      cases kindEq_eq hk'
      obtain ⟨ps, pts, r, b, gt, hl, hE⟩ := hE f is ks k hm xs T hT
      obtain ⟨hgt, -, hty, hg, hbo⟩ := interpInsts_spec hE
      have hF := hFA _ hgt
      have he := enc_encodes_ctx hF hty hg hbo
      unfold tyAtElems at he
      rw [pkind_kind C _ _ hk] at he
      have hΓ : ctxKinds (K_of C) (interpCtx (tyAtElems C xs T is) ps) = fun x => (ps.zip ks).lookup x := by
        funext x
        rw [interpCtx, ctxKinds_zip, tyAtElems, pkinds_kind C _ _ hks]
      unfold tyAtElems at hΓ
      rw [hΓ] at he
      refine .inl ⟨teOf C, ps, b,
        enc C.names (K_of C) R0.program (interpInsts C R0 (tyAtElems C xs T is) ps b) []
          (interpCtx (tyAtElems C xs T is) ps) b, ⟨_, _, hl⟩,
        hP f is ps (encTys C.names (erase_all (paramTysOf (tyAtElems C xs T is))))
          (encTy C.names (erase (resTyOf (tyAtElems C xs T is)))) _ ⟨_, hm, rfl, rfl⟩ (by simp only [encInterpAt, hl, hT]), ?_, ?_⟩
      · have hfl' : (sigOf C).flat f is = false := by
          simpa [sigOf, CSig.sig] using hfl
        rw [hfl']
        exact he.mono_cl fun _ => rfl
      · intro O hO i T' h
        have := Inox.Bridge.resolve_empty hO T'
        rw [this]
        exact h.symm
    · cases hck
  · cases hck

end

end Inox.BagInput
