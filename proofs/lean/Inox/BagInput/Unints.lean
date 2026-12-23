/- Copyright 2009-2026 EPFL, Lausanne -/
-- SPDX-License-Identifier: Apache-2.0
import Inox.BagInput.SolutionAt
import Inox.EncodesCl
import Inox.TypedEncodes

/-!
# The uninterpreted functions of a coverage at `sigOf C`

An uninterpreted function of the input has an interpretation, a body of its parameters. The
encoded input interprets the function as what the encoder makes of that body (`encInterps`), and
`unints_sigOf` gives what `Funs` assumes of the uninterpreted functions at `sigOf C`: both programs
interpret them, and the encoded body encodes the body (`enc_encodes`, at `cl = true`, which gives the
encoding at the totality of the signature, `Encodes.mono_cl`; the functions aren't flat).

This covers the uninterpreted functions without type parameters (`unintsAtCheck`), and takes of the
interpretations of the input that they are pure and typed (`InterpsEncodable`, which the theorems
that use this assume and the checks don't establish).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The types of the parameters of a type of functions. -/
def paramTysOf : Ty → List Ty
  | .FunctionType Ts _ => Ts
  | .PiType ps _ => param_types ps
  | _ => []

/-- The type of the result of a type of functions. -/
def resTyOf : Ty → Ty
  | .FunctionType _ U => U
  | .PiType _ U => U
  | T => T

/-- The type of the uninterpreted function `f` of the input, where it has no type parameters. -/
def unintTyOf (R0 : InputRead) (f : Id) : Option Ty :=
  (R0.unintTys.find? fun u => u.1 == f && u.2.1.isEmpty).map (·.2.2)

/-- The context of the parameters `ps` of an interpretation of a function of type `T`. -/
def interpCtx (T : Ty) (ps : List Id) : List Param := zip_params ps (erase_all (paramTysOf T))

/-- The uninterpreted functions of the coverage have no type parameters, aren't flat, and have the
kinds of the types of their parameters and of their results in the input. -/
def unintsAtCheck (C : Coverage) (R0 : InputRead) : Bool :=
  C.sig.unint.all fun (f, is, ks, k) => is.isEmpty && !C.sig.flat.contains (f, is) &&
    match unintTyOf R0 f with
    | some T => match pkinds C [] (erase_all (paramTysOf T)), pkind C [] (erase (resTyOf T)) with
      | some ks', some k' => kindsEq ks ks' && kindEq k k'
      | _, _ => false
    | none => false

/-- **The interpretations of the uninterpreted functions of the coverage are pure and typed.** This is
an assumption on the interpretations of the input, which the checks don't establish: each
uninterpreted function of the coverage has an interpretation whose body is pure (`pure_expr`), type
checks without type bindings or instances at the type of the result of the function, in the context
of its parameters, and is one that the encoder covers (`gapFree`, `bagsOk`). -/
def InterpsEncodable (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ f is ks k, (f, is, ks, k) ∈ C.sig.unint → ∀ T, unintTyOf R0 f = some T →
    ∃ ps b, lookup_interpretation R0.interps f [] = .Ok (.Interpretation f [] ps b) ∧
      pure_expr b = true ∧
      type_of R0.program [] [] (interpCtx T ps) b = some (erase (resTyOf T)) ∧
      gapFree C.names (K_of C) b = true ∧
      bagsOk (K_of C) R0.program [] [] (interpCtx T ps) b = true

/-- The interpretation of the uninterpreted function `f` in the encoded input: what the encoder
makes of its interpretation in the input. -/
noncomputable def encInterp (C : Coverage) (R0 : InputRead) (f : Id) : Option Interpretation :=
  match lookup_interpretation R0.interps f [], unintTyOf R0 f with
  | .Ok (.Interpretation _ _ ps b), some T =>
    some (.Interpretation f [] ps (enc C.names (K_of C) R0.program [] [] (interpCtx T ps) b))
  | _, _ => none

/-- The interpretations of the uninterpreted functions of the coverage in the encoded input. -/
noncomputable def encInterps (C : Coverage) (R0 : InputRead) : List Interpretation :=
  C.sig.unint.filterMap fun u => encInterp C R0 u.1

theorem ctxKinds_zip (K : EncCfg) : ∀ (ps : List Id) (ts : List Ty) (x : Id),
    ctxKinds K (zip_params ps ts) x = (ps.zip (kindsOf K ts)).lookup x
  | [], _, x => by simp [ctxKinds, zip_params, ctx_type]
  | _ :: _, [], x => by simp [ctxKinds, zip_params, ctx_type, kindsOf]
  | p :: ps, t :: ts, x => by
    have ih := ctxKinds_zip K ps ts x
    simp only [ctxKinds] at ih ⊢
    simp only [zip_params, ctx_type, kindsOf, List.zip_cons_cons, List.lookup]
    by_cases hx : x = p
    · subst hx; simp
    · simp only [hx, ↓reduceDIte]
      have : (x == p) = false := by simpa using hx
      simp only [this]
      exact ih

section
variable {O : Oracle} {C : Coverage} {R0 : InputRead}

/-- **What `Funs` assumes of the uninterpreted functions at `sigOf C`**, where the checks hold, the
interpretations of the input are pure and typed (`InterpsEncodable`), and the encoded program `P`
interprets the functions as `encInterp`. -/
theorem unints_sigOf (hO : O.Sound) (hel : elemsOk C.plain = true) (hfit : fitCheck C R0 = true)
    (hgt : instances_ok R0.program [] [] = true) (hc : unintsAtCheck C R0 = true)
    (hE : InterpsEncodable C R0) {P : Program}
    (hP : ∀ f ps b', encInterp C R0 f = some (.Interpretation f [] ps b') → InterpIn f [] ps b' P) :
    ∀ f is ks k, (sigOf C).unint f is = some (ks, k) →
      ∃ Tu params body body', InterpIn f (is.map (elemsAt C)) params body R0.program ∧
        InterpIn f (is.map fun i => encTy C.names (elemsAt C i)) params body' P ∧
        Encodes C.names (sigOf C) Tu ((sigOf C).total f is) (fun x => (params.zip ks).lookup x)
          body body' k ((sigOf C).flat f is) ∧
        ∀ i T, Tu i T → O.resolve [] T = elemsAt C i := by
  intro f is ks k hu
  have hm : (f, is, ks, k) ∈ C.sig.unint := entryAt_mem hu
  have hck := List.all_eq_true.1 hc _ hm
  simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hck
  obtain ⟨⟨rfl, hfl⟩, hck⟩ := hck
  split at hck
  · next T hT =>
    split at hck
    · next ks' k' hks hk =>
      simp only [Bool.and_eq_true] at hck
      obtain ⟨hks', hk'⟩ := hck
      cases kindsEq_eq hks'
      cases kindEq_eq hk'
      obtain ⟨ps, b, hl, -, hty, hg, hbo⟩ := hE f [] ks k hm T hT
      have hF := fit_of C.names hel hfit hgt
      have he := enc_encodes_ctx hF hty hg hbo
      rw [pkind_kind C _ _ hk] at he
      have hΓ : ctxKinds (K_of C) (interpCtx T ps) = fun x => (ps.zip ks).lookup x := by
        funext x
        rw [interpCtx, ctxKinds_zip, pkinds_kind C _ _ hks]
      rw [hΓ] at he
      refine ⟨teOf C, ps, b, enc C.names (K_of C) R0.program [] [] (interpCtx T ps) b, hl,
        hP f ps _ (by simp only [encInterp, hl, hT]), ?_, fun i T' h => ?_⟩
      · have hfl' : (sigOf C).flat f [] = false := by
          simpa [sigOf, CSig.sig] using hfl
        rw [hfl']
        exact he.mono_cl fun _ => rfl
      · have := Inox.Bridge.resolve_empty hO T'
        rw [this]
        exact h.symm
    · cases hck
  · cases hck

/-- The functions of `sigOf C`, from the functions of the coverage (the first and last parts of
`Coverage.FunsIn`) and its uninterpreted functions at `sigOf C` (`unints_sigOf`), where it has no
functions at type arguments. -/
theorem funs_sigOf_unints (hok : C.Ok) (hfa : C.sig.funsAt = []) {Ps P : Program} {T0 : Nat → Ty}
    (hFs : C.FunsIn O Ps P T0)
    (hU : ∀ f is ks k, (sigOf C).unint f is = some (ks, k) →
      ∃ Tu params body body', InterpIn f (is.map T0) params body Ps ∧
        InterpIn f (is.map fun i => encTy C.names (T0 i)) params body' P ∧
        Encodes C.names (sigOf C) Tu ((sigOf C).total f is) (fun x => (params.zip ks).lookup x)
          body body' k ((sigOf C).flat f is) ∧
        ∀ i T, Tu i T → O.resolve [] T = T0 i) :
    Funs O Ps P C.names T0 (sigOf C) := by
  obtain ⟨h1, h3, h4⟩ := Coverage.funs_parts hok hFs.1 hFs.2.2
  have hX := sigOf_extends (C := C) hfa
  refine ⟨fun f is ks k h => ?_, hU, fun f tps ks k h => ?_, h4⟩
  · obtain ⟨Tf, tparams, params, body, body', i1, i2, he, hr⟩ := h1 f is ks k h
    exact ⟨Tf, tparams, params, body, body', i1, i2, he.move hX, hr⟩
  · simp [sigOf, CSig.sig, hfa, entryOf] at h

end

end Inox.BagInput
