/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.SolutionAt
public import Inox.BagInput.FitPoly
public import Inox.EncodesCl
public import Inox.TypedEncodes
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
# The uninterpreted functions of a coverage at `sigOf C`

An uninterpreted function of the input has an interpretation, a body of its parameters. The
encoded input interprets the function as what the encoder makes of that body (`encInterps`), and
`unints_sigOf_fit` gives what `Funs` assumes of the uninterpreted functions at `sigOf C`: both programs
interpret them, and the encoded body encodes the body (`enc_encodes`, at `cl = true`, which gives the
encoding at the totality of the signature, `Encodes.mono_cl`; the functions aren't flat).

This covers the uninterpreted functions without type parameters (`unintsAtCheck`), and takes of the
interpretations of the input that they are pure and typed (`InterpsEncodable`).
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

/-- A type of functions, dependent or not, without the refinements of its parameters and of its result. -/
theorem erase_arrow {T : Ty} {ts : List Ty} {u : Ty} (h : erase T = .FunctionType ts u) (hT : isArrow T = true) :
    erase_all (paramTysOf T) = ts ∧ erase (resTyOf T) = u := by
  cases T <;> simp only [isArrow, Bool.false_eq_true] at hT <;> simp only [erase, Ty.FunctionType.injEq] at h
  · exact h
  · exact ⟨by rw [paramTysOf, ← erase_params_types]; exact h.1, h.2⟩

theorem arrow_erase {T : Ty} (hT : isArrow T = true) :
    erase T = .FunctionType (erase_all (paramTysOf T)) (erase (resTyOf T)) := by
  cases T <;> simp only [isArrow, Bool.false_eq_true] at hT <;> simp only [erase, paramTysOf, resTyOf]
  rw [← erase_params_types]

/-- The types of the uninterpreted functions of the coverage, in the input, without refinements. -/
def inSigs (C : Coverage) (R0 : InputRead) : InterpSigs :=
  C.sig.unint.filterMap fun u => match unintTyOf R0 u.1 with
    | some T => if isArrow T then some (u.1, [], erase_all (paramTysOf T), erase (resTyOf T)) else none
    | none => none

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

/-- The interpretation of an uninterpreted function of the type `T`, of the parameters `ps` and the
body `b`, is one that the encoder covers with the instances `gt`: the body is pure (`pure_expr`), type
checks without type bindings at the type of the result of the function, in the context of its
parameters, and is one that the encoder covers (`gapFree`, `bagsOk`). -/
def InterpEncodable (C : Coverage) (R0 : InputRead) (T : Ty) (ps : List Id) (b : Expr)
    (gt : List Inst) : Prop :=
  instances_ok R0.program gt gt = true ∧ pure_expr R0.sorts b = true ∧
    type_of R0.program gt [] (interpCtx T ps) b = some (erase (resTyOf T)) ∧
    gapFree C.names (K_of C) b = true ∧ bagsOk (K_of C) R0.program gt [] (interpCtx T ps) b = true

/-- **The interpretations of the uninterpreted functions of the coverage are pure and typed**: each
uninterpreted function of the coverage has an interpretation that the encoder covers, with some
instances (`InterpEncodable`). -/
def InterpsEncodable (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ f is ks k, (f, is, ks, k) ∈ C.sig.unint → ∀ T, unintTyOf R0 f = some T →
    ∃ ps pts r b gt, lookup_interpretation R0.interps f [] = .Ok (.Interpretation f [] ps pts r b) ∧
      ids_fit_exactly ps (paramTysOf T) = true ∧ InterpEncodable C R0 T ps b gt

open Classical in
/-- Instances with which the encoder covers an interpretation, where there are some. -/
noncomputable def interpInsts (C : Coverage) (R0 : InputRead) (T : Ty) (ps : List Id) (b : Expr) :
    List Inst :=
  if h : ∃ gt, InterpEncodable C R0 T ps b gt then h.choose else []

theorem interpInsts_spec {C : Coverage} {R0 : InputRead} {T : Ty} {ps : List Id} {b : Expr}
    {gt : List Inst} (h : InterpEncodable C R0 T ps b gt) :
    InterpEncodable C R0 T ps b (interpInsts C R0 T ps b) := by
  have h' : ∃ gt, InterpEncodable C R0 T ps b gt := ⟨gt, h⟩
  rw [interpInsts, dite_eq_left h']; exact h'.choose_spec

/-- The body of the interpretation of the uninterpreted function `f` in the input. -/
noncomputable def inBody (R0 : InputRead) (f : Id) : Expr :=
  match lookup_interpretation R0.interps f [] with
  | .Ok (.Interpretation _ _ _ _ _ c) => c
  | _ => .Error

/-- The interpretation of the uninterpreted function `f` in the encoded input: what the encoder
makes of its interpretation in the input. -/
noncomputable def encInterp (C : Coverage) (R0 : InputRead) (f : Id) : Option Interpretation :=
  match lookup_interpretation R0.interps f [], unintTyOf R0 f with
  | .Ok (.Interpretation _ _ ps _ _ b), some T =>
    some (.Interpretation f [] ps (encTys C.names (erase_all (paramTysOf T))) (encTy C.names (erase (resTyOf T)))
      (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T ps b) [] (interpCtx T ps) b))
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
interprets the functions as bodies that the encoding `encInterp` of the body of the input encodes as. -/
theorem unints_sigOf_fit' (hFA : FitAll C R0)
    (hc : unintsAtCheck C R0 = true)
    (hE : InterpsEncodable C R0) {P : Program}
    (hP : ∀ f ps pts r b', (∃ u ∈ C.sig.unint, u.1 = f) →
      encInterp C R0 f = some (.Interpretation f [] ps pts r b') → ∃ b'', InterpIn f [] ps b'' P ∧
        ∀ b ks k, inBody R0 f = b → (∀ T, unintTyOf R0 f = some T →
            pkinds C [] (erase_all (paramTysOf T)) = some ks ∧ pkind C [] (erase (resTyOf T)) = some k) →
          Encodes C.names (sigOf C) (teOf C) true (fun x => (ps.zip ks).lookup x) b b' k false →
          Encodes C.names (sigOf C) (teOf C) true (fun x => (ps.zip ks).lookup x) b b'' k false) :
    UnintsAt C R0.program P (elemsAt C) := by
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
      obtain ⟨ps, pts, r, b, gt, hl, -, hE⟩ := hE f [] ks k hm T hT
      obtain ⟨hgt, -, hty, hg, hbo⟩ := interpInsts_spec hE
      have hF := hFA _ hgt
      have he := enc_encodes_ctx hF hty hg hbo
      replace he := encLamBody_encodes hF hty hg he
      rw [pkind_kind C _ _ hk] at he
      have hΓ : ctxKinds (K_of C) (interpCtx T ps) = fun x => (ps.zip ks).lookup x := by
        funext x
        rw [interpCtx, ctxKinds_zip, pkinds_kind C _ _ hks]
      rw [hΓ] at he
      obtain ⟨b'', hin, htr⟩ := hP f ps (encTys C.names (erase_all (paramTysOf T))) (encTy C.names (erase (resTyOf T)))
        (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T ps b) [] (interpCtx T ps) b) ⟨_, hm, rfl⟩
        (by simp only [encInterp, hl, hT])
      refine ⟨teOf C, ps, b, b'', ⟨_, _, hl⟩, hin, ?_, ?_⟩
      · have hfl' : (sigOf C).flat f [] = false := by
          simpa [sigOf, CSig.sig] using hfl
        rw [hfl']
        exact (htr b ks k (by simp only [inBody, hl]) (fun T' hT' => by
          rw [hT] at hT'; cases hT'; exact ⟨hks, hk⟩) he).mono_cl fun _ => rfl
      · intro O hO
        exact ⟨fun i T' h => by rw [Inox.Bridge.resolve_empty hO T']; exact h.1,
          fun i T' h hq => by rw [Inox.Bridge.resolve_empty hO T']; exact h.2 hq⟩
    · cases hck
  · cases hck


/-- **What `Funs` assumes of the uninterpreted functions at `sigOf C`**, where the checks hold, the
interpretations of the input are pure and typed (`InterpsEncodable`), and the encoded program `P`
interprets the functions as `encInterp`. -/
theorem unints_sigOf_fit (hFA : FitAll C R0)
    (hc : unintsAtCheck C R0 = true)
    (hE : InterpsEncodable C R0) {P : Program}
    (hP : ∀ f ps pts r b', (∃ u ∈ C.sig.unint, u.1 = f) →
      encInterp C R0 f = some (.Interpretation f [] ps pts r b') → InterpIn f [] ps b' P) :
    UnintsAt C R0.program P (elemsAt C) :=
  unints_sigOf_fit' hFA hc hE fun f ps pts r b' hu he => ⟨b', hP f ps pts r b' hu he, fun _ _ _ _ _ h => h⟩

end

end Inox.BagInput
