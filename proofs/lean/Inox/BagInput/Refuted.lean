/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Assembled
import Inox.BagInput.MergeTyped

/-!
# An input with bags has no solution where its encoding has none

`no_solution_fns`: where the checks of the coverage hold, the input `R0`, whose quantifiers may range
over functions next to bags, has no solution, if the encoded input `Re` has none under any oracle that
answers as determined and admits the lambdas `es` of `Re`. This is what `linkedWhy_sound` shows of `Re`,
with `es` those of `InputRead.lams`. The interpretations of the uninterpreted functions of `Re` that are
merges of maps are typed under the oracle of the encoded input, which admits all closures at their type
where no type of functions of the coverage is one of merges (`noMergeFns`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

/-- Whether the type is of the shape of `mergeFnTy`. -/
def isMergeFnTy : Ty → Bool
  | .FunctionType [.SetType _, .MapType _ _, .MapType _ _] (.MapType _ _) => true
  | _ => false

/-- The encodings of the types of functions of the coverage aren't those of merges of maps. -/
def noMergeFns (C : Coverage) : Bool := C.fnKinds.all fun p => !isMergeFnTy (encTy C.names p.1)

theorem noMergeFns_sound {C : Coverage} (h : noMergeFns C = true) (K V : Ty) :
    ∀ T k, (T, k) ∈ C.fnKinds → mergeFnTy K V ≠ encTy C.names T := fun T k hm e => by
  have := List.all_eq_true.1 h _ hm
  simp only [← e, mergeFnTy, isMergeFnTy, Bool.not_true, Bool.false_eq_true] at this

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- **The input has no solution where the encoded input has none** under the oracles that answer as
determined and admit its lambdas. -/
theorem no_solution_fns (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hE : O.ExtCoherent) (hTWF : O.TypingWF Re.program) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Re.interps = mergeInterps C.plain.sig Re)
    (hit : interpsTypedCheck Re Re.interps = true) (hnm : noMergeFns C = true)
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain : Ty → Prop}
    (he : FnsEncoded (fnOracle O C R0 Re Ls) C R0 Re plain)
    {S : CSig} (hS : S.sig = sigOf C) {g : List (Id × Kind) → Expr → Kind}
    {lams : List (List Param × Expr)} {es : List LamEntry}
    (hfc : fnsCheck R0.program C S g lams es = true)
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
  intro vs hs
  have hs' : Solves O R0 vs := by
    simp only [coverCheck, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨hty, _, hq⟩ := hs
    have e : R0.vars.map (fun p => R0.tyOf p.1 p.2) = R0.vars.map Prod.snd := by
      simp [InputRead.tyOf, h.1.1.1.1.2]
    rw [e] at hty
    exact ⟨hty.imp fun _ _ h => h.elim (·.2.1) (·.1), hq⟩
  obtain ⟨O1, h1, h2, h3, h4, h5, ha, vs', hs1⟩ :=
    solution_admitsLams hO hTW hR hE hTWF hok h hi hc hU hne htot hf he hS hfc hin hs'
  exact hno O1 h1 h2 h3 h4 h5
    (interpsTyped_of_check (R := Re) (is := Re.interps) h1
      (fun K V v => ha _ v (noMergeFns_sound hnm K V)) hit) vs' hs1

end

end Inox.BagInput
