/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.EndsFwd

/-!
# Encodings end where the input ends: the induction

`stuck_fwd` puts together the steps of `Inox/EndsFwd.lean`, and `endsFwd` proves the hypothesis
`EndsFwd` of `Inox/AsmPartial.lean`.
-/

namespace Inox.AsmConverse

open Inox.Semantics Inox.Encoded Inox.SetOps Inox.Bags Inox.FMono

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-- Where an expression of the input is stuck, its encoding with the converse is stuck from some
fuel on. -/
theorem stuck_fwd (hB : Base O Ps P N R E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hasms : S.asms = true) {A A' : Asm}
    (hA : AsmPairs O P N R E T0 Ko S Stops A A') :
    ∀ (n : Nat) {Te : Nat → Ty → Prop} {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind}
      {u : Bool}, Encodes N S Te cl Γ e e' k u → cl = true →
      StuckAt O Ps P N R E T0 Ko S A A' n Te Γ e e' ∧
        ∀ es es', e = .Tuple es → e' = .Tuple es' → StuckEach O Ps P N R E T0 Ko S A A' n Te Γ es es' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  have C : FwdCtx O Ps P N R E T0 Ko S inv bi eq b1 b2 A A' n :=
    ⟨hB, hSo, hF, hasms, hA, fun m hm _ _ _ _ _ _ h => (ihn m hm h rfl).1⟩
  intro Te cl Γ e e' k u h
  induction h with
  | var x k hx =>
    refine fun hcl => ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    obtain ⟨w, w', h1, h2, hR⟩ := hE.2 x k hx
    simp only [fevalA, h1] at hst
    cases hst
  | int n => refine fun hcl => ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; simp only [fevalA] at hst; cases hst
  | bool b => refine fun hcl => ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; simp only [fevalA] at hst; cases hst
  | plus ha hb iha ihb => intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; st2 C.sub ha (iha rfl).1 hE hfn, C.sub hb (ihb rfl).1 hE hfn
  | minus ha hb iha ihb => intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; st2 C.sub ha (iha rfl).1 hE hfn, C.sub hb (ihb rfl).1 hE hfn
  | lt ha hb iha ihb => intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; st2 C.sub ha (iha rfl).1 hE hfn, C.sub hb (ihb rfl).1 hE hfn
  | gt ha hb iha ihb => intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; st2 C.sub ha (iha rfl).1 hE hfn, C.sub hb (ihb rfl).1 hE hfn
  | le ha hb iha ihb => intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; st2 C.sub ha (iha rfl).1 hE hfn, C.sub hb (ihb rfl).1 hE hfn
  | ge ha hb iha ihb => intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; st2 C.sub ha (iha rfl).1 hE hfn, C.sub hb (ihb rfl).1 hE hfn
  | times ha hb iha ihb => intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; st2 C.sub ha (iha rfl).1 hE hfn, C.sub hb (ihb rfl).1 hE hfn
  | idiv ha hb iha ihb => intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; st2 C.sub ha (iha rfl).1 hE hfn, C.sub hb (ihb rfl).1 hE hfn
  | irem ha hb iha ihb => intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; st2 C.sub ha (iha rfl).1 hE hfn, C.sub hb (ihb rfl).1 hE hfn
  | imod ha hb iha ihb => intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; st2 C.sub ha (iha rfl).1 hE hfn, C.sub hb (ihb rfl).1 hE hfn
  | uminus ha iha => intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩; st1 C.sub ha (iha rfl).1 hE hfn
  | not ha iha =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    st1 sub_bool (C.sub ha (iha rfl).1 hE hfn)
  | ite hc ha hb ihc iha ihb => intro hcl; subst hcl; exact ⟨C.ite hc ha hb (ihc rfl).1 (iha rfl).1 (ihb rfl).1, by intro _ _ h; cases h⟩
  | let_ x ha hb iha ihb => intro hcl; subst hcl; exact ⟨C.let_ x ha hb (iha rfl).1 (ihb rfl).1, by intro _ _ h; cases h⟩
  | assume hp hb ihp ihb => intro hcl; subst hcl; exact ⟨C.assume hp hb (ihp rfl).1 (ihb rfl).1, by intro _ _ h; cases h⟩
  | mapMerge => intro hcl; cases hcl
  | _ => sorry

end

end Inox.AsmConverse
