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

theorem relEq_prim {c : Inox.Prim.PrimC} {v v' : Value}
    (h : Rel O P N R E T0 Ko S (.prim c) v v') : v = v' := by cases h; rfl

theorem relEq_pk {k : Inox.Prim.PrimK} {v v' : Value}
    (h : Rel O P N R E T0 Ko S (primKind k) v v') : v = v' := (rel_primKind h).1.symm

theorem relEq_bool {v v' : Value} (h : Rel O P N R E T0 Ko S .bool v v') : v = v' := by
  cases h; rfl

theorem relEq_int {v v' : Value} (h : Rel O P N R E T0 Ko S .int v v') : v = v' := by
  cases h; rfl

/-- The components of the encoding of a tuple. -/
theorem tuple_inv {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {u : Bool} {e e' : Expr}
    {es es' : List Expr} {k : Kind} {ks : List Kind}
    (h : Encodes N S Te true Γ (.Tuple (e :: es)) (.Tuple (e' :: es')) (.tuple (k :: ks)) u) :
    Encodes N S Te true Γ e e' k u ∧ Encodes N S Te true Γ (.Tuple es) (.Tuple es') (.tuple ks) u := by
  cases h with
  | tupleCons he hr => exact ⟨he, hr⟩
  | primOp hp => cases hp

set_option hygiene false in
/-- The operators on primitive values, of one to four operands, whose facts it takes from the
components `he` of the tuple `ha` of their operands. -/
macro "prim_go" : tactic => `(tactic| first
  | (simp only [fevalA] at hst; cases hst)
  | (obtain ⟨i1, i2, i3, i4, -⟩ := he
     obtain ⟨h1, hr⟩ := tuple_inv ha
     obtain ⟨h2, hr⟩ := tuple_inv hr
     obtain ⟨h3, hr⟩ := tuple_inv hr
     obtain ⟨h4, hr⟩ := tuple_inv hr
     clear hr
     have s1 := (C.sub h1 i1 hE hfn).weq fun _ _ => relEq_pk
     have s2 := (C.sub h2 i2 hE hfn).weq fun _ _ => relEq_pk
     have s3 := (C.sub h3 i3 hE hfn).weq fun _ _ => relEq_pk
     have s4 := (C.sub h4 i4 hE hfn).weq fun _ _ => relEq_pk
     simp only [fevalA] at hst; stc [s1, s1.rmE, s1.intE, s2, s3, s4])
  | (obtain ⟨i1, i2, i3, -⟩ := he
     obtain ⟨h1, hr⟩ := tuple_inv ha
     obtain ⟨h2, hr⟩ := tuple_inv hr
     obtain ⟨h3, hr⟩ := tuple_inv hr
     clear hr
     have s1 := (C.sub h1 i1 hE hfn).weq fun _ _ => relEq_pk
     have s2 := (C.sub h2 i2 hE hfn).weq fun _ _ => relEq_pk
     have s3 := (C.sub h3 i3 hE hfn).weq fun _ _ => relEq_pk
     simp only [fevalA] at hst; stc [s1, s1.rmE, s1.intE, s2, s3])
  | (obtain ⟨i1, i2, -⟩ := he
     obtain ⟨h1, hr⟩ := tuple_inv ha
     obtain ⟨h2, hr⟩ := tuple_inv hr
     clear hr
     have s1 := (C.sub h1 i1 hE hfn).weq fun _ _ => relEq_pk
     have s2 := (C.sub h2 i2 hE hfn).weq fun _ _ => relEq_pk
     simp only [fevalA] at hst; stc [s1, s1.rmE, s1.intE, s2])
  | (obtain ⟨i1, -⟩ := he
     obtain ⟨h1, hr⟩ := tuple_inv ha
     clear hr
     have s1 := (C.sub h1 i1 hE hfn).weq fun _ _ => relEq_pk
     simp only [fevalA] at hst; stc [s1, s1.rmE, s1.intE]))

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
  | andNil =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA, feval_andA, feval_orA] at hst; cases hst
  | orNil =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA, feval_andA, feval_orA] at hst; cases hst
  | forall_ =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | forallUnused =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | propNot =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | propImplies =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | propEquals =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | propIf =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | propAndNil =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | propAndCons =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | propOrNil =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | propOrCons =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | extEquals =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | extMember =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | extSubset =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | bvLit =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | strLit =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; cases hst
  | error k =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    exact Ev.of 0 fun f _ => by simp only [fevalA]
  | frac n d =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    exact Ev.of 0 fun f _ => by simp only [fevalA] at hst ⊢; exact hst
  | div ha hb iha ihb =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; stc [((C.sub ha (iha rfl).1 hE hfn).weq fun _ _ => relEq_prim), ((C.sub hb (ihb rfl).1 hE hfn).weq fun _ _ => relEq_prim)]
  | toSigned ha iha =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; stc [((C.sub ha (iha rfl).1 hE hfn).weq fun _ _ => relEq_prim)]
  | toUnsigned ha iha =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; stc [((C.sub ha (iha rfl).1 hE hfn).weq fun _ _ => relEq_prim)]
  | strLen ha iha =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; stc [((C.sub ha (iha rfl).1 hE hfn).weq fun _ _ => relEq_prim).stringE]
  | strConcat ha hb iha ihb =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; stc [((C.sub ha (iha rfl).1 hE hfn).weq fun _ _ => relEq_prim).stringE, ((C.sub hb (ihb rfl).1 hE hfn).weq fun _ _ => relEq_prim).stringE]
  | substr ha hb hc iha ihb ihc =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    simp only [fevalA] at hst; stc [((C.sub ha (iha rfl).1 hE hfn).weq fun _ _ => relEq_prim).stringE, ((C.sub hb (ihb rfl).1 hE hfn).weq fun _ _ => relEq_int).intE, ((C.sub hc (ihc rfl).1 hE hfn).weq fun _ _ => relEq_int).intE]
  | implies ha hb iha ihb =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    have sa := sub_bool (C.sub ha (iha rfl).1 hE hfn)
    have sb := sub_bool (C.sub hb (ihb rfl).1 hE hfn)
    simp only [fevalA] at hst
    split at hst
    · rename_i va hva
      rcases sa.2 va hva with ⟨_, rfl, ea⟩ | sa'
      · cases va with
        | true =>
          simp only [dite_true] at hst
          split at hst
          · cases hst
          · rename_i hvb
            exact (ea.and (sb.1 hvb)).mono fun f e => by simp only [fevalA, e.1, e.2, dite_true]
          · cases hst
        | false => simp at hst
      · exact sa'.mono fun f e => by simp only [fevalA, e]
    · rename_i hva
      exact (sa.1 hva).mono fun f e => by simp only [fevalA, e]
    · cases hst
  | andCons ha hr iha ihr =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    have sa := sub_bool (C.sub ha (iha rfl).1 hE hfn)
    have ir := (ihr rfl).1 env env' hE fuel hfn
    simp only [fevalA] at ir
    simp only [fevalA, feval_andA] at hst
    split at hst
    · rename_i va hva
      rcases sa.2 va hva with ⟨_, rfl, ea⟩ | sa'
      · cases va with
        | true =>
          simp only [dite_true] at hst
          exact (ea.and (ir hst)).mono fun f e => by
            simp only [fevalA, feval_andA, e.1, e.2, dite_true]
        | false => simp at hst
      · exact sa'.mono fun f e => by simp only [fevalA, feval_andA, e]
    · rename_i hva
      exact (sa.1 hva).mono fun f e => by simp only [fevalA, feval_andA, e]
    · cases hst
  | orCons ha hr iha ihr =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    have sa := sub_bool (C.sub ha (iha rfl).1 hE hfn)
    have ir := (ihr rfl).1 env env' hE fuel hfn
    simp only [fevalA] at ir
    simp only [fevalA, feval_orA] at hst
    split at hst
    · rename_i va hva
      rcases sa.2 va hva with ⟨_, rfl, ea⟩ | sa'
      · cases va with
        | false =>
          simp only [Bool.false_eq_true, dite_false] at hst
          exact (ea.and (ir hst)).mono fun f e => by
            simp only [fevalA, feval_orA, e.1, e.2, Bool.false_eq_true, dite_false]
        | true => simp at hst
      · exact sa'.mono fun f e => by simp only [fevalA, feval_orA, e]
    · rename_i hva
      exact (sa.1 hva).mono fun f e => by simp only [fevalA, feval_orA, e]
    · cases hst
  | eq hu ha hb iha ihb =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    have sa := C.sub ha (iha rfl).1 hE hfn
    have sb := C.sub hb (ihb rfl).1 hE hfn
    simp only [fevalA] at hst
    split at hst
    · rename_i va hva
      rcases sa.2 va hva with ⟨va', hRa, ea⟩ | sa'
      · split at hst
        · rename_i vb hvb
          rcases sb.2 vb hvb with ⟨vb', hRb, eb⟩ | sb'
          · split at hst
            · cases hst
            · rename_i hq
              obtain ⟨m, -, hm⟩ := rel_value_eq_stuck (fuel := fuel) C.base.toBaseCore.eqs _ _ _ _ hRa hRb hq
              exact (ea.and (eb.and (Ev.of m hm))).mono fun f e => by
                simp only [fevalA, e.1, e.2.1, e.2.2]
            · cases hst
          · exact (ea.and sb').mono fun f e => by simp only [fevalA, e.1, e.2]
        · rename_i hvb
          exact (ea.and (sb.1 hvb)).mono fun f e => by simp only [fevalA, e.1, e.2]
        · cases hst
      · exact sa'.mono fun f e => by simp only [fevalA, e]
    · rename_i hva
      exact (sa.1 hva).mono fun f e => by simp only [fevalA, e]
    · cases hst
  | propAssume hc hkp hp hb ihp ihb =>
    intro hcl; subst hcl; refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases h⟩
    have hs := C.pairs.2.2 hp hkp env env' hE
    simp only [fevalA] at hst
    split at hst
    · rename_i h1
      rcases hs.1 h1 with hs'
      cases h2 : A'.as env' _ with
      | none => exact absurd h2 hs'
      | some b =>
        cases b with
        | true => exact ((ihb rfl).1 env env' hE fuel hfn hst).mono fun f e => by simp only [fevalA, h2, e]
        | false => exact Ev.of 0 fun f _ => by simp only [fevalA, h2]
    · rename_i h1
      exact Ev.of 0 fun f _ => by simp only [fevalA, hs.2 h1]
    · cases hst
  | primOp hp ha hk iha =>
    intro hcl; subst hcl hk
    refine ⟨fun env env' hE fuel hfn hst => ?_, by intro _ _ h; cases hp <;> cases h⟩
    have he := (iha rfl).2 _ _ rfl rfl
    clear ihn iha
    cases hp <;> prim_go
  | _ => sorry

end

end Inox.AsmConverse
