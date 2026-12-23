/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Encoded

/-!
# Encodings where values may be missing

`Encodes` with `cl = true` says that the encoding has a value in the input where it has one in the
encoded program; with `cl = false` it doesn't. An encoding of the first kind is one of the second
(`Encodes.mono_cl`): each rule asks less where `cl` is false.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

variable {N : Names} {S : Sig} {Te : Nat → Ty → Prop}

theorem truthKind_mono {ka : Kind} {a : Expr} {u cl cl' : Bool} (h : TruthKind ka a u cl)
    (hc : cl' = true → cl = true) : TruthKind ka a u cl' := by
  rcases h with h | h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨h1, h2, ?_⟩)
    cases cl' with
    | false => rfl
    | true => simp [hc rfl] at h3

theorem invCall_mono {cl cl' u : Bool} {g : Id} {tps : List Ty} {k : Kind}
    (h : InvCall S Te cl u g tps k) (hc : cl' = true → cl = true) : InvCall S Te cl' u g tps k := by
  obtain ⟨kb, hkb, h | ⟨h1, h2, h3⟩⟩ := h
  · obtain ⟨is, h1, h2, h3, h4⟩ := h
    exact ⟨kb, hkb, .inl ⟨is, h1, h2, h3, fun h => h4 (hc h)⟩⟩
  · exact ⟨kb, hkb, .inr ⟨h1, h2, fun h => h3 (hc h)⟩⟩

/-- The steps that close the hypotheses of a rule of `Encodes` at `cl = false`, from those at `cl`. -/
local macro "cl_close" : tactic => `(tactic| first
  | assumption
  | contradiction
  | (intro h0; cases h0; done)
  | (exact truthKind_mono ‹_› (fun h => by cases h))
  | (intro g hg; exact invCall_mono (‹∀ g0, S.invs _ = some g0 → InvCall _ _ _ _ g0 _ _› g hg) (fun h => by cases h))
  | (intro h0; apply_assumption; exact h0.imp id (fun h => by cases h))
  | (intro h0; apply_assumption; exact h0.imp id (fun h => by cases h)))

set_option linter.unusedTactic false in
set_option maxHeartbeats 4000000 in
/-- An encoding at `cl` is one at `cl = false`. -/
theorem Encodes.to_false {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (h : Encodes N S Te cl Γ e e' k u) : Encodes N S Te false Γ e e' k u := by
  induction h
  case adt =>
    exact Encodes.adt _ _ ‹_› ‹_› ‹_›
      (fun g hg => invCall_mono (‹∀ g0, S.invs _ = some g0 → InvCall _ _ _ _ g0 _ _› g hg) (fun h => by cases h)) ‹_›
  case adtApp =>
    exact Encodes.adtApp _ _ ‹_› ‹_› ‹_› ‹_›
      (fun g hg => invCall_mono (‹∀ g0, S.invs _ = some g0 → InvCall _ _ _ _ g0 _ _› g hg) (fun h => by cases h))
  case lambda =>
    exact Encodes.lambda ‹_› (fun h => ‹_ ∨ _ → _› (h.imp id (fun h => by cases h))) _ ‹_› ‹_› ‹_›
      ‹_› ‹_› ‹_› ‹_› ‹_›
  case forall_ =>
    exact Encodes.forall_ ‹_› (fun h => ‹_ ∨ S.skips = true → _› (h.imp (fun h => by cases h) id))
      (fun h => ‹_ ∨ _ → _› (h.imp id (fun h => by cases h))) ‹_› ‹_› ‹_›
  all_goals first
    | (apply Encodes.var <;> cl_close)
    | (apply Encodes.int <;> cl_close)
    | (apply Encodes.bool <;> cl_close)
    | (apply Encodes.plus <;> cl_close)
    | (apply Encodes.minus <;> cl_close)
    | (apply Encodes.lt <;> cl_close)
    | (apply Encodes.gt <;> cl_close)
    | (apply Encodes.le <;> cl_close)
    | (apply Encodes.ge <;> cl_close)
    | (apply Encodes.times <;> cl_close)
    | (apply Encodes.idiv <;> cl_close)
    | (apply Encodes.irem <;> cl_close)
    | (apply Encodes.imod <;> cl_close)
    | (apply Encodes.uminus <;> cl_close)
    | (apply Encodes.eq <;> cl_close)
    | (apply Encodes.not <;> cl_close)
    | (apply Encodes.andNil <;> cl_close)
    | (apply Encodes.andCons <;> cl_close)
    | (apply Encodes.orNil <;> cl_close)
    | (apply Encodes.orCons <;> cl_close)
    | (apply Encodes.implies <;> cl_close)
    | (apply Encodes.ite <;> cl_close)
    | (apply Encodes.let_ <;> cl_close)
    | (apply Encodes.assume <;> cl_close)
    | (apply Encodes.empty <;> cl_close)
    | (apply Encodes.single <;> cl_close)
    | (apply Encodes.singleZero <;> cl_close)
    | (apply Encodes.singleIf <;> cl_close)
    | (apply Encodes.singleLet <;> cl_close)
    | (apply Encodes.snoc <;> cl_close)
    | (apply Encodes.add <;> cl_close)
    | (apply Encodes.union <;> cl_close)
    | (apply Encodes.difference <;> cl_close)
    | (apply Encodes.intersection <;> cl_close)
    | (apply Encodes.mult <;> cl_close)
    | (apply Encodes.tupleNil <;> cl_close)
    | (apply Encodes.tupleCons <;> cl_close)
    | (apply Encodes.tupleSelect <;> cl_close)
    | (apply Encodes.sel <;> cl_close)
    | (apply Encodes.isCtor <;> cl_close)
    | (apply Encodes.selApp <;> cl_close)
    | (apply Encodes.isCtorApp <;> cl_close)
    | (apply Encodes.callPoly <;> cl_close)
    | (apply Encodes.callAt <;> cl_close)
    | (apply Encodes.mapMerge <;> cl_close)
    | (apply Encodes.mapMergeOp <;> cl_close)
    | (apply Encodes.app <;> cl_close)
    | (apply Encodes.forallUnused <;> cl_close)
    | (apply Encodes.propNot <;> cl_close)
    | (apply Encodes.propImplies <;> cl_close)
    | (apply Encodes.propEquals <;> cl_close)
    | (apply Encodes.propIf <;> cl_close)
    | (apply Encodes.propAndNil <;> cl_close)
    | (apply Encodes.propAndCons <;> cl_close)
    | (apply Encodes.propOrNil <;> cl_close)
    | (apply Encodes.propOrCons <;> cl_close)
    | (apply Encodes.propAssume <;> cl_close)
    | (apply Encodes.uninterp <;> cl_close)
    | (apply Encodes.error <;> cl_close)
    | (apply Encodes.frac <;> cl_close)
    | (apply Encodes.bvLit <;> cl_close)
    | (apply Encodes.div <;> cl_close)
    | (apply Encodes.toSigned <;> cl_close)
    | (apply Encodes.strLit <;> cl_close)
    | (apply Encodes.strConcat <;> cl_close)
    | (apply Encodes.strLen <;> cl_close)
    | (apply Encodes.substr <;> cl_close)
    | (apply Encodes.toUnsigned <;> cl_close)
    | (apply Encodes.primOp <;> cl_close)
    | (apply Encodes.mapEmpty <;> cl_close)
    | (apply Encodes.mapLit <;> cl_close)
    | (apply Encodes.mapApply <;> cl_close)
    | (apply Encodes.mapUpdated <;> cl_close)
    | (apply Encodes.setEmpty <;> cl_close)
    | (apply Encodes.setLit <;> cl_close)
    | (apply Encodes.setAdd <;> cl_close)
    | (apply Encodes.member <;> cl_close)
    | (apply Encodes.subset <;> cl_close)
    | (apply Encodes.setUnion <;> cl_close)
    | (apply Encodes.setInter <;> cl_close)
    | (apply Encodes.setDiff <;> cl_close)
    | (apply Encodes.extEquals <;> cl_close)
    | (apply Encodes.extMember <;> cl_close)
    | (apply Encodes.extSubset <;> cl_close)
    | (rename_i hub hcb _ _ _ _ hps hkb hb _
       exact Encodes.forallUnused (cl := false) hub (fun h => hcb (.inr (h.resolve_left (by simp)))) hps
         hkb hb)

/-- An encoding at `cl` is one at any `cl'` that is true only where `cl` is. -/
theorem Encodes.mono_cl {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (h : Encodes N S Te cl Γ e e' k u) {cl' : Bool} (hc : cl' = true → cl = true) :
    Encodes N S Te cl' Γ e e' k u := by
  cases cl' with
  | false => exact h.to_false
  | true => exact hc rfl ▸ h

end Inox.Encoded
