/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorInoxOps
public import Inox.Rules.Coverage.GeneratorMergedSites

@[expose] public section

/-!
# `CallHyp` and `ArgRunHyp` for Inox's operations, without `TruthPlain`

With `CallHyp.truthPlain` dropped, Inox's operations (`inoxOps` and `inoxOpsExact`) meet `CallHyp` for any
refinements `refs` whose templates have no lets (`hlets`), including refinements with calls and functions typed
by truth at no polarity (`exactlyTyped`). So `ArgRunHyp`, `bodySites_msite_at`, and `bodyRows_blk_at` hold of
them directly at any fuel that suffices (`FuelOk`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge Sites InoxOps

section
variable {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}

/-- The guards of Inox's operations keep lets free of calls and their values `Bare`. -/
theorem inoxOps_guardLets (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders) :
    GuardKeepsLets (inoxOps heads refs bnd) := by
  intro e g hg he
  have htester : ∀ sn dd i x, Free (BadLet (inoxOps heads refs bnd)) x →
      Free (BadLet (inoxOps heads refs bnd)) (.Apply (.DtTester sn dd i) x) := fun sn dd i x hx =>
    freeX_apply iteMarks_badLet
      (freeX_of_args iteMarks_badLet (fun _ _ _ h => by cases h) (by simp [bodiesOf]) (by simp [argsOf])) hx
  have hdiv : ∀ d, Free (BadLet (inoxOps heads refs bnd)) d →
      Free (BadLet (inoxOps heads refs bnd)) (.not (.eq d (.Numeral 0))) := fun d hd =>
    freeX_not iteMarks_badLet (freeX_eq iteMarks_badLet hd
      (freeX_of_args iteMarks_badLet (fun _ _ _ h => by cases h) (by simp [bodiesOf]) (by simp [argsOf])))
  unfold inoxOps at hg
  dsimp only at hg
  split at hg
  · split at hg
    · cases hg
    · split at hg
      · split at hg
        · cases hg
        · cases hg; exact htester _ _ _ _ (he.arg (by simp [argsOf]))
      · cases hg; exact htester _ _ _ _ (he.arg (by simp [argsOf]))
  all_goals first
    | (split at hg
       · cases hg; exact freeX_bool iteMarks_badLet false
       · cases hg
       · cases hg; exact hdiv _ (he.arg (by simp [argsOf])))
    | cases hg

/-- The calls that Inox merges are applications, hence no conjunctions or equations. -/
theorem inoxOps_fnShaped (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders) :
    FnCallsShaped (inoxOps heads refs bnd) := by
  intro t ht
  cases t
  case Apply f a => exact ⟨fun _ _ h => by cases h, fun _ _ h => by cases h⟩
  all_goals simp [inoxOps] at ht

/-- **Inox's operations meet `CallHyp`**, without `TruthPlain`, whenever their refinements have no lets. -/
theorem inoxOps_callHyp (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders)
    (hlets : ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) →
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f) :
    CallHyp (inoxOps heads refs bnd) :=
  { toHyp := inoxOps_hyp heads refs bnd hlets
    specialIte := fun _ _ _ => rfl
    guardLets := inoxOps_guardLets heads refs bnd
    fnShaped := inoxOps_fnShaped heads refs bnd }

/-- **Inox's operations meet `ArgRunHyp`**, without `TruthPlain`, whenever their refinements have no lets. -/
theorem inoxOps_argRunHyp (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders)
    (hlets : ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) →
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f) :
    ArgRunHyp (inoxOps heads refs bnd) :=
  (inoxOps_callHyp heads refs bnd hlets).argRunHyp (inoxOps_replHyp heads refs bnd)

/-- **Setting `exactly` keeps `CallHyp`**, as no field of `CallHyp` reads `Ops.exactly`. -/
theorem CallHyp.withExactly {o : Ops} (h : CallHyp o) (ex : SmtTerm → Bool) :
    CallHyp { o with exactly := ex } :=
  have hci : ∀ {o₁ o₂ : Ops}, (∀ t, o₁.call t = o₂.call t) → ∀ {t s}, CallIn o₁ t s → CallIn o₂ t s := by
    intro o₁ o₂ heq t s hcs
    induction hcs with
    | here hh => exact .here ((heq _).symm.trans hh)
    | arg ha _ ih => exact .arg ha ih
    | body hb _ ih => exact .body hb ih
  have hbad : ∀ s, BadLet { o with exactly := ex } s → BadLet o s := fun s hb =>
    hb.imp (fun ⟨hl, f, hf⟩ => ⟨hl, f, hci (fun _ => rfl) hf⟩) id
  have hbad' : ∀ s, BadLet o s → BadLet { o with exactly := ex } s := fun s hb =>
    hb.imp (fun ⟨hl, f, hf⟩ => ⟨hl, f, hci (fun _ => rfl) hf⟩) id
  { toHyp := h.toHyp.withExactly ex
    specialIte := h.specialIte
    guardLets := fun e g hg he => (h.guardLets e g hg (he.weaken hbad)).weaken hbad'
    fnShaped := h.fnShaped }

/-- **Inox's operations with `exactlyTyped` functions meet `CallHyp`**, without `TruthPlain`. -/
theorem inoxOpsExact_callHyp (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders)
    (exact : native_String → Bool)
    (hlets : ∀ t h f, (inoxOpsExact heads refs bnd exact).truthOf t = some (h, f) →
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f) :
    CallHyp (inoxOpsExact heads refs bnd exact) :=
  (inoxOps_callHyp heads refs bnd hlets).withExactly _

/-- **Inox's operations with `exactlyTyped` functions meet `ArgRunHyp`**, without `TruthPlain`. -/
theorem inoxOpsExact_argRunHyp (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders)
    (exact : native_String → Bool)
    (hlets : ∀ t h f, (inoxOpsExact heads refs bnd exact).truthOf t = some (h, f) →
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f) :
    ArgRunHyp (inoxOpsExact heads refs bnd exact) :=
  (inoxOpsExact_callHyp heads refs bnd exact hlets).argRunHyp (inoxOpsExact_replHyp heads refs bnd exact)

/-- **Each call the generator prints for `inoxOps` is at a merged site**, at any fuel that suffices (`FuelOk`),
with no `TruthPlain` premise. -/
theorem inoxOps_bodySites_msite_at
    (hlets : ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) →
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f)
    {start e₀ : SmtTerm} (he : (NoCall (inoxOps heads refs bnd) e₀ ∧ LetsOk (inoxOps heads refs bnd) e₀) ∨
      (TameS (inoxOps heads refs bnd) false e₀ ∧ Sites.Deep e₀))
    (next : Nat) (hfr : FreshBelow (inoxOps heads refs bnd) next e₀) (n : Nat)
    (hn : FuelOk (inoxOps heads refs bnd) e₀ n) :
    ∀ q ∈ bodySites (inoxOps heads refs bnd) start
        ((Gen.rec (inoxOps heads refs bnd) n start [] e₀ none).run { next }).1
        ((Gen.rec (inoxOps heads refs bnd) n start [] e₀ none).run { next }).2.clauses,
      MSite (inoxOps heads refs bnd) start e₀
        ((Gen.rec (inoxOps heads refs bnd) n start [] e₀ none).run { next }).2.clauses q.1 q.2 :=
  (inoxOps_callHyp heads refs bnd hlets).bodySites_msite_at (inoxOps_replHyp heads refs bnd) he next hfr n hn

/-- **Each call the generator prints for `inoxOpsExact` is at a merged site**, at any fuel that suffices (`FuelOk`),
with no `TruthPlain` premise. -/
theorem inoxOpsExact_bodySites_msite_at {exact : native_String → Bool}
    (hlets : ∀ t h f, (inoxOpsExact heads refs bnd exact).truthOf t = some (h, f) →
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f)
    {start e₀ : SmtTerm}
    (he : (NoCall (inoxOpsExact heads refs bnd exact) e₀ ∧ LetsOk (inoxOpsExact heads refs bnd exact) e₀) ∨
      (TameS (inoxOpsExact heads refs bnd exact) false e₀ ∧ Sites.Deep e₀))
    (next : Nat) (hfr : FreshBelow (inoxOpsExact heads refs bnd exact) next e₀) (n : Nat)
    (hn : FuelOk (inoxOpsExact heads refs bnd exact) e₀ n) :
    ∀ q ∈ bodySites (inoxOpsExact heads refs bnd exact) start
        ((Gen.rec (inoxOpsExact heads refs bnd exact) n start [] e₀ none).run { next }).1
        ((Gen.rec (inoxOpsExact heads refs bnd exact) n start [] e₀ none).run { next }).2.clauses,
      MSite (inoxOpsExact heads refs bnd exact) start e₀
        ((Gen.rec (inoxOpsExact heads refs bnd exact) n start [] e₀ none).run { next }).2.clauses q.1 q.2 :=
  (inoxOpsExact_callHyp heads refs bnd exact hlets).bodySites_msite_at
    (inoxOpsExact_replHyp heads refs bnd exact) he next hfr n hn

end

end Inox.Rules.Coverage.Gen
