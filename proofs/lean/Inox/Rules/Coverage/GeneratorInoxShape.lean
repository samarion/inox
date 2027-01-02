/- Copyright 2009-2026 EPFL, Lausanne -/
module
public import Inox.Rules.Coverage.GeneratorRecShape
public import Inox.Rules.Coverage.GeneratorInoxOps

@[expose] public section

/-!
# Inox's operations keep the shape of the generator's outputs

`inoxOps_shapeHyp`: Inox's special terms are the binders and the applications of functions that are no chains of
applications, so the terms that `rec` builds of chains, of other operations and of fresh constants aren't special.
With `inoxOps_hyp` and `inoxOps_replHyp`, `Sites.Out.shaped` holds of `inoxOps` (`Sites.Out.shaped_inox`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh InoxOps Sites

theorem chainB_of_chain {o : Ops} : ∀ {f : SmtTerm}, Chain o f → InoxOps.chainB f = true
  | _, .leaf h0 hb => by
    rw [chainB_of_ne fun g b h => by subst h; simp [argsOf] at h0, h0, hb]; rfl
  | _, .app _ hg => by simp only [InoxOps.chainB]; exact chainB_of_chain hg

/-- **Inox's operations make no special term of what `rec` builds.** -/
theorem inoxOps_shapeHyp (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders) :
    ShapeHyp (inoxOps heads refs bnd) where
  chainSpecial f a hc := by
    show (!InoxOps.chainB f) = false
    rw [chainB_of_chain hc]; rfl
  specialOp t as hA hs := by
    cases t
    case Apply g x => exact (hA g x rfl).elim
    all_goals exact hs
  specialImp _ _ := rfl
  specialFresh _ _ _ := rfl

variable {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}

/-- **The arguments that Inox's generator makes of shaped arguments are shaped.** -/
theorem Sites.Out.shaped_inox (hlets : ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) →
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f)
    {st : Bool} {a c : SmtTerm} (ha : Shaped (inoxOps heads refs bnd) st a) (h : Out (inoxOps heads refs bnd) a c) :
    Shaped (inoxOps heads refs bnd) st c ∧ (HeadOk (inoxOps heads refs bnd) a → HeadOk (inoxOps heads refs bnd) c) :=
  Out.shaped (inoxOps_hyp heads refs bnd hlets) (inoxOps_shapeHyp heads refs bnd) (inoxOps_replHyp heads refs bnd) ha h

end Inox.Rules.Coverage.Gen
