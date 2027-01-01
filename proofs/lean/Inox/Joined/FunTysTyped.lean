/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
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
# The types of the variables of a typed input pass `funTysOk`

`InputRead.funTysOk` compares the types of the variables of the input as the checker reads them
(`InputRead.vars`) with those that the input declares (`InputRead.funTys`, `InputRead.tyOf`). Where
the reader gives each variable the type `varTy T` of its declared type `T`, and records `T` where
the two differ (`ReadsVars`), the check is one on each declared type on its own (`VarTyOk`), and
`funTysOk_of_typed` gives it. `Δ` is the types as the reader keeps them: a variable of a refined type
or of a set of refined elements whose refinements mention other variables is read at the type
without them, and its refinements as constraints (`refinedVars` in `readInputKindsRaw`), so that
`closedIn` refuses nothing there.

`VarTyOk` is what the check refuses of typed inputs, as [What a certificate
passes](../../doc/accepted-checks.md) lists:
- a variable of a function type with refinements (`isArrow`);
- under total functions, function values whose parameters have refinements, where they needn't
  terminate only at these (`InputRead.compOk`, `InputRead.fnOk`);
- a variable other than a function value, or of a set or a refined type, whose refinements mention
  other variables, or have lambdas, quantifiers or propositions, or calls at refined type arguments,
  or are nested more than 100 deep (`closedIn`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The reader gives the variables of the input, of the declared types `Δ`, the types `varTy` of
these, in `InputRead.vars`, and records the declared type of each variable where the two differ, in
`InputRead.funTys`, so that `InputRead.tyOf` gives it back. -/
structure InputRead.ReadsVars (R : InputRead) (Δ : List (Id × Ty)) : Prop where
  vars : R.vars = Δ.map fun p => (p.1, varTy p.2)
  tyOf : ∀ x T, (x, T) ∈ Δ → R.tyOf x (varTy T) = T
  funTys : ∀ x T T', (x, T) ∈ Δ → R.funTys.lookup x = some T' → T' = T ∧ varTy T ≠ T

/-- The sets and the refined types, which the checker reads without their refinements (`varTy`). -/
def setOrRef : Ty → Bool
  | .SetType _ | .RefinementType _ _ _ => true
  | _ => false

/-- What `funTysOk` asks of the declared type `T` of a variable: a set or a refined type that the
checker reads without its refinements mentions no variable (`closedIn`); a type of function values is
a type of functions itself, not a refinement of one (`isArrow`); the function values of the type, and
of the components of its tuples, are of types of `InputRead.fnOk` (`InputRead.compOk`); and the type of
another value, as the checker reads it, mentions no variable (`varClosed`). -/
structure InputRead.VarTyOk (R : InputRead) (T : Ty) : Prop where
  closed : varTy T ≠ T → setOrRef T = true → closedIn 100 [] T = true
  arrow : isFnTy T = true → isArrow T = true
  comps : R.compOk T = true
  plain : isFnTy T = false → varClosed (varTy T) = true

/-- **The types of the variables of a typed input pass `funTysOk`**: where the reader reads the
declared types `Δ` of the variables (`ReadsVars`), and each of these is of `VarTyOk`. -/
theorem funTysOk_of_typed {R : InputRead} {Δ : List (Id × Ty)} (hR : R.ReadsVars Δ)
    (hT : ∀ p ∈ Δ, R.VarTyOk p.2) : R.funTysOk = true := by
  unfold InputRead.funTysOk
  simp only [hR.vars, List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp_apply]
  refine ⟨⟨fun ⟨x, T⟩ hp => ?_, fun ⟨x, T⟩ hp => ?_⟩, fun ⟨x, T⟩ hp => ?_⟩
  · dsimp only
    split
    · next T' hl =>
      obtain ⟨hTT, hne⟩ := hR.funTys x T T' hp hl
      rw [hTT]
      simp only [Bool.and_eq_true]
      refine ⟨tyBeq_refl _, ?_⟩
      have hc := (hT _ hp).closed hne
      cases T <;> simp only [setOrRef, forall_const] at hc <;> simp [hc]
    · rfl
  · dsimp only
    rw [hR.tyOf x T hp]
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨?_, (hT _ hp).comps⟩
    cases hf : isFnTy T
    · exact .inl rfl
    · exact .inr ((hT _ hp).arrow hf)
  · dsimp only
    rw [hR.tyOf x T hp]
    simp only [Bool.or_eq_true]
    cases hf : isFnTy T
    · exact .inr ((hT _ hp).plain hf)
    · exact .inl rfl

end Inox.Joined
