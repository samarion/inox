/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamHasType
import Inox.Joined.ExtTy
/-!
# Classes with one oracle

The classes of values with the answers of one oracle (`SameO`), which needn't be sound: that its
evaluations are monotone and alike on equivalent values (`Runs`) is enough. Function values of one
class, applied to arguments of one class, have results of one class (`sameO_apply`), and a
predicate that type checks is true in all environments of one class or in none (`evals_cenv`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered

set_option linter.unusedSectionVars false
variable {O : Oracle} {P : Program}

/-- Values of one class at the type `T`, with the answers of the oracle `O` only. -/
abbrev SameO (O : Oracle) (P : Program) : Ty → Value → Value → Prop := SameW (· = O) P

theorem sameO_refl {T : Ty} {a : Value} (h : TR O P T a a) : SameO O P T a a :=
  .step (stepW_self fun _ hW => hW ▸ h)

theorem sameO_self {T : Ty} {a b : Value} (h : SameO O P T a b) : TR O P T a a ∧ TR O P T b b :=
  ⟨(sameW_self h).1 O rfl, (sameW_self h).2 O rfl⟩

theorem sameO_tr {T : Ty} {a b : Value} (h : TR O P T a b) (h' : TR O P T b a) (ha : TR O P T a a)
    (hb : TR O P T b b) : SameO O P T a b :=
  .step ⟨fun _ hW => hW ▸ ha, fun _ hW => hW ▸ hb, .inl fun _ hW => hW ▸ ⟨h, h'⟩⟩

/-- Function values of one class, applied to arguments of one class position by position, have
results of one class. -/
theorem sameO_apply (hO : Runs O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : SameO O P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (SameO O P) Ts xs ys) {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ SameO O P U a b :=
  sameW_apply (worlds_one hO) hf hx ha

/-! ## Environments of one class -/

/-- One step of a class of environments for the variables of `Γ`: each related to itself, and
related both ways or with equivalent values. -/
def EStep (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (E1 E2 : List Binding) : Prop :=
  TEnv O P Γ E1 E1 ∧ TEnv O P Γ E2 E2 ∧ (TEnv O P Γ E1 E2 ∧ TEnv O P Γ E2 E1 ∨ LookEV E1 E2)

/-- Environments of one class: a chain of steps. -/
abbrev CEnv (O : Oracle) (P : Program) (Γ : List (Id × Ty)) : List Binding → List Binding → Prop :=
  Inox.Classes.Gen (EStep O P Γ)

theorem cenv_self {Γ : List (Id × Ty)} {E1 E2 : List Binding} (h : CEnv O P Γ E1 E2) :
    TEnv O P Γ E1 E1 ∧ TEnv O P Γ E2 E2 := by
  induction h with
  | step h => exact ⟨h.1, h.2.1⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

theorem cenv_refl {Γ : List (Id × Ty)} {E : List Binding} (h : TEnv O P Γ E E) :
    CEnv O P Γ E E := .step ⟨h, h, .inl ⟨h, h⟩⟩

theorem cenv_nil (E1 E2 : List Binding) : CEnv O P [] E1 E2 :=
  .step ⟨tenv_nil _ _, tenv_nil _ _, .inl ⟨tenv_nil _ _, tenv_nil _ _⟩⟩

/-- Values of one class bound to one variable keep the class of environments. -/
theorem cenv_cons {Γ : List (Id × Ty)} {E1 E2 : List Binding} (h : CEnv O P Γ E1 E2) (x : Id)
    {T : Ty} {a b : Value} (hab : SameO O P (erase T) a b) :
    CEnv O P ((x, T) :: Γ) (.Binding x a :: E1) (.Binding x b :: E2) := by
  have h1 := (cenv_self h).1
  have hb : TR O P (erase T) b b := (sameO_self hab).2
  refine .trans (b := .Binding x b :: E1) ?_ ?_
  · induction hab with
    | step h => exact .step ⟨tenv_cons h1 x (h.1 O rfl), tenv_cons h1 x (h.2.1 O rfl), h.2.2.imp
        (fun h => ⟨tenv_cons h1 x (h O rfl).1, tenv_cons h1 x (h O rfl).2⟩) fun h => lookEV_cons (lookEV_refl _) x h⟩
    | symm h ih => exact .symm (ih (sameO_self h).2)
    | trans _ h ih1 ih2 => exact .trans (ih1 (sameO_self h).1) (ih2 hb)
  · induction h with
    | step h => exact .step ⟨tenv_cons h.1 x hb, tenv_cons h.2.1 x hb, h.2.2.imp
        (fun h => ⟨tenv_cons h.1 x hb, tenv_cons h.2 x hb⟩) fun h =>
          lookEV_cons h x (Inox.Equivalent.eqv_refl b)⟩
    | symm h ih => exact .symm (ih (cenv_self h).1)
    | trans _ h ih1 ih2 => exact .trans (ih1 h1) (ih2 (cenv_self h).1)

/-- The predicate `p` evaluates to `true` in the bindings `E`. -/
def Evals (O : Oracle) (P : Program) (E : List Binding) (p : Expr) : Prop :=
  ∃ n, eval O P true n (.Env [] E) p = .Ok (.BoolV true)

/-- A predicate that type checks evaluates to `true` in all environments of a class or in none. -/
theorem evals_cenv (hO : Runs O P) {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {Γ : List (Id × Ty)} {p : Expr} (hp : tcE (pCs P) (pSs P) GT [] Γ p = some .BooleanType)
    {E1 E2 : List Binding} (h : CEnv O P Γ E1 E2) : Evals O P E1 p ↔ Evals O P E2 p := by
  have tr : ∀ {E1 E2 : List Binding}, TEnv O P Γ E1 E2 → Evals O P E1 p → Evals O P E2 p := by
    rintro E1 E2 h ⟨n, hn⟩
    obtain ⟨N, w, hw, hN⟩ := tr_congr hO.rest hO.mono n GT hGT [] _ p _ [] _ _ hp h tyAgree_nil _ hn
    obtain ⟨rfl, -⟩ := tr_scalar hw (.inr (.inl rfl))
    exact ⟨N, hN N (Int.le_refl _)⟩
  have ev : ∀ {E1 E2 : List Binding}, LookEV E1 E2 → Evals O P E1 p → Evals O P E2 p := by
    rintro E1 E2 h ⟨n, hn⟩
    obtain ⟨w, hw, he⟩ := (hO.eval_ev (n := n) (e := p) h).ok hn
    refine ⟨n, hw.trans ?_⟩
    cases w <;> simp_all [Inox.Equivalent.EV, equiv_value]
  induction h with
  | step h =>
    rcases h.2.2 with h | h
    · exact ⟨tr h.1, tr h.2⟩
    · refine ⟨ev h, ev fun x => ?_⟩
      have := h x
      rw [Inox.Equivalent.lookup_eq] at this ⊢
      revert this
      cases lookup_var _ x <;> cases lookup_var _ x
      all_goals simp only [Inox.Equivalent.lk, imp_self, Bool.false_eq_true]
      exact Inox.Equivalent.eqv_symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end Inox.Joined
