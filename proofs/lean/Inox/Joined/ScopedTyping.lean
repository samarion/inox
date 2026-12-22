/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Scoped
import Inox.Joined.TypedClosures

/-!
# The type check of expressions that name no type parameter

An expression that is in scope of some variables (`Scoped.inScope`) makes no closure and names no
type, so it type checks alike whatever types its context binds (`tcE_scoped`). A lambda of such a
body then has closures of its type in any type environment (`tcv_lam`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {cs : List Constructor} {ss : List ADTSort} {GT : List (Id × List Ty × List Ty × Ty)}

/-- The expression is in scope of some variables. -/
def NamesNoTy (e : Expr) : Prop := ∃ X, Inox.Scoped.inScope X e = true

theorem tcL_scoped (σ : List (Id × Ty)) {n : Nat}
    (ih : ∀ e : Expr, sizeOf e < n → NamesNoTy e → ∀ Γ, tcE cs ss GT σ Γ e = tcE cs ss GT [] Γ e) :
    ∀ (es : List Expr), sizeOf es < n → (∃ X, Inox.Scoped.inScopeL X es = true) → ∀ Γ,
      tcL cs ss GT σ Γ es = tcL cs ss GT [] Γ es
  | [], _, _, _ => by simp only [tcL]
  | e :: es, hs, ⟨X, h⟩, Γ => by
    simp only [Inox.Scoped.inScopeL, Bool.and_eq_true] at h
    simp only [List.cons.sizeOf_spec] at hs
    simp only [tcL, ih e (by omega) ⟨X, h.1⟩ Γ, tcL_scoped σ ih es (by omega) ⟨X, h.2⟩ Γ]

theorem tcE_scoped_s (σ : List (Id × Ty)) : ∀ (n : Nat) (e : Expr), sizeOf e < n → NamesNoTy e →
    ∀ Γ, tcE cs ss GT σ Γ e = tcE cs ss GT [] Γ e
  | 0, _, h, _, _ => absurd h (by omega)
  | n + 1, e, hs, ⟨X, h⟩, Γ => by
    have ihE : ∀ a : Expr, sizeOf a < sizeOf e → ∀ Y, Inox.Scoped.inScope Y a = true → ∀ Γ,
        tcE cs ss GT σ Γ a = tcE cs ss GT [] Γ a :=
      fun a ha Y hY => tcE_scoped_s σ n a (by omega) ⟨Y, hY⟩
    have ihL : ∀ es : List Expr, sizeOf es < sizeOf e → ∀ Y, Inox.Scoped.inScopeL Y es = true →
        ∀ Γ, tcL cs ss GT σ Γ es = tcL cs ss GT [] Γ es := fun es he Y hY =>
      tcL_scoped σ (n := n) (fun a ha hY' => tcE_scoped_s σ n a ha hY') es (by omega) ⟨Y, hY⟩
    cases e <;> simp only [Inox.Scoped.inScope, Bool.and_eq_true, Bool.false_eq_true,
      List.isEmpty_iff] at h
    all_goals try obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    all_goals try obtain ⟨⟨h1, h2⟩, h3⟩ := h
    all_goals try obtain ⟨h1, h2⟩ := h
    all_goals
      have hX := fun a ha hY => ihE a ha X hY
      have hL := fun a ha hY => ihL a ha X hY
      simp only [tcE, List.map_nil]
    case Let y v b =>
      rw [hX v (by simp; omega) h1]
      cases tcE cs ss GT [] Γ v with
      | none => rfl
      | some T => exact ihE b (by simp) (y :: X) h2 _
    all_goals
      simp (disch := first | assumption | (simp; done) | (simp; omega)) only [hX, hL]

theorem tcE_scoped (σ : List (Id × Ty)) {X : List Id} {e : Expr}
    (h : Inox.Scoped.inScope X e = true) (Γ : List (Id × Ty)) :
    tcE cs ss GT σ Γ e = tcE cs ss GT [] Γ e :=
  tcE_scoped_s σ _ e (Nat.lt_succ_self _) ⟨X, h⟩ Γ

/-- The types that a type environment binds, resolved. -/
def tysOf : List TypeBinding → List (Id × Ty)
  | [] => []
  | .TypeBinding y u uenv :: tys => (y, Intended.resolveT uenv u) :: tysOf tys

theorem tyAgree_tysOf : ∀ tys : List TypeBinding, TyAgree (tysOf tys) tys
  | [] => tyAgree_nil
  | .TypeBinding y u uenv :: tys => fun x => by
    rw [esubst_tp]
    by_cases hx : x = y
    · subst hx
      rw [resolveT_tp_some (y := x) (u := u) (uenv := uenv) (by simp [lookup_type])]
      simp [tysOf]
    · have h := tyAgree_tysOf tys x
      rw [esubst_tp] at h
      have hl : (tysOf (.TypeBinding y u uenv :: tys)).lookup x = (tysOf tys).lookup x := by
        have : (x == y) = false := by simpa using hx
        simp [tysOf, List.lookup_cons, this]
      rw [hl, ← h]
      have ht : lookup_type (.TypeBinding y u uenv :: tys) x = lookup_type tys x := by
        simp [lookup_type, hx]
      cases hr : lookup_type tys x with
      | none => rw [resolveT_tp_none hr, resolveT_tp_none (ht.trans hr)]
      | some b =>
        obtain ⟨z, w, wenv⟩ := b
        rw [resolveT_tp_some hr, resolveT_tp_some (ht.trans hr)]

variable {O : Oracle} {P : Program}

/-- The closures of a lambda that type checks, whose body names no type and whose parameters have
types without type parameters, are values of its type in any type environment, where the variables
that it captures have such values of their types. -/
theorem tcv_lam {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
    {U : Ty} {ps : List Param} {b : Expr} {X : List Id}
    (hps : ∀ σ : List (Id × Ty), erase_all ((param_types ps).map (esubst fun x => σ.lookup x)) =
      erase_all (param_types ps))
    (hsc : Inox.Scoped.inScope X b = true)
    (hb : tcE (pCs P) (pSs P) GT [] ((param_ids ps).zip (erase_all (param_types ps)) ++ Γ) b =
      some U) {vs : List Binding}
    (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
    (tys : List TypeBinding) :
    TCV O P (.FunctionType (erase_all (param_types ps)) (erase U)) (.ClosureV ps b (.Env tys vs)) := by
  rw [← hps (tysOf tys)] at hb ⊢
  exact .clo GT hGT (tysOf tys) Γ ((tcE_scoped _ hsc _).trans hb) hval (tyAgree_tysOf tys)

end Inox.Joined
