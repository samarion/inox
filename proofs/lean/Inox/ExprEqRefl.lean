/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Kinds

/-! The structural equality of types and expressions (`tyBeq`, `exprBeq`) holds of a type and
itself: its fuel, the depth of the first argument, is enough. -/

namespace Inox

open Inox.Semantics

theorem intsBeq_refl : ∀ xs : List Int, intsBeq xs xs = true
  | [] => rfl
  | x :: xs => by simp [intsBeq, intsBeq_refl xs]

theorem listEqM_refl {α : Type} {eq : α → α → Option Bool} :
    ∀ xs : List α, (∀ x ∈ xs, eq x x = some true) → listEqM eq xs xs = some true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [listEqM, h x (by simp), listEqM_refl xs fun y hy => h y (by simp [hy]), optAnd]

theorem tysDepth_mem : ∀ {ts : List Ty} {t : Ty}, t ∈ ts → tyDepth t ≤ tysDepth ts
  | u :: ts, t, h => by
    rw [tysDepth]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := tysDepth_mem h; omega

theorem exprsDepth_mem : ∀ {es : List Expr} {e : Expr}, e ∈ es → exprDepth e ≤ exprsDepth es
  | u :: ts, t, h => by
    rw [exprsDepth]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := exprsDepth_mem h; omega

theorem paramsDepth_mem : ∀ {ps : List Param} {p : Param}, p ∈ ps → paramDepth p ≤ paramsDepth ps
  | u :: ts, t, h => by
    rw [paramsDepth]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := paramsDepth_mem h; omega

theorem exprPairsDepth_mem : ∀ {ps : List ExprPair} {p : ExprPair}, p ∈ ps →
    exprPairDepth p ≤ exprPairsDepth ps
  | u :: ts, t, h => by
    rw [exprPairsDepth]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := exprPairsDepth_mem h; omega

theorem fullEqFuel_refl : ∀ n : Nat,
    (∀ a : Ty, tyDepth a < n → tyFullEqFuel n a a = some true) ∧
    (∀ a : Expr, exprDepth a < n → exprEqFuel n a a = some true)
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ht, he⟩ := fullEqFuel_refl n
    have hts : ∀ ts, tysDepth ts < n → listEqM (tyFullEqFuel n) ts ts = some true :=
      fun ts h => listEqM_refl ts fun t hm => ht t (by have := tysDepth_mem hm; omega)
    have hes : ∀ es, exprsDepth es < n → listEqM (exprEqFuel n) es es = some true :=
      fun es h => listEqM_refl es fun t hm => he t (by have := exprsDepth_mem hm; omega)
    have hps : ∀ ps, paramsDepth ps < n →
        listEqM (paramEqMWith (tyFullEqFuel n)) ps ps = some true :=
      fun ps h => listEqM_refl ps fun p hm => by
        have := paramsDepth_mem hm
        cases p with
        | Param x t =>
          rw [paramDepth] at this
          simp [paramEqMWith, ht t (by omega), optAnd]
    have hpp : ∀ ps, exprPairsDepth ps < n →
        listEqM (exprPairEqMWith (exprEqFuel n)) ps ps = some true :=
      fun ps h => listEqM_refl ps fun p hm => by
        have := exprPairsDepth_mem hm
        cases p with
        | ExprPair a b =>
          rw [exprPairDepth] at this
          simp [exprPairEqMWith, he a (by omega), he b (by omega), optAnd]
    constructor
    · intro a h
      rw [tyFullEqFuel]
      cases a <;> simp only [tyDepth] at h <;> dsimp only [tyFullEqStep] <;>
        simp (discharger := omega) only [ht, he, hts, hps, optAnd, beq_self_eq_true, Bool.and_self]
    · intro a h
      rw [exprEqFuel]
      cases a <;> simp only [exprDepth] at h <;> unfold exprEqStep <;>
        simp (discharger := omega) only [ht, he, hts, hes, hps, hpp, optAnd, beq_self_eq_true,
          Bool.and_self, intsBeq_refl]

theorem tyBeq_refl (T : Ty) : tyBeq T T = true := by
  unfold tyBeq
  rw [(fullEqFuel_refl _).1 T (Nat.lt_succ_self _)]

theorem exprBeq_refl (e : Expr) : exprBeq e e = true := by
  unfold exprBeq
  rw [(fullEqFuel_refl _).2 e (Nat.lt_succ_self _)]

theorem tysBeq_refl : ∀ Ts : List Ty, tysBeq Ts Ts = true
  | [] => rfl
  | T :: Ts => by simp only [tysBeq, tyBeq_refl T, tysBeq_refl Ts, Bool.and_self]

theorem Lowered.tysEqB_refl (Ts : List Ty) : Lowered.tysEqB Ts Ts = true := tysBeq_refl Ts

theorem Lowered.tyEq_refl (n : Nat) (T : Ty) : Lowered.tyEq n T T = true := tyBeq_refl T

end Inox
