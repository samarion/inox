/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Source
import all Inox.Semantics

@[expose] public section

/-!
# The checks of the fragment only look variables up

The type that the fragment gives an expression (`tyE`), the checks that it doesn't get stuck
(`safeE`, `safeP`, `safeB`, and `trackB` of an assumption) and the kind that the check infers of
it (`infer`, with `inferAll`, `inferList`, `inferArgs` and `inferForall`) only depend on the
context through the types that it looks variables up to (`List.lookup`): they are the same in two
contexts where every variable looks up to the same type (`infer_congr_lookup` and the other
`*_congr_lookup`). So a context can be reordered where its variables are distinct
(`lookup_swap`, `lookup_perm`): the reader types the body of `forall x. forall z. q` under
`z, x, Γ` and checks the quantifier over `[x, z]` that it merges them into under `x, z, Γ`.

What `safeE` is told of the operations that may get stuck (`E`) has to look variables up only
as well (`RespLookup`), as the one of `safeP` does, which says nothing.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Inox.Bridge

open Inox.Semantics

variable {D : List Data} {S : List Sig}

/-- Binding a variable in front of two contexts keeps their lookups the same. -/
theorem lookup_cons_congr {Γ1 Γ2 : List (Id × Ty)} (h : ∀ y, Γ1.lookup y = Γ2.lookup y)
    (x : Id) (T : Ty) : ∀ y, ((x, T) :: Γ1).lookup y = ((x, T) :: Γ2).lookup y := by
  intro y
  cases hy : y == x <;> simp [List.lookup, hy, h y]

/-- Binding variables in front of two contexts keeps their lookups the same. -/
theorem lookup_append_congr {Γ1 Γ2 : List (Id × Ty)} (h : ∀ y, Γ1.lookup y = Γ2.lookup y) :
    ∀ l : List (Id × Ty), ∀ y, (l ++ Γ1).lookup y = (l ++ Γ2).lookup y
  | [] => h
  | (x, T) :: l => lookup_cons_congr (lookup_append_congr h l) x T

/-- Two variables of distinct names can be swapped in a context, as the reader does where it merges
`forall x. forall z. q` into a quantifier over `[x, z]`. -/
theorem lookup_swap {x z : Id} (hxz : x ≠ z) (T U : Ty) (Γ : List (Id × Ty)) :
    ∀ y, ((x, T) :: (z, U) :: Γ).lookup y = ((z, U) :: (x, T) :: Γ).lookup y := by
  intro y
  cases hx : y == x <;> cases hz : y == z <;> simp only [List.lookup, hx, hz]
  exact absurd ((beq_iff_eq.mp hx).symm.trans (beq_iff_eq.mp hz)) hxz

/-- Variables of distinct names can be bound in front of a context in any order. -/
theorem lookup_perm {l1 l2 : List (Id × Ty)} (hp : l1.Perm l2) (hd : (l1.map Prod.fst).Nodup)
    (Γ : List (Id × Ty)) : ∀ y, (l1 ++ Γ).lookup y = (l2 ++ Γ).lookup y := by
  induction hp with
  | nil => exact fun _ => rfl
  | cons p _ ih =>
    obtain ⟨x, T⟩ := p
    exact lookup_cons_congr (ih (List.nodup_cons.mp hd).2) x T
  | swap p q l =>
    obtain ⟨z, U⟩ := p
    obtain ⟨x, T⟩ := q
    have hxz : x ≠ z := fun e => by subst e; simp at hd
    exact lookup_swap hxz T U (l ++ Γ)
  | trans h12 _ ih1 ih2 =>
    exact fun y => (ih1 hd y).trans (ih2 ((h12.map Prod.fst).nodup_iff.mp hd) y)

/-- `tyE_congr_lookup`, for the expressions smaller than `n`. -/
theorem tyE_congr_n : ∀ n (e : Expr), sizeOf e < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
    (∀ y, Γ1.lookup y = Γ2.lookup y) → tyE D S Γ1 e = tyE D S Γ2 e
  | 0, _, hn, _, _, _ => by omega
  | n + 1, e, hn, Γ1, Γ2, h => by
    have h1 : ∀ e', sizeOf e' < n → tyE D S Γ1 e' = tyE D S Γ2 e' :=
      fun e' he => tyE_congr_n n e' he h
    have hL : ∀ es : List Expr, sizeOf es < n → tyEs D S Γ1 es = tyEs D S Γ2 es := by
      intro es hes
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp at hes
        simp only [tyEs]
        rw [h1 e (by omega), ih (by omega)]
    cases e
    case Variable x => simp only [tyE, h x]
    case Let x v b =>
      simp at hn
      simp only [tyE]
      rw [h1 v (by omega)]
      exact tyE_congr_n n b (by omega) (lookup_cons_congr h _ _)
    all_goals
      try simp at hn
      simp (disch := omega) only [tyE, h1, hL]

/-- The type of an expression is the same in two contexts where the variables look up to the same
types. -/
theorem tyE_congr_lookup {Γ1 Γ2 : List (Id × Ty)} (h : ∀ y, Γ1.lookup y = Γ2.lookup y)
    (e : Expr) : tyE D S Γ1 e = tyE D S Γ2 e :=
  tyE_congr_n _ e (Nat.lt_succ_self _) h

/-- `tyE_congr_lookup`, for lists. -/
theorem tyEs_congr_lookup {Γ1 Γ2 : List (Id × Ty)} (h : ∀ y, Γ1.lookup y = Γ2.lookup y) :
    ∀ es : List Expr, tyEs D S Γ1 es = tyEs D S Γ2 es
  | [] => rfl
  | e :: es => by simp only [tyEs, tyE_congr_lookup h e, tyEs_congr_lookup h es]

/-- What `safeE` is told of the operations that may get stuck only looks variables up. -/
def RespLookup (E : Risks) : Prop :=
  ∀ Φ (Γ1 Γ2 : List (Id × Ty)), (∀ y, Γ1.lookup y = Γ2.lookup y) → ∀ e, E Φ Γ1 e = E Φ Γ2 e

/-- Saying nothing of the operations that may get stuck, as `safeP` does, only looks variables
up. -/
theorem respLookup_false : RespLookup fun _ _ _ => false := fun _ _ _ _ _ => rfl

/-- `safeE_congr_lookup`, for the expressions smaller than `n`. -/
theorem safeE_congr_n : ∀ n (e : Expr), sizeOf e < n → ∀ {E : Risks}, RespLookup E →
    ∀ {Γ1 Γ2 : List (Id × Ty)}, (∀ y, Γ1.lookup y = Γ2.lookup y) →
      ∀ Φ, safeE D S E Φ Γ1 e = safeE D S E Φ Γ2 e
  | 0, _, hn, _, _, _, _, _, _ => by omega
  | n + 1, e, hn, E, hE, Γ1, Γ2, h, Φ => by
    have h1 : ∀ Φ e', sizeOf e' < n → safeE D S E Φ Γ1 e' = safeE D S E Φ Γ2 e' :=
      fun Φ e' he => safeE_congr_n n e' he hE h Φ
    have hT : ∀ e', tyE D S Γ1 e' = tyE D S Γ2 e' := tyE_congr_lookup h
    have hE' : ∀ Φ e', E Φ Γ1 e' = E Φ Γ2 e' := fun Φ e' => hE Φ Γ1 Γ2 h e'
    have hAll : ∀ es : List Expr, sizeOf es < n →
        ∀ Φ, safeAllE D S E Φ Γ1 es = safeAllE D S E Φ Γ2 es := by
      intro es hes
      induction es with
      | nil => intro Φ; simp only [safeAllE]
      | cons e es ih =>
        intro Φ
        simp at hes
        simp only [safeAllE]
        rw [h1 Φ e (by omega), ih (by omega)]
    have hSeq : ∀ r (es : List Expr), sizeOf es < n →
        ∀ Φ, safeSeqE D S E r Φ Γ1 es = safeSeqE D S E r Φ Γ2 es := by
      intro r es hes
      induction es with
      | nil => intro Φ; simp only [safeSeqE]
      | cons e es ih =>
        intro Φ
        simp at hes
        simp only [safeSeqE]
        rw [h1 Φ e (by omega), ih (by omega)]
    cases e
    case Let x v b =>
      simp at hn
      simp only [safeE]
      rw [h1 Φ v (by omega), hT v,
        safeE_congr_n n b (by omega) respLookup_false (lookup_cons_congr h _ _)]
    all_goals
      try simp at hn
      simp (disch := omega) only [safeE, h1, hT, hE', hAll, hSeq]

/-- Whether an expression is known not to get stuck is the same in two contexts where the
variables look up to the same types, where what `safeE` is told of the operations that may get
stuck only looks variables up. -/
theorem safeE_congr_lookup {E : Risks} (hE : RespLookup E) {Γ1 Γ2 : List (Id × Ty)}
    (h : ∀ y, Γ1.lookup y = Γ2.lookup y) (Φ : List (Expr × Bool)) (e : Expr) :
    safeE D S E Φ Γ1 e = safeE D S E Φ Γ2 e :=
  safeE_congr_n _ e (Nat.lt_succ_self _) hE h Φ

/-- `safeE_congr_lookup`, for lists. -/
theorem safeAllE_congr_lookup {E : Risks} (hE : RespLookup E) {Γ1 Γ2 : List (Id × Ty)}
    (h : ∀ y, Γ1.lookup y = Γ2.lookup y) :
    ∀ (Φ : List (Expr × Bool)) (es : List Expr), safeAllE D S E Φ Γ1 es = safeAllE D S E Φ Γ2 es
  | _, [] => by simp only [safeAllE]
  | Φ, e :: es => by
    simp only [safeAllE, safeE_congr_lookup hE h Φ e, safeAllE_congr_lookup hE h Φ es]

/-- `safeE_congr_lookup`, for the operands of a conjunction or a disjunction. -/
theorem safeSeqE_congr_lookup {E : Risks} (hE : RespLookup E) {Γ1 Γ2 : List (Id × Ty)}
    (h : ∀ y, Γ1.lookup y = Γ2.lookup y) (r : Bool) :
    ∀ (Φ : List (Expr × Bool)) (es : List Expr),
      safeSeqE D S E r Φ Γ1 es = safeSeqE D S E r Φ Γ2 es
  | _, [] => by simp only [safeSeqE]
  | Φ, e :: es => by
    simp only [safeSeqE, safeE_congr_lookup hE h Φ e, safeSeqE_congr_lookup hE h r _ es]

/-- `safeE_congr_lookup`, for `safeP`. -/
theorem safeP_congr_lookup {Γ1 Γ2 : List (Id × Ty)} (h : ∀ y, Γ1.lookup y = Γ2.lookup y)
    (Φ : List (Expr × Bool)) (e : Expr) : safeP D S Φ Γ1 e = safeP D S Φ Γ2 e :=
  safeE_congr_lookup respLookup_false h Φ e

/-- `safeE_congr_lookup`, for `safeB`. -/
theorem safeB_congr_lookup {Γ1 Γ2 : List (Id × Ty)} (h : ∀ y, Γ1.lookup y = Γ2.lookup y)
    (e : Expr) : safeB D S Γ1 e = safeB D S Γ2 e :=
  safeP_congr_lookup h [] e

/-- `safeE_congr_lookup`, for `trackB`. -/
theorem trackB_congr_lookup {Γ1 Γ2 : List (Id × Ty)} (h : ∀ y, Γ1.lookup y = Γ2.lookup y) :
    ∀ e : Expr, trackB D S Γ1 e = trackB D S Γ2 e := by
  intro e
  cases e
  case Forall ps q => exact safeB_congr_lookup (lookup_append_congr h _) q
  all_goals rfl

/-- `infer_congr_lookup`, for the expressions smaller than `n`. -/
theorem infer_congr_n : ∀ n (e : Expr), sizeOf e < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
    (∀ y, Γ1.lookup y = Γ2.lookup y) → infer D S Γ1 e = infer D S Γ2 e
  | 0, _, hn, _, _, _ => by omega
  | n + 1, e, hn, Γ1, Γ2, h => by
    have ih : ∀ e', sizeOf e' < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
        (∀ y, Γ1.lookup y = Γ2.lookup y) → infer D S Γ1 e' = infer D S Γ2 e' :=
      fun e' he _ _ hl => infer_congr_n n e' he hl
    have h1 : ∀ e', sizeOf e' < n → infer D S Γ1 e' = infer D S Γ2 e' :=
      fun e' he => ih e' he h
    have hAll : ∀ es : List Expr, sizeOf es < n → inferAll D S Γ1 es = inferAll D S Γ2 es := by
      intro es hes
      induction es with
      | nil => simp only [inferAll]
      | cons e es ihl =>
        simp at hes
        simp only [inferAll]
        rw [h1 e (by omega), ihl (by omega)]
    have hList : ∀ es : List Expr, sizeOf es < n → inferList D S Γ1 es = inferList D S Γ2 es := by
      intro es hes
      induction es with
      | nil => simp only [inferList]
      | cons e es ihl =>
        simp at hes
        simp only [inferList]
        rw [h1 e (by omega), ihl (by omega)]
    have hArgs : ∀ es : List Expr, sizeOf es < n →
        ∀ Ts, inferArgs D S Γ1 es Ts = inferArgs D S Γ2 es Ts := by
      intro es hes
      induction es with
      | nil => intro Ts; cases Ts <;> simp only [inferArgs]
      | cons e es ihl =>
        intro Ts
        simp at hes
        cases Ts
        · simp only [inferArgs]
        · simp only [inferArgs]
          rw [h1 e (by omega), ihl (by omega)]
    have hF : ∀ p, sizeOf p < n → inferForall D S Γ1 p = inferForall D S Γ2 p := by
      intro p hp
      cases p
      case Forall ps q =>
        simp at hp
        simp only [inferForall]
        split
        · next x T =>
          rw [ih q (by omega) (lookup_cons_congr h x T),
            safeB_congr_lookup (lookup_cons_congr h x T)]
        · rw [ih q (by omega) (lookup_append_congr h _),
            safeB_congr_lookup (lookup_append_congr h _)]
      all_goals simp only [inferForall]
    have hTr : ∀ p, trackB D S Γ1 p = trackB D S Γ2 p := trackB_congr_lookup h
    cases e
    case Variable x => simp only [infer, h x]
    case Let x a b =>
      simp at hn
      have hb : ∀ T, infer D S ((x, T) :: Γ1) b = infer D S ((x, T) :: Γ2) b :=
        fun T => ih b (by omega) (lookup_cons_congr h x T)
      simp only [infer, h1 a (by omega), hb]
    case FunctionInvocation f tps args =>
      simp at hn
      cases tps <;> simp (disch := omega) only [infer, hArgs]
    case ADT c tps args =>
      simp at hn
      cases tps <;> simp (disch := omega) only [infer, hArgs]
    all_goals
      try simp at hn
      simp (disch := omega) only [infer, h1, hAll, hList, hArgs, hF, hTr]

/-- The kind that the check infers of an expression is the same in two contexts where the
variables look up to the same types: a context can be reordered where its variables are
distinct. -/
theorem infer_congr_lookup {Γ1 Γ2 : List (Id × Ty)} (h : ∀ y, Γ1.lookup y = Γ2.lookup y)
    (e : Expr) : infer D S Γ1 e = infer D S Γ2 e :=
  infer_congr_n _ e (Nat.lt_succ_self _) h

/-- `infer_congr_lookup`, for `inferAll`. -/
theorem inferAll_congr_lookup {Γ1 Γ2 : List (Id × Ty)} (h : ∀ y, Γ1.lookup y = Γ2.lookup y) :
    ∀ es : List Expr, inferAll D S Γ1 es = inferAll D S Γ2 es
  | [] => by simp only [inferAll]
  | e :: es => by simp only [inferAll, infer_congr_lookup h e, inferAll_congr_lookup h es]

/-- `infer_congr_lookup`, for `inferList`. -/
theorem inferList_congr_lookup {Γ1 Γ2 : List (Id × Ty)} (h : ∀ y, Γ1.lookup y = Γ2.lookup y) :
    ∀ es : List Expr, inferList D S Γ1 es = inferList D S Γ2 es
  | [] => by simp only [inferList]
  | e :: es => by simp only [inferList, infer_congr_lookup h e, inferList_congr_lookup h es]

/-- `infer_congr_lookup`, for `inferArgs`. -/
theorem inferArgs_congr_lookup {Γ1 Γ2 : List (Id × Ty)} (h : ∀ y, Γ1.lookup y = Γ2.lookup y) :
    ∀ (es : List Expr) (Ts : List Ty), inferArgs D S Γ1 es Ts = inferArgs D S Γ2 es Ts
  | [], [] | [], _ :: _ | _ :: _, [] => by simp only [inferArgs]
  | e :: es, _ :: Ts => by
    simp only [inferArgs, infer_congr_lookup h e, inferArgs_congr_lookup h es Ts]

/-- `infer_congr_lookup`, for `inferForall`. -/
theorem inferForall_congr_lookup {Γ1 Γ2 : List (Id × Ty)} (h : ∀ y, Γ1.lookup y = Γ2.lookup y)
    (p : Expr) : inferForall D S Γ1 p = inferForall D S Γ2 p := by
  cases p
  case Forall ps q =>
    simp only [inferForall]
    split
    · next x T =>
      rw [infer_congr_lookup (lookup_cons_congr h x T) q,
        safeB_congr_lookup (lookup_cons_congr h x T)]
    · rw [infer_congr_lookup (lookup_append_congr h _) q,
        safeB_congr_lookup (lookup_append_congr h _)]
  all_goals simp only [inferForall]

end Inox.Bridge
