/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.ReadBack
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

The same holds of two contexts that only agree on the free variables of the expression
(`occurs_free`; `*_congr_free`), so that a variable that it doesn't mention can have another type,
or be shadowed by a parameter: of the checks above, of the types that choose the operators of its
term (`mapTyE`, `isBv`, `isSigned`, `width`, `isReal`), and of the term that Inox prints of it
(`trM_congr_free`, `trsM_congr_free`). There `E` has to only look up the free variables of the
operation that it is given (`RespFree`).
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

/-! ## Contexts that agree on the free variables

The same holds of two contexts where only the free variables of the expression (`occurs_free`)
look up to the same types: a variable that the expression doesn't mention can be bound to another
type, or shadowed by a parameter (`*_congr_free`). -/

set_option hygiene false in
/-- Closes `sizeOf a < n` by `omega`, and `∀ y, occurs_free y a = true → _` of a subexpression `a`
from the hypothesis `h` of the expression. -/
local macro "free_disch" : tactic => `(tactic| first
  | omega
  | (intro y hy; apply h; revert hy
     simp (config := { contextual := true }) [occurs_free, occurs_free_exprs]))

/-- Binding a variable in front of two contexts keeps them agreeing where they agreed on the other
variables. -/
theorem lookup_cons_free {Γ1 Γ2 : List (Id × Ty)} {P : Id → Prop} {x : Id}
    (h : ∀ y, P y → y ≠ x → Γ1.lookup y = Γ2.lookup y) (T : Ty) :
    ∀ y, P y → ((x, T) :: Γ1).lookup y = ((x, T) :: Γ2).lookup y := by
  intro y hy
  cases hyx : y == x
  · have hne : y ≠ x := by simpa using hyx
    simp [List.lookup, hyx, h y hy hne]
  · simp [List.lookup, hyx]

/-- Binding variables in front of two contexts keeps them agreeing where they agreed on the other
variables. -/
theorem lookup_append_free {Γ1 Γ2 : List (Id × Ty)} :
    ∀ {P : Id → Prop} (l : List (Id × Ty)), (∀ y, P y → y ∉ l.map Prod.fst → Γ1.lookup y = Γ2.lookup y) →
      ∀ y, P y → (l ++ Γ1).lookup y = (l ++ Γ2).lookup y
  | _, [], h => fun y hy => h y hy (by simp)
  | P, (x, T) :: l, h => lookup_cons_free (P := P) (fun y hy hne =>
      lookup_append_free (P := fun y => P y ∧ y ≠ x) l (fun y' hy' hn' => h y' hy'.1 (by
        simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hy'.2, hn'⟩)) y ⟨hy, hne⟩) T

/-- The names of the parameters of a quantifier are those of `paramPairs`. -/
theorem mem_id_param_ids (y : Id) : ∀ ps : List Param,
    mem_id y (param_ids ps) = decide (y ∈ (paramPairs ps).map Prod.fst)
  | [] => by simp [param_ids, mem_id, paramPairs]
  | .Param x T :: ps => by
    simp only [param_ids, mem_id, paramPairs, mem_id_param_ids y ps, List.map_cons, List.mem_cons,
      Bool.decide_or]

/-- A free variable of the body of a quantifier that isn't one of its parameters is free in it. -/
theorem occurs_free_forall {y : Id} {ps : List Param} {q : Expr} (hq : occurs_free y q = true)
    (hn : y ∉ (paramPairs ps).map Prod.fst) : occurs_free y (.Forall ps q) = true := by
  have : mem_id y (param_ids ps) = false := by rw [mem_id_param_ids]; exact decide_eq_false hn
  simp [occurs_free, this, hq]

/-- `tyE_congr_free`, for the expressions smaller than `n`. -/
theorem tyE_congr_free_n : ∀ n (e : Expr), sizeOf e < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
    (∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) → tyE D S Γ1 e = tyE D S Γ2 e
  | 0, _, hn, _, _, _ => by omega
  | n + 1, e, hn, Γ1, Γ2, h => by
    have h1 : ∀ e', sizeOf e' < n → (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        tyE D S Γ1 e' = tyE D S Γ2 e' := fun e' he hf => tyE_congr_free_n n e' he hf
    have hL : ∀ es : List Expr, sizeOf es < n →
        (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
        tyEs D S Γ1 es = tyEs D S Γ2 es := by
      intro es hes hf
      induction es with
      | nil => rfl
      | cons e es ih =>
        simp at hes
        simp only [tyEs]
        rw [h1 e (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy])),
          ih (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy]))]
    cases e
    case Variable x => simp only [tyE, h x (by simp [occurs_free])]
    case Let x v b =>
      simp at hn
      simp only [tyE]
      rw [h1 v (by omega) (fun y hy => h y (by simp [occurs_free, hy]))]
      exact tyE_congr_free_n n b (by omega)
        (lookup_cons_free (fun y hy hne => h y (by simp [occurs_free, hy, hne])) _)
    all_goals
      try simp at hn
      simp (disch := free_disch) only [tyE, h1, hL]

/-- The type of an expression is the same in two contexts where its free variables look up to the
same types. -/
theorem tyE_congr_free {Γ1 Γ2 : List (Id × Ty)} {e : Expr}
    (h : ∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) : tyE D S Γ1 e = tyE D S Γ2 e :=
  tyE_congr_free_n _ e (Nat.lt_succ_self _) h

/-- `tyE_congr_free`, for lists. -/
theorem tyEs_congr_free {Γ1 Γ2 : List (Id × Ty)} : ∀ {es : List Expr},
    (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
      tyEs D S Γ1 es = tyEs D S Γ2 es
  | [], _ => rfl
  | e :: es, h => by
    simp only [tyEs, tyE_congr_free (e := e) (fun y hy => h y (by simp [occurs_free_exprs, hy])),
      tyEs_congr_free (es := es) (fun y hy => h y (by simp [occurs_free_exprs, hy]))]

/-- `mapTyE_congr_free`, for the expressions smaller than `n`. -/
theorem mapTyE_congr_free_n : ∀ n (e : Expr), sizeOf e < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
    (∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) → mapTyE D S Γ1 e = mapTyE D S Γ2 e
  | 0, _, hn, _, _, _ => by omega
  | n + 1, e, hn, Γ1, Γ2, h => by
    have h1 : ∀ e', sizeOf e' < n → (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        mapTyE D S Γ1 e' = mapTyE D S Γ2 e' := fun e' he hf => mapTyE_congr_free_n n e' he hf
    have hT : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        tyE D S Γ1 e' = tyE D S Γ2 e' := fun _ hf => tyE_congr_free hf
    cases e
    case Variable x => simp only [mapTyE, h x (by simp [occurs_free])]
    case Let x v b =>
      simp at hn
      simp only [mapTyE]
      rw [hT v (fun y hy => h y (by simp [occurs_free, hy]))]
      exact mapTyE_congr_free_n n b (by omega)
        (lookup_cons_free (fun y hy hne => h y (by simp [occurs_free, hy, hne])) _)
    all_goals
      try simp at hn
      simp (disch := free_disch) only [mapTyE, h1, hT]

/-- The type of maps of an expression is the same in two contexts where its free variables look
up to the same types. -/
theorem mapTyE_congr_free {Γ1 Γ2 : List (Id × Ty)} {e : Expr}
    (h : ∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) :
    mapTyE D S Γ1 e = mapTyE D S Γ2 e :=
  mapTyE_congr_free_n _ e (Nat.lt_succ_self _) h

/-- `isBv_congr_free`, for the expressions smaller than `n`. -/
theorem isBv_congr_free_n : ∀ n (e : Expr), sizeOf e < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
    (∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) → isBv D S Γ1 e = isBv D S Γ2 e
  | 0, _, hn, _, _, _ => by omega
  | n + 1, e, hn, Γ1, Γ2, h => by
    have h1 : ∀ e', sizeOf e' < n → (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        isBv D S Γ1 e' = isBv D S Γ2 e' := fun e' he hf => isBv_congr_free_n n e' he hf
    have hT : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        tyE D S Γ1 e' = tyE D S Γ2 e' := fun _ hf => tyE_congr_free hf
    have hM : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        mapTyE D S Γ1 e' = mapTyE D S Γ2 e' := fun _ hf => mapTyE_congr_free hf
    cases e
    case Variable x => simp only [isBv, h x (by simp [occurs_free])]
    case Let x v b =>
      simp at hn
      simp only [isBv]
      rw [hT v (fun y hy => h y (by simp [occurs_free, hy]))]
      exact isBv_congr_free_n n b (by omega)
        (lookup_cons_free (fun y hy hne => h y (by simp [occurs_free, hy, hne])) _)
    all_goals
      try simp at hn
      simp (disch := free_disch) only [isBv, h1, hT, hM]

/-- Whether an expression is of bit-vectors is the same in two contexts where its free variables look up to the same types. -/
theorem isBv_congr_free {Γ1 Γ2 : List (Id × Ty)} {e : Expr}
    (h : ∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) : isBv D S Γ1 e = isBv D S Γ2 e :=
  isBv_congr_free_n _ e (Nat.lt_succ_self _) h

/-- `isSigned_congr_free`, for the expressions smaller than `n`. -/
theorem isSigned_congr_free_n : ∀ n (e : Expr), sizeOf e < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
    (∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) → isSigned D S Γ1 e = isSigned D S Γ2 e
  | 0, _, hn, _, _, _ => by omega
  | n + 1, e, hn, Γ1, Γ2, h => by
    have h1 : ∀ e', sizeOf e' < n → (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        isSigned D S Γ1 e' = isSigned D S Γ2 e' := fun e' he hf => isSigned_congr_free_n n e' he hf
    have hT : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        tyE D S Γ1 e' = tyE D S Γ2 e' := fun _ hf => tyE_congr_free hf
    have hM : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        mapTyE D S Γ1 e' = mapTyE D S Γ2 e' := fun _ hf => mapTyE_congr_free hf
    cases e
    case Variable x => simp only [isSigned, h x (by simp [occurs_free])]
    case Let x v b =>
      simp at hn
      simp only [isSigned]
      rw [hT v (fun y hy => h y (by simp [occurs_free, hy]))]
      exact isSigned_congr_free_n n b (by omega)
        (lookup_cons_free (fun y hy hne => h y (by simp [occurs_free, hy, hne])) _)
    all_goals
      try simp at hn
      simp (disch := free_disch) only [isSigned, h1, hT, hM]

/-- Whether an expression is of signed bit-vectors is the same in two contexts where its free variables look up to the same types. -/
theorem isSigned_congr_free {Γ1 Γ2 : List (Id × Ty)} {e : Expr}
    (h : ∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) : isSigned D S Γ1 e = isSigned D S Γ2 e :=
  isSigned_congr_free_n _ e (Nat.lt_succ_self _) h

/-- `width_congr_free`, for the expressions smaller than `n`. -/
theorem width_congr_free_n : ∀ n (e : Expr), sizeOf e < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
    (∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) → width D S Γ1 e = width D S Γ2 e
  | 0, _, hn, _, _, _ => by omega
  | n + 1, e, hn, Γ1, Γ2, h => by
    have h1 : ∀ e', sizeOf e' < n → (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        width D S Γ1 e' = width D S Γ2 e' := fun e' he hf => width_congr_free_n n e' he hf
    have hT : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        tyE D S Γ1 e' = tyE D S Γ2 e' := fun _ hf => tyE_congr_free hf
    have hM : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        mapTyE D S Γ1 e' = mapTyE D S Γ2 e' := fun _ hf => mapTyE_congr_free hf
    cases e
    case Variable x => simp only [width, h x (by simp [occurs_free])]
    case Let x v b =>
      simp at hn
      simp only [width]
      rw [hT v (fun y hy => h y (by simp [occurs_free, hy]))]
      exact width_congr_free_n n b (by omega)
        (lookup_cons_free (fun y hy hne => h y (by simp [occurs_free, hy, hne])) _)
    all_goals
      try simp at hn
      simp (disch := free_disch) only [width, h1, hT, hM]

/-- The width of an expression is the same in two contexts where its free variables look up to the same types. -/
theorem width_congr_free {Γ1 Γ2 : List (Id × Ty)} {e : Expr}
    (h : ∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) : width D S Γ1 e = width D S Γ2 e :=
  width_congr_free_n _ e (Nat.lt_succ_self _) h

/-- `isReal_congr_free`, for the expressions smaller than `n`. -/
theorem isReal_congr_free_n : ∀ n (e : Expr), sizeOf e < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
    (∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) → isReal D S Γ1 e = isReal D S Γ2 e
  | 0, _, hn, _, _, _ => by omega
  | n + 1, e, hn, Γ1, Γ2, h => by
    have h1 : ∀ e', sizeOf e' < n → (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        isReal D S Γ1 e' = isReal D S Γ2 e' := fun e' he hf => isReal_congr_free_n n e' he hf
    have hT : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        tyE D S Γ1 e' = tyE D S Γ2 e' := fun _ hf => tyE_congr_free hf
    have hM : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        mapTyE D S Γ1 e' = mapTyE D S Γ2 e' := fun _ hf => mapTyE_congr_free hf
    cases e
    case Variable x => simp only [isReal, h x (by simp [occurs_free])]
    case Let x v b =>
      simp at hn
      simp only [isReal]
      rw [hT v (fun y hy => h y (by simp [occurs_free, hy]))]
      exact isReal_congr_free_n n b (by omega)
        (lookup_cons_free (fun y hy hne => h y (by simp [occurs_free, hy, hne])) _)
    all_goals
      try simp at hn
      simp (disch := free_disch) only [isReal, h1, hT, hM]

/-- Whether an expression is a real is the same in two contexts where its free variables look up to the same types. -/
theorem isReal_congr_free {Γ1 Γ2 : List (Id × Ty)} {e : Expr}
    (h : ∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) : isReal D S Γ1 e = isReal D S Γ2 e :=
  isReal_congr_free_n _ e (Nat.lt_succ_self _) h
/-- What `safeE` is told of the operations that may get stuck only looks up the free variables of
the operation. -/
def RespFree (E : Risks) : Prop :=
  ∀ Φ (Γ1 Γ2 : List (Id × Ty)) e, (∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) →
    E Φ Γ1 e = E Φ Γ2 e

/-- Saying nothing of the operations that may get stuck, as `safeP` does, looks up no variable. -/
theorem respFree_false : RespFree fun _ _ _ => false := fun _ _ _ _ _ => rfl

/-- `safeE_congr_free`, for the expressions smaller than `n`. -/
theorem safeE_congr_free_n : ∀ n (e : Expr), sizeOf e < n → ∀ {E : Risks}, RespFree E →
    ∀ {Γ1 Γ2 : List (Id × Ty)}, (∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) →
      ∀ Φ, safeE D S E Φ Γ1 e = safeE D S E Φ Γ2 e
  | 0, _, hn, _, _, _, _, _, _ => by omega
  | n + 1, e, hn, E, hE, Γ1, Γ2, h, Φ => by
    have h1 : ∀ Φ e', sizeOf e' < n → (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        safeE D S E Φ Γ1 e' = safeE D S E Φ Γ2 e' :=
      fun Φ e' he hf => safeE_congr_free_n n e' he hE hf Φ
    have hT : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        tyE D S Γ1 e' = tyE D S Γ2 e' := fun _ hf => tyE_congr_free hf
    have hE' : ∀ Φ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        E Φ Γ1 e' = E Φ Γ2 e' := fun Φ e' hf => hE Φ Γ1 Γ2 e' hf
    have hAll : ∀ es : List Expr, sizeOf es < n →
        (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
        ∀ Φ, safeAllE D S E Φ Γ1 es = safeAllE D S E Φ Γ2 es := by
      intro es hes hf
      induction es with
      | nil => intro Φ; simp only [safeAllE]
      | cons e es ih =>
        intro Φ
        simp at hes
        simp only [safeAllE]
        rw [h1 Φ e (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy])),
          ih (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy]))]
    have hSeq : ∀ r (es : List Expr), sizeOf es < n →
        (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
        ∀ Φ, safeSeqE D S E r Φ Γ1 es = safeSeqE D S E r Φ Γ2 es := by
      intro r es hes hf
      induction es with
      | nil => intro Φ; simp only [safeSeqE]
      | cons e es ih =>
        intro Φ
        simp at hes
        simp only [safeSeqE]
        rw [h1 Φ e (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy])),
          ih (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy]))]
    cases e
    case Let x v b =>
      simp at hn
      simp only [safeE]
      rw [h1 Φ v (by omega) (fun y hy => h y (by simp [occurs_free, hy])),
        hT v (fun y hy => h y (by simp [occurs_free, hy])),
        safeE_congr_free_n n b (by omega) respFree_false
          (lookup_cons_free (fun y hy hne => h y (by simp [occurs_free, hy, hne])) _)]
    all_goals
      try simp at hn
      simp (disch := free_disch) only [safeE, h1, hT, hE', hAll, hSeq]

/-- Whether an expression is known not to get stuck is the same in two contexts where its free
variables look up to the same types, where what `safeE` is told of the operations that may get
stuck only looks up their free variables. -/
theorem safeE_congr_free {E : Risks} (hE : RespFree E) {Γ1 Γ2 : List (Id × Ty)} {e : Expr}
    (h : ∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) (Φ : List (Expr × Bool)) :
    safeE D S E Φ Γ1 e = safeE D S E Φ Γ2 e :=
  safeE_congr_free_n _ e (Nat.lt_succ_self _) hE h Φ

/-- `safeE_congr_free`, for lists. -/
theorem safeAllE_congr_free {E : Risks} (hE : RespFree E) {Γ1 Γ2 : List (Id × Ty)} :
    ∀ {es : List Expr}, (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
      ∀ Φ : List (Expr × Bool), safeAllE D S E Φ Γ1 es = safeAllE D S E Φ Γ2 es
  | [], _, _ => by simp only [safeAllE]
  | e :: es, h, Φ => by
    simp only [safeAllE,
      safeE_congr_free hE (e := e) (fun y hy => h y (by simp [occurs_free_exprs, hy])) Φ,
      safeAllE_congr_free hE (es := es) (fun y hy => h y (by simp [occurs_free_exprs, hy])) Φ]

/-- `safeE_congr_free`, for the operands of a conjunction or a disjunction. -/
theorem safeSeqE_congr_free {E : Risks} (hE : RespFree E) {Γ1 Γ2 : List (Id × Ty)} (r : Bool) :
    ∀ {es : List Expr}, (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
      ∀ Φ : List (Expr × Bool), safeSeqE D S E r Φ Γ1 es = safeSeqE D S E r Φ Γ2 es
  | [], _, _ => by simp only [safeSeqE]
  | e :: es, h, Φ => by
    simp only [safeSeqE,
      safeE_congr_free hE (e := e) (fun y hy => h y (by simp [occurs_free_exprs, hy])) Φ,
      safeSeqE_congr_free hE r (es := es) (fun y hy => h y (by simp [occurs_free_exprs, hy]))]

/-- `safeE_congr_free`, for `safeP`. -/
theorem safeP_congr_free {Γ1 Γ2 : List (Id × Ty)} {e : Expr}
    (h : ∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) (Φ : List (Expr × Bool)) :
    safeP D S Φ Γ1 e = safeP D S Φ Γ2 e :=
  safeE_congr_free respFree_false h Φ

/-- `safeE_congr_free`, for `safeB`. -/
theorem safeB_congr_free {Γ1 Γ2 : List (Id × Ty)} {e : Expr}
    (h : ∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) :
    safeB D S Γ1 e = safeB D S Γ2 e :=
  safeP_congr_free h []

/-- `safeE_congr_free`, for `trackB`. -/
theorem trackB_congr_free {Γ1 Γ2 : List (Id × Ty)} {e : Expr}
    (h : ∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) :
    trackB D S Γ1 e = trackB D S Γ2 e := by
  cases e
  case Forall ps q =>
    exact safeB_congr_free (lookup_append_free _ (fun y hy hn => h y (occurs_free_forall hy hn)))
  all_goals rfl

/-- `infer_congr_free`, for `inferForall`, given it for the expressions smaller than `n`. -/
theorem inferForall_congr_free_of {n : Nat}
    (ih : ∀ e', sizeOf e' < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
      (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) → infer D S Γ1 e' = infer D S Γ2 e')
    {Γ1 Γ2 : List (Id × Ty)} {p : Expr} (hp : sizeOf p < n)
    (h : ∀ y, occurs_free y p = true → Γ1.lookup y = Γ2.lookup y) :
    inferForall D S Γ1 p = inferForall D S Γ2 p := by
  cases p
  case Forall ps q =>
    simp at hp
    have hq := lookup_append_free (paramPairs ps) (fun y hy hn => h y (occurs_free_forall hy hn))
    rcases ps with _ | ⟨⟨x, T⟩, _ | ⟨p, ps⟩⟩
    · simp only [inferForall]
      rw [ih q (by omega) hq, safeB_congr_free hq]
    · have hq' : ∀ y, occurs_free y q = true → ((x, T) :: Γ1).lookup y = ((x, T) :: Γ2).lookup y := hq
      simp only [inferForall]
      rw [ih q (by omega) hq', safeB_congr_free hq']
    · simp only [inferForall]
      rw [ih q (by omega) hq, safeB_congr_free hq]
  all_goals simp only [inferForall]

/-- `infer_congr_free`, for the expressions smaller than `n`. -/
theorem infer_congr_free_n : ∀ n (e : Expr), sizeOf e < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
    (∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) → infer D S Γ1 e = infer D S Γ2 e
  | 0, _, hn, _, _, _ => by omega
  | n + 1, e, hn, Γ1, Γ2, h => by
    have ih : ∀ e', sizeOf e' < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
        (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
          infer D S Γ1 e' = infer D S Γ2 e' :=
      fun e' he _ _ hl => infer_congr_free_n n e' he hl
    have h1 : ∀ e', sizeOf e' < n → (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        infer D S Γ1 e' = infer D S Γ2 e' := fun e' he hf => ih e' he hf
    have hAll : ∀ es : List Expr, sizeOf es < n →
        (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
        inferAll D S Γ1 es = inferAll D S Γ2 es := by
      intro es hes hf
      induction es with
      | nil => simp only [inferAll]
      | cons e es ihl =>
        simp at hes
        simp only [inferAll]
        rw [h1 e (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy])),
          ihl (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy]))]
    have hList : ∀ es : List Expr, sizeOf es < n →
        (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
        inferList D S Γ1 es = inferList D S Γ2 es := by
      intro es hes hf
      induction es with
      | nil => simp only [inferList]
      | cons e es ihl =>
        simp at hes
        simp only [inferList]
        rw [h1 e (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy])),
          ihl (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy]))]
    have hArgs : ∀ es : List Expr, sizeOf es < n →
        (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
        ∀ Ts, inferArgs D S Γ1 es Ts = inferArgs D S Γ2 es Ts := by
      intro es hes hf
      induction es with
      | nil => intro Ts; cases Ts <;> simp only [inferArgs]
      | cons e es ihl =>
        intro Ts
        simp at hes
        cases Ts
        · simp only [inferArgs]
        · simp only [inferArgs]
          rw [h1 e (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy])),
            ihl (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy]))]
    have hF : ∀ p, sizeOf p < n → (∀ y, occurs_free y p = true → Γ1.lookup y = Γ2.lookup y) →
        inferForall D S Γ1 p = inferForall D S Γ2 p :=
      fun _ hp hf => inferForall_congr_free_of ih hp hf
    have hTr : ∀ p, (∀ y, occurs_free y p = true → Γ1.lookup y = Γ2.lookup y) →
        trackB D S Γ1 p = trackB D S Γ2 p := fun _ hf => trackB_congr_free hf
    cases e
    case Variable x => simp only [infer, h x (by simp [occurs_free])]
    case Let x a b =>
      simp at hn
      have hb : ∀ T, infer D S ((x, T) :: Γ1) b = infer D S ((x, T) :: Γ2) b :=
        fun T => ih b (by omega)
          (lookup_cons_free (fun y hy hne => h y (by simp [occurs_free, hy, hne])) T)
      simp only [infer, h1 a (by omega) (fun y hy => h y (by simp [occurs_free, hy])), hb]
    case FunctionInvocation f tps args =>
      simp at hn
      cases tps <;> simp (disch := free_disch) only [infer, hArgs]
    case ADT c tps args =>
      simp at hn
      cases tps <;> simp (disch := free_disch) only [infer, hArgs]
    all_goals
      try simp at hn
      simp (disch := free_disch) only [infer, h1, hAll, hList, hArgs, hF, hTr]

/-- The kind that the check infers of an expression is the same in two contexts where its free
variables look up to the same types. -/
theorem infer_congr_free {Γ1 Γ2 : List (Id × Ty)} {e : Expr}
    (h : ∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) :
    infer D S Γ1 e = infer D S Γ2 e :=
  infer_congr_free_n _ e (Nat.lt_succ_self _) h

/-- `infer_congr_free`, for `inferAll`. -/
theorem inferAll_congr_free {Γ1 Γ2 : List (Id × Ty)} : ∀ {es : List Expr},
    (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
      inferAll D S Γ1 es = inferAll D S Γ2 es
  | [], _ => by simp only [inferAll]
  | e :: es, h => by
    simp only [inferAll, infer_congr_free (e := e) (fun y hy => h y (by simp [occurs_free_exprs, hy])),
      inferAll_congr_free (es := es) (fun y hy => h y (by simp [occurs_free_exprs, hy]))]

/-- `infer_congr_free`, for `inferList`. -/
theorem inferList_congr_free {Γ1 Γ2 : List (Id × Ty)} : ∀ {es : List Expr},
    (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
      inferList D S Γ1 es = inferList D S Γ2 es
  | [], _ => by simp only [inferList]
  | e :: es, h => by
    simp only [inferList, infer_congr_free (e := e) (fun y hy => h y (by simp [occurs_free_exprs, hy])),
      inferList_congr_free (es := es) (fun y hy => h y (by simp [occurs_free_exprs, hy]))]

/-- `infer_congr_free`, for `inferArgs`. -/
theorem inferArgs_congr_free {Γ1 Γ2 : List (Id × Ty)} : ∀ {es : List Expr},
    (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
      ∀ Ts : List Ty, inferArgs D S Γ1 es Ts = inferArgs D S Γ2 es Ts
  | [], _, [] | [], _, _ :: _ | _ :: _, _, [] => by simp only [inferArgs]
  | e :: es, h, _ :: Ts => by
    simp only [inferArgs, infer_congr_free (e := e) (fun y hy => h y (by simp [occurs_free_exprs, hy])),
      inferArgs_congr_free (es := es) (fun y hy => h y (by simp [occurs_free_exprs, hy])) Ts]

/-- `infer_congr_free`, for `inferForall`. -/
theorem inferForall_congr_free {Γ1 Γ2 : List (Id × Ty)} {p : Expr}
    (h : ∀ y, occurs_free y p = true → Γ1.lookup y = Γ2.lookup y) :
    inferForall D S Γ1 p = inferForall D S Γ2 p :=
  inferForall_congr_free_of (n := sizeOf p + 1) (fun _ _ _ _ hf => infer_congr_free hf)
    (Nat.lt_succ_self _) h

/-- `trM_congr_free`, for the expressions smaller than `n`. -/
theorem trM_congr_free_n : ∀ n (e : Expr), sizeOf e < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
    (∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) → trM D S Γ1 e = trM D S Γ2 e
  | 0, _, hn, _, _, _ => by omega
  | n + 1, e, hn, Γ1, Γ2, h => by
    have ih : ∀ e', sizeOf e' < n → ∀ {Γ1 Γ2 : List (Id × Ty)},
        (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
          trM D S Γ1 e' = trM D S Γ2 e' :=
      fun e' he _ _ hl => trM_congr_free_n n e' he hl
    have h1 : ∀ e', sizeOf e' < n → (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        trM D S Γ1 e' = trM D S Γ2 e' := fun e' he hf => ih e' he hf
    have hL : ∀ es : List Expr, sizeOf es < n →
        (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
        trsM D S Γ1 es = trsM D S Γ2 es := by
      intro es hes hf
      induction es with
      | nil => simp only [trsM]
      | cons e es ihl =>
        simp at hes
        simp only [trsM]
        rw [h1 e (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy])),
          ihl (by omega) (fun y hy => hf y (by simp [occurs_free_exprs, hy]))]
    have hT : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        tyE D S Γ1 e' = tyE D S Γ2 e' := fun _ hf => tyE_congr_free hf
    have hTs : ∀ es, (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
        tyEs D S Γ1 es = tyEs D S Γ2 es := fun _ hf => tyEs_congr_free hf
    have hB : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        isBv D S Γ1 e' = isBv D S Γ2 e' := fun _ hf => isBv_congr_free hf
    have hSg : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        isSigned D S Γ1 e' = isSigned D S Γ2 e' := fun _ hf => isSigned_congr_free hf
    have hW : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        width D S Γ1 e' = width D S Γ2 e' := fun _ hf => width_congr_free hf
    have hR : ∀ e', (∀ y, occurs_free y e' = true → Γ1.lookup y = Γ2.lookup y) →
        isReal D S Γ1 e' = isReal D S Γ2 e' := fun _ hf => isReal_congr_free hf
    cases e
    case Variable x => simp only [trM, h x (by simp [occurs_free])]
    case Let x v b =>
      simp at hn
      have hb : ∀ T, trM D S ((x, T) :: Γ1) b = trM D S ((x, T) :: Γ2) b :=
        fun T => ih b (by omega)
          (lookup_cons_free (fun y hy hne => h y (by simp [occurs_free, hy, hne])) T)
      simp only [trM, h1 v (by omega) (fun y hy => h y (by simp [occurs_free, hy])),
        hT v (fun y hy => h y (by simp [occurs_free, hy])), hb]
    case Forall ps q =>
      simp at hn
      simp only [trM]
      rw [ih q (by omega)
        (lookup_append_free _ (fun y hy hn => h y (occurs_free_forall hy hn)))]
    all_goals
      try simp at hn
      simp (disch := free_disch) only [trM, h1, hL, hT, hTs, hB, hSg, hW, hR]

/-- The term that Inox prints of an expression is the same in two contexts where its free
variables look up to the same types. -/
theorem trM_congr_free {Γ1 Γ2 : List (Id × Ty)} {e : Expr}
    (h : ∀ y, occurs_free y e = true → Γ1.lookup y = Γ2.lookup y) :
    trM D S Γ1 e = trM D S Γ2 e :=
  trM_congr_free_n _ e (Nat.lt_succ_self _) h

/-- `trM_congr_free`, for lists. -/
theorem trsM_congr_free {Γ1 Γ2 : List (Id × Ty)} : ∀ {es : List Expr},
    (∀ y, occurs_free_exprs y es = true → Γ1.lookup y = Γ2.lookup y) →
      trsM D S Γ1 es = trsM D S Γ2 es
  | [], _ => by simp only [trsM]
  | e :: es, h => by
    simp only [trsM, trM_congr_free (e := e) (fun y hy => h y (by simp [occurs_free_exprs, hy])),
      trsM_congr_free (es := es) (fun y hy => h y (by simp [occurs_free_exprs, hy]))]

end Inox.Bridge
