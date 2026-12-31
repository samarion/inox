/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Check
public import Inox.Lowered.SubstA
import all Inox.Semantics

@[expose] public section

/-!
# The types that the check infers, under substitutions

Where a variable `z` is substituted by an expression `r` in an expression without binders
(`Simplified.substW false`), the type that the check infers (`infer`) of the result in `Γ` is that
of the expression in `Γ'`, where `Γ'` gives `z` the type of `r` in `Γ` (none where `r` has none)
and the other variables their types in `Γ` (`infer_substW`, and `inferL_substW`, `allT_substW` and
`allP_substW` for lists), for a table whose templates type no expression (`K.exp`) and an `r` that
isn't an error. The same holds of chains of substitutions, as `Joined.readNamed` applies them
(`infer_substChain`).

The check infers the type of an expression without binders from the types of all its
subexpressions, except for the branches of a conditional that are errors: where `r` has no type,
the substitution changes nothing in an expression that has a type after it (`substW_untyped`), and
where it changes something, `r` has a type (`infer_of_substW_ne`).
-/

namespace Inox.Quotient

open Inox.Semantics
open Inox.Simplified (substW substPair)

set_option linter.internalConstructors false

section
variable {K : Table} (hK : ∀ Γ e, K.exp Γ e = none) {z : Id} {r : Expr} {Γ Γ' : List (Id × ST)}

/-- `inferL`, given what `infer` does of each expression of a list. -/
theorem inferL_substW {n : Nat}
    (ih : ∀ e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' = infer K Γ' w e) :
    ∀ es es', es.mapM (substW false z r n) = some es' → ∀ w, inferL K Γ w es' = inferL K Γ' w es
  | [], es', h, w => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp only [inferL]
  | a :: as, es', h, w => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    simp only [inferL, ih a a' ha w, inferL_substW ih as as' has w]

/-- `allT`, given what `infer` does of each expression of a list. -/
theorem allT_substW {n : Nat}
    (ih : ∀ e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' = infer K Γ' w e) :
    ∀ es es', es.mapM (substW false z r n) = some es' → ∀ p, allT K Γ p es' = allT K Γ' p es
  | [], es', h, p => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp only [allT]
  | a :: as, es', h, p => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    simp only [allT, ih a a' ha false, allT_substW ih as as' has p]

/-- `allP`, given what `infer` does of each expression of a list of pairs. -/
theorem allP_substW {n : Nat}
    (ih : ∀ e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' = infer K Γ' w e) :
    ∀ ps ps', ps.mapM (substPair (substW false z r n)) = some ps' → ∀ T U,
      allP K Γ T U ps' = allP K Γ' T U ps
  | [], ps', h, T, U => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp only [allP]
  | .ExprPair a b :: ps, ps', h, T, U => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨q, hq, ps'', hps, rfl⟩ := h
    simp only [substPair] at hq
    split at hq
    · next a' b' ha hb =>
      cases hq
      simp only [allP, ih a a' ha false, ih b b' hb false, allP_substW ih ps ps'' hps T U]
    · cases hq

/-- An expression is an error where it is one after the substitution of `r` (which isn't one). -/
theorem substW_isErr (hr : isErr r = false) :
    ∀ {n e e'}, substW false z r n e = some e' → isErr e' = isErr e
  | 0, _, _, h => by simp [substW] at h
  | n + 1, e, e', h => by
    cases e <;> simp only [substW, Option.map_eq_some_iff] at h
    all_goals
      repeat (first
        | (obtain ⟨_, _, rfl⟩ := h)
        | (split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h))
    all_goals try rfl
    case Variable y => split <;> simp_all [isErr]

include hK in
/-- The type that the check infers of `e` where `z` is `r`, in `Γ`, is that of `e` in `Γ'`, where
`z` has the type of `r` in `Γ` (with or without asking for a representation) and the other
variables have their types in `Γ`. -/
theorem infer_substW (hr : isErr r = false) (hz : look Γ' z = infer K Γ false r) (hw : infer K Γ true r = infer K Γ false r)
    (hl : ∀ y, y ≠ z → look Γ' y = look Γ y) :
    ∀ n e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' = infer K Γ' w e
  | 0, _, _, h, _ => by simp [substW] at h
  | n + 1, e, e', h, w => by
    have ih := infer_substW hr hz hw hl n
    have ihL := inferL_substW ih
    have ihT := allT_substW ih
    have ihP := allP_substW ih
    cases e <;> simp only [substW, Option.map_eq_some_iff, Bool.false_and,
      Bool.false_eq_true, ite_false, reduceCtorEq] at h
    case Variable y =>
      simp only [Option.some.injEq] at h
      subst h
      by_cases hy : y = z
      · subst hy
        simp only [ite_true]
        rw [infer.eq_def K Γ' w (.Variable y)]
        simp only [hK]
        rw [hz]
        cases w
        · rfl
        · exact hw
      · simp only [hy, ite_false]
        unfold infer
        simp only [hK, hl y hy]
    all_goals
      repeat (first
        | (obtain ⟨_, _, rfl⟩ := h)
        | (split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h))
    all_goals
      unfold infer
      simp (disch := assumption) only [hK, ih, ihL, ihT, ihP, substW_isErr hr]

/-- `inferL` where substituting changes nothing in the expressions that have types. -/
theorem inferL_untyped {n : Nat}
    (ih : ∀ e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' ≠ none → e' = e) :
    ∀ es es', es.mapM (substW false z r n) = some es' → ∀ w, inferL K Γ w es' ≠ none → es' = es
  | [], es', h, w, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    exact h.symm
  | a :: as, es', h, w, ht => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    simp only [inferL] at ht
    split at ht
    · next T Ts hT hTs =>
      rw [ih a a' ha w (by simp [hT]), inferL_untyped ih as as' has w (by simp [hTs])]
    · exact absurd rfl ht

/-- `allT` where substituting changes nothing in the expressions that have types. -/
theorem allT_untyped {n : Nat}
    (ih : ∀ e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' ≠ none → e' = e)
    {p : Option ST → Bool} (hp : p none = false) :
    ∀ es es', es.mapM (substW false z r n) = some es' → allT K Γ p es' = true → es' = es
  | [], es', h, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    exact h.symm
  | a :: as, es', h, ht => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    simp only [allT, Bool.and_eq_true] at ht
    rw [ih a a' ha false (fun hn => by simp [hn, hp] at ht), allT_untyped ih hp as as' has ht.2]

/-- `allP` where substituting changes nothing in the expressions that have types. -/
theorem allP_untyped {n : Nat}
    (ih : ∀ e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' ≠ none → e' = e) :
    ∀ ps ps', ps.mapM (substPair (substW false z r n)) = some ps' → ∀ T U,
      allP K Γ T U ps' = true → ps' = ps
  | [], ps', h, _, _, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    exact h.symm
  | .ExprPair a b :: ps, ps', h, T, U, ht => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨q, hq, ps'', hps, rfl⟩ := h
    simp only [substPair] at hq
    split at hq
    · next a' b' ha hb =>
      cases hq
      simp only [allP, Bool.and_eq_true] at ht
      rw [ih a a' ha false (fun hn => by simp [hn, isT] at ht),
        ih b b' hb false (fun hn => by simp [hn, isT] at ht), allP_untyped ih ps ps'' hps T U ht.2]
    · cases hq

/-- An expression that is an error after the substitution of `r` (which isn't one) was one before. -/
theorem substW_err (hr : isErr r = false) {n : Nat} {e e' : Expr} (h : substW false z r n e = some e')
    (he : isErr e' = true) : e' = e := by
  have h2 := substW_isErr hr h
  rw [he] at h2
  cases e <;> simp [isErr] at h2
  cases e' <;> simp [isErr] at he
  cases n <;> simp [substW] at h ⊢

set_option linter.unusedSimpArgs false in
include hK in
/-- Where `r` has no type in `Γ` (and isn't an error), substituting `z` by `r` changes nothing in
an expression without binders that has a type after the substitution: the check infers the type
of an expression from the types of all its subexpressions, except for the branches of a
conditional that are errors. -/
theorem substW_untyped (hr : isErr r = false) (hr0 : ∀ w, infer K Γ w r = none) :
    ∀ n e e', substW false z r n e = some e' → ∀ w, infer K Γ w e' ≠ none → e' = e
  | 0, _, _, h, _, _ => by simp [substW] at h
  | n + 1, e, e', h, w, ht => by
    have ih := substW_untyped hr hr0 n
    have ihL := inferL_untyped ih
    cases e <;> simp only [substW, Option.map_eq_some_iff, Bool.false_and,
      Bool.false_eq_true, ite_false, reduceCtorEq] at h
    case Variable y =>
      simp only [Option.some.injEq] at h
      subst h
      split
      · next hy => subst hy; simp only [ite_true] at ht; exact absurd (hr0 w) ht
      · rfl
    all_goals
      repeat (first
        | (obtain ⟨_, _, rfl⟩ := h)
        | (split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; subst h))
    all_goals
      unfold infer at ht
      simp only [hK] at ht
    all_goals
      repeat' (split at ht)
    all_goals first
      | exact absurd rfl ht
      | (congr 1 <;> first
          | (apply substW_err hr <;> assumption)
          | (refine ih _ _ ?_ false ?_; assumption; intro hn; simp [hn, isT, isTruthy, baseOf, shOf, setOf, bagOf, mapOf, tupOf, op1T, op2T, op3T, bothT, callT, adtT, absT, lawT, propT, repOf, adtOf, inferL] at *; done)
          | (refine ih _ _ ?_ true ?_; assumption; intro hn; simp [hn, isT, isTruthy, baseOf, shOf, setOf, bagOf, mapOf, tupOf, op1T, op2T, op3T, bothT, callT, adtT, absT, lawT, propT, repOf, adtOf, inferL] at *; done)
          | (refine ih _ _ ?_ w ?_; assumption; intro hn; simp [hn, isT, isTruthy, baseOf, shOf, setOf, bagOf, mapOf, tupOf, op1T, op2T, op3T, bothT, callT, adtT, absT, lawT, propT, repOf, adtOf, inferL] at *)
          | (refine inferL_untyped ih _ _ ?_ false ?_; assumption; intro hn; simp [hn, isT, isTruthy, baseOf, shOf, setOf, bagOf, mapOf, tupOf, op1T, op2T, op3T, bothT, callT, adtT, absT, lawT, propT, repOf, adtOf, inferL] at *; done)
          | (refine inferL_untyped ih _ _ ?_ true ?_; assumption; intro hn; simp [hn, isT, isTruthy, baseOf, shOf, setOf, bagOf, mapOf, tupOf, op1T, op2T, op3T, bothT, callT, adtT, absT, lawT, propT, repOf, adtOf, inferL] at *; done)
          | (apply allT_untyped ih (p := isT _) rfl <;> assumption)
          | (refine allP_untyped ih _ _ ?_ _ _ ‹allP _ _ _ _ _ = true›; assumption)
          | (refine allP_untyped ih _ _ ?_ _ _ ((Bool.and_eq_true _ _).mp ‹(allP _ _ _ _ _ && _) = true›).1; assumption))

include hK in
/-- Where substituting `z` by `r` (which isn't an error) changes an expression without binders that
has a type after the substitution, `r` has a type. -/
theorem infer_of_substW_ne (hr : isErr r = false) (hw : infer K Γ true r = infer K Γ false r)
    {n : Nat} {e e' : Expr} (h : substW false z r n e = some e') (hne : e' ≠ e) {w : Bool} {U : ST}
    (ht : infer K Γ w e' = some U) : infer K Γ false r ≠ none := by
  intro h0
  have hr0 : ∀ w, infer K Γ w r = none := by
    intro w; cases w
    · exact h0
    · rw [hw]; exact h0
  exact hne (substW_untyped hK hr hr0 n e e' h w (by simp [ht]))

end

/-- `e` where each variable of `rs` is substituted in turn by its expression, as
`Joined.readNamed` substitutes the reads of `rs`. -/
def substChain : List (Id × Expr) → Expr → Option Expr
  | [], e => some e
  | (z, t) :: rs, e => (Inox.Simplified.subst z t 1000 e).bind (substChain rs)

/-- The contexts `Γ'` and `Γ` of the expressions before and after the substitutions of `rs`: each
variable of `rs` has, before its substitution, the type that its expression has after it. -/
def ChainCtx (K : Table) : List (Id × Expr) → List (Id × ST) → List (Id × ST) → Prop
  | [], Γ', Γ => Γ' = Γ
  | (z, t) :: rs, Γ', Γ => ∃ Γm, ChainCtx K rs Γm Γ ∧ look Γ' z = infer K Γm false t ∧
      isErr t = false ∧ infer K Γm true t = infer K Γm false t ∧ ∀ y, y ≠ z → look Γ' y = look Γm y

/-- `infer_substW` for a chain of substitutions. -/
theorem infer_substChain {K : Table} (hK : ∀ Γ e, K.exp Γ e = none) :
    ∀ (rs : List (Id × Expr)) (Γ' Γ : List (Id × ST)) (e e' : Expr), substChain rs e = some e' →
      ChainCtx K rs Γ' Γ → ∀ w, infer K Γ w e' = infer K Γ' w e
  | [], Γ', Γ, e, e', h, hc, w => by
    simp only [substChain, Option.some.injEq] at h
    simp only [ChainCtx] at hc
    subst h hc; rfl
  | (z, t) :: rs, Γ', Γ, e, e', h, hc, w => by
    simp only [substChain, Option.bind_eq_some_iff] at h
    obtain ⟨e1, h1, h2⟩ := h
    obtain ⟨Γm, hm, hz, hr, hw, hl⟩ := hc
    rw [infer_substChain hK rs Γm Γ e1 e' h2 hm w]
    exact infer_substW hK hr hz hw hl 1000 e e1 h1 w

end Inox.Quotient
