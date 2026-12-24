/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.GuardedLinked
public import Inox.Joined.InterpApply
public import Inox.Joined.ClosureSwap
import all Inox.Semantics

@[expose] public section

/-!
# The guarded interpretations keep the properties of the interpretations

`guardInterps C R0 Re is` replaces the bodies of the interpretations that `guardCheck` accepts by bodies that check
the refinements of their results (`guardWrap`). The functions, type arguments, types of the parameters and results
of the interpretations are kept, and the new bodies are pure where the old ones are, with the lambdas of the old
ones. So the guarded interpretations are of the declared types (`interpsDeclared_guardInterps`), fit the same
signatures (`sigsFit_guardInterps`), and are pure (`interpsPure_guardInterps`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-! ### The expressions that evaluation comes to are among the subexpressions -/

theorem anyL_of_mem {p : Expr → Bool} {q : Ty → Bool} : ∀ {es : List Expr} {a : Expr}, a ∈ es →
    anyE p q a = true → anyL p q es = true
  | e :: es, a, ha, h => by
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [anyL, h]
    · simp [anyL, anyL_of_mem ha h]

theorem anyPairs_of_mem {p : Expr → Bool} {q : Ty → Bool} : ∀ {es : List ExprPair} {a : Expr},
    a ∈ es.flatMap (fun | .ExprPair a b => [a, b]) → anyE p q a = true → anyPairs p q es = true
  | .ExprPair c d :: es, a, ha, h => by
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl) | ha
    · simp [anyPairs, h]
    · simp [anyPairs, h]
    · simp [anyPairs, anyPairs_of_mem ha h]

set_option linter.unusedTactic false in
/-- What `anyE` finds in an expression that evaluation comes to, it finds in the expression. -/
theorem anyE_kid {p : Expr → Bool} {q : Ty → Bool} {e a : Expr} (ha : a ∈ valKids e)
    (h : anyE p q a = true) : anyE p q e = true := by
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    simp only [anyE, Bool.or_eq_true] <;>
    first
    | exact .inr (anyL_of_mem ha h)
    | exact .inr (.inl (anyL_of_mem ha h))
    | simp [anyL_of_mem ha h]
    | simp [anyPairs_of_mem ha h]
    | exact .inr (.inr (anyL_of_mem ha h))
    | exact .inr (.inl (anyPairs_of_mem ha h))
    | exact .inr (.inl (.inl (anyPairs_of_mem ha h)))
    | exact .inr (anyPairs_of_mem ha h)
    | (rcases ha with rfl | ha
       · simp [h]
       · first
         | simp [anyL_of_mem ha h]
         | simp [anyPairs_of_mem ha h])
    | (rcases ha with rfl | rfl | rfl | rfl <;> simp [h])

/-- The evaluation of an expression of no lambdas comes to none. -/
theorem anyE_isLam_of_lamIn {q : Ty → Bool} {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param} {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) :
    anyE isLam q e = true := by
  induction h with
  | lam => simp [anyE, isLam]
  | kid ha _ ih => exact anyE_kid ha ih
  | letV _ _ ih => simp [anyE, ih]
  | letA _ ih => simp [anyE, ih]

/-- The lambdas that evaluation comes to read the program only through its constructors and sorts. -/
theorem lamIn_congr {P P' : Program} (hc : pCs P = pCs P') (hs : pSs P = pSs P')
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param}
    {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) : LamIn P' GT σ Γ e Δ ps b := by
  induction h with
  | lam => exact .lam
  | kid ha _ ih => exact .kid ha ih
  | letV ha _ ih => exact .letV (by rw [← hc, ← hs]; exact ha) ih
  | letA _ ih => exact .letA ih

theorem not_lamIn_variable {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {z : Id} {ps : List Param} {b : Expr} :
    ¬ LamIn P GT σ Γ (.Variable z) Δ ps b := fun h => by
  have := anyE_isLam_of_lamIn (q := fun _ => false) h
  simp [anyE, isLam] at this

/-- The lambdas that evaluating `letVars xs zs e` comes to are those of `e`, in a larger context. -/
theorem lamIn_letVars {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Δ : List (Id × Ty)}
    {ps : List Param} {b : Expr} : ∀ {xs zs : List Id} {Γ : List (Id × Ty)} {e : Expr},
    LamIn P GT σ Γ (letVars xs zs e) Δ ps b → ∃ Γ', LamIn P GT σ Γ' e Δ ps b
  | x :: xs, z :: zs, Γ, e, h => by
    simp only [letVars] at h
    cases h with
    | kid ha => simp [valKids] at ha
    | letV _ h => exact lamIn_letVars h
    | letA h => exact absurd h not_lamIn_variable
  | [], _, Γ, e, h => ⟨Γ, by simpa [letVars] using h⟩
  | _ :: _, [], Γ, e, h => ⟨Γ, by simpa [letVars] using h⟩

/-- The lambdas that evaluating `guardWrap` comes to are those of the body that it wraps, where the guard has no
lambdas. -/
theorem lamIn_guardWrap {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)}
    {ps' : List Param} {b' : Expr} {ps qs xs : List Id} {y y0 : Id} {c p : Expr}
    (hp : anyE isLam (fun _ => false) p = false) (h : LamIn P GT σ Γ (guardWrap ps qs xs y y0 c p) Δ ps' b') :
    ∃ Γ', LamIn P GT σ Γ' c Δ ps' b' := by
  simp only [guardWrap] at h
  cases h with
  | kid ha => simp [valKids] at ha
  | letA h => exact lamIn_letVars h
  | letV _ h =>
    obtain ⟨Γ', h⟩ := lamIn_letVars h
    simp only [guardBody] at h
    cases h with
    | kid ha => simp [valKids] at ha
    | letA h => exact absurd h not_lamIn_variable
    | letV _ h =>
      cases h with
      | kid ha hk =>
        simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha
        have := anyE_isLam_of_lamIn (q := fun _ => false) hk
        rcases ha with e | e | e <;> rw [e] at this
        · rw [hp] at this; cases this
        · simp [anyE, isLam] at this
        · simp [anyE, isLam] at this

/-! ### The shape of the guarded interpretations -/

section
variable {C : Coverage} {R0 Re : InputRead}

/-- A guarded interpretation is the interpretation, or the same function at the same type arguments and types, with a
body that wraps the original one in the check of the refinement that `guardCheck` accepts. -/
theorem guardInterp_cases (f : Id) (tps : List Ty) (qs : List Id) (pts : List Ty) (r : Ty) (c : Expr) :
    guardInterp C R0 Re (.Interpretation f tps qs pts r c) = .Interpretation f tps qs pts r c ∨
      ∃ T' y B q, unintTyOf Re f = some T' ∧ resTyOf T' = .RefinementType y B q ∧ tps = [] ∧
        guardCheck C R0 Re f = true ∧ qs.length = (refParams T').length ∧
        guardInterp C R0 Re (.Interpretation f tps qs pts r c) =
          .Interpretation f tps (freshNames (qs ++ refParams T' ++ [y]) qs.length) pts r
            (guardWrap qs (freshNames (qs ++ refParams T' ++ [y]) qs.length) (refParams T') y
              (freshAfter (qs ++ refParams T' ++ [y]) qs.length) c (resGuard R0 f)) := by
  simp only [guardInterp]
  split
  · next T' hT' =>
    split
    · next y B q hr =>
      split
      · next hg =>
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hg
        exact .inr ⟨T', y, B, q, hT', hr, hg.1.1, hg.1.2, hg.2, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

/-- The interpretations that `guardInterps` gives are of the functions, type arguments and types of interpretations
of `is`, with their bodies or the wrapped ones. -/
theorem mem_guardInterps {is : List Interpretation} {f : Id} {tps : List Ty} {qs' : List Id} {pts : List Ty}
    {r : Ty} {c' : Expr} (h : Interpretation.Interpretation f tps qs' pts r c' ∈ guardInterps C R0 Re is) :
    ∃ qs c, Interpretation.Interpretation f tps qs pts r c ∈ is ∧
      (c' = c ∨ ∃ T' y B q, unintTyOf Re f = some T' ∧ resTyOf T' = .RefinementType y B q ∧ tps = [] ∧
        guardCheck C R0 Re f = true ∧ qs.length = (refParams T').length ∧
        c' = guardWrap qs (freshNames (qs ++ refParams T' ++ [y]) qs.length) (refParams T') y
          (freshAfter (qs ++ refParams T' ++ [y]) qs.length) c (resGuard R0 f)) := by
  obtain ⟨i, hi, he⟩ := List.mem_map.1 h
  obtain ⟨g, us, qs, pts0, r0, c⟩ := i
  rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) g us qs pts0 r0 c with hg | ⟨T', y, B, q, hT', hr, hu, hk, hl, hg⟩
  · rw [hg] at he
    injection he with e1 e2 e3 e4 e5 e6
    subst e1 e2 e4 e5 e6
    exact ⟨qs, c, hi, .inl rfl⟩
  · rw [hg] at he
    injection he with e1 e2 e3 e4 e5 e6
    subst e1 e2 e4 e5 e6
    exact ⟨qs, c, hi, .inr ⟨T', y, B, q, hT', hr, hu, hk, hl, rfl⟩⟩

/-! ### Declared types, signatures and purity -/

/-- The guarded interpretations are of the declared types where the interpretations are. -/
theorem interpsDeclared_guardInterps {is : List Interpretation} (h : InterpsDeclared { R0 with interps := is }) :
    InterpsDeclared { R0 with interps := guardInterps C R0 Re is } := by
  intro f tps qs' pts r c' hm
  obtain ⟨qs, c, hi, -⟩ := mem_guardInterps hm
  exact h f tps qs pts r c hi

/-- The guarded interpretations fit the signatures that the interpretations fit. -/
theorem sigsFit_guardInterps {is : List Interpretation} (h : InputRead.SigsFit { R0 with interps := is }) :
    InputRead.SigsFit { R0 with interps := guardInterps C R0 Re is } := by
  obtain ⟨S, ⟨hS1, hS2⟩, hS3, hS4⟩ := h
  refine ⟨S, ⟨hS1, fun f us qs' pts r c' hm => ?_⟩, hS3, hS4⟩
  obtain ⟨qs, c, hi, -⟩ := mem_guardInterps (C := C) (R0 := R0) (Re := Re) (is := is) hm
  exact hS2 f us qs pts r c hi

/-- The guarded interpretations are pure where the interpretations are, with the lambdas of the interpretations, so
at declared types where these are. -/
theorem interpsPure_guardInterps {is : List Interpretation}
    (h : InterpsPure ({ R0 with interps := is } : InputRead).program) :
    InterpsPure ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program := by
  intro f tps qs' pts r c' hm
  obtain ⟨qs, c, hi, hc⟩ := mem_guardInterps (C := C) (R0 := R0) (Re := Re) (is := is) hm
  obtain ⟨hp, hl⟩ := h f tps qs pts r c hi
  have hl' : (∃ GT σ Γ Δ ps b, LamIn ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      GT σ Γ c Δ ps b) → declared_types (pSs ({ R0 with interps := is } : InputRead).program) (erase_all pts) = true :=
    fun ⟨GT, σ, Γ, Δ, ps, b, hb⟩ => hl ⟨GT, σ, Γ, Δ, ps, b, lamIn_congr (P := ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
      (P' := ({ R0 with interps := is } : InputRead).program) rfl rfl hb⟩
  rcases hc with rfl | ⟨T', y, B, q, hT', hr, -, hk, -, rfl⟩
  · exact ⟨hp, hl'⟩
  · obtain ⟨-, -, -, T, -, y1, B1, -, p1, -, -, -, hT, -, hr1, -, -, -, -, -, -, -, -, -, -, -, -, hla, -, -, hgt, -⟩ :=
      guardCheck_spec hk
    rw [resGuard_eq hT hr1]
    refine ⟨by rw [pure_guardWrap, Bool.and_eq_true]; exact ⟨hp, (guardTyped_spec hgt).1⟩, fun ⟨GT, σ, Γ, Δ, ps, b, hb⟩ => ?_⟩
    obtain ⟨Γ', hb⟩ := lamIn_guardWrap hla hb
    exact hl' ⟨GT, σ, Γ', Δ, ps, b, hb⟩

end

/-! ### Solutions across interpretations -/

theorem forall₂_imp_of_mem {α β : Type} {Rl Rr : α → β → Prop} {Q : β → Prop}
    (h : ∀ a b, Q b → Rl a b → Rr a b) : ∀ {l1 : List α} {l2 : List β}, List.Forall₂ Rl l1 l2 →
      (∀ b ∈ l2, Q b) → List.Forall₂ Rr l1 l2
  | _, _, .nil, _ => .nil
  | _, _, .cons hab hs, hq =>
    .cons (h _ _ (hq _ List.mem_cons_self) hab) (forall₂_imp_of_mem h hs fun b hb => hq b (List.mem_cons_of_mem _ hb))

/-- **Solutions across interpretations.** A solution of an input is one of the input with other
interpretations, where the typings of the variables are of the class and the queries hold alike. -/
theorem inputSolution_interps {O : Oracle} {R : InputRead} {is' : List Interpretation} {A A' : Ask}
    [hc : AdmitsCaptured A O R.program] [hc' : AdmitsCaptured A' O ({ R with interps := is' } : InputRead).program]
    (hH : InterpsHyps O R.funs R.ctors R.sorts R.interps is'
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions) A)
    (hTW : O.Answered)
    (hGT' : ∀ GT, GTOk ({ R with interps := is' } : InputRead).program GT → GTOk R.program GT)
    (hA' : ∀ T v, A' T v → A T v) {vs : List Value}
    (hty : ∀ T ∈ R.vars.map (fun p => R.tyOf p.1 p.2),
      TyC O R.program ({ R with interps := is' } : InputRead).program A (.Env [] (R.bindsOf vs)) T ∧
        tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase (Intended.resolveT [] T)) = true)
    (hq : ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∀ q ∈ R.query,
      (∃ n, ftruth noGraph O R.program n (.Env [] bs) q = .Ok true) →
        ∃ n, ftruth noGraph O ({ R with interps := is' } : InputRead).program n (.Env [] bs) q = .Ok true)
    (h : InputSolution O R vs) : InputSolution O { R with interps := is' } vs := by
  obtain ⟨hvs, bs, hbs, hQ⟩ := h
  have : AdmitsCaptured A O (.Program R.funs R.ctors R.sorts R.interps
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions)) := hc
  have : AdmitsCaptured A' O (.Program R.funs R.ctors R.sorts is'
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions)) := hc'
  have ht : ∀ T, TyC O R.program ({ R with interps := is' } : InputRead).program A (.Env [] (R.bindsOf vs)) T →
      tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase (Intended.resolveT [] T)) = true → ∀ v,
      O.has_type R.program (.Env [] (R.bindsOf vs)) v T = true →
      O.has_type ({ R with interps := is' } : InputRead).program (.Env [] (R.bindsOf vs)) v T = true :=
    fun T h1 h2 v h3 => has_type_interps (A' := A') hH hTW hGT' hA' h1 h2 h3
  refine ⟨forall₂_imp_of_mem (fun v T hT hv => ?_) hvs hty, bs, hbs, fun q hm => hq bs hbs q hm (hQ q hm)⟩
  rcases hv with ⟨h1, h2, h3⟩ | ⟨h2, h3⟩
  · exact .inl ⟨h1, ht T hT.1 hT.2 v h2, h3⟩
  · exact .inr ⟨ht T hT.1 hT.2 v h2, h3⟩

end Inox.BagInput
