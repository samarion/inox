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
of `is`, with their parameters and bodies or the wrapped ones. -/
theorem mem_guardInterps {is : List Interpretation} {f : Id} {tps : List Ty} {qs' : List Id} {pts : List Ty}
    {r : Ty} {c' : Expr} (h : Interpretation.Interpretation f tps qs' pts r c' ∈ guardInterps C R0 Re is) :
    ∃ qs c, Interpretation.Interpretation f tps qs pts r c ∈ is ∧
      guardInterp C R0 Re (.Interpretation f tps qs pts r c) = .Interpretation f tps qs' pts r c' ∧
      ((qs' = qs ∧ c' = c) ∨ ∃ T' y B q, unintTyOf Re f = some T' ∧ resTyOf T' = .RefinementType y B q ∧ tps = [] ∧
        guardCheck C R0 Re f = true ∧ qs.length = (refParams T').length ∧
        qs' = freshNames (qs ++ refParams T' ++ [y]) qs.length ∧
        c' = guardWrap qs (freshNames (qs ++ refParams T' ++ [y]) qs.length) (refParams T') y
          (freshAfter (qs ++ refParams T' ++ [y]) qs.length) c (resGuard R0 f)) := by
  obtain ⟨i, hi, he⟩ := List.mem_map.1 h
  obtain ⟨g, us, qs, pts0, r0, c⟩ := i
  rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) g us qs pts0 r0 c with hg | ⟨T', y, B, q, hT', hr, hu, hk, hl, hg⟩
  · have he' := he
    rw [hg] at he'
    injection he' with e1 e2 e3 e4 e5 e6
    subst e1 e2 e3 e4 e5 e6
    exact ⟨qs, c, hi, he, .inl ⟨rfl, rfl⟩⟩
  · have he' := he
    rw [hg] at he'
    injection he' with e1 e2 e3 e4 e5 e6
    subst e1 e2 e4 e5
    exact ⟨qs, c, hi, he, .inr ⟨T', y, B, q, hT', hr, hu, hk, hl, e3.symm, e6.symm⟩⟩

/-! ### Declared types, signatures and purity -/

/-- The guarded interpretations are of the declared types where the interpretations are. -/
theorem interpsDeclared_guardInterps {is : List Interpretation} (h : InterpsDeclared { R0 with interps := is }) :
    InterpsDeclared { R0 with interps := guardInterps C R0 Re is } := by
  intro f tps qs' pts r c' hm
  obtain ⟨qs, c, hi, -, -⟩ := mem_guardInterps hm
  exact h f tps qs pts r c hi

/-- The guarded interpretations fit the signatures that the interpretations fit. -/
theorem sigsFit_guardInterps {is : List Interpretation} (h : InputRead.SigsFit { R0 with interps := is }) :
    InputRead.SigsFit { R0 with interps := guardInterps C R0 Re is } := by
  obtain ⟨S, ⟨hS1, hS2⟩, hS3, hS4⟩ := h
  refine ⟨S, ⟨hS1, fun f us qs' pts r c' hm => ?_⟩, hS3, hS4⟩
  obtain ⟨qs, c, hi, -, -⟩ := mem_guardInterps (C := C) (R0 := R0) (Re := Re) (is := is) hm
  exact hS2 f us qs pts r c hi

/-- The guarded interpretations are pure where the interpretations are, with the lambdas of the interpretations, so
at declared types where these are. -/
theorem interpsPure_guardInterps {is : List Interpretation}
    (h : InterpsPure ({ R0 with interps := is } : InputRead).program) :
    InterpsPure ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program := by
  intro f tps qs' pts r c' hm
  obtain ⟨qs, c, hi, -, hc⟩ := mem_guardInterps (C := C) (R0 := R0) (Re := Re) (is := is) hm
  obtain ⟨hp, hl⟩ := h f tps qs pts r c hi
  have hl' : (∃ GT σ Γ Δ ps b, LamIn ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      GT σ Γ c Δ ps b) → declared_types (pSs ({ R0 with interps := is } : InputRead).program) (erase_all pts) = true :=
    fun ⟨GT, σ, Γ, Δ, ps, b, hb⟩ => hl ⟨GT, σ, Γ, Δ, ps, b, lamIn_congr (P := ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
      (P' := ({ R0 with interps := is } : InputRead).program) rfl rfl hb⟩
  rcases hc with ⟨-, rfl⟩ | ⟨T', y, B, q, hT', hr, -, hk, -, -, rfl⟩
  · exact ⟨hp, hl'⟩
  · obtain ⟨-, -, -, T, -, y1, B1, -, p1, -, -, -, hT, -, hr1, -, -, -, -, -, -, -, -, -, -, -, -, hla, -, -, hgt, -⟩ :=
      guardCheck_spec hk
    rw [resGuard_eq hT hr1]
    refine ⟨by rw [pure_guardWrap, Bool.and_eq_true]; exact ⟨hp, (guardTyped_spec hgt).1⟩, fun ⟨GT, σ, Γ, Δ, ps, b, hb⟩ => ?_⟩
    obtain ⟨Γ', hb⟩ := lamIn_guardWrap hla hb
    exact hl' ⟨GT, σ, Γ', Δ, ps, b, hb⟩

end

/-! ### The results of the guarded interpretations -/

/-- **The results of a guarded interpretation are of the type of its result**, refinement included, at all the
arguments of the types of its parameters without their refinements, where it is a function value of its type. -/
theorem resultsRefined_guardInterp {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {C : Coverage} {R0 Re R : InputRead}
    (hcs : R.ctors = R0.ctors) (hss : R.sorts = R0.sorts) {f : Id} {qs : List Id} {c : Expr} {T' : Ty} {y : Id}
    (hk : guardCheck C R0 Re f = true) (hT' : unintTyOf Re f = some T') {B0 : Ty} {q0 : Expr}
    (hr : resTyOf T' = .RefinementType y B0 q0) (hl : qs.length = (refParams T').length) {T : Ty}
    (hT : unintTyOf R0 f = some T)
    (hv : FunTyped O R T (interpClosure T (freshNames (qs ++ refParams T' ++ [y]) qs.length)
      (guardWrap qs (freshNames (qs ++ refParams T' ++ [y]) qs.length) (refParams T') y
        (freshAfter (qs ++ refParams T' ++ [y]) qs.length) c (resGuard R0 f)))) :
    ResultsRefined O R T (interpClosure T (freshNames (qs ++ refParams T' ++ [y]) qs.length)
      (guardWrap qs (freshNames (qs ++ refParams T' ++ [y]) qs.length) (refParams T') y
        (freshAfter (qs ++ refParams T' ++ [y]) qs.length) c (resGuard R0 f))) := by
  obtain ⟨-, -, -, T1, T2, y1, B1, B2, p1, p2, -, -, hT1, hT2, hr1, hr2, -, hA, -, hxs, -, hB, -, -, hf, -, -, -, -, -, -, -⟩ :=
    guardCheck_spec hk
  have e1 : T1 = T := Option.some.inj (hT1.symm.trans hT)
  have e2 : T2 = T' := Option.some.inj (hT2.symm.trans hT')
  rw [e2, hr] at hr2
  injection hr2 with ey
  rw [e1] at hr1 hA hxs hf
  rw [e2] at hxs
  subst ey
  rw [resGuard_eq hT hr1] at hv ⊢
  rw [hxs] at hv ⊢ hl
  have hres : resultTy T = .RefinementType y B1 p1 := by
    cases T <;> exact hr1
  have hB' : argTyOk R.ctors R.sorts B1 = true := by rw [hcs, hss]; exact hB
  exact resultsRefined_guardWrap hO hTW hA hres (param_ids_interpParams _ _) (freshNames_nodup _ _)
    (freshNames_length _ _).symm (by rw [freshNames_length]; exact hl.symm)
    (fun x hx hm => freshNames_not_mem hm (List.mem_append_left _ (List.mem_append_left _ hx)))
    (fun x hx hm => freshNames_not_mem hm (List.mem_append_left _ (List.mem_append_right _ hx)))
    (freshAfter_not_mem_names _ _)
    (fun hm => freshAfter_not_mem _ _ (List.mem_append_left _ (List.mem_append_right _ hm)))
    (fun z hz => hf z (fvE_sound _ hz)) hB' hv

/-! ### The typings of the guarded interpretations -/

/-- The erased types of the parameters of a type of functions, dependent or not. -/
def argTysE : Ty → List Ty
  | .FunctionType ts _ => erase_all (Intended.resolveA [] ts)
  | .PiType ps _ => erase_params (Intended.resolveP [] ps)
  | _ => []

theorem interpParams_types : ∀ {qs qs' : List Id} (Ts : List Ty), qs.length = qs'.length →
    param_types (interpParams qs Ts) = param_types (interpParams qs' Ts)
  | [], [], _, _ => rfl
  | _ :: qs, _ :: qs', [], h => by
    simp only [interpParams, param_types, interpParams_types (qs := qs) (qs' := qs') [] (by simpa using h)]
  | _ :: qs, _ :: qs', _ :: Ts, h => by
    simp only [interpParams, param_types, interpParams_types (qs := qs) (qs' := qs') Ts (by simpa using h)]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- **The guarded interpretations are typed** where the interpretations are: the typings of the closures of the
interpretations carry to those of the guarded ones, which have their results at the arguments of the erased types of
the parameters (`has_type_swap_fn`, `has_type_swap_pi`), and the guarded ones have the refinements of their results
(`resultsRefined_guardInterp`). The contracts, the class of the types of the functions, the agreement of the results of
the closures, their admission and the refined results of the interpretations that `guardCheck` doesn't guard are
asked of the programs of the interpretations and of the guarded ones. -/
theorem interpsTyped_guardInterps {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {C : Coverage}
    {R0 Re : InputRead} {is : List Interpretation} {A : Ask}
    [KeepsAdmitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program]
    (hH : InterpsHyps O R0.funs R0.ctors R0.sorts is (guardInterps C R0 Re is)
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions) A)
    (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hC' : InputRead.ContractsHold O { R0 with interps := guardInterps C R0 Re is })
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (hcl : ∀ f tparams T tps qs pts r c, (f, tparams, T) ∈ R0.unintTys →
      Interpretation.Interpretation f tps qs pts r c ∈ is → tparams.length = tps.length →
      ∀ qs' c', guardInterp C R0 Re (.Interpretation f tps qs pts r c) = .Interpretation f tps qs' pts r c' →
        TyC O ({ R0 with interps := is } : InputRead).program
          ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program A (.Env [] [])
          (tyAt (tparams.zip tps) T) ∧
        AppAgree O A ({ R0 with interps := is } : InputRead).program
          ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (argTysE (tyAt (tparams.zip tps) T))
          (interpClosure (tyAt (tparams.zip tps) T) qs c) (interpClosure (tyAt (tparams.zip tps) T) qs' c') ∧
        AppTyped O A ({ R0 with interps := is } : InputRead).program (argTysE (tyAt (tparams.zip tps) T))
          (erase (Intended.resolveT [] (resultTy (tyAt (tparams.zip tps) T))))
          (interpClosure (tyAt (tparams.zip tps) T) qs c) ∧
        admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
          (O.resolve [] (tyAt (tparams.zip tps) T)) (interpClosure (tyAt (tparams.zip tps) T) qs' c') = true ∧
        (R0.total = true → c' = c →
          ResultsRefined O { R0 with interps := guardInterps C R0 Re is } (tyAt (tparams.zip tps) T)
            (interpClosure (tyAt (tparams.zip tps) T) qs c))) :
    InputRead.InterpsTyped O { R0 with interps := guardInterps C R0 Re is } := by
  refine ⟨hC', fun f T hf => ?_, fun f tparams T hf tps qs' pts r c' hm hl => ?_⟩
  · obtain ⟨ps, pts, r, b, hb⟩ := hit.2.1 f T hf
    have hb' := List.mem_map_of_mem (f := guardInterp C R0 Re) hb
    rcases guardInterp_cases (C := C) (R0 := R0) (Re := Re) f [] ps pts r b with hg | ⟨_, _, _, _, -, -, -, -, -, hg⟩
    · rw [hg] at hb'; exact ⟨_, _, _, _, hb'⟩
    · rw [hg] at hb'; exact ⟨_, _, _, _, hb'⟩
  obtain ⟨qs, c, hi, hg, hc⟩ := mem_guardInterps hm
  have ht := hit.2.2 f tparams T hf tps qs pts r c hi hl
  obtain ⟨hty, hap, hapt, hadm, hRR⟩ := hcl f tparams T tps qs pts r c hf hi hl qs' c' hg
  dsimp only at ht ⊢
  have hlen : qs.length = qs'.length := by
    rcases hc with ⟨rfl, -⟩ | ⟨-, -, -, -, -, -, -, -, -, rfl, -⟩
    · rfl
    · exact (freshNames_length _ _).symm
  obtain ⟨hF, hT, -⟩ := ht
  have hA : isArrow (tyAt (tparams.zip tps) T) = true := by
    have h2 := hF.2
    revert h2
    cases tyAt (tparams.zip tps) T <;> simp [isArrow]
  have hty' : O.has_type ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (.Env [] [])
      (interpClosure (tyAt (tparams.zip tps) T) qs' c') (tyAt (tparams.zip tps) T) = true := by
    generalize tyAt (tparams.zip tps) T = T' at hT hty hap hapt hadm hA ⊢
    cases T' with
    | FunctionType ts t =>
      exact has_type_swap_fn hH hTW hT hty (by simp only [interpParams_types _ hlen.symm]) hap hapt hadm
    | «PiType» ps t =>
      exact has_type_swap_pi hH hTW hT hty (by simp only [interpParams_types _ hlen.symm]) hap hapt hadm
    | _ => simp [isArrow] at hA
  have hF' := funTyped_of_has_type hO hTW hA hty'
  refine ⟨hF', hty', fun htot => ?_⟩
  rcases hc with ⟨rfl, rfl⟩ | ⟨T'', y, B, q, hT'', hr, rfl, hk, hlq, rfl, rfl⟩
  · exact hRR htot rfl
  · have h0 : tparams = [] := List.eq_nil_of_length_eq_zero hl
    subst h0
    simp only [List.zip_nil_left, tyAt_nil] at hF' ⊢
    exact resultsRefined_guardInterp (C := C) (R0 := R0) (Re := Re) (R := { R0 with interps := guardInterps C R0 Re is })
      hO hTW rfl rfl hk hT'' hr hlq
      (hU f T hf) hF'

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

/-! ### The transfer to the guarded interpretations -/

/-- **The guarded interpretations keep what the checker asks of the interpretations**, with the same oracle: they
are of the declared types, pure, fit the signatures and are typed, and the solutions of the input with the
interpretations are solutions with the guarded ones. This is all of `GuardTransfer` at `O' = O` but the facts of the
oracle. It asks, of the programs with the interpretations and with the guarded ones, the hypotheses of the moves of
typings across interpretations (`hH`, `hGT'`, `hA'`), the contracts in the guarded program, the class of the types of
the functions and of the variables, the agreement of the closures of the interpretations and of the guarded ones, their
admission, the refined results of the interpretations that `guardCheck` doesn't guard, and the truth of the queries
across the interpretations. -/
theorem guardTransfer_parts {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {C : Coverage} {R0 Re : InputRead}
    {is : List Interpretation} {A A' : Ask}
    [KeepsAdmitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program]
    [AdmitsCaptured A O ({ R0 with interps := is } : InputRead).program]
    [AdmitsCaptured A' O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program]
    (hid : InterpsDeclared { R0 with interps := is })
    (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hH : InterpsHyps O R0.funs R0.ctors R0.sorts is (guardInterps C R0 Re is)
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions) A)
    (hGT' : ∀ GT, GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT →
      GTOk ({ R0 with interps := is } : InputRead).program GT)
    (hA' : ∀ T v, A' T v → A T v)
    (hC' : InputRead.ContractsHold O { R0 with interps := guardInterps C R0 Re is })
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (hcl : ∀ f tparams T tps qs pts r c, (f, tparams, T) ∈ R0.unintTys →
      Interpretation.Interpretation f tps qs pts r c ∈ is → tparams.length = tps.length →
      ∀ qs' c', guardInterp C R0 Re (.Interpretation f tps qs pts r c) = .Interpretation f tps qs' pts r c' →
        TyC O ({ R0 with interps := is } : InputRead).program
          ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program A (.Env [] [])
          (tyAt (tparams.zip tps) T) ∧
        AppAgree O A ({ R0 with interps := is } : InputRead).program
          ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (argTysE (tyAt (tparams.zip tps) T))
          (interpClosure (tyAt (tparams.zip tps) T) qs c) (interpClosure (tyAt (tparams.zip tps) T) qs' c') ∧
        AppTyped O A ({ R0 with interps := is } : InputRead).program (argTysE (tyAt (tparams.zip tps) T))
          (erase (Intended.resolveT [] (resultTy (tyAt (tparams.zip tps) T))))
          (interpClosure (tyAt (tparams.zip tps) T) qs c) ∧
        admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
          (O.resolve [] (tyAt (tparams.zip tps) T)) (interpClosure (tyAt (tparams.zip tps) T) qs' c') = true ∧
        (R0.total = true → c' = c →
          ResultsRefined O { R0 with interps := guardInterps C R0 Re is } (tyAt (tparams.zip tps) T)
            (interpClosure (tyAt (tparams.zip tps) T) qs c)))
    (hty : ∀ vs, ∀ T ∈ R0.vars.map (fun p => ({ R0 with interps := is } : InputRead).tyOf p.1 p.2),
      TyC O ({ R0 with interps := is } : InputRead).program
          ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program A
          (.Env [] (({ R0 with interps := is } : InputRead).bindsOf vs)) T ∧
        tcvTy R0.sorts (tcvSorts R0.ctors R0.sorts) (erase (Intended.resolveT [] T)) = true)
    (hq : ∀ vs, InputSolution O { R0 with interps := is } vs → ∀ bs, bind_all (R0.vars.map Prod.fst) vs = .Ok bs →
      ∀ q ∈ R0.query, (∃ n, ftruth noGraph O ({ R0 with interps := is } : InputRead).program n (.Env [] bs) q = .Ok true) →
        ∃ n, ftruth noGraph O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program n (.Env [] bs) q =
          .Ok true) :
    InterpsDeclared { R0 with interps := guardInterps C R0 Re is } ∧
      InterpsPure ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program ∧
      InputRead.SigsFit { R0 with interps := guardInterps C R0 Re is } ∧
      InputRead.InterpsTyped O { R0 with interps := guardInterps C R0 Re is } ∧
      ∀ vs, InputSolution O { R0 with interps := is } vs →
        InputSolution O { R0 with interps := guardInterps C R0 Re is } vs :=
  ⟨interpsDeclared_guardInterps hid, interpsPure_guardInterps hIP, sigsFit_guardInterps hfit,
    interpsTyped_guardInterps hO hTW hH hit hC' hU hcl,
    fun vs h => inputSolution_interps (R := { R0 with interps := is }) (A' := A') hH hTW hGT' hA' (hty vs)
      (hq vs h) h⟩

end Inox.BagInput
