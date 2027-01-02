/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.CheckInput
public import Inox.Local
import all Inox.Semantics

@[expose] public section

/-!
# Interpretations that check the refinements of their results

Where `guardCheck` holds of an uninterpreted function `f`, the encoded interpretation of `f` checks the
refinement of the result of the type of `f` in the encoded input (`guardedBody`), and the theorems of the
checker ask the interpretation of `f` in the input to check the refinement of its own type (`GuardsOk`).
`guardInterps` makes such interpretations of any: the body `c` of the interpretation, on parameters
renamed to fresh names, and then the check of the refinement on its result (`guardWrap`).

* `freshNames`: names that differ from each other and from those of a list;
* `guardInterps_ok`: the interpretations of `guardInterps` have the shape that `GuardsOk` asks for, where
  those that the lookup finds have as many parameters as the type of the function.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-! ## Fresh names -/

/-- A name of `k` characters. -/
def nameOfLen (k : Nat) : Id := "".pushn 'g' k

theorem nameOfLen_length (k : Nat) : (nameOfLen k).length = k := by
  simp [nameOfLen, String.length_pushn]

/-- The length of the longest name of `avoid`. -/
def maxLen (avoid : List Id) : Nat := (avoid.map String.length).foldr max 0

theorem length_le_maxLen : ∀ {avoid : List Id} {x : Id}, x ∈ avoid → x.length ≤ maxLen avoid
  | _ :: _, _, .head _ => by simp [maxLen]
  | a :: as, x, .tail _ h => by
    have := length_le_maxLen h
    simp only [maxLen, List.map_cons, List.foldr_cons] at this ⊢
    omega

/-- `n` names, of distinct lengths above those of the names of `avoid`. -/
def freshNames (avoid : List Id) (n : Nat) : List Id :=
  (List.range n).map fun i => nameOfLen (maxLen avoid + 1 + i)

/-- A name longer than those of `freshNames avoid n`. -/
def freshAfter (avoid : List Id) (n : Nat) : Id := nameOfLen (maxLen avoid + 1 + n)

theorem freshNames_length (avoid : List Id) (n : Nat) : (freshNames avoid n).length = n := by
  simp [freshNames]

theorem mem_freshNames {avoid : List Id} {n : Nat} {x : Id} (h : x ∈ freshNames avoid n) :
    ∃ i < n, x.length = maxLen avoid + 1 + i := by
  simp only [freshNames, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, hi, nameOfLen_length _⟩

theorem freshNames_nodup (avoid : List Id) (n : Nat) : (freshNames avoid n).Nodup := by
  unfold freshNames
  refine List.Nodup.map_on (fun i _ j _ e => ?_) List.nodup_range
  have := congrArg String.length e
  rw [nameOfLen_length, nameOfLen_length] at this
  omega

theorem freshNames_not_mem {avoid : List Id} {n : Nat} {x : Id} (h : x ∈ freshNames avoid n) : x ∉ avoid :=
  fun hx => by
    obtain ⟨i, -, e⟩ := mem_freshNames h
    have := length_le_maxLen hx
    omega

theorem freshAfter_not_mem (avoid : List Id) (n : Nat) : freshAfter avoid n ∉ avoid := fun hx => by
  have := length_le_maxLen hx
  rw [freshAfter, nameOfLen_length] at this
  omega

theorem freshAfter_not_mem_names (avoid : List Id) (n : Nat) : freshAfter avoid n ∉ freshNames avoid n := fun hx => by
  obtain ⟨i, hi, e⟩ := mem_freshNames hx
  rw [freshAfter, nameOfLen_length] at e
  omega

/-! ## Guarded interpretations -/

/-- The interpretation `i`, where `guardCheck` holds of its function and it has as many parameters as the type of the
function in the encoded input `Re`, with parameters of fresh names, also apart from the free variables of its body, its body on the parameters of `i`, and then the
refinement of the result of the type of the function in the input `R0` (`resGuard`). -/
noncomputable def guardInterp (C : Coverage) (R0 Re : InputRead) : Interpretation → Interpretation
  | .Interpretation f tps qs pts r c =>
    match unintTyOf Re f with
    | some T' => match resTyOf T' with
      | .RefinementType y _ _ =>
        if tps.isEmpty && guardCheck C R0 Re f && qs.length == (refParams T').length then
          .Interpretation f tps (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) pts r
            (guardWrap qs (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) (refParams T') y
              (freshAfter (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f))
        else .Interpretation f tps qs pts r c
      | _ => .Interpretation f tps qs pts r c
    | none => .Interpretation f tps qs pts r c

/-- The guarded interpretations of `is`. -/
noncomputable def guardInterps (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) : List Interpretation :=
  is.map (guardInterp C R0 Re)

/-- The function and the type arguments of an interpretation. -/
def interpKey : Interpretation → Id × List Ty
  | .Interpretation f tps _ _ _ _ => (f, tps)

theorem interpKey_guardInterp (C : Coverage) (R0 Re : InputRead) (i : Interpretation) :
    interpKey (guardInterp C R0 Re i) = interpKey i := by
  obtain ⟨f, tps, qs, pts, r, c⟩ := i
  simp only [guardInterp]
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- The lookup of an interpretation in a list mapped by a function that keeps the functions and the type arguments of
interpretations finds the image of the one that the lookup in the list finds. -/
theorem lookup_interpretation_map {g : Interpretation → Interpretation} (hg : ∀ i, interpKey (g i) = interpKey i)
    {f : Id} {tps : List Ty} : ∀ {is : List Interpretation} {j : Interpretation},
      lookup_interpretation (is.map g) f tps = .Ok j → ∃ i, lookup_interpretation is f tps = .Ok i ∧ j = g i
  | [], _, h => by simp [lookup_interpretation] at h
  | i :: is, j, h => by
    obtain ⟨f', tps', qs, pts, r, c⟩ := i
    have hk := hg (.Interpretation f' tps' qs pts r c)
    generalize e : g (.Interpretation f' tps' qs pts r c) = gi at hk
    obtain ⟨f'', tps'', qs'', pts'', r'', c''⟩ := gi
    simp only [interpKey, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [List.map_cons, e] at h
    simp only [lookup_interpretation] at h ⊢
    by_cases hc : f = f'' ∧ tps = tps''
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [and_self, dite_true, Result.Ok.injEq] at h ⊢
      exact ⟨_, rfl, h ▸ e.symm⟩
    · simp only [hc, dite_false] at h ⊢
      exact lookup_interpretation_map hg h

theorem guardInterp_of {C : Coverage} {R0 Re : InputRead} {f : Id} {qs : List Id} {pts : List Ty} {r : Ty} {c : Expr}
    {T' : Ty} (hT' : unintTyOf Re f = some T') {y : Id} {B' : Ty} {p' : Expr}
    (hr : resTyOf T' = .RefinementType y B' p') (hg : guardCheck C R0 Re f = true)
    (hl : qs.length = (refParams T').length) :
    guardInterp C R0 Re (.Interpretation f [] qs pts r c) =
      .Interpretation f [] (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) pts r
        (guardWrap qs (freshNames (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) (refParams T') y
          (freshAfter (qs ++ refParams T' ++ [y] ++ fvE c) qs.length) c (resGuard R0 f)) := by
  have hc : (([] : List Ty).isEmpty && guardCheck C R0 Re f && qs.length == (refParams T').length) = true := by
    simp [hg, hl]
  simp only [guardInterp, hT', hr, hc, ↓reduceIte]

/-- **The guarded interpretations check the refinements of the results that `GuardsOk` asks for**, where the
interpretations that the lookup finds of the functions that `guardCheck` accepts have as many parameters as the
types of these functions. -/
theorem guardInterps_ok {C : Coverage} {R0 Re : InputRead} {is : List Interpretation}
    (hl : ∀ f T' qs pts r c, guardCheck C R0 Re f = true → unintTyOf Re f = some T' →
      lookup_interpretation is f [] = .Ok (.Interpretation f [] qs pts r c) → qs.length = (refParams T').length) :
    GuardsOk C { R0 with interps := guardInterps C R0 Re is } Re := by
  intro f hg T' y B' p' hT' hr qs pts r c hlk
  rw [guardCheck_interps_l] at hg
  obtain ⟨i, hi, e⟩ := lookup_interpretation_map (interpKey_guardInterp C R0 Re) hlk
  obtain ⟨f0, tps0, qs0, pts0, r0, c0⟩ := i
  have hk : interpKey (.Interpretation f0 tps0 qs0 pts0 r0 c0) = (f, []) := by
    rw [← interpKey_guardInterp C R0 Re, ← e]; rfl
  simp only [interpKey, Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  have hl0 := hl f0 T' qs0 pts0 r0 c0 hg hT' hi
  rw [guardInterp_of hT' hr hg hl0, Interpretation.Interpretation.injEq] at e
  obtain ⟨-, -, rfl, -, -, rfl⟩ := e
  have hres : resGuard { R0 with interps := guardInterps C R0 Re is } f0 = resGuard R0 f0 := rfl
  rw [hres]
  refine ⟨qs0, freshAfter (qs0 ++ refParams T' ++ [y] ++ fvE c0) qs0.length, c0, rfl, freshNames_nodup _ _,
    (freshNames_length _ _).symm, by rw [freshNames_length, hl0], fun x hx hx' => ?_, fun x hx hx' => ?_, ?_, ?_⟩
  · exact freshNames_not_mem hx' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
  · exact freshNames_not_mem hx' (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
  · exact freshAfter_not_mem_names _ _
  · exact fun hx => freshAfter_not_mem _ _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))

/-! ## Quantified guarded interpretations (listing both closures)

For an interpretation whose body `c` is impure (e.g. contains quantifiers), wrapping `c` in a dead
`let`-binding `let z = (qs : erased pts) => c in c` leaves evaluation unchanged (`eval_keepOrigBody`)
while keeping the original lambda entry `([], zip_params qs (erase_all pts), c)` and all lambdas inside
`c` in `listedLams` of the guarded program. Pure bodies use `guardInterp` verbatim so purity is kept. -/

/-- A name longer than those of `freshNames avoid n` and `freshAfter avoid n`. -/
def freshThird (avoid : List Id) (n : Nat) : Id := nameOfLen (maxLen avoid + 2 + n)

theorem freshThird_length (avoid : List Id) (n : Nat) : (freshThird avoid n).length = maxLen avoid + 2 + n :=
  nameOfLen_length _

theorem freshThird_not_mem (avoid : List Id) (n : Nat) : freshThird avoid n ∉ avoid := fun hx => by
  have := length_le_maxLen hx
  rw [freshThird_length] at this
  omega

theorem freshThird_not_mem_names (avoid : List Id) (n : Nat) : freshThird avoid n ∉ freshNames avoid n := fun hx => by
  obtain ⟨i, hi, e⟩ := mem_freshNames hx
  rw [freshThird_length] at e
  omega

theorem freshThird_ne_after (avoid : List Id) (n : Nat) : freshThird avoid n ≠ freshAfter avoid n := fun e => by
  have := congrArg String.length e
  rw [freshThird_length, freshAfter, nameOfLen_length] at this
  omega

/-- Wrap `c` with a dead `let`-binding to its original lambda so the guarded program lists both the
guarded closure and the original closure (plus all lambdas inside `c`). -/
def keepOrigBody (qs : List Id) (pts : List Ty) (z : Id) (c : Expr) : Expr :=
  .Let z (.Lambda (zip_params qs (erase_all pts)) c) c

/-- Evaluating `keepOrigBody` is identical to evaluating `c` whenever `z` is not free in `c`. -/
theorem eval_keepOrigBody {O : Oracle} {P : Program} {n : Int} {tys : List TypeBinding}
    {vars : List Binding} {qs : List Id} {pts : List Ty} {z : Id} {c : Expr}
    (hz : occurs_free z c = false) :
    eval O P true n (.Env tys vars) (keepOrigBody qs pts z c) = eval O P true n (.Env tys vars) c := by
  rw [keepOrigBody, eval, eval]
  simp only [env_bind]
  exact Inox.Local.eval_local (fun x hx => by
    have hne : x ≠ z := fun e => by rw [e, hz] at hx; cases hx
    simp [lookup_var, hne]) n

/-- The avoid list for choosing fresh names when guarding `i`. -/
def guardAvoid (qs : List Id) (T' : Ty) (y : Id) (c : Expr) : List Id :=
  qs ++ refParams T' ++ [y] ++ fvE c

/-- Like `guardInterp`, except that impure bodies of guarded functions are wrapped with
`keepOrigBody` so the guarded program still lists the original lambda entry and its inner lambdas.
Pure bodies produce the exact same expression as `guardInterp`. -/
noncomputable def guardInterpQ (C : Coverage) (R0 Re : InputRead) : Interpretation → Interpretation
  | .Interpretation f tps qs pts r c =>
    match unintTyOf Re f with
    | some T' => match resTyOf T' with
      | .RefinementType y _ _ =>
        if tps.isEmpty && guardCheck C R0 Re f && qs.length == (refParams T').length then
          let av := guardAvoid qs T' y c
          let qs' := freshNames av qs.length
          let y0 := freshAfter av qs.length
          let b := if pure_expr R0.sorts c then c else keepOrigBody qs pts (freshThird av qs.length) c
          .Interpretation f tps qs' pts r (guardWrap qs qs' (refParams T') y y0 b (resGuard R0 f))
        else .Interpretation f tps qs pts r c
      | _ => .Interpretation f tps qs pts r c
    | none => .Interpretation f tps qs pts r c

/-- The guarded interpretations of `is` that also retain the original lambdas of impure bodies. -/
noncomputable def guardInterpsQ (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) :
    List Interpretation :=
  is.map (guardInterpQ C R0 Re)

theorem interpKey_guardInterpQ (C : Coverage) (R0 Re : InputRead) (i : Interpretation) :
    interpKey (guardInterpQ C R0 Re i) = interpKey i := by
  obtain ⟨f, tps, qs, pts, r, c⟩ := i
  simp only [guardInterpQ]
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

/-- On pure bodies, `guardInterpQ` coincides identically with `guardInterp`. -/
theorem guardInterpQ_of_pure {C : Coverage} {R0 Re : InputRead} {f : Id} {tps : List Ty}
    {qs : List Id} {pts : List Ty} {r : Ty} {c : Expr} (hp : pure_expr R0.sorts c = true) :
    guardInterpQ C R0 Re (.Interpretation f tps qs pts r c) =
      guardInterp C R0 Re (.Interpretation f tps qs pts r c) := by
  simp only [guardInterpQ, guardInterp, guardAvoid, hp, ↓reduceIte]

/-- Case analysis on `guardInterpQ`. -/
theorem guardInterpQ_cases {C : Coverage} {R0 Re : InputRead} (f : Id) (tps : List Ty) (qs : List Id)
    (pts : List Ty) (r : Ty) (c : Expr) :
    guardInterpQ C R0 Re (.Interpretation f tps qs pts r c) = .Interpretation f tps qs pts r c ∨
      ∃ T' y B q, unintTyOf Re f = some T' ∧ resTyOf T' = .RefinementType y B q ∧ tps = [] ∧
        guardCheck C R0 Re f = true ∧ qs.length = (refParams T').length ∧
        let av := guardAvoid qs T' y c
        let qs' := freshNames av qs.length
        let y0 := freshAfter av qs.length
        let b := if pure_expr R0.sorts c then c else keepOrigBody qs pts (freshThird av qs.length) c
        guardInterpQ C R0 Re (.Interpretation f tps qs pts r c) =
          .Interpretation f tps qs' pts r (guardWrap qs qs' (refParams T') y y0 b (resGuard R0 f)) := by
  simp only [guardInterpQ]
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

theorem guardInterpQ_sig {C : Coverage} {R0 Re : InputRead} (f : Id) (us : List Ty) (qs : List Id)
    (pts : List Ty) (r : Ty) (c : Expr) :
    ∃ qs' c', guardInterpQ C R0 Re (.Interpretation f us qs pts r c) = .Interpretation f us qs' pts r c' := by
  rcases guardInterpQ_cases (C := C) (R0 := R0) (Re := Re) f us qs pts r c with hg | ⟨_, _, _, _, _, _, _, _, _, hg⟩
  · exact ⟨qs, c, hg⟩
  · exact ⟨_, _, hg⟩

theorem mem_guardInterpsQ {C : Coverage} {R0 Re : InputRead} {is : List Interpretation}
    {f : Id} {tps : List Ty} {qs' : List Id} {pts : List Ty} {r : Ty} {c' : Expr}
    (h : Interpretation.Interpretation f tps qs' pts r c' ∈ guardInterpsQ C R0 Re is) :
    ∃ qs c, Interpretation.Interpretation f tps qs pts r c ∈ is ∧
      guardInterpQ C R0 Re (.Interpretation f tps qs pts r c) = .Interpretation f tps qs' pts r c' := by
  obtain ⟨i, hi, he⟩ := List.mem_map.1 h
  obtain ⟨g, us, qs, pts0, r0, c⟩ := i
  obtain ⟨qs'', c'', hg⟩ := guardInterpQ_sig (C := C) (R0 := R0) (Re := Re) g us qs pts0 r0 c
  have he' := he
  rw [hg] at he'
  injection he' with e1 e2 _ e4 e5 _
  subst e1 e2 e4 e5
  exact ⟨qs, c, hi, he⟩

/-- Free variables of erased types are empty, so `zip_params qs (erase_all pts)` has no free variables. -/
theorem occurs_free_params_zip_erase (x : Id) : ∀ (qs : List Id) (ts : List Ty),
    (∀ t ∈ ts, occurs_free_type x t = false) → occurs_free_params x (zip_params qs ts) = false
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: qs, t :: ts, ht => by
    have h1 := ht t List.mem_cons_self
    have h2 := occurs_free_params_zip_erase x qs ts fun u hu => ht u (List.mem_cons_of_mem _ hu)
    simp only [zip_params, occurs_free_params, h1, h2, Bool.or_self]

theorem occurs_free_keepOrigBody_of_not_free {x z : Id} {qs : List Id} {pts : List Ty} {c : Expr}
    (hc : occurs_free x c = false)
    (hp : occurs_free_params x (zip_params qs (erase_all pts)) = false) :
    occurs_free x (keepOrigBody qs pts z c) = false := by
  simp only [keepOrigBody, occurs_free, hp, hc, Bool.or_false, Bool.and_false]

/-- The fresh name `freshThird av n` never occurs free in `c` when `fvE c ⊆ av`. -/
theorem freshThird_not_free {av : List Id} {n : Nat} {c : Expr} (hsub : ∀ x ∈ fvE c, x ∈ av) :
    occurs_free (freshThird av n) c = false := by
  cases h : occurs_free (freshThird av n) c
  · rfl
  · exact absurd (hsub _ (fvE_sound _ h)) (freshThird_not_mem av n)

theorem guardInterpsQ_of_guardInterpQ {C : Coverage} {R0 Re : InputRead} {f : Id} {qs : List Id}
    {pts : List Ty} {r : Ty} {c : Expr} {T' : Ty} (hT' : unintTyOf Re f = some T') {y : Id} {B' : Ty}
    {p' : Expr} (hr : resTyOf T' = .RefinementType y B' p') (hg : guardCheck C R0 Re f = true)
    (hl : qs.length = (refParams T').length) :
    let av := guardAvoid qs T' y c
    let qs' := freshNames av qs.length
    let y0 := freshAfter av qs.length
    let b := if pure_expr R0.sorts c then c else keepOrigBody qs pts (freshThird av qs.length) c
    guardInterpQ C R0 Re (.Interpretation f [] qs pts r c) =
      .Interpretation f [] qs' pts r (guardWrap qs qs' (refParams T') y y0 b (resGuard R0 f)) := by
  have hc : (([] : List Ty).isEmpty && guardCheck C R0 Re f && qs.length == (refParams T').length) = true := by
    simp [hg, hl]
  simp only [guardInterpQ, hT', hr, hc, ↓reduceIte]

end Inox.BagInput
