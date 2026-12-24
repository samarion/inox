/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.PolyFns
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
# The calls of the uninterpreted functions of the input in `sigOf C`

A call of an uninterpreted function of `Fit` is one of an instance of the input, which `UnintDeclGen` types.
A function without type parameters is in the coverage at no elements. A function with type parameters
(`unintTParams`) is in `sigOf C` at the elements of its type arguments, where these are erased and of
`okTy` (`polyUnint`), with the kinds that `instSub` makes of its entry at the elements of its type
parameters: those of the types of its instance (`kindsOf_subst`).

* `ucall_at`: the call is in `sigOf C`, at the elements of its type arguments.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

variable {C : Coverage} {R0 : InputRead}

/-- The elements of the bags of types of `okTy` are of these types. -/
theorem elemTys_bagOf (hel : elemsOk C.plain = true) : ∀ {tps : List Ty}, (∀ t ∈ tps, elemsAt C (bagOf C t) = t) →
    ElemTys (teOf C) (tps.map (bagOf C)) tps
  | [], _ => .nil
  | t :: _, h => .cons (teOf_eq hel (h t (.head _))) (elemTys_bagOf hel fun t' ht' => h t' (.tail _ ht'))

/-- **The calls of the uninterpreted functions of the instances of the input are in `sigOf C`**: at no
elements for a function without type parameters, and at the elements of the type arguments for a function
with type parameters, where these are erased and of `okTy`. -/
theorem ucall_at (hel : elemsOk C.plain = true) (hU : UnintDeclGen C R0) {gt : List Inst}
    (hgt : ∀ i ∈ gt, InstDecl R0.program i) {f : Id} {tps : List Ty} {nm : Id} {itps ts : List Ty} {u : Ty}
    (hfi : find_interp gt f (erase_all (subst_types [] tps)) = some (.Interp nm itps ts u))
    (hc : unintTParams C f ≠ none → erase_all tps = tps ∧ ∀ t ∈ tps, okTy C t = true) :
    ∃ is, (sigOf C).unint f is = some (kindsOf (K_of C) ts, kindOf (K_of C) u) ∧ ElemTys (teOf C) is tps ∧
      (sigOf C).total f is = true := by
  obtain ⟨hm, us, ts', u', he, hus⟩ := find_interp_mem hfi
  cases he
  rw [subst_nils, erase_all_erase_all] at hus
  rcases hU _ _ _ _ (hgt _ hm) with ⟨rfl, _, ts1, u1, -, -, rfl, rfl, -, h1, h2⟩ |
      ⟨xs, Ts, U, js, hxs, hlen, hpo, e1, e2, hb1, hb2, -, hjs, hen, htot⟩
  · obtain rfl : tps = [] := by
      cases tps with
      | nil => rfl
      | cons _ _ => simp [erase_all] at hus
    rw [kindsOf_erase, kindOf_erase] at h1
    exact ⟨[], by simp only [sigOf, h1, Option.some_or], .nil, by simp [sigOf, h2]⟩
  obtain ⟨htps, hok⟩ := hc (by simp [hxs])
  rw [htps] at hus
  obtain ⟨js', ks, k, hP⟩ := polyOk_unintGen hpo hel hxs
  obtain rfl : js' = js := Option.some.inj (hP.elems.symm.trans hjs)
  obtain ⟨rfl, rfl⟩ : kindsOf (K_of C) Ts = ks ∧ kindOf (K_of C) U = k := by
    have := hen.symm.trans hP.unint
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this
  have hte : ∀ t ∈ tps, erase t = t := erase_of_mem_erase_all htps
  have hel' : ∀ t ∈ tps, elemsAt C (bagOf C t) = t := fun t ht => (elemsAt_bagOf hel t (hte t ht) (hok t ht)).1
  have hmap : (tps.map (bagOf C)).map (elemsAt C) = tps := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id tps]
    exact List.map_congr_left fun t ht => hel' t ht
  have hoa : ((tps.map (bagOf C)).map (elemsAt C)).all (noBag C.names) = true := by
    rw [hmap]
    exact List.all_eq_true.2 fun t ht => by
      have := hok t ht
      simp only [okTy, Bool.and_eq_true] at this
      exact this.1.1.1
  have hlis : (tps.map (bagOf C)).length = xs.length := by
    rw [List.length_map, ← hus, length_erase_all, hlen]
  have hsub : instSub C xs ((tps.map (bagOf C)).map (elemsAt C)) = instSub C xs itps := by
    rw [hmap, ← hus, instSub_erase]
  refine ⟨tps.map (bagOf C), ?_, elemTys_bagOf hel hel', sigOf_total_unint_of hP hxs hpo hlis hoa htot⟩
  rw [sigOf_unint_gen_of hP hxs hpo hlis hoa, hsub]
  have h1 : kindsOf (K_of C) ts = (kindsOf (K_of C) Ts).map (instSub C xs itps).kind := by
    rw [← kindsOf_erase, e1, kindsOf_erase, kindsOf_subst hel _ _ _ (bagsInL_sound hel _ _ hb1)]
  have h2 : kindOf (K_of C) u = (instSub C xs itps).kind (kindOf (K_of C) U) := by
    rw [← kindOf_erase, e2, kindOf_erase, kindOf_subst hel _ _ _ (bagsIn_sound hel _ _ hb2)]
  rw [h1, h2]

/-- `valsPlainCheck` makes every call of an uninterpreted function one of `ucallOkOf`: the coverage has no
uninterpreted functions with type parameters. -/
theorem ucallOk_of_vals (h : valsPlainCheck C = true) (f : Id) (tps : List Ty) :
    ucallOkOf C f tps = true := by
  simp only [valsPlainCheck, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true,
    Option.isNone_iff_eq_none] at h
  have h2 := h.2
  cases hx : unintTParams C f with
  | none => simp [ucallOkOf, hx]
  | some xs =>
    obtain ⟨e, hm, rfl⟩ := unintTParams_mem hx
    rw [h2 e hm] at hx
    cases hx

/-- **The calls of the uninterpreted functions of `Fit`** are in `sigOf C`, where the instances of the input
are of the types that it declares. -/
theorem ucallFit_of (hel : elemsOk C.plain = true) (hU : UnintDeclGen C R0) {gt : List Inst}
    (hgt : ∀ i ∈ gt, InstDecl R0.program i) : UCallFit C gt := by
  intro f tps nm itps ts u hc hfi
  refine ucall_at hel hU hgt hfi fun hx => ?_
  have hx' : (unintTParams C f).isNone = false := by
    cases h : unintTParams C f
    · exact absurd h hx
    · rfl
  simp only [ucallOkOf, hx', Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hc
  exact ⟨tysEq_eq hc.1, hc.2⟩

end Inox.BagInput
