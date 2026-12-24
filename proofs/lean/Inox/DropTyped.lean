/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefColl
public import Inox.ExactEq
import all Inox.Semantics

@[expose] public section

/-!
# Tidy encodings of bags of exact elements are typed

A tidy tree of the encoder's bags (`SumTree`) gives each of its keys a positive multiplicity, so each key is equal
to a key of a typed encoding of the same bag, where the bag is typed. At exact types (`exactTy`) the equality only
holds between equal values, and a key that checks at the type is then of it: the encodings of bags that functions
give, and whose keys of multiplicity 0 they drop (`Inox.Bags.dropsAt`), are typed where they relate to typed bags
(`DropTyped`), also for elements with invariants or refined fields, which need not be typed where they don't relate
to typed values.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}
variable (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2)
include hB

/-- `sumTree_typed`, where the equality of the encoded program keeps the typing of the encoded elements only for
elements that check at their type, which the keys of a tree that checks do. -/
theorem sumTree_typedC {A A' : Ty} {i : Nat} {gt : List Inst}
    (hA : TypedAlike O Ps P N R E T0 S [] [] (.BagType A) (.ADTType N.wbag [A']) (.bag i))
    (hw : ∀ x, O.WF (.has_type P (.Env [] []) x A')) (hA' : erase A' = A')
    (heq : ∀ fuel x y, O.has_type P (.Env [] []) x A' = true → ValChecks O P gt A' y →
      O.value_eq P fuel x y = .Ok true → O.has_type P (.Env [] []) y A' = true)
    {vars : List Binding} {v v' : Value} (hr : Rel O P N R E T0 S (.bag i) v v')
    (hv : O.has_type Ps (.Env [] vars) v (.BagType A) = true)
    {tps : List Ty} {t : Value} (he : v' = .ADTV N.wrap tps [t]) (ht : SumTree N t)
    (hc : ValChecks O P gt (.ADTType N.wbag [A']) v') (vars' : List Binding) :
    O.has_type P (.Env [] vars') v' (.ADTType N.wbag [A']) = true := by
  have hO := hB.sound
  have hT := hB.typing
  obtain ⟨v'', t1, hr''⟩ := hA.fwd vars [] v hv
  cases hr with
  | bag _ b xs c args _ henc _ _ hto hfo =>
  simp only [Value.ADTV.injEq, List.cons.injEq] at he
  obtain ⟨-, -, rfl, -⟩ := he
  cases hr'' with
  | bag _ _ _ c2 args2 _ henc2 _ _ hto2 =>
  obtain ⟨c3, args3, e3, -, ht3, -⟩ := wrap_of_typed hO hT hB.names hB.bags hB.sort hB.onlyTrees hB.wrap
    hB.onlyWrap t1
  simp only [Value.ADTV.injEq, List.cons.injEq] at e3
  obtain ⟨-, eP, ⟨rfl, -, rfl⟩, -⟩ := e3
  rw [← eP] at ht3
  obtain ⟨d2, ks2, sh2⟩ := ht3.shape
  obtain ⟨⟨d, ks, sh⟩, hm⟩ := henc
  have hc' : ValChecks O P gt (.ADTType N.wbag [A'])
      (.ADTV N.wrap [encTy N (T0 i)] [.ADTV c [encTy N (T0 i)] args]) := hc
  have kc := tree_keys_check hB.bags hB.sort hA' sh (wrap_check hB.wrap hA' hc')
  have keys : ∀ k' ∈ ks, O.has_type P (.Env [] []) k' A' = true := by
    intro k' hk
    obtain ⟨w, hwk⟩ := shape_keys sh k' hk
    obtain ⟨D, hD⟩ := (hB.key i hfo).eq w k' w k' hwk hwk
    rw [(hB.keyS i hfo).refl w ⟨k', hwk⟩] at hD
    obtain ⟨d1, m1⟩ := hm w k' hwk
    have pos := (sumTree_mult_pos m1 ht sh).2 k' hk D hD
    obtain ⟨d3, m3⟩ := henc2.2 w k' hwk
    obtain ⟨k, hk2, hv⟩ := mult_pos_key m3 hto2 pos sh2
    exact heq d3 k k' (shape_keys sh2 k hk2) (kc k' hk) (hv d3 (Int.le_refl _))
  exact hO.det (has_type_wrap hO hB.names hB.bags hB.sort hB.wrap eP.symm hto
    (shape_of sh fun k' hk' => hO.det_true (hw k') (keys k' hk')) vars')

/-- **The tidy encodings of bags of exact elements are typed** where they relate to typed bags, at the types of
elements whose keys of multiplicity 0 the encoder drops. -/
theorem dropTyped_exact {A : Ty} {i n : Nat}
    (hA : TypedAlike O Ps P N R E T0 S [] [] (.BagType A) (.ADTType N.wbag [encTy N A]) (.bag i))
    (hw : ∀ x, O.WF (.has_type P (.Env [] []) x (encTy N A))) (hA' : erase (encTy N A) = encTy N A)
    (hx : exactTy P n (encTy N A) = true) (hd : S.dropTys (encTy N A) = true) :
    DropTyped O Ps P N R E T0 S A i := by
  have hO := hB.sound
  have hT := hB.typing
  intro vars vars' v v' hr htv hv
  obtain ⟨⟨w', hw', hE⟩, hc⟩ := hr
  obtain ⟨gt, hc⟩ := admissible_checks hc
  have hcw : ValChecks O P gt (.ADTType N.wbag [encTy N A]) w' := by
    obtain ⟨L, u, hu, hcu⟩ := hc
    exact ⟨L, u, Inox.Equivalent.eqv_trans hE hu, by simpa only [encTy, erase, erase_all, hA'] using hcu⟩
  cases htv with
  | free hf => simp only [tidyFree, keptAt, hd, Bool.not_true, Bool.and_false, Bool.false_eq_true] at hf
  | @bag _ tps t ht =>
    obtain ⟨ws, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 (Inox.Equivalent.eqv_symm hE)
    match ws, q with
    | [t2], q =>
      simp only [equiv_values, Bool.and_eq_true] at q
      simp only [encTy]
      rw [← has_type_ev hT hE]
      exact sumTree_typedC hB hA hw hA' (fun fuel x y hx' hy he => exactTy_typed hO hT hx hx' hy he) hw' hv rfl
        (ht.ev q.1) hcw vars'
    | [], q | _ :: _ :: _, q => simp at q

end Inox.Encoded
