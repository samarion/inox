/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.RefArgs
import Inox.PairBack

/-!
# Bags of refined elements whose encodings are typed

A function that a quantifier ranges over may give bags of refined elements, such as those of
`Int → Bag[{y : Int | 0 < y}]`. Where its encoding gives a tree of the encoded type, whose keys all satisfy the
refinement, the bag that relates to it has elements that do too: each element relates to an element of a positive
multiplicity in the tree, which, as the elements are compared as they are (`baseRef`), is a key of the tree.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hT : O.Answered) {Te : Nat → Ty → Prop} {D : Id → List Ty → List Ty → Kind → Prop}
  (hT0 : TysAt O N S.quant Te T0 [] [])
include hB hT hT0

/-- A value of a type of `RefArg` that is compared as it is is of the type where it is of the type without its
refinements and relates to a value of the encoded type, in variables that relate. -/
theorem RefArg.back_base {Γ : List (Id × Kind)} {A A' : Ty} {k : Kind} (h : RefArg S N Te D Γ A A' k)
    (hb : baseRef A' = true) : ∀ vars vars', RelEnv O P N R E T0 S Γ vars vars' → ∀ x x',
      Rel O P N R E T0 S k x x' → O.has_type Ps (.Env [] vars) x (erase A) = true →
      O.has_type P (.Env [] vars') x' A' = true → O.has_type Ps (.Env [] vars) x A = true := by
  have hO := hB.sound
  induction h with
  | base he _ => intro vars vars' _ x x' _ hx _; rwa [he] at hx
  | @refine Γ t t' k y p p' _ hp ih =>
    intro vars vars' hΓ x x' hr hx hx'
    obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 hx'
    have e := (hB.refined _ _ _ _ _ _ hp _ _ hT0 vars vars' hΓ x x' hr).2.2
    exact (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨ih hb vars vars' (.nil vars vars') x x' hr hx h1, e ▸ h2⟩
  | tupleNil | tupleCons | bag | set | map | sigmaLast | sigmaCons | inst => simp [baseRef] at hb

/-- **A bag of refined elements is of its type where its encoding is**, as it is of the type without the
refinements, where the elements are compared as they are. -/
theorem resBag_back {A A' : Ty} {i : Nat} {k : Kind} (h : RefArg S N Te D [] A A' k) (hk : BagKind S i k)
    (hb : baseRef A' = true) {vars vars' : List Binding} {v v' : Value} (hr : RelE O P N R E T0 S (.bag i) v v')
    (hv : O.has_type Ps (.Env [] vars) v (.BagType (erase A)) = true)
    (hv' : O.has_type P (.Env [] vars') v' (.ADTType N.wbag [A']) = true) :
    O.has_type Ps (.Env [] vars) v (.BagType A) = true := by
  have hO := hB.sound
  have r0 := Inox.Bridge.resolve_empty hO
  obtain ⟨w', hr, q⟩ := hr
  rw [← has_type_ev hT q] at hv'
  cases hr with
  | bag _ b xs c args hxs henc _ _ hto =>
  obtain ⟨c3, args3, e3, -, ht3, -⟩ := wrap_of_typed hO hT hB.names hB.bags hB.sort hB.onlyTrees hB.wrap
    hB.onlyWrap hv'
  simp only [Value.ADTV.injEq, List.cons.injEq] at e3
  obtain ⟨-, eP, ⟨rfl, -, rfl⟩, -⟩ := e3
  rw [← eP] at ht3
  obtain ⟨d0, ks, sh⟩ := ht3.shape
  obtain ⟨b', xs', e, hb', hel, hd⟩ := (bag_typed_iff hO hT).1 hv
  simp only [Value.BagV.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine (bag_typed_iff hO hT).2 ⟨b, xs, rfl, by simpa only [env_types, r0, erase_erase] using hb',
    fun x n hm => ⟨(hel x n hm).1, ?_⟩, hd⟩
  obtain ⟨x'', hx⟩ := canon_key hxs hm
  obtain ⟨d, m⟩ := henc.2 x x'' hx
  rw [mult_mem (hB.keyS i) hxs hm] at m
  obtain ⟨key, hkey, hq⟩ := mult_pos_key m hto (hel x n hm).1 sh
  have t1 := baseRef_eq hO hT hb d key x'' (shape_keys sh key hkey) (hq d (Int.le_refl _))
  have hx' : Rel O P N R E T0 S k x x'' := by
    rcases hk with rfl | rfl
    · exact .elem i x x'' hx
    · exact hB.relK i x x'' hx
  exact h.back_base hB hT hT0 hb vars [] (.nil vars []) x x'' hx' (hel x n hm).2 t1

end
end Inox.Encoded
