/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnBack
public import Inox.FnTyDet
public import Inox.BagOrder
import all Inox.Semantics

@[expose] public section

/-!
# Functions of the input are congruent where equal arguments share an encoding

Two bags of the input that are the same may list their elements in other orders, and a function of the input might
tell them apart. The encoder makes both the same tree, so where the function has an encoding, its values at both are
those that the encoding has at the tree (`congr_cross`). The kinds whose values that are the same share their encodings
are those of `crossK`: bags, primitive values, and tuples of these.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

mutual
/-- The kinds whose values that are the same encode alike. -/
def crossK : Kind → Bool
  | .int | .bool | .other _ | .prim _ | .bag _ => true
  | .tuple ks => crossKs ks
  | _ => false
/-- `crossK` of each kind. -/
def crossKs : List Kind → Bool
  | [] => true
  | k :: ks => crossK k && crossKs ks
end

theorem crossKs_iff : ∀ {ks : List Kind}, crossKs ks = true ↔ ∀ k ∈ ks, crossK k = true
  | [] => by simp [crossKs]
  | k :: ks => by simp [crossKs, crossKs_iff (ks := ks)]

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

open Classical in
/-- **The values of the kinds of `crossK` that are the same in the input share their encodings.** -/
theorem cross_rel (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {d : Int}
    (hd : 0 < d) {k : Kind} {a a' : Value} (ha : Rel O P N R E T0 S k a a') :
    crossK k = true → ∀ {b b' : Value}, Rel O P N R E T0 S k b b' →
      same_upto_with O O.answer Ps d a b = true → Rel O P N R E T0 S k b a' := by
  have hO := hB.sound
  induction ha with
  | int n =>
    intro _ b b' hb h
    cases hb with
    | int m =>
    rw [same_upto_leaf hd (by simp only [LeafV]), decide_eq_true_iff] at h
    obtain ⟨_, h⟩ := h
    rw [hO.value_eq] at h
    simp at h; subst h; exact .int _
  | bool n =>
    intro _ b b' hb h
    cases hb with
    | bool m =>
    rw [same_upto_leaf hd (by simp only [LeafV]), decide_eq_true_iff] at h
    obtain ⟨_, h⟩ := h
    rw [hO.value_eq] at h
    simp at h; subst h; exact .bool _
  | other x n =>
    intro _ b b' hb h
    cases hb with
    | other _ m =>
    rw [same_upto_leaf hd (by simp only [LeafV]), decide_eq_true_iff] at h
    obtain ⟨_, h⟩ := h
    rw [hO.value_eq] at h
    simp at h; subst h; exact .other _ _
  | prim c v hv =>
    intro _ b b' hb h
    cases hb with
    | prim _ _ hw =>
    have : v = b := by
      rw [same_upto_leaf hd (by
        cases c <;> cases v <;> simp only [Inox.Prim.PrimC.has, Bool.false_eq_true] at hv <;> trivial),
        decide_eq_true_iff] at h
      obtain ⟨_, h⟩ := h
      rw [prim_value_eq hO hv hw] at h
      simpa using h
    subst this
    exact .prim _ _ hv
  | bag i t xs c args hxs henc hc ht hto hfo =>
    intro _ b b' hb h
    cases hb with
    | bag _ u ys c2 args2 hys henc2 hc2 hu hto2 _ =>
    have hE := hB.keyS i hfo
    have hs := fun a b ha hb => hB.sameS i hfo a b ha hb d hd
    rw [same_upto_bag hd, counts_sub hE hs hys hxs (by simp), counts_sub hE hs hxs hys (by simp),
      bag_eq_sub hE hxs hys, decide_eq_true_iff] at h
    exact .bag i u ys c args hys ⟨henc.1, fun w w' hw => by
      obtain ⟨m, hm⟩ := henc.2 w w' hw
      exact ⟨m, by rwa [← h w ⟨_, hw⟩]⟩⟩ hc hu hto hfo
  | tupleNil => intro _ b b' hb _; cases hb; exact .tupleNil
  | tupleCons h1 h2 ih1 ih2 =>
    intro hk b b' hb h
    cases hb with
    | tupleCons g1 g2 =>
    simp only [crossK, crossKs, Bool.and_eq_true] at hk ih2
    rw [same_upto_tuple hd] at h
    simp only [all_same_upto_with, Bool.and_eq_true] at h
    exact .tupleCons (ih1 hk.1 g1 h.1) (ih2 hk.2 g2 (by rw [same_upto_tuple hd]; exact h.2))
  | _ => intro hk; simp [crossK] at hk

/-- A value of a kind without functions is the same as itself. -/
theorem fo_same_self (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A : Id → Bool} (hA : S.fo A) {k : Kind}
    (hk : FK S A k) {a a' : Value} (ha : Rel O P N R E T0 S k a a') (d : Int) :
    same_upto_with O O.answer Ps d a a = true := by
  by_cases hd : 0 < d
  · rw [fo_same_size hB.sound hB.keyS hB.quot hB.keyMaps hB.ctorS hB.pctorS hA
      (fun i hi a b ha hb d hd => hB.sameS i hi a b ha hb d hd) (sizeOf a + sizeOf a + 1) hk (by omega) (by omega)
      ⟨_, ha⟩ ⟨_, ha⟩ d hd]
    exact (rel_keyEq hB.sound hB.keyS hB.quot hB.keyMaps hB.ctorS hB.pctorS hA hk.1 hk.2).refl _ ⟨_, ha⟩
  · exact same_upto_nonpos (by omega) _ _

/-- **A function of the input with an encoding is congruent**, where equal arguments share their encodings
(`crossK`), its results hold no functions, and it has values of their type at the arguments of its types. -/
theorem congr_cross (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
    (htot : S.totalFns = true) (hR : O.Respects)
    (h0 : S.asms = true → Inox.AsmConverse.ftOf Ps = .PartialFunctions → ∀ s, S.eqs s = none)
    (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps) {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hets : erase_all ts = ts)
    (hargs : ArgAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hdet : TypeDet O Ps (.TupleType ts))
    (hsa : SameTy O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hsq : SameAns O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hres : SameTy O Ps P N R E T0 S u k) (hrq : SameAns O Ps P N R E T0 S u k)
    {f f' : Value} (hf : RelE O P N R E T0 S (.fn ks k) f f')
    (hp : FnTyping.ParamsAre O (.Env [] []) ts f)
    (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions ∧
      O.function_terminates Ps (.Env [] []) f ts = true)
    (hty : O.function_has_type Ps (.Env [] []) f ts u = true)
    {A : Id → Bool} (hfo : S.fo A) (hk : FK S A k) (hks : crossKs ks = true) : O.congruent Ps f = true := by
  have hO := hB.sound
  have hT := hB.typing
  refine congr_back_of hB hSo hF htot hR h0 hFt hets hargs hdet hsa hsq hres hrq hf hp hA hty
    fun g' _ _ xs ys vs' ws' rv rw' _ _ _ _ hsame =>
      ⟨vs', cross_rel hB.toBaseCore Int.one_pos rv (by simpa only [crossK] using hks) rw' (hsame 1 Int.one_pos), ?_⟩
  by_cases h : ∃ n x, apply_with O O.answer P true n g' vs' = .Ok x
  · obtain ⟨n, x, h⟩ := h
    exact .inr ⟨n, x, x, ⟨h, h⟩, fun x1 x' _ _ hx _ ex _ tx _ d => by
      rw [← (hres _ _ _ _ hx hx tx tx).ev hO hR ex ex O.answer hT.consistentC d]
      exact fo_same_self hB.toBaseCore hfo hk hx d⟩
  · exact .inl fun n x => ⟨fun e => h ⟨n, x, e⟩, fun e => h ⟨n, x, e⟩⟩

end

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  {G : Ty → Kind → Prop} (hA : AsmsFns S Ps G) {A : Id → Bool} (hfo : S.fo A)
  (hq : ∀ i, S.quant i = true → foKind A (S.elemKind i) = true)
  (hpk : S.ParamFo A)
  (hC : Inox.CallPred.Same S.calls Ps P) (hs : FnTyping.SameFns Ps P)
  {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} (hT : TysAt O N S.quant Te T0 tys tys')
  (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f') {D : Bool → Id → List Ty → Kind → Prop}
  (hD : SortsAlike O Ps P N R E T0 S D)
  (hp : ∀ t k, FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D false t k → erase t = t →
    plain (encTy N (O.resolve tys t)))
  (hadm : ∀ ts u ks k, FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D
      (.FunctionType ts u) (.fn ks k) → G (.FunctionType ts u) (.fn ks k) →
    (S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks)) →
    erase (.FunctionType ts u) = .FunctionType ts u →
    Admits O Ps P N R E T0 S (O.resolve tys (.FunctionType ts u)) (.fn ks k))
  (hel : ElemsSame O Ps S R E)
  (hdt : S.asms = false ∨ ∀ ts u ks k,
    FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D (.FunctionType ts u) (.fn ks k) →
    erase (.FunctionType ts u) = .FunctionType ts u → ArgTy S N Te (.TupleType ts) (.tuple ks))
  (hfw : ∀ ts u ks k, FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D (.FunctionType ts u) (.fn ks k) →
    erase (.FunctionType ts u) = .FunctionType ts u →
    ∀ f, admitted O Ps (O.resolve tys (.FunctionType ts u)) f = true →
      ∃ w f', equiv_value f w = true ∧ Rel O P N R E T0 S (.fn ks k) w f')
include hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hp hadm hel hdt hfw

/-- `congr_cross` at the types of `FnsTy`. -/
theorem fnTy_congr
    (hDd : ∀ b s args k, D b s args k → (S.asms = false → TypeDet O Ps (.ADTType s args)) ∧
      SameAns O Ps P N R E T0 S (.ADTType s args) k)
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hA0 : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions)
    (hf : S.asms = false ∨ ArgTy S N Te (.TupleType ts) (.tuple ks))
    (hts : FnsTyAt S N Te (PartsC O Ps P N R T0 S Te) G D false (.TupleType ts) (.tuple ks))
    (hu : FnsTy S N Te (PartsC O Ps P N R T0 S Te) G D u k)
    (ht : erase (.FunctionType ts u) = .FunctionType ts u) (hkf : argFo A (.fn ks k) = true)
    (hk : FK S A k) (hks : crossKs ks = true) {f f' : Value} (hr : RelE O P N R E T0 S (.fn ks k) f f')
    (hc : admissible O Ps (O.lambdas Ps) (O.resolve tys (.FunctionType ts u)) f = true)
    (h1 : O.function_has_type Ps (.Env [] []) f (O.resolve_all tys ts) (O.resolve tys u) = true)
    (h2 : O.function_terminates Ps (.Env [] []) f (O.resolve_all tys ts) = true) :
    O.congruent Ps f = true := by
  have hO := hB.sound
  have htf := ht
  simp only [erase, Ty.FunctionType.injEq] at ht
  simp only [argFo, Bool.and_eq_true] at hkf
  have hte : erase (.TupleType ts) = .TupleType ts := by simp only [erase, ht.1]
  have al := fnTyAt_alike hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hts hp hadm hte
    (by simp only [argFo]; exact hkf.1)
  have alu := fnTyAt_alike hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hu hp hadm ht.2 hkf.2
  have ht1 := fnTy_det hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hp hadm hel hdt hfw hDd hts hte
    (by simp only [argFo]; exact hkf.1)
  have hu1 := fnTy_det hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hT ha hD hp hadm hel hdt hfw hDd hu ht.2 hkf.2
  have det : TypeDet O Ps (O.resolve tys (.TupleType ts)) :=
    hf.elim ht1.1 fun h => argTy_det hB hSo hC hT h hte
  rw [hO.resolve] at al ht1 det hc
  simp only [erase, Ty.TupleType.injEq] at al hc
  exact congr_cross hB hSo hF htot hR (eqs_of_notBoth hA0) hFt al.1 al.2.2.1 det al.2.2.2 ht1.2 alu.2.2.2 hu1.2 hr
    (closure_params hO hr hc) (hA0.imp id fun h => ⟨h, h2⟩) h1 hfo hk hks

end

end Inox.Encoded
