/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Encoded
import Inox.ArgTyping

/-!
# The hypotheses on the elements of bags can be met

The theorem of the encoding (`Encodes`) is about a predicate `K` of the elements of bags and an
equality `E` on them, with the hypotheses of `Base`. `base_exists` gives both, for elements that are
integers, booleans, the values of a type parameter, or those of a sort of flat fields: the
hypotheses don't contradict each other, and none but those on the definitions of the programs is
left to a user of the theorem.

`K` holds of the values of the type of the elements and of those of their kind, which are the
constructors of the sort with fields of the kinds of its fields. `E` compares two of them up to
the type arguments of their constructors (`strip`), as the equality of the semantics does
(`flat_value_eq`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

mutual
/-- A value without the type arguments of its constructors. -/
def strip : Value → Value
  | .ADTV c _ vs => .ADTV c [] (stripAll vs)
  | .TupleV vs => .TupleV (stripAll vs)
  | v => v
def stripAll : List Value → List Value
  | [] => []
  | v :: vs => strip v :: stripAll vs
end

/-- Values of flat kinds. -/
inductive FlatV (S : Sig) : Kind → Value → Prop where
  | int (n : Int) : FlatV S .int (.IntV n)
  | bool (b : Bool) : FlatV S .bool (.BoolV b)
  | prim {c : Inox.Prim.PrimC} {v : Value} (h : c.has v = true) : FlatV S (.prim c) v
  | tupleNil : FlatV S (.tuple []) (.TupleV [])
  | tupleCons {k : Kind} {ks : List Kind} {v : Value} {vs : List Value} (h : FlatV S k v)
      (hr : FlatV S (.tuple ks) (.TupleV vs)) : FlatV S (.tuple (k :: ks)) (.TupleV (v :: vs))
  | adt {c s : Id} {fs : List (Id × Kind)} {tps : List Ty} {vs : List Value}
      (h : S.ctors c = some (s, fs)) (hr : FlatV S (.tuple (fs.map Prod.snd)) (.TupleV vs)) :
      FlatV S (.adt s) (.ADTV c tps vs)

section
variable {O : Oracle} {Ps P Q : Program} {N : Names} {K : Value → Prop}
  {E : Value → Value → Bool} {T0 : Ty} {Ko : Value → Prop} {S : Sig} {inv bi eq b1 b2 : Id}

theorem flatV_of_rel {k : Kind} {v v' : Value} (h : Rel O P N K E T0 Ko S k v v') :
    FlatKind S k → FlatV S k v := by
  induction h with
  | int => exact fun _ => .int _
  | bool => exact fun _ => .bool _
  | prim _ _ hv => exact fun _ => .prim hv
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hf
    cases hf with
    | tuple hks => exact .tupleCons (ih (hks _ (by simp))) (ihr (.tuple fun k hk => hks k (by simp [hk])))
  | adt hc _ ih =>
    intro hf
    cases hf with
    | adt hfs => exact .adt hc (ih (.tuple fun k hk => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
        exact hfs _ _ hc p hp))
  | _ => intro hf; cases hf

theorem flatV_closure {k : Kind} {v : Value} (h : FlatV S k v) : has_closure v = false := by
  have key : ∀ {k v}, FlatV S k v → has_closure v = false ∧
      ∀ vs, v = .TupleV vs → any_has_closure vs = false := by
    intro k v h
    induction h with
    | int | bool => exact ⟨rfl, by simp⟩
    | @prim c v hv => cases c <;> cases v <;> simp_all [Inox.Prim.PrimC.has, has_closure]
    | tupleNil => exact ⟨by simp [has_closure, any_has_closure], by simp [any_has_closure]⟩
    | tupleCons _ _ ih ihr =>
      have h2 := ihr.2 _ rfl
      exact ⟨by simp [has_closure, any_has_closure, ih.1, h2], by simp [any_has_closure, ih.1, h2]⟩
    | adt _ _ ih => exact ⟨by simp [has_closure, ih.2 _ rfl], by simp⟩
  exact (key h).1

open Classical in
/-- The equality of the semantics compares values of a flat kind up to the type arguments of their
constructors. -/
theorem flat_value_eq (hO : O.Sound) (hC : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn c s fs Q)
    (fuel : Int) {k : Kind} {v : Value} (h : FlatV S k v) :
    ∀ {w : Value}, FlatV S k w → O.value_eq Q fuel v w = .Ok (decide (strip v = strip w)) := by
  have key : ∀ {k v}, FlatV S k v → (∀ {w}, FlatV S k w →
      O.value_eq Q fuel v w = .Ok (decide (strip v = strip w))) ∧
      ∀ vs ws, v = .TupleV vs → FlatV S k (.TupleV ws) →
        O.values_eq Q fuel vs ws = .Ok (decide (stripAll vs = stripAll ws)) := by
    intro k v h
    induction h with
    | int n =>
      refine ⟨fun hw => ?_, by simp⟩
      cases hw
      rw [hO.value_eq]
      simp [strip]
    | bool n =>
      refine ⟨fun hw => ?_, by simp⟩
      cases hw
      rw [hO.value_eq]
      simp [strip]
    | @prim c v hv =>
      refine ⟨fun hw => ?_, ?_⟩
      · cases hw with
        | prim hw =>
          rename_i w
          rw [hO.value_eq]
          cases c <;> cases v <;> cases w <;>
            simp_all [Inox.Prim.PrimC.has, strip]
      · rintro vs ws rfl
        cases c <;> simp [Inox.Prim.PrimC.has] at hv
    | tupleNil =>
      have h2 : ∀ vs ws, Value.TupleV [] = .TupleV vs → FlatV S (.tuple []) (.TupleV ws) →
          O.values_eq Q fuel vs ws = .Ok (decide (stripAll vs = stripAll ws)) := by
        intro vs ws e hw
        cases e
        cases hw
        rw [hO.values_eq]
        simp
      refine ⟨fun hw => ?_, h2⟩
      cases hw
      rw [hO.value_eq]
      simp only [strip]
      simpa using h2 _ _ rfl .tupleNil
    | @tupleCons k ks v vs _ _ ih ihr =>
      have h2 : ∀ us ws, Value.TupleV (v :: vs) = .TupleV us → FlatV S (.tuple (k :: ks)) (.TupleV ws) →
          O.values_eq Q fuel us ws = .Ok (decide (stripAll us = stripAll ws)) := by
        intro us ws e hw
        cases e
        cases hw with
        | tupleCons hw hws =>
          rw [hO.values_eq]
          simp only [ih.1 hw, stripAll, List.cons.injEq]
          rename_i w ws
          by_cases e : strip v = strip w
          · simp only [e, decide_true, dite_true, true_and]
            exact ihr.2 _ _ rfl hws
          · simp [e]
      refine ⟨fun hw => ?_, h2⟩
      cases hw with
      | tupleCons hw hws =>
        rw [hO.value_eq]
        simp only [strip, Value.TupleV.injEq]
        exact h2 _ _ rfl (.tupleCons hw hws)
    | @adt c s fs tps vs hc _ ih =>
      refine ⟨fun hw => ?_, by simp⟩
      cases hw with
      | @adt d _ fs' tps' ws hd hws =>
        have hq : sort_equality Q c = none := by
          have := hC c s fs hc
          cases Q with
          | Program _ cs ss _ _ _ =>
          obtain ⟨_, _, h1, _, h2⟩ := this
          simp [sort_equality, h1, h2]
        rw [hO.value_eq]
        simp only [hq, strip, Value.ADTV.injEq, true_and]
        by_cases e : c = d
        · subst e
          rw [hc] at hd
          cases hd
          simp only [dite_true, true_and]
          exact ih.2 _ _ rfl hws
        · simp [e]
  exact fun {_} hw => (key h).1 hw

open Inox.Local in
/-- A type `T0` of elements that `Base` can be met for, with the kind of their expressions: a type
parameter, or a type without refinements nor bags whose values are of a flat kind, and whose sorts
with type arguments are of `oks`. The kind of their expressions may be `elem` for integers and
booleans too. -/
inductive ElemOf (S : Sig) (N : Names) (oks : Id → Bool) : Ty → Prop where
  | tparam {a : Id} (h : S.elemKind = .elem) : ElemOf S N oks (.TypeParameter a)
  | int (h : S.elemKind = .elem) : ElemOf S N oks .IntegerType
  | bool (h : S.elemKind = .elem) : ElemOf S N oks .BooleanType
  | pure {T : Ty} (h : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] T)
      (hκ : S.elemKind = pureKind S.elemKind T) (he : erase T = T)
      (hb : encTy N T = T ∧ noBag N T = true) (hp : plainTy oks (fun _ => true) T = true) :
      ElemOf S N oks T

open Inox.Local in
/-- No sort is plain by assumption. -/
theorem plainSorts_none (Q : Program) : PlainSorts Q fun _ => false := by
  cases Q
  exact ⟨by simp, by simp⟩

open Inox.Local in
/-- The typing of the values of a plain type is that of a type of elements, in a program where it
is well-founded. -/
theorem elemTy_of_plain (hO : O.Sound) {oks : Id → Bool} (hP : PlainSorts Q oks) {T0 : Ty}
    (he : erase T0 = T0) (hp : plainTy oks (fun _ => true) T0 = true)
    (hw : ∀ v, O.WF (.has_type Q (.Env [] []) v T0)) : ElemTy O Q T0 := by
  have key : ∀ tenv vars T v, O.resolve tenv T = T0 →
      O.Det (.has_type Q (.Env tenv vars) v T) (O.has_type Q (.Env [] []) v T0) :=
    fun tenv vars T v hr =>
      (det_has_type_resolved hO hP (w' := []) hr hp _).2 (hO.det_answer (hw v))
  exact ⟨he, Inox.Bridge.resolve_empty hO T0, fun tenv vars T v hr => ⟨_, key tenv vars T v hr⟩,
    fun tenv vars T v hr => hO.det (key tenv vars T v hr)⟩

theorem erase_ne_refine : ∀ (t : Ty) {x : Id} {u : Ty} {p : Expr}, erase t ≠ .RefinementType x u p
  | .RefinementType _ t _, _, _, _ => by simpa only [erase] using erase_ne_refine t
  | .TypeParameter _, _, _, _ | .TupleType _, _, _, _ | .SetType _, _, _, _ | .BagType _, _, _, _
  | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _ | .ADTType _ _, _, _, _
  | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ | .IntegerType, _, _, _ | .BooleanType, _, _, _
  | .UnitType, _, _, _ | .CharType, _, _, _ | .RealType, _, _, _ | .StringType, _, _, _
  | .BVType _ _, _, _, _ | .FPType _ _, _, _, _ | .RoundingModeType, _, _, _
  | .PropType, _, _, _ => by simp [erase]

theorem pow2_pos (n : Int) : 0 < pow2 n := by
  rw [pow2]
  split
  · decide
  · have := pow2_pos (n - 1)
    omega
termination_by n.toNat

/-- The types of flat kinds without sorts have values. -/
theorem pure_inhab (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop}
    {κ : Kind} : ∀ {T : Ty}, PureTy D ok R [] T → erase T = T → inhKind (pureKind κ T) = true →
      FlatKind S (pureKind κ T) → ∃ v, O.WF (.has_type Q (.Env [] []) v T) ∧
        O.has_type Q (.Env [] []) v T = true := by
  have prim : ∀ {T : Ty} {v : Value}, Inox.Local.primTy T = true → prim_has_type v T = true →
      ∃ v, O.WF (.has_type Q (.Env [] []) v T) ∧ O.has_type Q (.Env [] []) v T = true := by
    intro T v h hv
    have hw : O.WF (.has_type Q (.Env [] []) v T) := by
      cases T <;> simp [Inox.Local.primTy] at h <;> wf_leaf
    refine ⟨v, hw, ?_⟩
    rw [hO.has_type _ _ _ _ hw]
    cases T <;> simp [Inox.Local.primTy] at h <;> exact hv
  intro T h
  generalize hB : ([] : List Id) = B at h
  induction h with
  | int => exact fun _ _ _ => prim (v := .IntV 0) rfl rfl
  | bool => exact fun _ _ _ => prim (v := .BoolV true) rfl rfl
  | prim h =>
    intro _ _ _
    cases h with
    | unit => exact prim (v := .UnitV) rfl rfl
    | char => exact prim (v := .CharV 0) rfl rfl
    | real => exact prim (v := .RealV 0 1) rfl (by simp [prim_has_type, abs, gcd])
    | string => exact prim (v := .StringV []) rfl (by simp [prim_has_type, valid_chars])
    | bv s w => exact prim (v := .BVV s w 0) rfl (by simp [prim_has_type, pow2_pos w])
    | fp e s =>
      exact prim (v := .FPV e s 0) rfl (by
        simp [prim_has_type, pow2_pos (e + s), fp_canonical, fp_nan, fp_frac])
    | rm => exact prim (v := .RoundingModeV .RNE) rfl rfl
  | @tuple ts ht ih =>
    intro he hi hf
    simp only [erase, Ty.TupleType.injEq] at he
    simp only [pureKind, inhKind] at hi hf
    replace hf : ∀ k ∈ pureKinds κ ts, FlatKind S k := by cases hf; assumption
    clear ht
    induction ts with
    | nil =>
      have w0 : O.WF (.have_types Q (.Env [] []) [] []) := by wf_leaf
      have w1 : O.WF (.has_type Q (.Env [] []) (.TupleV []) (.TupleType [])) := by wf_of [w0]
      refine ⟨.TupleV [], w1, ?_⟩
      rw [hO.has_type _ _ _ _ w1]
      simp only
      rw [hO.have_types _ _ _ _ w0]
    | cons t ts iht =>
      simp only [erase_all, List.cons.injEq, pureKinds, inhKinds, Bool.and_eq_true] at he hi hf
      obtain ⟨v, w1, h1⟩ := ih t (by simp) he.1 hi.1 (hf _ (by simp))
      obtain ⟨vt, w2, h2⟩ := iht (fun t h => ih t (by simp [h])) he.2 hi.2
        (fun k h => hf k (by simp [h]))
      cases vt with
      | TupleV vs =>
        obtain ⟨w, e⟩ := tuple_typed hO w1 w2
        exact ⟨.TupleV (v :: vs), w, by rw [e, h1, h2]; rfl⟩
      | _ => rw [hO.has_type _ _ _ _ w2] at h2; simp at h2
  | tparam h => subst hB; cases h
  | refine _ _ _ _ => intro he; exact absurd he (erase_ne_refine _)
  | set _ _ _ | map _ _ _ _ _ _ => intro _ _ hf; cases hf
  | adt _ _ _ _ _ => intro _ hi _; simp [pureKind, inhKind] at hi
  | sigma _ _ _ => intro he; simp [erase] at he

open Classical in
/-- The equality on elements: that of their values without type arguments. -/
noncomputable def flatEq (a b : Value) : Bool := decide (strip a = strip b)

open Inox.Local in
/-- The hypotheses of `Base` on the elements of bags can be met, given those on the definitions of
the programs. -/
theorem base_exists (hO : O.Sound) (hT : O.TypingWF P) (hN : N.Distinct) (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hW : HasWrap N eq P) (hot : OnlyTrees N P) (how : OnlyWrap N P)
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P)
    (hKoS : ∀ fuel a b, Ko a → Ko b → O.value_eq Ps fuel a b = .Ok (flatEq a b))
    (hKo : ∀ fuel a b, Ko a → Ko b → O.value_eq P fuel a b = .Ok (flatEq a b))
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn c s fs Ps)
    (cP : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn c s fs P)
    (pS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn c s fs Ps)
    (pP : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn c s fs P)
    (hm : ∀ f g, S.merge = some (f, g) → MergeIn f g P)
    (hE : S.extEq = false → ∃ fns cs ss is ft, Ps = .Program fns cs ss is .NoFunctionEquality ft)
    (sS : SortsIn S.sorts S.invs Ps) (sP : SortsIn S.sorts S.invs P) {oks : Id → Bool}
    (hoS : PlainSorts Ps oks) (hoP : PlainSorts P oks) (hT0 : ElemOf S N oks T0) :
    ∃ K, (∀ v, O.has_type P (.Env [] []) v T0 = true → K v) ∧
      Base O Ps P N K flatEq T0 Ko S inv bi eq b1 b2 := by
  have wS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo sS)
  have wP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo sP)
  have leaf : S.elemKind = .elem → ∀ {T}, ElemOf S N oks T → T = .IntegerType ∨ T = .BooleanType ∨ (∃ a, T = .TypeParameter a) := by
    intro hk T h
    cases h with
    | tparam _ => exact .inr (.inr ⟨_, rfl⟩)
    | int _ => exact .inl rfl
    | bool _ => exact .inr (.inl rfl)
    | pure h hκ he _ _ =>
      rw [hk] at hκ
      cases h with
      | int => exact .inl rfl
      | bool => exact .inr (.inl rfl)
      | prim h => cases h <;> simp [pureKind] at hκ
      | tparam h => cases h
      | refine _ _ _ => exact absurd he (erase_ne_refine _)
      | _ => simp [pureKind] at hκ
  -- the kind of the elements, whose values are flat
  have hκ : ∃ κ, (S.elemKind = .elem ∨ S.elemKind = κ) ∧
      (∀ v, O.has_type P (.Env [] []) v T0 = true → FlatV S κ v) := by
    cases hT0 with
    | int h =>
      refine ⟨.int, .inl h, fun v hv => ?_⟩
      rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv
      cases v <;> simp [prim_has_type] at hv
      exact .int _
    | bool h =>
      refine ⟨.bool, .inl h, fun v hv => ?_⟩
      rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv
      cases v <;> simp [prim_has_type] at hv
      exact .bool _
    | tparam h =>
      refine ⟨.int, .inl h, fun v hv => ?_⟩
      rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv
      simp only [env_types, lookup_type] at hv
      cases v <;> simp at hv
      exact .int _
    | pure h hκ he hb hp =>
      by_cases hk : S.elemKind = .elem
      · rcases leaf hk (.pure h hκ he hb hp) with rfl | rfl | ⟨a, rfl⟩
        · refine ⟨.int, .inl hk, fun v hv => ?_⟩
          rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv
          cases v <;> simp [prim_has_type] at hv
          exact .int _
        · refine ⟨.bool, .inl hk, fun v hv => ?_⟩
          rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv
          cases v <;> simp [prim_has_type] at hv
          exact .bool _
        · cases h with
          | prim h => cases h
          | tparam h => cases h
      · refine ⟨_, .inr hκ, fun v hv => ?_⟩
        exact flatV_of_rel (rel_pure (P := P) (N := N) (K := fun _ => False)
          (E := fun _ _ => false) (T0 := .IntegerType) (Ko := Ko) hO hSo sP wP
          (sizeOf v) v (Nat.le_refl _) 0 [] h (by simp [Cond]) hv)
          (hκ ▸ hSo.2.2.2.resolve_left hk)
  obtain ⟨κ, hκ, typedV⟩ := hκ
  let K' : Value → Prop := fun v =>
    O.has_type P (.Env [] []) v T0 = true ∨ (S.elemKind ≠ .elem ∧ FlatV S S.elemKind v)
  have toV : ∀ v, K' v → FlatV S κ v := by
    rintro v (h | ⟨h, hv⟩)
    · exact typedV v h
    · rwa [hκ.resolve_left h] at hv
  have keyOf : ∀ {Q : Program} {J : Value → Prop},
      (∀ fuel a b, J a → J b → O.value_eq Q fuel a b = .Ok (flatEq a b)) → KeyEq O Q J flatEq :=
    fun h => {
      eq := h
      refl := fun _ _ => by simp [flatEq]
      symm := fun _ _ _ _ h => by simpa [flatEq, eq_comm] using h
      trans := fun _ _ _ _ _ _ h1 h2 => by
        simp only [flatEq, decide_eq_true_eq] at *
        exact h1.trans h2 }
  -- the typing of the elements, which is well-founded and the same in both programs
  have wf : ∀ {Q : Program}, SortsIn S.sorts S.invs Q → Inox.CallPred.Defines S.calls Q →
      ∀ v, O.WF (.has_type Q (.Env [] []) v T0) := by
    intro Q sQ dQ v
    cases hT0 with
    | pure h _ _ _ _ =>
      exact pure_wf hO sQ hSo.1 (Inox.CallPred.pred_wf (O := O) dQ (invCalls hSo sQ)) (n := 0)
        (tenv' := []) [] h (by simp [Cond]) v
    | _ => wf_leaf
  have erased : erase T0 = T0 := by
    cases hT0 with
    | pure _ _ he _ _ => exact he
    | _ => rfl
  have plain : plainTy oks (fun _ => true) T0 = true := by
    cases hT0 with
    | pure _ _ _ _ hp => exact hp
    | _ => rfl
  refine ⟨K', fun v h => .inl h, {
    sound := hO, typing := hT, names := hN, bags := hP, sort := hS, wrap := hW
    onlyTrees := hot, onlyWrap := how, equals := hQ, h12 := h12
    keyS := keyOf fun fuel a b ha hb => flat_value_eq hO cS fuel (toV a ha) (toV b hb)
    key := keyOf fun fuel a b ha hb => flat_value_eq hO cP fuel (toV a ha) (toV b hb)
    keyOS := keyOf hKoS, keyO := keyOf hKo
    elems := fun v h => .inl h
    ctorS := cS, ctor := cP, pctorS := pS, merge := hm, pctor := pP
    noClosure := fun v h => flatV_closure (toV v h)
    elemTyS := elemTy_of_plain hO hoS erased plain (wf sS hC.1)
    elemTy := elemTy_of_plain hO hoP erased plain (wf sP hC.2)
    noBag := ?_
    inhab := ?_
    elemsS := fun v => ?_
    kindK := fun hne v h => .inr ⟨hne, flatV_of_rel h (hSo.2.2.2.resolve_left hne)⟩
    noFunEq := hE, sortsS := sS, sortsP := sP }⟩
  · cases hT0 with
    | pure _ _ _ hb _ => exact hb
    | _ => exact ⟨rfl, rfl⟩
  · intro hi
    by_cases hk : S.elemKind = .elem
    · rcases leaf hk hT0 with rfl | rfl | ⟨a, rfl⟩
      · exact ⟨.IntV 0, by rw [hO.has_type _ _ _ _ (by wf_leaf)]; rfl⟩
      · exact ⟨.BoolV true, by rw [hO.has_type _ _ _ _ (by wf_leaf)]; rfl⟩
      · exact ⟨.IntV 0, by rw [hO.has_type _ _ _ _ (by wf_leaf)]; rfl⟩
    · cases hT0 with
      | pure h hκ he _ _ =>
        obtain ⟨v, _, hv⟩ := pure_inhab (Q := P) hO h he (hκ ▸ hi)
          (hκ ▸ hSo.2.2.2.resolve_left hk)
        exact ⟨v, hv⟩
      | tparam h | int h | bool h => exact absurd h hk
  · cases hT0 with
    | pure h _ _ _ _ =>
      exact has_type_same hO sS sP hSo.1 wS wP (Inox.CallPred.pred_same hO hC sS sP (invCalls hSo sS))
        (sizeOf v) v (Nat.le_refl _) 0 [] [] h (by simp [Cond])
    | int _ | bool _ => rw [hO.has_type _ _ _ _ (by wf_leaf), hO.has_type _ _ _ _ (by wf_leaf)]
    | tparam _ =>
      rw [hO.has_type _ _ _ _ (by wf_leaf), hO.has_type _ _ _ _ (by wf_leaf)]
      simp [env_types, lookup_type]

end

end Inox.Encoded
