/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Input
import Inox.SameAlike
import Inox.FnAdmit
import Inox.CoverageMove
import Inox.AsmApply

/-!
# The types of functions that the quantifiers of an input range over

`Coverage.encoded` assumes of the types of quantified parameters whose typing need not be determined in
the input that their values relate to those of what the encoder makes of them (`OneWay`).
`Coverage.oneWay` proves it for a coverage of a certificate from `fnsCheck`, where the encoded program
admits the functions that encode one of the input, and no others (`Admits`).
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Typing

theorem bagsOfCheck_sound {Te : Types} {own : List Nat} {ok : Nat → Prop} (h : ∀ i ∈ own, ok i) :
    ∀ (n : Nat) {t : Ty}, sizeOf t < n → bagsOfCheck Te own t = true →
      BagsOf (fun A => ∀ i, TeOf Te i A → ok i) t
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, hn, hc => by
    unfold bagsOfCheck at hc
    unfold BagsOf
    split at hc
    · intro i hi
      have := List.all_eq_true.1 hc _ hi
      simp only [Bool.or_eq_true, List.contains_iff_mem] at this
      rcases this with h1 | h1
      · rw [tyNe_self] at h1; cases h1
      · exact h _ h1
    · exact bagsOfCheck_sound h n (by simp at hn; omega) hc
    · exact bagsOfCheck_sound h n (by simp at hn; omega) hc
    · simp only [Bool.and_eq_true] at hc
      exact ⟨bagsOfCheck_sound h n (by simp at hn; omega) hc.1,
        bagsOfCheck_sound h n (by simp at hn; omega) hc.2⟩
    · trivial
    · simp only [Bool.and_eq_true] at hc
      exact ⟨bagsOfCheck_sound h n (by simp at hn; omega) hc.1,
        bagsOfCheck_sound h n (by simp at hn ⊢; omega) hc.2⟩
    · split <;> simp_all

section
variable {O : Oracle} {N : Names} {T0 : Nat → Ty} {Te : Types} {tys tys' : List TypeBinding}

theorem elemAt_eq (hO : O.Sound) (hT : TysAt O N (TeOf Te) T0 tys tys') {t u : Ty}
    (h : elemAt T0 Te t = some u) : O.resolve tys t = u := by
  unfold elemAt at h
  split at h
  · next hc => cases h; exact resolve_closed hO _ _ hc
  · obtain ⟨⟨i, t'⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    have := List.find?_some hf
    cases tyEq_eq this
    exact hT.1 i _ (List.mem_of_find?_eq_some hf)

theorem atTy_of_elemAt {t u : Ty} (h : elemAt T0 Te t = some u) : atTy T0 Te t = u := by
  unfold atTy
  split <;> simp [h]

theorem getD_eq (hO : O.Sound) (hT : TysAt O N (TeOf Te) T0 tys tys') {t v : Ty}
    (h : O.resolve tys t = v) : O.resolve tys t = (elemAt T0 Te t).getD v := by
  cases he : elemAt T0 Te t with
  | none => exact h
  | some u => exact elemAt_eq hO hT he

theorem consTy_eq (hO : O.Sound) (t : Ty) (ts : List Ty) :
    O.resolve tys (.TupleType (t :: ts)) =
      consTy (O.resolve tys t) (O.resolve tys (.TupleType ts)) := by
  have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
    rw [hO.resolve]
  rw [e, e, hO.resolve_all]
  rfl

theorem atTy_arg (hO : O.Sound) (hr : ∀ p ∈ Te, tyEq p.2 p.2 = true) (hT : TysAt O N (TeOf Te) T0 tys tys') {S : Sig} {t : Ty} {k : Kind}
    (h : ArgTy S N (TeOf Te) t k) : O.resolve tys t = atTy T0 Te t := by
  induction h with
  | @elem i t k h _ _ =>
    have : ∃ u, elemAt T0 Te t = some u := by
      unfold elemAt
      split
      · exact ⟨_, rfl⟩
      · refine Option.isSome_iff_exists.1 ?_
        rw [Option.isSome_map, List.find?_isSome]
        exact ⟨_, h, hr _ h⟩
    obtain ⟨u, hu⟩ := this
    rw [elemAt_eq hO hT hu, atTy_of_elemAt hu]
  | pure _ hc _ =>
    rw [resolve_closed hO _ _ hc]
    exact (atTy_of_elemAt (by simp [elemAt, hc])).symm
  | refine _ ih =>
    rw [atTy]; exact getD_eq hO hT (by rw [hO.resolve]; simp only [ih])
  | bag _ _ _ ih => rw [atTy]; exact getD_eq hO hT (by rw [hO.resolve]; simp only [ih])
  | set _ _ _ ih => rw [atTy]; exact getD_eq hO hT (by rw [hO.resolve]; simp only [ih])
  | map _ _ _ _ _ ih ih' => rw [atTy]; exact getD_eq hO hT (by rw [hO.resolve]; simp only [ih, ih'])
  | tupleNil =>
    have h : elemAt T0 Te (.TupleType []) = some (.TupleType []) := by
      simp [elemAt, closedTy, closedTys]
    rw [elemAt_eq hO hT h, atTy_of_elemAt h]
  | tupleCons _ _ ih ihr =>
    rw [atTy]; exact getD_eq hO hT (by rw [consTy_eq hO, ih, ihr])

/-- What an environment makes of a type of `FnsTy`, from what it makes of the types of elements. -/
theorem atTy_eq (hO : O.Sound) (hr : ∀ p ∈ Te, tyEq p.2 p.2 = true) (hT : TysAt O N (TeOf Te) T0 tys tys') {S : Sig} {ok : Ty → Prop}
    {G : Ty → Kind → Prop} {t : Ty} {k : Kind} (h : FnsTy S N (TeOf Te) ok G t k) :
    O.resolve tys t = atTy T0 Te t := by
  induction h with
  | base h _ => exact atTy_arg hO hr hT h
  | @fn ts u _ _ _ _ _ _ ih ihu =>
    rw [atTy]
    refine getD_eq hO hT ?_
    rw [← ih, ← ihu]
    have e : O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := by rw [hO.resolve]
    rw [e, hO.resolve]
    rfl
  | tupleCons _ _ ih ihr =>
    rw [atTy]; exact getD_eq hO hT (by rw [consTy_eq hO, ih, ihr])

end

/-- `FnsTy` at a signature with more elements. -/
theorem _root_.Inox.Encoded.FnsTy.move {S : Sig} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)}
    {ta : Id → List Ty → Bool} {qt : Nat → Bool} (hX : S.Extends ek fa ta qt) {N : Names} {Te : Nat → Ty → Prop}
    {ok : Ty → Prop} {G : Ty → Kind → Prop} {t : Ty} {k : Kind} (h : FnsTy S N Te ok G t k) :
    FnsTy (S.withElems ek fa ta qt) N Te ok G t k := by
  induction h with
  | base h ho => exact .base (h.move hX) ho
  | fn hg hc _ _ ih ihu => exact .fn hg (fun h => (hc h).move hX) ih ihu
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr

theorem fnTyCheck_sound {N : Names} {S : CSig} {T0 : Nat → Ty} {Te : Types} {own : List Nat}
    {G : List (Ty × Kind)} {ok : Nat → Prop} (h : ∀ i ∈ own, ok i) :
    ∀ (n : Nat) {t : Ty} {k : Kind}, sizeOf t < n → fnTyCheck N S T0 Te own G t k = true →
      FnsTy S.sig N (TeOf Te) (fun A => ∀ i, TeOf Te i A → ok i)
        (fun t k => (atTy T0 Te t, k) ∈ G) t k
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, k, hn, hc => by
    rw [fnTyCheck.eq_def] at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true] at hc
      exact .base (argTyCheck_sound _ (Nat.lt_succ_self _) hc.1)
        (bagsOfCheck_sound h _ (Nat.lt_succ_self _) hc.2)
    · split at hc
      · next ts u ks k =>
        simp only [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨⟨⟨t', k'⟩, hm, ht, hk⟩, hcmp⟩, h1⟩, h2⟩ := hc
        cases tyEq_eq ht
        cases kindEq_eq hk
        refine .fn hm (fun hks => ?_) (fnTyCheck_sound h n (by have := size_ty_pos u; simp at hn ⊢; omega) h1)
          (fnTyCheck_sound h n (by have := size_pos ts; simp at hn; omega) h2)
        rcases hcmp with hcmp | hcmp
        · rw [hks] at hcmp; cases hcmp
        · exact argTyCheck_sound _ (Nat.lt_succ_self _) hcmp
      · simp only [Bool.and_eq_true] at hc
        exact .tupleCons (fnTyCheck_sound h n (by simp at hn; omega) hc.1)
          (fnTyCheck_sound h n (by simp at hn ⊢; omega) hc.2)
      · cases hc

/-- A type of functions of a coverage, in environments that make the types of elements theirs. -/
def Coverage.FnsAt (C : Coverage) (O : Oracle) (T0 : Nat → Ty) (S : Sig) (t : Ty) (k : Kind) : Prop :=
  (t, k) ∈ C.fnKinds ∧ erase t = t ∧
    ∃ (Te : Types) (tys tys' : List TypeBinding) (ts : List Ty) (u : Ty) (ks : List Kind) (k' : Kind),
      TysAt O C.names (TeOf Te) T0 tys tys' ∧ k = .fn ks k' ∧
        t = O.resolve tys (.FunctionType ts u) ∧ (S.cmpArgs ks = true →
          ArgTy S C.names (TeOf Te) (.TupleType ts) (.tuple ks))

/-- Programs with the same functions have the same function types. -/
theorem ftOf_same {Ps P : Program} (h : FnTyping.SameFns Ps P) :
    Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps := by
  cases Ps; cases P; exact h.symm

/-- The values of the types of quantified parameters whose typing need not be determined in the input
relate to those of what the encoder makes of these types, where the values of the elements `C.own` of
bags are of their types, the encoded program admits the encodings of functions of the input, and its
evaluation keeps type checks. -/
theorem Coverage.oneWay {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
    {Ko : Value → Prop} {inv bi eq b1 b2 : Id} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    (hX : C.sig.sig.Extends ek fa ta qt)
    (hT0 : ∀ L k t t', (L, k, t, t') ∈ C.sig.fns → ∀ p ∈ L, T0 p.1 = elemTy C.elems p.1)
    (hB : Base O Ps P C.names R E T0 Ko (C.sig.sig.withElems ek fa ta qt) inv bi eq b1 b2)
    (hFn : Funs O Ps P C.names T0 (C.sig.sig.withElems ek fa ta qt))
    (hRs : Inox.FEquivalent.FRespects noGraph O Ps)
    (hR : Inox.FEquivalent.FRespects noGraph O P) (hs : FnTyping.SameFns Ps P)
    {plain : Ty → Prop} (hK : Keeps O P plain)
    (hp : ∀ Te tys tys', TysAt O C.names (TeOf Te) T0 tys tys' → ∀ t k,
      FnsTy (C.sig.sig.withElems ek fa ta qt) C.names (TeOf Te) (fun A => ∀ i, TeOf Te i A →
        OwnedC O P C.names R T0 i) (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds)
        t k → erase t = t → plain (encTy C.names (O.resolve tys t)))
    (he : ∀ i, qt i = true → ∀ gt v v', R i v v' →
      O.has_type Ps (.Env [] []) v (T0 i) = true →
      ValChecks O P gt (encTy C.names (T0 i)) v' →
        O.has_type P (.Env [] []) v' (encTy C.names (T0 i)) = true)
    (how : ∀ i ∈ C.own, OwnedC O P C.names R T0 i)
    {A : Id → Bool} (hfo : (C.sig.sig.withElems ek fa ta qt).fo A)
    (hq : ∀ i, (C.sig.sig.withElems ek fa ta qt).quant i = true →
      foKind A ((C.sig.sig.withElems ek fa ta qt).elemKind i) = true)
    (hpk : foKind A (C.sig.sig.withElems ek fa ta qt).paramKind = true)
    (hak : ∀ L k t t', (L, k, t, t') ∈ C.sig.fns → argFo A k = true)
    (hna : (C.sig.sig.withElems ek fa ta qt).asms = false ∨
      Inox.AsmConverse.ftOf Ps = .TotalFunctions)
    (ha : ∀ t k, C.FnsAt O T0 (C.sig.sig.withElems ek fa ta qt) t k →
      Admits O Ps P C.names R E T0 Ko (C.sig.sig.withElems ek fa ta qt) t k) :
    OneWay O Ps P C.names R E T0 Ko (C.sig.sig.withElems ek fa ta qt) := by
  rintro Te k t t' ⟨L, hm, rfl⟩ tys tys' hT
  have h := List.all_eq_true.1 ((Bool.and_eq_true _ _).mp hC.2.2.2.2.2).1 _ hm
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨htot, he1⟩, he2⟩, hrf⟩, hty⟩ := h
  cases tyEq_eq he2
  have hFT := (fnTyCheck_sound how _ (Nat.lt_succ_self _) hty).move hX
  have hO := hB.sound
  have hrf := List.all_eq_true.1 hrf
  have hSo : (C.sig.sig.withElems ek fa ta qt).Ok := sigOk_sound hC.1
  refine fnTy_fwd hB hRs hR hT ((fnTy_alike hB hR.oracle hK hSo hFn htot (ftOf_same hs) hna hfo hq hpk hFn.2.2.2
    hs hT he (fun _ _ _ _ hr => apply_alike_base hB hSo hFn hR.oracle (ftOf_same hs) htot hr)
    hFT (hp L tys tys' hT) (fun ts u ks k hf hg hc he => ha _ _ ⟨?_, ?_, L, tys, tys', ts, u, ks, k,
      hT, rfl, rfl, hc⟩) (tyEq_eq he1) (hak _ _ _ _ hm)).imp_right And.left)
  · have e := hT0 _ _ _ _ hm
    have hT' : TysAt O C.names (TeOf L) (elemTy C.elems) tys tys' :=
      ⟨fun i T h => e (i, T) h ▸ hT.1 i T h, fun i T h => e (i, T) h ▸ hT.2.1 i T h, hT.2.2⟩
    rw [atTy_eq hO hrf hT' hf]
    exact hg
  · exact fnTy_erase hB.toBaseCore hT hf he

theorem litKind_sound {u : Ty} {k : Kind} (h : litKind u k = true) {b : Expr} {w : Value} {k' : Kind}
    (hb : constVal b = some (w, k')) (hu : u = constTy b) : k = k' := by
  subst hu
  cases b <;> simp only [constVal, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨-, rfl⟩ := hb <;> simp only [constTy] at h <;> unfold litKind at h <;>
    split at h <;> simp_all

/-- A literal relates to itself at a kind of `litKindAt`, where the literals of the kinds of the elements
of bags are such elements. -/
theorem litKindAt_rel {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig} {C : CSig}
    {u : Ty} {k : Kind} (hR : ∀ i, k = .elem i → ∀ b w, constVal b = some (w, elemKindAt C i) → R i w w)
    (h : litKindAt C u k = true) {b : Expr} {w : Value} {k' : Kind} (hb : constVal b = some (w, k'))
    (hu : u = constTy b) : Encoded.Rel O P N R E T0 Ko S k w w := by
  unfold litKindAt at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · cases litKind_sound h hb hu
    exact const_rel hb
  · split at h
    · next i =>
      exact .elem i _ _ (hR i rfl b w (litKind_sound h hb hu ▸ hb))
    · cases h

/-- What the check says of a type of functions and its kind. -/
theorem Coverage.fnKinds_sound {C : Coverage} (hC : C.Ok) {t : Ty} {k : Kind}
    (h : (t, k) ∈ C.fnKinds) : noBag C.names t = true ∧ (∀ k', (t, k') ∈ C.fnKinds → k = k') ∧
      ∀ ts u ks k0, t = .FunctionType ts u → k = .fn ks k0 → litKindAt C.sig u k0 = true := by
  have h' := List.all_eq_true.1 ((Bool.and_eq_true _ _).mp hC.2.2.2.2.2).2 _ h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  refine ⟨h1, fun k' hk' => ?_, ?_⟩
  · rcases h3 _ hk' with h | h
    · rw [tyNe_self] at h; cases h
    · exact kindEq_eq h
  · rintro ts u ks k0 rfl rfl
    exact h2

/-- The oracle of the encoded program that admits the encodings of the functions of the input at the
types of functions of a coverage does so, where each of these functions has an encoding that type
checks. -/
theorem Coverage.admits {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
    {Ko : Value → Prop} {S : Sig}
    (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    {L : List LambdaEntry} (hT0 : ∀ i, erase (T0 i) = T0 i)
    (hfwd : ∀ t k, (t, k) ∈ C.fnKinds → erase t = t → ∀ f, O.has_type Ps (.Env [] []) f t = true →
      ∃ w f', equiv_value f w = true ∧ Encoded.Rel O P C.names R E T0 Ko S k w f' ∧
        admissible O P L (encTy C.names t) f' = true)
    (hlit : ∀ i, (∃ ts u ks, (.FunctionType ts u, .fn ks (.elem i)) ∈ C.fnKinds) → ∀ b w,
      constVal b = some (w, elemKindAt C.sig i) → R i w w) {t : Ty} {k : Kind}
    (h : C.FnsAt (encOracle O Ps P C.names R E T0 Ko S C.fnKinds L) T0 S t k) :
    Admits (encOracle O Ps P C.names R E T0 Ko S C.fnKinds L) Ps P C.names R E
      T0 Ko S t k := by
  have hO1 := encOracle_sound (P := P) (N := C.names) (R := R) (E := E) (T0 := T0)
    (Ko := Ko) (S := S) (G := C.fnKinds) (L := L) hO hT hR hne
  obtain ⟨hm, he, Te, tys, tys', ts, u, ks, k', hTy, rfl, rfl, hc⟩ := h
  have e : ∀ ts u, (encOracle O Ps P C.names R E T0 Ko S C.fnKinds L).resolve tys
      (.FunctionType ts u) = .FunctionType _ _ := fun ts u => hO1.resolve _ _
  rw [e] at hm he ⊢
  obtain ⟨-, -, h3⟩ := C.fnKinds_sound hC hm
  refine encOracle_admits hO hT hR hne (fun t k k' h h' => (C.fnKinds_sound hC h).2.1 _ h')
    (fun t k h => (C.fnKinds_sound hC h).1) hm he (fun hks => ?_)
    (fun b w k' hb hu => litKindAt_rel (fun i hi => hlit i ⟨_, _, _, hi ▸ hm⟩)
      (h3 _ _ _ _ rfl rfl) hb hu) (hfwd _ _ hm he)
  have := argTy_resolved hO1 hT0 hTy (hc hks)
  rw [hO1.resolve] at this
  simp only [erase, Ty.FunctionType.injEq] at this he
  rwa [he.1] at this

end Inox.Input
