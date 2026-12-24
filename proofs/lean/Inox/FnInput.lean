/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Input
import Inox.SameAlike
import Inox.FnsData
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
variable {O : Oracle} {N : Names} {Q : Nat → Bool} {T0 : Nat → Ty} {Te : Types} {tys tys' : List TypeBinding}

theorem elemAt_eq (hO : O.Sound) (hT : TysAt O N Q (TeOf Te) T0 tys tys') {t u : Ty}
    (h : elemAt T0 Te t = some u) (hx : erase (O.resolve tys t) = O.resolve tys t) : O.resolve tys t = u := by
  unfold elemAt at h
  split at h
  · next hc => cases h; exact resolve_closed hO _ _ hc
  · obtain ⟨⟨i, t'⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    have := List.find?_some hf
    cases tyEq_eq this
    rw [← hx]
    exact hT.1 i _ (List.mem_of_find?_eq_some hf)

theorem atTy_of_elemAt {t u : Ty} (h : elemAt T0 Te t = some u) : atTy T0 Te t = u := by
  unfold atTy
  split <;> simp [h]

theorem getD_eq (hO : O.Sound) (hT : TysAt O N Q (TeOf Te) T0 tys tys') {t v : Ty}
    (hx : erase (O.resolve tys t) = O.resolve tys t)
    (h : O.resolve tys t = v) : O.resolve tys t = (elemAt T0 Te t).getD v := by
  cases he : elemAt T0 Te t with
  | none => exact h
  | some u => exact elemAt_eq hO hT he hx

theorem consTy_eq (hO : O.Sound) (t : Ty) (ts : List Ty) :
    O.resolve tys (.TupleType (t :: ts)) =
      consTy (O.resolve tys t) (O.resolve tys (.TupleType ts)) := by
  have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
    rw [hO.resolve]
  rw [e, e, hO.resolve_all]
  rfl

/-- What an environment makes of a type of `ArgTy`, where it makes an erased type of it, from what
it makes of the types of elements. -/
theorem atTy_arg (hO : O.Sound) (hr : ∀ p ∈ Te, tyEq p.2 p.2 = true) (hT : TysAt O N Q (TeOf Te) T0 tys tys')
    {S : Sig} {t : Ty} {k : Kind} (h : ArgTy S N (TeOf Te) t k)
    (hx : erase (O.resolve tys t) = O.resolve tys t) : O.resolve tys t = atTy T0 Te t := by
  have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
    rw [hO.resolve]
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
    rw [elemAt_eq hO hT hu hx, atTy_of_elemAt hu]
  | pure _ hc _ =>
    rw [resolve_closed hO _ _ hc]
    exact (atTy_of_elemAt (by simp [elemAt, hc])).symm
  | refine _ _ =>
    rw [hO.resolve] at hx
    exact absurd hx (erase_ne_refine _)
  | bag _ _ _ ih =>
    have hx1 := hx
    rw [hO.resolve] at hx1
    simp only [erase, Ty.BagType.injEq] at hx1
    rw [atTy]; exact getD_eq hO hT hx (by rw [hO.resolve]; simp only [ih hx1])
  | set _ _ _ ih =>
    have hx1 := hx
    rw [hO.resolve] at hx1
    simp only [erase, Ty.SetType.injEq] at hx1
    rw [atTy]; exact getD_eq hO hT hx (by rw [hO.resolve]; simp only [ih hx1])
  | map _ _ _ _ _ ih ih' =>
    have hx1 := hx
    rw [hO.resolve] at hx1
    simp only [erase, Ty.MapType.injEq] at hx1
    rw [atTy]; exact getD_eq hO hT hx (by rw [hO.resolve]; simp only [ih hx1.1, ih' hx1.2])
  | tupleNil =>
    have h : elemAt T0 Te (.TupleType []) = some (.TupleType []) := by
      simp [elemAt, closedTy, closedTys]
    rw [elemAt_eq hO hT h hx, atTy_of_elemAt h]
  | @tupleCons t ts _ _ _ _ ih ihr =>
    have hx' := hx
    rw [e, hO.resolve_all] at hx'
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at hx'
    have h2 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.2]
    rw [atTy]; exact getD_eq hO hT hx (by rw [consTy_eq hO, ih hx'.1, ihr h2])

/-- What an environment makes of a type of `FnsTy`, where it makes an erased type of it, from what it
makes of the types of elements, where it leaves the sorts of the type as they are. -/
theorem atTy_eq (hO : O.Sound) (hr : ∀ p ∈ Te, tyEq p.2 p.2 = true) (hT : TysAt O N Q (TeOf Te) T0 tys tys')
    {S : Sig} {ok : Ty → Prop}
    {G : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    (hD : ∀ s args k, D s args k → O.resolve tys (.ADTType s args) = .ADTType s args)
    {t : Ty} {k : Kind} (h : FnsTy S N (TeOf Te) ok G D t k)
    (hx : erase (O.resolve tys t) = O.resolve tys t) :
    O.resolve tys t = atTy T0 Te t := by
  have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
    rw [hO.resolve]
  induction h with
  | base h _ => exact atTy_arg hO hr hT h hx
  | sort h => rw [atTy] <;> first | exact getD_eq hO hT hx (hD _ _ _ h) | (intros; simp_all)
  | @fn ts u _ _ _ _ _ _ ih ihu =>
    have hx' := hx
    rw [hO.resolve] at hx'
    simp only [erase, Ty.FunctionType.injEq] at hx'
    have h1 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.1]
    rw [atTy]
    refine getD_eq hO hT hx ?_
    rw [← ih h1, ← ihu hx'.2]
    rw [e, hO.resolve]
    rfl
  | @tupleCons t ts _ _ _ _ ih ihr =>
    have hx' := hx
    rw [e, hO.resolve_all] at hx'
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at hx'
    have h2 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.2]
    rw [atTy]; exact getD_eq hO hT hx (by rw [consTy_eq hO, ih hx'.1, ihr h2])

end

/-- `FnsTy` at a signature with more elements. -/
theorem _root_.Inox.Encoded.FnsTy.move {S : Sig} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)}
    {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}
    (hX : S.Extends ek fa ta qt fu fl tot) {N : Names} {Te : Nat → Ty → Prop}
    {ok : Ty → Prop} {G : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop} {t : Ty} {k : Kind}
    (h : FnsTy S N Te ok G D t k) : FnsTy (S.withElems ek fa ta qt fu fl tot) N Te ok G D t k := by
  induction h with
  | base h ho => exact .base (h.move hX) ho
  | sort h => exact .sort h
  | fn hg hc _ _ ih ihu => exact .fn hg (fun h => (hc h).move hX) ih ihu
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr

theorem fnTyCheck_sound {N : Names} {S : CSig} {T0 : Nat → Ty} {Te : Types} {own : List Nat}
    {G : List (Ty × Kind)} {F : List (Id × List Ty × Kind)} {ok : Nat → Prop} (h : ∀ i ∈ own, ok i) :
    ∀ (n : Nat) {t : Ty} {k : Kind}, sizeOf t < n → fnTyCheck N S T0 Te own G F t k = true →
      FnsTy S.sig N (TeOf Te) (fun A => ∀ i, TeOf Te i A → ok i)
        (fun t k => (atTy T0 Te t, k) ∈ G) (fun s args k => (s, args, k) ∈ F) t k
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, k, hn, hc => by
    rw [fnTyCheck.eq_def] at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true] at hc
      exact .base (argTyCheck_sound _ (Nat.lt_succ_self _) hc.1)
        (bagsOfCheck_sound h _ (Nat.lt_succ_self _) hc.2)
    · split at hc
      · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨s', args', k'⟩, hm, ⟨rfl, ha⟩, hk⟩ := hc
        cases tysEq_eq ha
        cases kindEq_eq hk
        exact .sort hm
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

/-- `FoFnsTy` at a signature with more elements. -/
theorem _root_.Inox.Encoded.FoFnsTy.move {S : Sig} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}
    (hX : S.Extends ek fa ta qt fu fl tot)
    {N : Names} {A : Id → Bool} {Te : Nat → Ty → Prop} {ok : Ty → Prop} {G : Ty → Kind → Prop}
    {t : Ty} {k : Kind} (h : FoFnsTy S N A Te ok G t k) :
    FoFnsTy (S.withElems ek fa ta qt fu fl tot) N A Te ok G t k := ⟨h.1.move hX, h.2⟩

theorem _root_.Inox.Encoded.FieldsEnc.mono_field {N : Names} {pred : Kind → Id → Expr → Expr → Prop}
    {field field' : Ty → Kind → Prop} {tps : List Id} {args : List Ty} {ps ps' : List Param}
    {ks : List Kind} (hf : ∀ T k, field T k → field' T k) (h : FieldsEnc N pred field tps args ps ps' ks) :
    FieldsEnc N pred field' tps args ps ps' ks := by
  induction h with
  | nil => exact .nil
  | cons h hf' _ ih => exact .cons h (hf _ _ hf') ih

/-- `DataSorts` at a signature with more elements. -/
theorem _root_.Inox.Encoded.DataSorts.move {O : Oracle} {Ps P : Program} {S : Sig} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}
    {N : Names} {B B' : Ty → Kind → Prop} (hB : ∀ t k, B t k → B' t k)
    {D : Id → List Ty → Kind → Prop} (h : DataSorts O Ps P S N B D) :
    DataSorts O Ps P (S.withElems ek fa ta qt fu fl tot) N B' D := by
  intro s args k hd
  obtain ⟨h1, h2, h3, tps, hE⟩ := h s args k hd
  refine ⟨h1, h2, h3, tps, ⟨hE.len, hE.noBag, hE.kind, hE.sortS, hE.sortP, fun c ps hc => ?_, hE.ctorP⟩⟩
  obtain ⟨ps', ks, e1, e2, e3⟩ := hE.ctorS c ps hc
  exact ⟨ps', ks, e1, e2, e3.mono_field fun T k h => ⟨h.1.mono hB, h.2⟩⟩

theorem dataCheck_sound {base : Ty → Kind → Bool} {B : Ty → Kind → Prop}
    (h : ∀ t k, base t k = true → B t k) {F : List (Id × List Ty × Kind)} :
    ∀ (n : Nat) {t : Ty} {k : Kind}, sizeOf t < n → dataCheck base F t k = true →
      DataTy B (fun s args k => (s, args, k) ∈ F) t k
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, k, hn, hc => by
    rw [dataCheck.eq_def] at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact .base (h _ _ hc)
    · split at hc
      · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨s', args', k'⟩, hm, ⟨rfl, ha⟩, hk⟩ := hc
        cases tysEq_eq ha
        cases kindEq_eq hk
        exact .sort hm
      · simp only [Bool.and_eq_true] at hc
        exact .tupleCons (dataCheck_sound h n (by simp at hn; omega) hc.1)
          (dataCheck_sound h n (by simp at hn ⊢; omega) hc.2)
      · cases hc

/-- Whether the type `t` of the kind `k` is of `fnTyCheck`, of a kind of `argFo` for the sorts `A`. -/
def foFnTyCheck (N : Names) (S : CSig) (T0 : Nat → Ty) (Te : Types) (own : List Nat)
    (G : List (Ty × Kind)) (A : Id → Bool) (t : Ty) (k : Kind) : Bool :=
  fnTyCheck N S T0 Te own G [] t k && argFo A k

theorem foFnTyCheck_sound {N : Names} {S : CSig} {T0 : Nat → Ty} {Te : Types} {own : List Nat}
    {G : List (Ty × Kind)} {A : Id → Bool} {ok : Nat → Prop} (h : ∀ i ∈ own, ok i) (t : Ty) (k : Kind)
    (hc : foFnTyCheck N S T0 Te own G A t k = true) :
    FoFnsTy S.sig N A (TeOf Te) (fun A => ∀ i, TeOf Te i A → ok i)
      (fun t k => (atTy T0 Te t, k) ∈ G) t k := by
  simp only [foFnTyCheck, Bool.and_eq_true] at hc
  exact ⟨(fnTyCheck_sound h _ (Nat.lt_succ_self _) hc.1).mono (fun _ h => h) (fun _ _ h => h)
    fun _ _ _ h => List.not_mem_nil h, hc.2⟩

/-- A type of functions of a coverage, in environments that make the types of elements theirs. -/
def Coverage.FnsAt (C : Coverage) (O : Oracle) (T0 : Nat → Ty) (S : Sig) (t : Ty) (k : Kind) : Prop :=
  (t, k) ∈ C.fnKinds ∧ erase t = t ∧
    ∃ (Te : Types) (tys tys' : List TypeBinding) (ts : List Ty) (u : Ty) (ks : List Kind) (k' : Kind),
      TysAt O C.names S.quant (TeOf Te) T0 tys tys' ∧ k = .fn ks k' ∧
        t = O.resolve tys (.FunctionType ts u) ∧ (S.cmpArgs ks = true →
          ArgTy S C.names (TeOf Te) (.TupleType ts) (.tuple ks))

/-- Programs with the same functions have the same function types. -/
theorem ftOf_same {Ps P : Program} (h : FnTyping.SameFns Ps P) :
    Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps := by
  cases Ps; cases P; exact h.symm

/-- The values of the types of quantified parameters whose typing need not be determined in the input
relate to those of what the encoder makes of these types, where the values of the elements `C.own` of
bags are of their types, the encoded program admits the encodings of functions of the input, the sorts
`C.fnSorts` whose fields hold functions are defined as `FnSorts` says, and its evaluation keeps type
checks. -/
theorem Coverage.oneWay {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}
    (hX : C.sig.sig.Extends ek fa ta qt fu fl tot)
    (hT0 : ∀ L k t t', (L, k, t, t') ∈ C.sig.fns → ∀ p ∈ L, T0 p.1 = elemTy C.elems p.1)
    (hB : Base O Ps P C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot) inv bi eq b1 b2)
    (hFn : Funs O Ps P C.names T0 (C.sig.sig.withElems ek fa ta qt fu fl tot))
    (hRs : Inox.FEquivalent.FRespects noGraph O Ps)
    (hR : Inox.FEquivalent.FRespects noGraph O P) (hs : FnTyping.SameFns Ps P)
    {plain : Ty → Prop} (hK : Keeps O P plain)
    (hp : ∀ Te tys tys', TysAt O C.names qt (TeOf Te) T0 tys tys' → ∀ t k,
      FnsTy (C.sig.sig.withElems ek fa ta qt fu fl tot) C.names (TeOf Te) (fun A => ∀ i, TeOf Te i A →
        OwnedC O P C.names R T0 i) (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) NoSorts
        t k → erase t = t → plain (encTy C.names (O.resolve tys t)))
    (he : ∀ i, qt i = true → ∀ gt v v', R i v v' →
      O.has_type Ps (.Env [] []) v (T0 i) = true →
      ValChecks O P gt (encTy C.names (T0 i)) v' →
        O.has_type P (.Env [] []) v' (encTy C.names (T0 i)) = true)
    (how : ∀ i ∈ C.own, OwnedC O P C.names R T0 i)
    {A : Id → Bool} (hfo : (C.sig.sig.withElems ek fa ta qt fu fl tot).fo A)
    (hq : ∀ i, (C.sig.sig.withElems ek fa ta qt fu fl tot).quant i = true →
      foKind A ((C.sig.sig.withElems ek fa ta qt fu fl tot).elemKind i) = true)
    (hpk : foKind A (C.sig.sig.withElems ek fa ta qt fu fl tot).paramKind = true)
    (hak : ∀ L k t t', (L, k, t, t') ∈ C.sig.fns → tyEq (erase t) t = true → dataCheck
      (foFnTyCheck C.names C.sig (elemTy C.elems) L C.own C.fnKinds A) C.fnSorts t k = true)
    (hna : (C.sig.sig.withElems ek fa ta qt fu fl tot).asms = false ∨
      Inox.AsmConverse.ftOf Ps = .TotalFunctions)
    (ha : ∀ t k, C.FnsAt O T0 (C.sig.sig.withElems ek fa ta qt fu fl tot) t k →
      Admits O Ps P C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot) t k)
    (hTe : C.fnSorts ≠ [] → TysAt O C.names qt (TeOf C.elems) T0 [] [] ∧
      ∀ p ∈ C.elems, T0 p.1 = elemTy C.elems p.1)
    (hD : FnSorts O Ps P (C.sig.sig.withElems ek fa ta qt fu fl tot) C.names A (TeOf C.elems)
      (fun A => ∀ i, TeOf C.elems i A → OwnedC O P C.names R T0 i)
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ C.fnKinds)
      (fun s args k => (s, args, k) ∈ C.fnSorts))
    (hRf : ∀ L k t t', (L, k, t, t') ∈ C.sig.fns → tyEq (erase t) t = false → ∀ tys tys',
      TypedFwd O Ps P C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot) tys tys' t t' k) :
    OneWay O Ps P C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot) := by
  rintro Te Γ k t t' ⟨L, hm, rfl⟩ tys tys' hT
  refine TypedFwd.at ?_ Γ
  have h := List.all_eq_true.1 ((Bool.and_eq_true _ _).mp hC.2.2.2.2.2).1 _ hm
  by_cases he1 : tyEq (erase t) t = true
  swap
  · exact hRf _ _ _ _ hm (by simpa using he1) tys tys'
  simp only [he1, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨htot, he2⟩, hrf⟩, hre⟩, -⟩ := h
  cases tyEq_eq he2
  have hFD := (dataCheck_sound (foFnTyCheck_sound how) _ (Nat.lt_succ_self _) (hak _ _ _ _ hm he1)).mono
    fun _ _ h => h.move hX
  have hO := hB.sound
  have hSo : (C.sig.sig.withElems ek fa ta qt fu fl tot).Ok := sigOk_sound hC.1
  -- the encoded program admits the encodings of the functions of the types of functions of a
  -- configuration of the types of elements
  have hadm : ∀ {L : Types} {tys tys' : List TypeBinding}, (∀ p ∈ L, T0 p.1 = elemTy C.elems p.1) →
      (∀ p ∈ L, tyEq p.2 p.2 = true) → TysAt O C.names qt (TeOf L) T0 tys tys' → ∀ ts u ks k,
      FnsTy (C.sig.sig.withElems ek fa ta qt fu fl tot) C.names (TeOf L)
        (fun A => ∀ i, TeOf L i A → OwnedC O P C.names R T0 i)
        (fun t k => (atTy (elemTy C.elems) L t, k) ∈ C.fnKinds) NoSorts (.FunctionType ts u) (.fn ks k) →
      (atTy (elemTy C.elems) L (.FunctionType ts u), .fn ks k) ∈ C.fnKinds →
      ((C.sig.sig.withElems ek fa ta qt fu fl tot).cmpArgs ks = true →
        ArgTy (C.sig.sig.withElems ek fa ta qt fu fl tot) C.names (TeOf L) (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      Admits O Ps P C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot)
        (O.resolve tys (.FunctionType ts u)) (.fn ks k) := by
    intro L tys tys' e hr hT ts u ks k hf hg hc he
    refine ha _ _ ⟨?_, ?_, L, tys, tys', ts, u, ks, k, hT, rfl, rfl, hc⟩
    · have hT' : TysAt O C.names qt (TeOf L) (elemTy C.elems) tys tys' :=
        ⟨fun i T h => e (i, T) h ▸ hT.1 i T h, fun i T h => e (i, T) h ▸ hT.2.1 i T h, hT.2.2.1,
          fun i T h hq => e (i, T) h ▸ hT.2.2.2 i T h hq⟩
      rw [atTy_eq hO hr hT' (fun _ _ _ h => h.elim) hf (fnTy_erase hB.toBaseCore hT (fun _ _ _ h => h.elim) hf he)]
      exact hg
    · exact fnTy_erase hB.toBaseCore hT (fun _ _ _ h => h.elim) hf he
  have e := data_erase hO (fun _ _ h => fnTy_erase hB.toBaseCore hT (fun _ _ _ h => h.elim) h.1)
    (fun s args k hd => ⟨(hD s args k hd).2.2.1 tys, (hD s args k hd).1⟩) hFD (tyEq_eq he1)
  refine below_fwd hB hRs hR hT e fun n => ?_
  have ha' := fun ks k f f' (hr : Rel O P C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot) (.fn ks k) f f') =>
    apply_alike_base hB hSo hFn hR.oracle (ftOf_same hs) htot hr
  by_cases hF : C.fnSorts = []
  · -- without such sorts, `FnsData` is `FnsTy`
    have hno : ∀ s args k, (s, args, k) ∈ C.fnSorts → False := fun s args k hd => by
      rw [hF] at hd; cases hd
    exact data_below hB hR.oracle hK hSo hFn htot (ftOf_same hs) hna hfo hq hpk hFn.2.2.2 hs he ha'
      hT (hp L tys tys' hT) (hadm (hT0 _ _ _ _ hm) (List.all_eq_true.1 hrf) hT)
      (fun s args k hd => (hno s args k hd).elim) (fun s args k hd => (hno s args k hd).elim) hFD
      (tyEq_eq he1)
  · obtain ⟨hTe, hTe0⟩ := hTe hF
    have hre : ∀ p ∈ C.elems, tyEq p.2 p.2 = true := by
      rcases hre with hre | hre
      · exact absurd (List.isEmpty_iff.1 hre) hF
      · exact List.all_eq_true.1 hre
    exact fnsData_below hB hR.oracle hK hSo hFn htot (ftOf_same hs) hna hfo hq hpk hFn.2.2.2 hs he ha'
      hTe (hp C.elems [] [] hTe) (hadm hTe0 hre hTe) hD
      hT (hp L tys tys' hT) (hadm (hT0 _ _ _ _ hm) (List.all_eq_true.1 hrf) hT) hFD
      (tyEq_eq he1) n

theorem litKind_sound {u : Ty} {k : Kind} (h : litKind u k = true) {b : Expr} {w : Value} {k' : Kind}
    (hb : constVal b = some (w, k')) (hu : u = constTy b) : k = k' := by
  subst hu
  cases b <;> simp only [constVal, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨-, rfl⟩ := hb <;> simp only [constTy] at h <;> unfold litKind at h <;>
    split at h <;> simp_all

/-- A literal relates to itself at a kind of `litKindAt`, where the literals of the kinds of the elements
of bags are such elements. -/
theorem litKindAt_rel {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {C : CSig}
    {u : Ty} {k : Kind} (hR : ∀ i, k = .elem i → ∀ b w, constVal b = some (w, elemKindAt C i) → R i w w)
    (h : litKindAt C u k = true) {b : Expr} {w : Value} {k' : Kind} (hb : constVal b = some (w, k'))
    (hu : u = constTy b) : Encoded.Rel O P N R E T0 S k w w := by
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
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
    (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    {L : List LambdaEntry} (hT0 : ∀ i, erase (T0 i) = T0 i)
    (hfwd : ∀ t k, (t, k) ∈ C.fnKinds → erase t = t → ∀ f, O.has_type Ps (.Env [] []) f t = true →
      ∃ w f', equiv_value f w = true ∧ Encoded.Rel O P C.names R E T0 S k w f' ∧
        admissible O P L (encTy C.names t) f' = true)
    (hlit : ∀ i, (∃ ts u ks, (.FunctionType ts u, .fn ks (.elem i)) ∈ C.fnKinds) → ∀ b w,
      constVal b = some (w, elemKindAt C.sig i) → R i w w) {t : Ty} {k : Kind}
    (h : C.FnsAt (encOracle O Ps P C.names R E T0 S C.fnKinds L) T0 S t k) :
    AdmitsEnc (encOracle O Ps P C.names R E T0 S C.fnKinds L) Ps P C.names R E
      T0 S t k := by
  have hO1 := encOracle_sound (P := P) (N := C.names) (R := R) (E := E) (T0 := T0)
    (S := S) (G := C.fnKinds) (L := L) hO hT hR hne
  obtain ⟨hm, he, Te, tys, tys', ts, u, ks, k', hTy, rfl, rfl, hc⟩ := h
  have e : ∀ ts u, (encOracle O Ps P C.names R E T0 S C.fnKinds L).resolve tys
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

/-! ## The sorts whose fields hold functions -/

/-- Whether the fields `ps` of a constructor in the input, `ps'` in the encoded input, of a sort of the
type parameters `tps` at the type arguments `args`, of the kinds `ks`, are of types without refinements
whose encodings are the types of the fields of the encoding, and which are, at these arguments, of
types without refinements that `data` accepts. -/
def dataFieldsCheck (N : Names) (data : Ty → Kind → Bool) (tps : List Id)
    (args : List Ty) : List Param → List Param → List Kind → Bool
  | [], [], [] => true
  | .Param _ T :: ps, .Param _ U :: ps', k :: ks =>
    tyEq (erase T) T && tyEq U (encTy N T) && data (fieldAt tps args T) k &&
      tyEq (erase (fieldAt tps args T)) (fieldAt tps args T) && dataFieldsCheck N data tps args ps ps' ks
  | _, _, _ => false

theorem dataFieldsCheck_sound {N : Names} {data : Ty → Kind → Bool} {D : Ty → Kind → Prop} {tps : List Id}
    {args : List Ty} (h0 : ∀ t k, data t k = true → D t k) :
    ∀ {ps ps' : List Param} {ks : List Kind}, dataFieldsCheck N data tps args ps ps' ks = true →
      FieldsEnc N (fun _ _ _ _ => False) (fun T k => D T k ∧ erase T = T) tps args ps ps' ks
  | [], [], [], _ => .nil
  | .Param _ T :: ps, .Param _ U :: ps', k :: ks, h => by
    simp only [dataFieldsCheck, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    cases tyEq_eq h2
    exact .cons (.base (tyEq_eq h1)) ⟨h0 _ _ h3, tyEq_eq h4⟩ (dataFieldsCheck_sound h0 h5)
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [dataFieldsCheck] at h

/-- Whether the sorts `F` at type arguments, whose fields may hold functions, are as `DataSorts` takes
them: at type arguments without type parameters, refinements and bags, of kinds of these sorts, without
invariants, defined by `P` as the encodings of those of `Ps` (`sortDefCheck`), with fields of types that
`base` accepts, and of these sorts (`dataFieldsCheck`). -/
def dataSortsCheck (N : Names) (S : CSig) (base : Ty → Kind → Bool) (F : List (Id × List Ty × Kind))
    (Ps P : Program) : Bool :=
  F.all fun (s, args, k) => tysEq (erase_all args) args && noBags N args && kindOfSort s k &&
    (S.invs.lookup s).isNone && Inox.Lowered.closedTys args &&
    match sortDefCheck Ps P none s with
    | some (tps, ctors) => args.length == tps.length && ctors.all fun (c, ps, ps') =>
        match ctorKinds S c s args k with
        | some ks => dataFieldsCheck N (dataCheck base F) tps args ps ps' ks
        | none => false
    | none => false

theorem dataSortsCheck_sound {O : Oracle} (hO : O.Sound) {N : Names} {S : CSig} {base : Ty → Kind → Bool}
    {B : Ty → Kind → Prop} {F : List (Id × List Ty × Kind)} {Ps P : Program}
    (h0 : ∀ t k, base t k = true → B t k) (h : dataSortsCheck N S base F Ps P = true) :
    DataSorts O Ps P S.sig N B (fun s args k => (s, args, k) ∈ F) := by
  intro s args k hF
  have h := List.all_eq_true.1 h _ hF
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨he, hn⟩, hk⟩, hi⟩, hc⟩, h⟩ := h
  have hi : S.sig.invs s = none := Option.isNone_iff_eq_none.1 hi
  refine ⟨tysEq_eq he, hi, fun tys => Inox.Lowered.resolve_closed hO tys (t := .ADTType s args)
    (by simp only [Inox.Lowered.closedTy]; exact hc), ?_⟩
  cases hd : sortDefCheck Ps P none s with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    obtain ⟨tps, ctors⟩ := d
    obtain ⟨h1, h2, h3, h4⟩ := sortDefCheck_sound hd
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨hl, hcs⟩ := h
    have hkind : k = .adt s ∨ ∃ κs, k = .app s κs := by
      unfold kindOfSort at hk
      split at hk
      · exact .inl (by rw [beq_iff_eq.1 hk])
      · exact .inr ⟨_, by rw [beq_iff_eq.1 hk]⟩
      · cases hk
    refine ⟨tps, hl, hn, hkind, hi ▸ h1, hi ▸ h2, fun c ps hd => ?_, h4⟩
    obtain ⟨ps', hd', hm⟩ := h3 c ps hd
    have := hcs _ hm
    split at this
    · next ks hk =>
      exact ⟨ps', ks, hd', ctorKinds_sound hk, dataFieldsCheck_sound (fun _ _ h => dataCheck_sound h0 _ (Nat.lt_succ_self _) h) this⟩
    · cases this

/-- Whether the sorts `F` at type arguments are as `FnSorts` takes them. -/
def fnSortsCheck (N : Names) (S : CSig) (T0 : Nat → Ty) (Te : Types) (own : List Nat)
    (G : List (Ty × Kind)) (F : List (Id × List Ty × Kind)) (A : Id → Bool) (Ps P : Program) : Bool :=
  dataSortsCheck N S (foFnTyCheck N S T0 Te own G A) F Ps P

end Inox.Input
