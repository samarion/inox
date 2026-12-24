/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.PlainCheck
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
# A check of the types that evaluation keeps in the encoded program

`varKeeps_of_check`: `VarKeeps` for the oracle of the encoded input, at the predicate `encPlain` of
the types of `tyOkS` in the encoded program, with the sorts of the coverage, the datatypes of the
encoder (`encOkS`), the equality of the datatype of the bags of the encoder (`encEqS`), and the
instances of the sorts of `argSorts` and of `fnSorts`, encoded (`encAds`). `encPlainB` checks that
these are closed under the unfolding of the semantics, with instances of `G` for the equalities of
these instances, and that the types of the elements of the coverage are of `tyOkS` once encoded.

The types of `PosTy` resolve, at environments of `TysAt`, to types whose elements over which
quantifiers range are exactly the types of the elements of `elemsAt`: those of the coverage, or type
parameters. Their pure types are closed and the same once encoded, and their datatypes of
`argSorts` and of `fnSorts` have closed type arguments, so the rest resolve to themselves, and
bags become values of the datatype of the encoder at what the encoder makes of their elements.
These elements range over every type of `okTy`, so the equality of this datatype is taken to
evaluate at every type of `tyOkS` (`hwb`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The sorts of the coverage, then the datatypes of the encoder. -/
def encOkS (C : Coverage) : List Id := inOkS C ++ [C.names.wbag, C.names.bag]

/-- The datatype of the bags of the encoder, which has an equality of its own. -/
def encEqS (C : Coverage) : List Id := [C.names.wbag]

/-- The instances of sorts of the datatypes of `argSorts` and of `fnSorts`, encoded. -/
def encAds (C : Coverage) : List (Id × List Ty) :=
  (argSorts C ++ C.fnSorts).map fun a => (a.1, encTys C.names a.2.1)

/-- The types of `tyOkS` in the encoded program, of `encOkS`, `encEqS` and `encAds`. -/
def encOk (C : Coverage) (Re : InputRead) (t : Ty) : Bool :=
  tyOkS (pSs Re.program) (encOkS C) [] (encEqS C) (encAds C) t

/-- What `VarKeeps` is at: the types without refinements of `encOk`. -/
def encPlain (C : Coverage) (Re : InputRead) (t : Ty) : Prop := erase t = t → encOk C Re t = true

/-- Whether the types of `encOk` are closed under the unfolding of the semantics in the encoded
program, with instances of `G` for the equalities of `encAds`, the sorts of the coverage have the
arities of the coverage and no equality of their own there, the datatype of the bags of the encoder
has one type parameter, the instances of `argSorts` and `fnSorts` are closed, and the types of the
elements of the coverage are of `encOk` once encoded. -/
def encPlainB (C : Coverage) (Re : InputRead) (G : List Inst) : Bool :=
  let P := Re.program
  sortsOkB P (encOkS C) [] (encEqS C) && adtsOkS P (encOkS C) [] (encEqS C) (encAds C) &&
    adtsEqB P G (encAds C) &&
    (C.sig.sorts.all fun e => sortArityEq (pSs P) e.1 (e.2.1.map .TypeParameter) &&
      !Inox.Joined.sortEq (pSs P) e.1) &&
    sortArityEq (pSs P) C.names.wbag [.TypeParameter C.names.T] &&
    ((argSorts C ++ C.fnSorts).all fun a => closedTys a.2.1) &&
    C.elems.all fun p => encOk C Re (encTy C.names (erase p.2))

section
variable {O : Oracle} (hO : O.Sound) (tys : List TypeBinding)
include hO

theorem resolve_tupleT (ts : List Ty) : O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := by
  rw [hO.resolve]

theorem resolve_bagT (t : Ty) : O.resolve tys (.BagType t) = .BagType (O.resolve tys t) := by
  rw [hO.resolve]

theorem resolve_setT (t : Ty) : O.resolve tys (.SetType t) = .SetType (O.resolve tys t) := by
  rw [hO.resolve]

theorem resolve_mapT (t u : Ty) :
    O.resolve tys (.MapType t u) = .MapType (O.resolve tys t) (O.resolve tys u) := by
  rw [hO.resolve]

theorem resolve_fnT (ts : List Ty) (u : Ty) :
    O.resolve tys (.FunctionType ts u) = .FunctionType (O.resolve_all tys ts) (O.resolve tys u) := by
  rw [hO.resolve]

theorem resolve_all_nilT : O.resolve_all tys [] = [] := by rw [hO.resolve_all]

theorem resolve_all_consT (t : Ty) (ts : List Ty) :
    O.resolve_all tys (t :: ts) = O.resolve tys t :: O.resolve_all tys ts := by
  rw [hO.resolve_all]

end

section
variable {O : Oracle} (hO : O.Sound) {C : Coverage} {Re : InputRead} {G : List Inst}
  (hprim : ∀ t, PrimTy t → HasTyOk (pSs Re.program) t = true)
  (h : encPlainB C Re G = true)
  {Te : Types} {tys tys' : List TypeBinding}
  (hT : TysAt O C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys')
include hO hprim h hT

theorem encOk_argTy {t : Ty} {k : Kind} (ha : ArgTy (sigOf C) C.names (TeOf Te) t k)
    (he : erase t = t) : encOk C Re (encTy C.names (O.resolve tys t)) = true := by
  have h' := h
  simp only [encPlainB, Bool.and_eq_true, List.all_eq_true] at h'
  obtain ⟨⟨⟨⟨-, hsorts⟩, hwb⟩, -⟩, hel⟩ := h'
  induction ha with
  | @elem i t k hTe hq _ =>
    have hr := hT.2.2.2 i t hTe hq
    have he' := hT.1 i t hTe
    rw [hr] at he' ⊢
    simp only [sigOf] at hq
    unfold quantOf at hq
    unfold elemsAt at he' ⊢
    split at hq
    · rename_i hlt
      simp only [hlt, ↓reduceIte] at he' ⊢
      unfold Input.elemTy at he' ⊢
      cases hl : C.elems.lookup i with
      | none => rfl
      | some u =>
        rw [hl] at he'
        simp only [Option.getD_some] at he' ⊢
        have := hel _ (mem_of_lookup_some hl)
        rwa [he'] at this
    · rename_i hlt
      simp only [hlt, ↓reduceIte] at he' ⊢
      revert hq
      unfold elemsAt
      simp only [hlt, ↓reduceIte]
      generalize (if okTy C (erase (tyOfCode (i - top C))) = true then erase (tyOfCode (i - top C))
        else .IntegerType) = u
      intro hq
      cases u <;> simp only [isTParam, Bool.false_eq_true] at hq
      rfl
  | refine => exact absurd he (erase_ne_refT _ _ _ _)
  | pure hp hc hen =>
    rw [resolve_closed hO tys _ hc, hen]
    rw [he] at hp
    refine tyOkS_pureTy hprim (fun e hm => ?_) hp he
    have := hsorts e hm
    simp only [Bool.not_eq_true'] at this
    exact ⟨List.contains_iff_mem.2 (List.mem_append_left _ (List.mem_map.2 ⟨_, hm, rfl⟩)),
      this.1, this.2, rfl⟩
  | bag _ _ _ ih =>
    simp only [erase, Ty.BagType.injEq] at he
    rw [resolve_bagT hO]
    simp only [encTy, encOk, tyOkS, tysOkS, Bool.or_eq_true, Bool.and_eq_true, Bool.and_true]
    refine .inr ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ih he⟩, .inl rfl⟩
    · simp [encOkS]
    · exact (sortArityEq_len rfl).trans hwb
    · simp [encEqS]
  | set _ _ _ ih =>
    simp only [erase, Ty.SetType.injEq] at he
    rw [resolve_setT hO]
    simp only [encTy, encOk, tyOkS] at ih ⊢; exact ih he
  | map _ _ _ _ _ ih1 ih2 =>
    simp only [erase, Ty.MapType.injEq] at he
    rw [resolve_mapT hO]
    simp only [encTy, encOk, tyOkS, Bool.and_eq_true] at ih1 ih2 ⊢; exact ⟨ih1 he.1, ih2 he.2⟩
  | tupleNil =>
    rw [resolve_tupleT hO, resolve_all_nilT hO]; rfl
  | tupleCons _ _ ih1 ih2 =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    have := ih2 (by simp only [erase]; rw [he.2])
    rw [resolve_tupleT hO] at this ⊢
    rw [resolve_all_consT hO]
    simp only [encTy, encTys, encOk, tyOkS, tysOkS, Bool.and_eq_true] at this ih1 ⊢
    exact ⟨ih1 he.1, this⟩

omit hprim hT in
theorem encOk_sort {s : Id} {args : List Ty} {k : Kind} (hm : (s, args, k) ∈ argSorts C ++ C.fnSorts) :
    encOk C Re (encTy C.names (O.resolve tys (.ADTType s args))) = true := by
  simp only [encPlainB, Bool.and_eq_true, List.all_eq_true] at h
  have hc := h.1.2 _ hm
  rw [resolve_closed hO tys (.ADTType s args) (by simpa [closedTy] using hc)]
  simp only [encTy, encOk, tyOkS, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact .inl ⟨(s, encTys C.names args), List.mem_map.2 ⟨_, hm, rfl⟩, rfl, tysBeq_refl _⟩

omit hprim h hT in
theorem encOk_fn {ts : List Ty} {u : Ty} :
    encOk C Re (encTy C.names (O.resolve tys (.FunctionType ts u))) = true := by
  rw [resolve_fnT hO]; rfl

theorem encOk_fnsTy {ok : Ty → Prop} {Gf : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    (hD : ∀ s args k, D s args k → (s, args, k) ∈ argSorts C) {t : Ty} {k : Kind}
    (hf : FnsTy (sigOf C) C.names (TeOf Te) ok Gf D t k) (he : erase t = t) :
    encOk C Re (encTy C.names (O.resolve tys t)) = true := by
  induction hf with
  | base ha _ => exact encOk_argTy hO hprim h hT ha he
  | sort hs => exact encOk_sort hO h (List.mem_append_left _ (hD _ _ _ hs))
  | fn => exact encOk_fn hO
  | tupleCons _ _ ih1 ih2 =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    have := ih2 (by simp only [erase]; rw [he.2])
    rw [resolve_tupleT hO] at this ⊢
    rw [resolve_all_consT hO]
    simp only [encTy, encTys, encOk, tyOkS, tysOkS, Bool.and_eq_true] at this ih1 ⊢
    exact ⟨ih1 he.1, this⟩

/-- **The types of `PosTy` resolve to types of `encOk` once encoded**, where its datatypes are of
`argSorts` and of `fnSorts`. -/
theorem encOk_posTy {ok : Ty → Prop} {F : Kind → Prop} {X Gf : Ty → Kind → Prop}
    {Y D : Id → List Ty → Kind → Prop}
    (hY : ∀ s args k, Y s args k → (s, args, k) ∈ argSorts C)
    (hD : ∀ s args k, D s args k → (s, args, k) ∈ C.fnSorts) {t : Ty} {k : Kind}
    (hp : PosTy (sigOf C) C.names (TeOf Te) ok F X Y Gf D t k) (he : erase t = t) :
    encOk C Re (encTy C.names (O.resolve tys t)) = true := by
  induction hp with
  | base hf _ => exact encOk_fnsTy hO hprim h hT hY hf he
  | sort hs => exact encOk_sort hO h (List.mem_append_right _ (hD _ _ _ hs))
  | fn => exact encOk_fn hO
  | tupleCons _ _ ih1 ih2 =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    have := ih2 (by simp only [erase]; rw [he.2])
    rw [resolve_tupleT hO] at this ⊢
    rw [resolve_all_consT hO]
    simp only [encTy, encTys, encOk, tyOkS, tysOkS, Bool.and_eq_true] at this ih1 ⊢
    exact ⟨ih1 he.1, this⟩
  | set _ _ ih =>
    simp only [erase, Ty.SetType.injEq] at he
    rw [resolve_setT hO]
    simp only [encTy, encOk, tyOkS] at ih ⊢; exact ih he
  | map _ _ _ _ ih1 ih2 =>
    simp only [erase, Ty.MapType.injEq] at he
    rw [resolve_mapT hO]
    simp only [encTy, encOk, tyOkS, Bool.and_eq_true] at ih1 ih2 ⊢; exact ⟨ih1 he.1, ih2 he.2⟩

end

/-- `encPlainB` gives a predicate closed under the unfolding of the semantics in the encoded
program, where the equality of the datatype of the bags of the encoder evaluates at the types of
`encOk`. -/
theorem tyClosed_enc {C : Coverage} {Re : InputRead} {G : List Inst} (hG : InstsHold Re.program G)
    (h : encPlainB C Re G = true)
    (hwb : ∀ ts, tysOkS (pSs Re.program) (encOkS C) [] (encEqS C) (encAds C) ts = true →
      erase_all ts = ts → ∀ c Fs, ctorTys (pCs Re.program) (pSs Re.program) C.names.wbag ts c = some Fs →
        EqEv Re.program C.names.wbag ts Fs) :
    TyClosed Re.program (fun t => encOk C Re t = true ∧ erase t = t) := by
  simp only [encPlainB, Bool.and_eq_true] at h
  refine tyClosed_sorts hG h.1.1.1.1.1.1 h.1.1.1.1.1.2 h.1.1.1.1.2 fun s ts hs _ => ?_
  simp only [encEqS, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hs
  subst hs
  exact fun h => hwb ts h.1 h.2

/-- **`VarKeeps` for the oracle of the encoded input, where `encPlainB` checks the types of the
coverage**, `O` admits every closure and lists the lambdas of the encoded program, its primitive
types are of `HasTyOk`, and the equality of the datatype of the bags of the encoder evaluates at
the types of `encOk`. -/
theorem varKeeps_of_check {O : Oracle} {C : Coverage} {R0 Re : InputRead} {Ls : List LambdaEntry}
    {G : List Inst} {S : USig} (hO : O.Sound) (hTA : O.Answered) (hR : O.Respects)
    (hne : R0.program ≠ Re.program) (hx : exactFns C = []) (hTW : O.TypingWF Re.program)
    (hS : ∀ f, Re.unintTys.any (·.1 == f) = true → S f = Re.declSig f)
    (hLs : lamsListedB Re Ls = true) (hGw : GenericWith Re.program S)
    (hcl : closedTC Re.program = true) (hIP : InterpsPure Re.program)
    (hprim : ∀ t, PrimTy t → HasTyOk (pSs Re.program) t = true)
    (hG : InstsHold Re.program G) (h : encPlainB C Re G = true)
    (hwb : ∀ ts, tysOkS (pSs Re.program) (encOkS C) [] (encEqS C) (encAds C) ts = true →
      erase_all ts = ts → ∀ c Fs, ctorTys (pCs Re.program) (pSs Re.program) C.names.wbag ts c = some Fs →
        EqEv Re.program C.names.wbag ts Fs) :
    VarKeeps (varOracle O C R0 Re Ls) C R0 Re (encPlain C Re) :=
  have hK := keeps_varOracle_cl hO hTA hR hne hx hTW hS hLs hGw hcl hIP (tyClosed_enc hG h hwb)
  ⟨⟨fun t he hp => hK.typed t he ⟨hp he, he⟩, hK.apply⟩,
    fun _ _ _ hT _ _ hp he _ => encOk_posTy (varOracle_sound hO hTA hR hne) hprim h hT
      (fun _ _ _ hm => hm) (fun _ _ _ hm => hm) hp he⟩

end Inox.BagInput
