/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Fit
import Inox.AnnChecks

/-!
# Functions with type parameters next to bags

The entry of a function with type parameters `xs` at the types `us` is what `instSub C xs us` makes of
its entry at the elements of `xs` (`polyEntry`). `kindOf_subst`: the kind of a type where `us` stand
for `xs` is what `instSub C xs us` makes of its kind, where the bags of the type whose elements
mention `xs` are of elements of their own type (`BagsAt`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input

variable {C : Coverage}

theorem mentionsInL_append (xs : List Id) : ∀ ts us : List Ty,
    mentionsInL xs (append_types ts us) = (mentionsInL xs ts || mentionsInL xs us)
  | [], _ => by simp [append_types, mentionsInL]
  | t :: ts, us => by
    simp only [append_types, mentionsInL, mentionsInL_append xs ts us, Bool.or_assoc]

mutual
theorem mentionsIn_erase (xs : List Id) : ∀ t : Ty, mentionsIn xs (erase t) = mentionsIn xs t
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType | .TypeParameter _ => rfl
  | .TupleType ts => by simp only [erase, mentionsIn, mentionsInL_erase xs ts]
  | .SetType t => by simp only [erase, mentionsIn, mentionsIn_erase xs t]
  | .BagType t => by simp only [erase, mentionsIn, mentionsIn_erase xs t]
  | .MapType k v => by simp only [erase, mentionsIn, mentionsIn_erase xs k, mentionsIn_erase xs v]
  | .FunctionType ts t => by simp only [erase, mentionsIn, mentionsInL_erase xs ts, mentionsIn_erase xs t]
  | .ADTType _ ts => by simp only [erase, mentionsIn, mentionsInL_erase xs ts]
  | .RefinementType _ t _ => by simp only [erase, mentionsIn, mentionsIn_erase xs t]
  | .PiType ps t => by simp only [erase, mentionsIn, mentionsInP_erase xs ps, mentionsIn_erase xs t]
  | .SigmaType ps t => by
    simp only [erase, mentionsIn, mentionsInL_append, mentionsInP_erase xs ps, mentionsInL,
      mentionsIn_erase xs t, Bool.or_false]
theorem mentionsInL_erase (xs : List Id) : ∀ ts : List Ty, mentionsInL xs (erase_all ts) = mentionsInL xs ts
  | [] => rfl
  | t :: ts => by simp only [erase_all, mentionsInL, mentionsIn_erase xs t, mentionsInL_erase xs ts]
theorem mentionsInP_erase (xs : List Id) : ∀ ps : List Param,
    mentionsInL xs (erase_params ps) = mentionsInP xs ps
  | [] => rfl
  | .Param _ t :: ps => by
    simp only [erase_params, mentionsInL, mentionsInP, mentionsIn_erase xs t, mentionsInP_erase xs ps]
end

/-- The elements of the bags of an erased type are of that type, or integers in place of types that
the encoder doesn't take. -/
theorem elemsAt_bagOf_or (hel : elemsOk C.plain = true) (u : Ty) (hu : erase u = u) :
    elemsAt C (bagOf C u) = u ∨ elemsAt C (bagOf C u) = .IntegerType := by
  cases hok : okTy C u
  · cases hi : indexOf C u with
    | some i =>
      have hel' : ∀ p ∈ C.elems, p.1 < top C ∧ elemTy C.elems p.1 = p.2 := by
        simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel
        intro p hp
        have := hel.1 p hp
        exact ⟨this.1, tyEq_eq this.2⟩
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hi
      have hm := List.mem_of_find?_eq_some hp
      have hpu := List.find?_some hp
      cases tyEq_eq hpu
      obtain ⟨hlt, he⟩ := hel' p hm
      left
      simp only [bagOf, hi, Option.getD_some, elemsAt, hlt, ↓reduceIte, he]
    | none =>
      right
      simp only [bagOf, hi, Option.getD_none, elemsAt, show ¬ top C + tyCode u < top C by omega,
        Nat.add_sub_cancel_left, tyOfCode_tyCode, hu, hok, ↓reduceIte, Bool.false_eq_true]
  · exact .inl (elemsAt_bagOf hel u hu hok).1

/-- The elements of bags of types that don't mention `xs` don't mention them. -/
theorem elemsAt_bagOf_unmentioned (hel : elemsOk C.plain = true) {xs : List Id} {u : Ty}
    (h : mentionsIn xs u = false) : mentionsIn xs (elemsAt C (bagOf C (erase u))) = false := by
  rcases elemsAt_bagOf_or hel (erase u) (erase_erase u) with e | e <;> rw [e]
  · rw [mentionsIn_erase]; exact h
  · rfl

mutual
/-- The bags of a type whose elements mention `xs` are of elements of the erasure of their type. -/
def BagsAt (C : Coverage) (xs : List Id) : Ty → Prop
  | .BagType t => mentionsIn xs t = true → elemsAt C (bagOf C (erase t)) = erase t
  | .TupleType ts | .ADTType _ ts => BagsAtL C xs ts
  | .SetType t | .RefinementType _ t _ => BagsAt C xs t
  | .MapType k v => BagsAt C xs k ∧ BagsAt C xs v
  | .FunctionType ts t => BagsAtL C xs ts ∧ BagsAt C xs t
  | .PiType ps t | .SigmaType ps t => BagsAtP C xs ps ∧ BagsAt C xs t
  | _ => True
def BagsAtL (C : Coverage) (xs : List Id) : List Ty → Prop
  | [] => True
  | t :: ts => BagsAt C xs t ∧ BagsAtL C xs ts
def BagsAtP (C : Coverage) (xs : List Id) : List Param → Prop
  | [] => True
  | .Param _ t :: ps => BagsAt C xs t ∧ BagsAtP C xs ps
end

theorem kindsOf_append (K : EncCfg) : ∀ ts us : List Ty,
    kindsOf K (append_types ts us) = kindsOf K ts ++ kindsOf K us
  | [], _ => by simp [append_types, kindsOf]
  | t :: ts, us => by simp only [append_types, kindsOf, kindsOf_append K ts us, List.cons_append]

mutual
/-- **The kinds of instances**: the kind of a type where `us` stand for `xs` is what `instSub C xs us`
makes of the kind of the type. -/
theorem kindOf_subst (hel : elemsOk C.plain = true) (xs : List Id) (us : List Ty) : ∀ t : Ty, BagsAt C xs t →
    kindOf (K_of C) (subst_type (zip_params xs us) t) = (instSub C xs us).kind (kindOf (K_of C) t)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp [subst_type, Encoded.kindOf]
  | .TypeParameter a, _ => by
    simp only [subst_type, Encoded.kindOf, K_of, K0, KSub.kind_other, instSub]
    cases ctx_type (zip_params xs us) a <;> rfl
  | .TupleType ts, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_tuple, kindsOf_subst hel xs us ts h]
  | .SetType t, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_set, kindOf_subst hel xs us t h]
  | .MapType k v, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_map, kindOf_subst hel xs us k h.1, kindOf_subst hel xs us v h.2]
  | .FunctionType ts t, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_fn, kindsOf_subst hel xs us ts h.1, kindOf_subst hel xs us t h.2]
  | .ADTType s ts, h => by
    simp only [subst_type, Encoded.kindOf]
    split
    · simp only [KSub.kind_app, kindsOf_subst hel xs us ts h]
    · rfl
  | .RefinementType _ t _, h => by
    simp only [subst_type, Encoded.kindOf, kindOf_subst hel xs us t h]
  | .PiType ps t, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_fn, kindsOfP_subst hel xs us ps h.1, kindOf_subst hel xs us t h.2]
  | .SigmaType ps t, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_tuple, kindsOf_append, kindsOfP_subst hel xs us ps h.1,
      kindsOf, kindOf_subst hel xs us t h.2, List.map_append, List.map_cons, List.map_nil]
  | .BagType t, h => by
    simp only [subst_type, Encoded.kindOf, KSub.kind_bag]
    show Kind.bag (bagOf C (erase (subst_type (zip_params xs us) t))) =
      Kind.bag (instBag C xs us (bagOf C (erase t)))
    unfold instBag
    cases hm : mentionsIn xs t
    · simp only [elemsAt_bagOf_unmentioned hel hm, Bool.false_eq_true, ↓reduceIte,
        subst_unmentioned xs us t hm, erase_erase]
    · simp only [h hm, mentionsIn_erase, hm, ↓reduceIte, Inox.QEquiv.subst_erase]
theorem kindsOf_subst (hel : elemsOk C.plain = true) (xs : List Id) (us : List Ty) :
    ∀ ts : List Ty, BagsAtL C xs ts →
    kindsOf (K_of C) (subst_types (zip_params xs us) ts) = (kindsOf (K_of C) ts).map (instSub C xs us).kind
  | [], _ => rfl
  | t :: ts, h => by
    simp only [subst_types, kindsOf, List.map_cons, kindOf_subst hel xs us t h.1, kindsOf_subst hel xs us ts h.2]
theorem kindsOfP_subst (hel : elemsOk C.plain = true) (xs : List Id) (us : List Ty) :
    ∀ ps : List Param, BagsAtP C xs ps →
    kindsOf (K_of C) (subst_params (zip_params xs us) ps) = (kindsOfP (K_of C) ps).map (instSub C xs us).kind
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [subst_params, kindsOf, kindsOfP, List.map_cons, kindOf_subst hel xs us t h.1, kindsOfP_subst hel xs us ps h.2]
end

/-! ## The types that the instances of a function resolve to -/

theorem erase_ne_refinement : ∀ (t : Ty) (x : Id) (u : Ty) (p : Expr), erase t ≠ .RefinementType x u p
  | .RefinementType _ t _, x, u, p => by rw [erase_refinement]; exact erase_ne_refinement t x u p
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _
  | .RealType, _, _, _ | .StringType, _, _, _ | .BVType _ _, _, _, _ | .FPType _ _, _, _, _
  | .RoundingModeType, _, _, _ | .PropType, _, _, _ | .TypeParameter _, _, _, _ | .TupleType _, _, _, _
  | .SetType _, _, _, _ | .BagType _, _, _, _ | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _
  | .ADTType _ _, _, _, _ | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ => by simp [erase]

section
variable {O : Oracle} (hO : O.Sound) (tys : List TypeBinding)
include hO

/-- The binding of a type parameter in `bind_types xs tps tys` is the type of `zip_params` of what
`tps` resolve to. -/
theorem lookup_bind_types (a : Id) : ∀ (xs : List Id) (tps : List Ty),
    match lookup_type (bind_types xs tps tys) a with
    | some (.TypeBinding _ t env) => env = tys ∧ t ∈ tps ∧
        ctx_type (zip_params xs (O.resolve_all tys tps)) a = some (O.resolve tys t)
    | none => ctx_type (zip_params xs (O.resolve_all tys tps)) a = none
  | [], _ => by simp [bind_types, lookup_type, zip_params, ctx_type]
  | _ :: _, [] => by simp [bind_types, lookup_type, hO.resolve_all, zip_params, ctx_type]
  | x :: xs, t :: tps => by
    have ih := lookup_bind_types a xs tps
    rw [hO.resolve_all]
    simp only [bind_types, lookup_type, zip_params, ctx_type]
    by_cases hax : a = x
    · simp [hax]
    · simp only [hax, ↓reduceDIte]
      revert ih
      split
      · next t' env _ =>
        intro ih
        exact ⟨ih.1, List.mem_cons_of_mem _ ih.2.1, ih.2.2⟩
      · exact id

mutual
/-- **Instances resolve to substitutions**: an erased type resolves, where `tps` stand for `xs`, to
the erasure of the type where what `tps` resolve to stand for `xs`, if these are erased. -/
theorem resolve_bind_subst (xs : List Id) (tps : List Ty)
    (hE : ∀ t ∈ tps, erase (O.resolve tys t) = O.resolve tys t) :
    ∀ T : Ty, erase T = T →
      O.resolve (bind_types xs tps tys) T = erase (subst_type (zip_params xs (O.resolve_all tys tps)) T)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]; rfl
  | .TypeParameter a, _ => by
    rw [hO.resolve]
    have h := lookup_bind_types hO tys a xs tps
    simp only [subst_type]
    cases hl : lookup_type (bind_types xs tps tys) a with
    | none => rw [hl] at h; simp only [h]; rfl
    | some b =>
      obtain ⟨y, t, env⟩ := b
      rw [hl] at h
      obtain ⟨rfl, ht, hc⟩ := h
      simp only [hc]; exact (hE t ht).symm
  | .TupleType ts, hT => by
    simp only [erase, Ty.TupleType.injEq] at hT
    rw [hO.resolve]; simp only [subst_type, erase, resolve_all_bind_subst xs tps hE ts hT]
  | .SetType u, hT => by
    simp only [erase, Ty.SetType.injEq] at hT
    rw [hO.resolve]; simp only [subst_type, erase, resolve_bind_subst xs tps hE u hT]
  | .BagType u, hT => by
    simp only [erase, Ty.BagType.injEq] at hT
    rw [hO.resolve]; simp only [subst_type, erase, resolve_bind_subst xs tps hE u hT]
  | .MapType u w, hT => by
    simp only [erase, Ty.MapType.injEq] at hT
    rw [hO.resolve]
    simp only [subst_type, erase, resolve_bind_subst xs tps hE u hT.1, resolve_bind_subst xs tps hE w hT.2]
  | .FunctionType ts u, hT => by
    simp only [erase, Ty.FunctionType.injEq] at hT
    rw [hO.resolve]
    simp only [subst_type, erase, resolve_all_bind_subst xs tps hE ts hT.1,
      resolve_bind_subst xs tps hE u hT.2]
  | .ADTType s ts, hT => by
    simp only [erase, Ty.ADTType.injEq] at hT
    rw [hO.resolve]; simp only [subst_type, erase, resolve_all_bind_subst xs tps hE ts hT.2]
  | .RefinementType x u p, hT => absurd hT (erase_ne_refinement _ x u p)
  | .PiType _ _, hT => by simp [erase] at hT
  | .SigmaType _ _, hT => by simp [erase] at hT
theorem resolve_all_bind_subst (xs : List Id) (tps : List Ty)
    (hE : ∀ t ∈ tps, erase (O.resolve tys t) = O.resolve tys t) :
    ∀ ts : List Ty, erase_all ts = ts →
      O.resolve_all (bind_types xs tps tys) ts =
        erase_all (subst_types (zip_params xs (O.resolve_all tys tps)) ts)
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, hT => by
    simp only [erase_all, List.cons.injEq] at hT
    rw [hO.resolve_all]
    simp only [subst_types, erase_all, resolve_bind_subst xs tps hE t hT.1,
      resolve_all_bind_subst xs tps hE ts hT.2]
end

mutual
/-- Type parameters bound to themselves resolve to themselves. -/
theorem resolve_bind_self (xs : List Id) : ∀ T : Ty,
    O.resolve (bind_types xs (xs.map .TypeParameter) []) T = T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]
  | .TypeParameter a => by
    rw [hO.resolve]
    have h := lookup_bind_types hO [] a xs (xs.map .TypeParameter)
    cases hl : lookup_type (bind_types xs (xs.map .TypeParameter) []) a with
    | none => simp only [hl]
    | some b =>
      obtain ⟨y, t, env⟩ := b
      rw [hl] at h
      obtain ⟨rfl, ht, -⟩ := h
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
      have hb : b = a := by
        clear ht
        induction xs with
        | nil => simp [bind_types, lookup_type] at hl
        | cons x xs ih =>
          simp only [List.map_cons, bind_types, lookup_type] at hl
          split at hl
          · next hax =>
            simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq, Ty.TypeParameter.injEq] at hl
            rw [hax]; exact hl.2.1.symm
          · exact ih hl
      subst hb
      simp only [hl]
      rw [hO.resolve]; rfl
  | .TupleType ts => by rw [hO.resolve]; simp only [resolve_all_bind_self xs ts]
  | .SetType u => by rw [hO.resolve]; simp only [resolve_bind_self xs u]
  | .BagType u => by rw [hO.resolve]; simp only [resolve_bind_self xs u]
  | .MapType u w => by rw [hO.resolve]; simp only [resolve_bind_self xs u, resolve_bind_self xs w]
  | .FunctionType ts u => by
    rw [hO.resolve]; simp only [resolve_all_bind_self xs ts, resolve_bind_self xs u]
  | .ADTType s ts => by rw [hO.resolve]; simp only [resolve_all_bind_self xs ts]
  | .RefinementType x u p => by rw [hO.resolve]; simp only [resolve_bind_self xs u]
  | .PiType ps u => by rw [hO.resolve]; simp only [resolve_params_bind_self xs ps, resolve_bind_self xs u]
  | .SigmaType ps u => by rw [hO.resolve]; simp only [resolve_params_bind_self xs ps, resolve_bind_self xs u]
theorem resolve_all_bind_self (xs : List Id) : ∀ ts : List Ty,
    O.resolve_all (bind_types xs (xs.map .TypeParameter) []) ts = ts
  | [] => by rw [hO.resolve_all]
  | t :: ts => by rw [hO.resolve_all]; simp only [resolve_bind_self xs t, resolve_all_bind_self xs ts]
theorem resolve_params_bind_self (xs : List Id) : ∀ ps : List Param,
    O.resolve_params (bind_types xs (xs.map .TypeParameter) []) ps = ps
  | [] => by rw [hO.resolve_params]
  | .Param x t :: ps => by
    rw [hO.resolve_params]; simp only [resolve_bind_self xs t, resolve_params_bind_self xs ps]
end

end

/-! ## Types of `okTy` at instances -/

theorem ctx_type_zip_mem {a : Id} {u : Ty} : ∀ {xs : List Id} {us : List Ty},
    ctx_type (zip_params xs us) a = some u → u ∈ us
  | [], _, h => by simp [zip_params, ctx_type] at h
  | _ :: _, [], h => by simp [zip_params, ctx_type] at h
  | x :: xs, v :: us, h => by
    simp only [zip_params, ctx_type] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctx_type_zip_mem h)

mutual
/-- A substitution of kinds keeps first-order kinds if it gives first-order kinds to type parameters. -/
theorem foKind_ksub {A : Id → Bool} {σ : KSub} (he : ∀ i, foKind A (σ.elem i) = true)
    (hσ : ∀ a, foKind A (σ.other a) = true) :
    ∀ k : Kind, foKind A k = true → foKind A (σ.kind k) = true
  | .elem i, _ => he i
  | .bag _, _ | .int, _ | .bool, _ | .prim _, _ | .param _, _ => by simp [KSub.kind, foKind]
  | .adt _, h => by simpa [KSub.kind, foKind] using h
  | .other a, _ => by simp only [KSub.kind]; exact hσ a
  | .fn _ _, h | .prop, h => by simp [foKind] at h
  | .tuple ks, h => by
    simp only [KSub.kind, foKind] at h ⊢; exact foKinds_ksub he hσ ks h
  | .set k, h => by simp only [KSub.kind, foKind] at h ⊢; exact foKind_ksub he hσ k h
  | .map k v, h => by
    simp only [KSub.kind, foKind, Bool.and_eq_true] at h ⊢
    exact ⟨foKind_ksub he hσ k h.1, foKind_ksub he hσ v h.2⟩
  | .app s ks, h => by
    simp only [KSub.kind, foKind, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, foKinds_ksub he hσ ks h.2⟩
theorem foKinds_ksub {A : Id → Bool} {σ : KSub} (he : ∀ i, foKind A (σ.elem i) = true) (hσ : ∀ a, foKind A (σ.other a) = true) :
    ∀ ks : List Kind, foKinds A ks = true → foKinds A (σ.kinds ks) = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [KSub.kinds, foKinds, Bool.and_eq_true] at h ⊢
    exact ⟨foKind_ksub he hσ k h.1, foKinds_ksub he hσ ks h.2⟩
end

/-- **Instances of `okTy`**: a type of `okTy` where types of `okTy` stand for type parameters is of
`okTy`, where its bags whose elements mention them are of their own elements. -/
theorem okTy_subst (hel : elemsOk C.plain = true) {xs : List Id} {us : List Ty} {T : Ty}
    (hB : BagsAt C xs T) (hT : okTy C T = true) (hu : ∀ u ∈ us, okTy C u = true) :
    okTy C (erase (subst_type (zip_params xs us) T)) = true := by
  simp only [okTy, Bool.and_eq_true] at hT ⊢
  refine ⟨noBag_erase _ _ (noBag_subst (fun x u h => ?_) T hT.1), ?_⟩
  · have := hu u (ctx_type_zip_mem h)
    simp only [okTy, Bool.and_eq_true] at this
    exact this.1
  · rw [kindOf_erase, ← kindOf_K, kindOf_subst hel xs us T hB]
    refine foKind_ksub (fun _ => rfl) (fun a => ?_) _ (by rw [kindOf_K]; exact hT.2)
    simp only [instSub]
    cases h : ctx_type (zip_params xs us) a with
    | none => rfl
    | some u =>
      have := hu u (ctx_type_zip_mem h)
      simp only [okTy, Bool.and_eq_true] at this
      simp only [kindOf_K]; exact this.2

end Inox.BagInput
