/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Fit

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

end Inox.BagInput
