/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Typing

/-!
# Values of refined types have the types without their refinements

A value of a type of `PureTy` also has the type without its refinements (`has_type_erase`), in any
environment. Erasing the refinements of a type also erases those of the arguments of its sorts, and the
invariant of a sort is called with the arguments of the type. So the arguments that lose refinements must be
those of sorts without invariants (`InvOk`); the other arguments are typed alike where the type parameters are
bound to types or to their erasures (`ECond`), as the invariants hold alike in any environment of types.

More generally, the values of a sort without invariant are of it at other arguments of which the values of
its arguments are, and that erase alike (`has_type_adt_mono`).
-/

namespace Inox.Typing

open Inox.Semantics

variable {O : Oracle} {I : Id → Option Id}

/-! ## Erasure and resolution -/

theorem resolve_all_append (hO : O.Sound) (tenv : List TypeBinding) : ∀ (ts us : List Ty),
    O.resolve_all tenv (append_types ts us) =
      append_types (O.resolve_all tenv ts) (O.resolve_all tenv us)
  | [], us => by rw [hO.resolve_all tenv []]; rfl
  | t :: ts, us => by
    show O.resolve_all tenv (t :: append_types ts us) = _
    rw [hO.resolve_all, hO.resolve_all tenv (t :: ts)]
    show _ = O.resolve tenv t :: append_types (O.resolve_all tenv ts) _
    simp only [resolve_all_append hO tenv ts us]

section
variable (hO : O.Sound) (tenv : List TypeBinding)
include hO

mutual
/-- Resolving the erasure of a type erases to what resolving the type does. -/
theorem erase_resolve_erase : ∀ t : Ty,
    erase (O.resolve tenv (erase t)) = erase (O.resolve tenv t)
  | .TupleType ts => by
    rw [hO.resolve, hO.resolve]; simp only [erase, erase_resolve_erase_all ts]
  | .SetType u => by rw [hO.resolve, hO.resolve]; simp only [erase, erase_resolve_erase u]
  | .BagType u => by rw [hO.resolve, hO.resolve]; simp only [erase, erase_resolve_erase u]
  | .MapType u w => by
    rw [hO.resolve, hO.resolve]; simp only [erase, erase_resolve_erase u, erase_resolve_erase w]
  | .FunctionType ts u => by
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_resolve_erase_all ts, erase_resolve_erase u]
  | .ADTType _ ts => by
    rw [hO.resolve, hO.resolve]; simp only [erase, erase_resolve_erase_all ts]
  | .RefinementType _ u _ => by
    rw [hO.resolve (t := .RefinementType _ u _)]; simp only [erase]; exact erase_resolve_erase u
  | .PiType ps u => by
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_resolve_erase_params ps, erase_resolve_erase u]
  | .SigmaType ps u => by
    rw [hO.resolve, hO.resolve]
    simp only [erase]
    rw [resolve_all_append hO, hO.resolve_all tenv [erase u]]
    dsimp only
    rw [hO.resolve_all tenv []]
    simp only [erase_all_append, erase_resolve_erase_params ps, erase_all_cons, erase_all_nil,
      erase_resolve_erase u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType | .TypeParameter _ => rfl
theorem erase_resolve_erase_all : ∀ ts : List Ty,
    erase_all (O.resolve_all tenv (erase_all ts)) = erase_all (O.resolve_all tenv ts)
  | [] => rfl
  | t :: ts => by
    rw [erase_all, hO.resolve_all, hO.resolve_all tenv (t :: ts)]
    simp only [erase_all, erase_resolve_erase t, erase_resolve_erase_all ts]
theorem erase_resolve_erase_params : ∀ ps : List Param,
    erase_all (O.resolve_all tenv (erase_params ps)) = erase_params (O.resolve_params tenv ps)
  | [] => by
    rw [hO.resolve_params]; show erase_all (O.resolve_all tenv []) = []; rw [hO.resolve_all]; rfl
  | .Param _ t :: ps => by
    rw [erase_params, hO.resolve_all, hO.resolve_params]
    simp only [erase_all, erase_params, erase_resolve_erase t, erase_resolve_erase_params ps]
end

/-- Resolving a type and its base erase alike. -/
theorem erase_resolve_base (t : Ty) :
    erase (O.resolve tenv (baseTy t)) = erase (O.resolve tenv t) := by
  cases t with
  | RefinementType x u p => rw [hO.resolve (t := .RefinementType x u p)]; rfl
  | _ => rfl
end

theorem erase_baseTy (t : Ty) : erase (baseTy t) = erase t := by
  cases t <;> rfl

/-- Erasure leaves no refinement at the top. -/
theorem erase_ne_refinement : ∀ (t : Ty) (x : Id) (u : Ty) (p : Expr),
    erase t ≠ .RefinementType x u p
  | .RefinementType _ t _, x, u, p => erase_ne_refinement t x u p
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _
  | .RealType, _, _, _ | .StringType, _, _, _ | .BVType _ _, _, _, _ | .FPType _ _, _, _, _
  | .RoundingModeType, _, _, _ | .PropType, _, _, _ | .TypeParameter _, _, _, _
  | .TupleType _, _, _, _ | .SetType _, _, _, _ | .BagType _, _, _, _ | .MapType _ _, _, _, _
  | .FunctionType _ _, _, _, _ | .ADTType _ _, _, _, _ | .PiType _ _, _, _, _
  | .SigmaType _ _, _, _, _ => by simp [erase]

theorem erase_all_map : ∀ ts : List Ty, erase_all ts = ts.map erase
  | [] => rfl
  | t :: ts => by simp [erase_all, erase_all_map ts]

theorem erase_params_map : ∀ ps : List Param, erase_params ps = ps.map (fun p => erase (paramTy p))
  | [] => rfl
  | .Param _ t :: ps => by simp [erase_params, erase_params_map ps, paramTy]

theorem append_types_eq : ∀ ts us : List Ty, append_types ts us = ts ++ us
  | [], _ => rfl
  | t :: ts, us => by simp [append_types, append_types_eq ts us]

/-! ## Erasure keeps types pure -/

theorem flat_erase : ∀ {t : Ty}, FlatTy t → FlatTy (erase t)
  | _, .int => .int
  | _, .bool => .bool
  | _, .prim h => by cases h <;> exact .prim (by constructor)
  | _, .refine h => by simp only [erase]; exact flat_erase h

/-- The erasure of a type of `PureTy` is of `PureTy`, where `ok` holds of the erasures of its types. -/
theorem pure_erase {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop}
    (hE : ∀ t, ok t → ok (erase t)) {B : List Id} {T : Ty} (hT : PureTy D ok R B T) :
    PureTy D ok R B (erase T) := by
  induction hT with
  | int => exact .int _
  | bool => exact .bool _
  | prim h => cases h <;> exact .prim _ (by constructor)
  | tparam h => exact .tparam h
  | tuple _ ih =>
    simp only [erase, erase_all_map]
    exact .tuple fun t ht => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact ih u hu
  | set _ hf ih => exact .set ih (flat_erase hf)
  | adt hs hl _ hok ih =>
    simp only [erase, erase_all_map]
    refine .adt hs (by simpa using hl) (fun t ht => ?_) (fun t ht => ?_) <;>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    · exact ih u hu
    · exact hE u (hok u hu)
  | refine _ _ _ ih => exact ih
  | sigma _ _ _ ihps ihu =>
    simp only [erase, erase_params_map, append_types_eq]
    refine .tuple fun t ht => ?_
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      rw [← erase_baseTy]
      exact ihps p hp
    · simp only [List.mem_singleton] at ht
      subst ht
      rw [← erase_baseTy]
      exact ihu
  | map _ hkf _ hf ihk ih => exact .map ihk (flat_erase hkf) ih (flat_erase hf)

/-! ## The types whose erasure keeps the invariants -/

/-- The refinements that the erasure of the type drops are not in the arguments of sorts with invariants
(`I`): the type has no refinements, or it is a sort without invariant, a refinement, or a type of tuples,
sets, maps or dependent tuples, of such types. -/
inductive InvOk (I : Id → Option Id) : Ty → Prop where
  | erased {t : Ty} (h : erase t = t) : InvOk I t
  | adt {s : Id} {args : List Ty} (hI : I s = none) (h : ∀ t ∈ args, InvOk I t) :
      InvOk I (.ADTType s args)
  | refine {x : Id} {t : Ty} {p : Expr} (h : InvOk I t) : InvOk I (.RefinementType x t p)
  | tuple {ts : List Ty} (h : ∀ t ∈ ts, InvOk I t) : InvOk I (.TupleType ts)
  | set {t : Ty} (h : InvOk I t) : InvOk I (.SetType t)
  | map {k t : Ty} (hk : InvOk I k) (h : InvOk I t) : InvOk I (.MapType k t)
  | sigma {ps : List Param} {u : Ty} (h : ∀ p ∈ ps, InvOk I (paramTy p)) (hu : InvOk I u) :
      InvOk I (.SigmaType ps u)

/-- The type parameters `B` are bound in `tenv` to types of `PureTy`, and in `tenv'` to these types, to
their erasures where they are of `InvOk`, or to types of `PureTy` of which, in `Q`, the values of the types
are and which erase alike, up to `n` bindings deep. -/
def ECond (O : Oracle) (Q : Program) (D : Sorts) (ok : Ty → Prop) (R : Id → Expr → Prop)
    (I : Id → Option Id) : Nat → List Id → List TypeBinding → List TypeBinding → Prop
  | 0, B, _, _ => B = []
  | n + 1, B, tenv, tenv' => ∀ a ∈ B, ∃ y u u' uenv uenv' B', lookup_type tenv a =
      some (.TypeBinding y u uenv) ∧ lookup_type tenv' a = some (.TypeBinding y u' uenv') ∧
      PureTy D ok R B' u ∧ ok u ∧
      (u' = u ∨ (u' = erase u ∧ InvOk I u) ∨
        (PureTy D ok R B' u' ∧ ok u' ∧ erase (O.resolve uenv u) = erase (O.resolve uenv' u') ∧
          ∀ w vars vars', O.has_type Q (.Env uenv vars) w u = true →
            O.has_type Q (.Env uenv' vars') w u' = true)) ∧
      ECond O Q D ok R I n B' uenv uenv'

section
variable {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}

theorem ECond.left : ∀ {n : Nat} {B : List Id} {tenv tenv' : List TypeBinding},
    ECond O Q D ok R I n B tenv tenv' → Cond D ok R n B tenv tenv
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, h => fun a ha =>
    let ⟨y, u, _, uenv, _, B', h1, _, hu, hok, _, hC⟩ := h a ha
    ⟨y, u, uenv, uenv, B', h1, h1, hu, hok, ECond.left hC⟩

theorem ECond.right (hE : ∀ t, ok t → ok (erase t)) : ∀ {n : Nat} {B : List Id}
    {tenv tenv' : List TypeBinding}, ECond O Q D ok R I n B tenv tenv' → Cond D ok R n B tenv' tenv'
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, h => fun a ha => by
    obtain ⟨y, u, u', _, uenv', B', _, h2, hu, hok, hor, hC⟩ := h a ha
    refine ⟨y, u', uenv', uenv', B', h2, h2, ?_, ?_, ECond.right hE hC⟩ <;>
      rcases hor with rfl | ⟨rfl, _⟩ | ⟨hu', hok', _⟩
    · exact hu
    · exact pure_erase hE hu
    · exact hu'
    · exact hok
    · exact hE _ hok
    · exact hok'

theorem lookup_bind_erase : ∀ (tps : List Id) (args : List Ty) (a : Id),
    a ∈ tps → args.length = tps.length →
      ∃ t ∈ args, (∀ tenv', lookup_type (bind_types tps args tenv') a =
        some (.TypeBinding a t tenv')) ∧ ∀ tenv', lookup_type (bind_types tps (erase_all args) tenv') a =
        some (.TypeBinding a (erase t) tenv')
  | [], _, a, h, _ => by simp at h
  | b :: tps, [], a, _, hl => by simp at hl
  | b :: tps, t :: args, a, h, hl => by
    by_cases hab : a = b
    · subst hab
      exact ⟨t, by simp, fun tenv' => by simp [bind_types, lookup_type],
        fun tenv' => by simp [bind_types, lookup_type, erase_all]⟩
    · have h' : a ∈ tps := by simpa [hab] using h
      obtain ⟨t', ht', e, e'⟩ := lookup_bind_erase tps args a h' (by simpa using hl)
      exact ⟨t', by simp [ht'], fun tenv' => by simp [bind_types, lookup_type, hab, e tenv'],
        fun tenv' => by simp [bind_types, lookup_type, erase_all, hab, e' tenv']⟩

/-- Binding the type parameters of a sort to its arguments on both sides. -/
theorem econd_bind {n : Nat} {B tps : List Id} {args : List Ty}
    {tenv tenv' : List TypeBinding} (ha : ∀ t ∈ args, PureTy D ok R B t) (hok : ∀ t ∈ args, ok t)
    (hl : args.length = tps.length) (hC : ECond O Q D ok R I n B tenv tenv') :
    ECond O Q D ok R I (n + 1) tps (bind_types tps args tenv) (bind_types tps args tenv') := by
  intro a hab
  obtain ⟨t, ht, e, _⟩ := lookup_bind_erase tps args a hab hl
  exact ⟨a, t, t, tenv, tenv', B, e tenv, e tenv', ha t ht, hok t ht, .inl rfl, hC⟩

/-- Binding the type parameters of a sort to its arguments, and to their erasures. -/
theorem econd_bind_erase {n : Nat} {B tps : List Id} {args : List Ty}
    {tenv tenv' : List TypeBinding} (ha : ∀ t ∈ args, PureTy D ok R B t) (hok : ∀ t ∈ args, ok t)
    (hi : ∀ t ∈ args, InvOk I t) (hl : args.length = tps.length)
    (hC : ECond O Q D ok R I n B tenv tenv') :
    ECond O Q D ok R I (n + 1) tps (bind_types tps args tenv) (bind_types tps (erase_all args) tenv') := by
  intro a hab
  obtain ⟨t, ht, e, e'⟩ := lookup_bind_erase tps args a hab hl
  exact ⟨a, t, erase t, tenv, tenv', B, e tenv, e' tenv', ha t ht, hok t ht, .inr (.inl ⟨rfl, hi t ht⟩), hC⟩

theorem erase_resolve_all_of (hO : O.Sound) {tenv tenv' : List TypeBinding} :
    ∀ ts : List Ty, (∀ t ∈ ts, erase (O.resolve tenv t) = erase (O.resolve tenv' t)) →
      erase_all (O.resolve_all tenv ts) = erase_all (O.resolve_all tenv' ts)
  | [], _ => by rw [hO.resolve_all, hO.resolve_all]
  | t :: ts, h => by
    rw [hO.resolve_all, hO.resolve_all tenv' (t :: ts)]
    simp only [erase_all, h t (by simp), erase_resolve_all_of hO ts (fun t' ht' => h t' (by simp [ht']))]

/-- Types of `PureTy` resolve to types of the same erasure where the type parameters are bound to types or
their erasures. -/
theorem resolve_erase (hO : O.Sound) :
    ∀ (n : Nat) {B : List Id} {T : Ty} {tenv tenv' : List TypeBinding}, PureTy D ok R B T →
      ECond O Q D ok R I n B tenv tenv' → erase (O.resolve tenv T) = erase (O.resolve tenv' T) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv tenv' hT
  induction hT generalizing tenv tenv' with
  | int => intro _; rw [hO.resolve, hO.resolve]
  | bool => intro _; rw [hO.resolve, hO.resolve]
  | prim h => intro _; cases h <;> rw [hO.resolve, hO.resolve]
  | @tparam a h =>
    intro hC
    cases n with
    | zero => simp only [ECond] at hC; subst hC; simp at h
    | succ m =>
      obtain ⟨y, u, u', uenv, uenv', B', h1, h2, hu, _, hor, hC'⟩ := hC a h
      rw [hO.resolve, hO.resolve]
      simp only []
      rw [h1, h2]
      simp only []
      rcases hor with rfl | ⟨rfl, _⟩ | ⟨_, _, he, _⟩
      · exact ihn m (Nat.lt_succ_self m) hu hC'
      · rw [erase_resolve_erase hO]; exact ihn m (Nat.lt_succ_self m) hu hC'
      · exact he
  | adt _ _ _ _ iha =>
    intro hC
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_resolve_all_of hO _ (fun t ht => iha t ht hC)]
  | refine _ _ _ ih =>
    intro hC
    rw [hO.resolve, hO.resolve]
    simp only [erase]; exact ih hC
  | @sigma ps u _ _ _ ihps ihu =>
    intro hC
    have hb : ∀ t, erase (O.resolve tenv (baseTy t)) = erase (O.resolve tenv' (baseTy t)) →
        erase (O.resolve tenv t) = erase (O.resolve tenv' t) := by
      intro t h
      rwa [erase_resolve_base hO, erase_resolve_base hO] at h
    have hp : ∀ qs : List Param, (∀ p ∈ qs, p ∈ ps) →
        erase_params (O.resolve_params tenv qs) = erase_params (O.resolve_params tenv' qs) := by
      intro qs h
      induction qs with
      | nil => rw [hO.resolve_params, hO.resolve_params]
      | cons q qs ih =>
        cases q with
        | Param x t =>
        rw [hO.resolve_params, hO.resolve_params tenv' (_ :: qs)]
        have h1 := hb t (by simpa [paramTy] using ihps (.Param x t) (h _ (by simp)) hC)
        simp only [erase_params, h1, ih (fun p hp => h p (by simp [hp]))]
    rw [hO.resolve, hO.resolve]
    simp only [erase, hp ps (fun _ h => h), hb u (ihu hC)]
  | set _ _ ih =>
    intro hC
    rw [hO.resolve, hO.resolve]
    simp only [erase, ih hC]
  | tuple _ iht =>
    intro hC
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_resolve_all_of hO _ (fun t ht => iht t ht hC)]
  | map _ _ _ _ ihk ih =>
    intro hC
    rw [hO.resolve, hO.resolve]
    simp only [erase, ih hC, ihk hC]

end

/-! ## Typing lists alike -/

theorem have_types_mono (hO : O.Sound) {Q : Program} {env env' : Env} {S : Ty → Prop} {f : Ty → Ty}
    (w1 : ∀ (ws : List Value) (us : List Ty), (∀ t ∈ us, S t) → O.WF (.have_types Q env ws us))
    (w2 : ∀ (ws : List Value) (us : List Ty), (∀ t ∈ us, S t) →
      O.WF (.have_types Q env' ws (us.map f))) :
    ∀ (ws : List Value) (us : List Ty), (∀ t ∈ us, S t) →
      (∀ w ∈ ws, ∀ t ∈ us, O.has_type Q env w t = true → O.has_type Q env' w (f t) = true) →
        O.have_types Q env ws us = true → O.have_types Q env' ws (us.map f) = true
  | [], [], hS, _, _ => by rw [hO.have_types _ _ _ _ (w2 _ _ hS)]; rfl
  | [], _ :: _, hS, _, h => by rw [hO.have_types _ _ _ _ (w1 _ _ hS)] at h; simp at h
  | _ :: _, [], hS, _, h => by rw [hO.have_types _ _ _ _ (w1 _ _ hS)] at h; simp at h
  | w :: ws, t :: us, hS, hi, h => by
    rw [hO.have_types _ _ _ _ (w1 _ _ hS)] at h
    rw [hO.have_types _ _ _ _ (w2 _ _ hS)]
    simp only [List.map_cons, Bool.and_eq_true] at h ⊢
    exact ⟨hi w (by simp) t (by simp) h.1, have_types_mono hO w1 w2 ws us
      (fun t ht => hS t (by simp [ht])) (fun w hw t ht => hi w (by simp [hw]) t (by simp [ht])) h.2⟩

theorem all_have_type_mono (hO : O.Sound) {Q : Program} {env env' : Env} {t t' : Ty}
    (w1 : ∀ xs, O.WF (.all_have_type Q env xs t)) (w2 : ∀ xs, O.WF (.all_have_type Q env' xs t')) :
    ∀ (xs : List Value), (∀ w ∈ xs, O.has_type Q env w t = true → O.has_type Q env' w t' = true) →
      O.all_have_type Q env xs t = true → O.all_have_type Q env' xs t' = true
  | [], _, _ => by rw [hO.all_have_type _ _ _ _ (w2 _)]
  | w :: xs, hi, h => by
    rw [hO.all_have_type _ _ _ _ (w1 _)] at h
    rw [hO.all_have_type _ _ _ _ (w2 _)]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨hi w (by simp) h.1, all_have_type_mono hO w1 w2 xs (fun w hw => hi w (by simp [hw])) h.2⟩

theorem map_has_type_mono (hO : O.Sound) {Q : Program} {env env' : Env} {k t k' t' : Ty}
    (w1 : ∀ xs, O.WF (.map_has_type Q env xs k t)) (w2 : ∀ xs, O.WF (.map_has_type Q env' xs k' t')) :
    ∀ (xs : List MapEntry),
      (∀ a b, MapEntry.MapEntry a b ∈ xs → O.has_type Q env a k = true → O.has_type Q env' a k' = true) →
      (∀ a b, MapEntry.MapEntry a b ∈ xs → O.has_type Q env b t = true → O.has_type Q env' b t' = true) →
      O.map_has_type Q env xs k t = true → O.map_has_type Q env' xs k' t' = true
  | [], _, _, _ => by rw [hO.map_has_type _ _ _ _ _ (w2 _)]
  | .MapEntry a b :: xs, hk, hv, h => by
    rw [hO.map_has_type _ _ _ _ _ (w1 _)] at h
    rw [hO.map_has_type _ _ _ _ _ (w2 _)]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨hk a b (by simp) h.1.1, hv a b (by simp) h.1.2⟩, map_has_type_mono hO w1 w2 xs
      (fun a b h => hk a b (by simp [h])) (fun a b h => hv a b (by simp [h])) h.2⟩

/-! ## Typing at the erasure -/

section
variable {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} {Q : Program}

/-- Values of types of `PureTy` keep their types where the type parameters are bound to types or their
erasures (`ECond`), whatever the values of the variables, and also have the erasures of the types of
`InvOk`. -/
theorem has_type_erase_k (hO : O.Sound) (hQ : SortsIn D I Q) (hW : SortsWF D ok R)
    (hRw : PredWF O D R Q) (hR : PredSame O D R Q Q) (hE : ∀ t, ok t → ok (erase t)) :
    ∀ (sz : Nat) (v : Value), sizeOf v ≤ sz → ∀ (n : Nat) {B : List Id} {T : Ty}
      {tenv tenv' : List TypeBinding} (vars vars' : List Binding), PureTy D ok R B T →
        ECond O Q D ok R I n B tenv tenv' → O.has_type Q (.Env tenv vars) v T = true →
          O.has_type Q (.Env tenv' vars') v T = true ∧
            (InvOk I T → O.has_type Q (.Env tenv' vars') v (erase T) = true) := by
  have wfL : ∀ {n : Nat} {B : List Id} {T : Ty} {tenv tenv' : List TypeBinding} (vars : List Binding),
      PureTy D ok R B T → ECond O Q D ok R I n B tenv tenv' → ∀ w,
        O.WF (.has_type Q (.Env tenv vars) w T) :=
    fun vars hT hC w => pure_wf hO hQ hW hRw vars hT hC.left w
  have wfR : ∀ {n : Nat} {B : List Id} {T : Ty} {tenv tenv' : List TypeBinding} (vars : List Binding),
      PureTy D ok R B T → ECond O Q D ok R I n B tenv tenv' → ∀ w,
        O.WF (.has_type Q (.Env tenv' vars) w T) :=
    fun vars hT hC w => pure_wf hO hQ hW hRw vars hT (ECond.right hE hC) w
  have wfE : ∀ {n : Nat} {B : List Id} {T : Ty} {tenv tenv' : List TypeBinding} (vars : List Binding),
      PureTy D ok R B T → ECond O Q D ok R I n B tenv tenv' → ∀ w,
        O.WF (.has_type Q (.Env tenv' vars) w (erase T)) :=
    fun vars hT hC w => pure_wf hO hQ hW hRw vars (pure_erase hE hT) (ECond.right hE hC) w
  intro sz
  induction sz using Nat.strongRecOn with
  | _ sz ihs =>
  intro v hv n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro B T tenv tenv' vars vars' hT
  induction hT generalizing tenv tenv' vars vars' with
  | int =>
    intro hC h
    have hA : O.has_type Q (.Env tenv' vars') v .IntegerType = true := by
      rw [hO.has_type _ _ _ _ (wfL vars (.int _) hC v)] at h
      rw [hO.has_type _ _ _ _ (wfR vars' (.int _) hC v)]
      exact h
    exact ⟨hA, fun _ => hA⟩
  | bool =>
    intro hC h
    have hA : O.has_type Q (.Env tenv' vars') v .BooleanType = true := by
      rw [hO.has_type _ _ _ _ (wfL vars (.bool _) hC v)] at h
      rw [hO.has_type _ _ _ _ (wfR vars' (.bool _) hC v)]
      exact h
    exact ⟨hA, fun _ => hA⟩
  | @prim t hp =>
    intro hC h
    have hA : O.has_type Q (.Env tenv' vars') v t = true := by
      rw [hO.has_type _ _ _ _ (wfL vars (.prim _ hp) hC v)] at h
      rw [hO.has_type _ _ _ _ (wfR vars' (.prim _ hp) hC v)]
      cases hp <;> exact h
    refine ⟨hA, fun _ => ?_⟩
    cases hp <;> exact hA
  | @tparam a ha =>
    intro hC h
    cases n with
    | zero => simp only [ECond] at hC; subst hC; simp at ha
    | succ m =>
      obtain ⟨y, u, u', uenv, uenv', B', h1, h2, hu, _, hor, hC'⟩ := hC a ha
      have hT : PureTy D ok R B (.TypeParameter a) := .tparam ha
      rw [hO.has_type _ _ _ _ (wfL vars hT hC v)] at h
      simp only [env_types, h1] at h
      have hA : O.has_type Q (.Env tenv' vars') v (.TypeParameter a) = true := by
        rw [hO.has_type _ _ _ _ (wfR vars' hT hC v)]
        simp only [env_types, h2]
        rcases hor with rfl | ⟨rfl, hI⟩ | ⟨_, _, _, hsem⟩
        · exact (ihn m (Nat.lt_succ_self m) [] [] hu hC' h).1
        · exact (ihn m (Nat.lt_succ_self m) [] [] hu hC' h).2 hI
        · exact hsem v [] [] h
      exact ⟨hA, fun _ => hA⟩
  | @adt s args tps ctors hs hl ha hok iha =>
    intro hC h
    clear iha
    have hT : PureTy D ok R B (.ADTType s args) := .adt hs hl ha hok
    cases v
    case ADTV c vtps vs =>
      rw [has_type_adt hO hQ hs _ _ _ _ _ _ (wfL vars hT hC _)] at h
      obtain ⟨fs, h1, h2, h3, h4⟩ := h
      have hfs : ∀ p ∈ fs, PureTy D ok R tps (paramTy p) := hW s tps ctors hs c fs (mem_of_lookup' h1)
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hv
        omega
      have hg : ∀ w ∈ vs, Good (DCtor D) w :=
        params_good hO hQ hW (n + 1) (cond_bind (tenv' := tenv) ha hok hl hC.left) hfs h3
      have hfields : ∀ {tA tB : List TypeBinding}, ECond O Q D ok R I (n + 1) tps tA tB →
          ∀ (ws : List Value) (gs : List Param) (V V' : List Binding), (∀ w ∈ ws, sizeOf w < sz) →
            (∀ p ∈ gs, PureTy D ok R tps (paramTy p)) →
              O.params_have_types Q (.Env tA V) ws gs = true →
                O.params_have_types Q (.Env tB V') ws gs = true := by
        intro tA tB hCb ws
        induction ws with
        | nil =>
          intro gs V V' _ hgs h
          rw [hO.params_have_types _ _ _ _ (params_pure_wf hO hQ hW hRw hCb.left _ _ _ hgs)] at h
          rw [hO.params_have_types _ _ _ _
            (params_pure_wf hO hQ hW hRw (ECond.right hE hCb) _ _ _ hgs)]
          exact h
        | cons w rest ih =>
          intro gs V V' hw hgs h
          rw [hO.params_have_types _ _ _ _ (params_pure_wf hO hQ hW hRw hCb.left _ _ _ hgs)] at h
          rw [hO.params_have_types _ _ _ _
            (params_pure_wf hO hQ hW hRw (ECond.right hE hCb) _ _ _ hgs)]
          cases gs with
          | nil => exact h
          | cons p gs =>
            cases p with
            | Param x t =>
            simp only [env_bind, Bool.and_eq_true] at h ⊢
            exact ⟨(ihs (sizeOf w) (hw w (by simp)) w (Nat.le_refl _) (n + 1) _ _
                (by simpa [paramTy] using hgs (.Param x t) (by simp)) hCb h.1).1,
              ih gs _ _ (fun w h => hw w (by simp [h])) (fun p hp => hgs p (by simp [hp])) h.2⟩
      have hres : erase_all (O.resolve_all tenv args) = erase_all (O.resolve_all tenv' args) :=
        erase_resolve_all_of hO args (fun t ht => resolve_erase hO n (ha t ht) hC)
      have hA : O.has_type Q (.Env tenv' vars') (.ADTV c vtps vs) (.ADTType s args) = true := by
        rw [has_type_adt hO hQ hs _ _ _ _ _ _ (wfR vars' hT hC _)]
        refine ⟨fs, h1, h2.trans hres, hfields (econd_bind ha hok hl hC) vs fs [] [] hsz hfs h3,
          fun f hf => ?_⟩
        rw [← hR.2 s tps ctors hs f ((sortInv_of hQ hs).trans hf) ((sortInv_of hQ hs).trans hf) args
          tenv tenv' _ (.adt ⟨s, tps, ctors, fs, hs, mem_of_lookup' h1⟩ hg)]
        exact h4 f hf
      refine ⟨hA, fun hI => ?_⟩
      cases hI with
      | erased he => rw [he]; exact hA
      | adt hIs hargs =>
        show O.has_type Q (.Env tenv' vars') (.ADTV c vtps vs) (.ADTType s (erase_all args)) = true
        rw [has_type_adt hO hQ hs _ _ _ _ _ _ (wfE vars' hT hC _)]
        refine ⟨fs, h1, ?_, hfields (econd_bind_erase ha hok hargs hl hC) vs fs [] [] hsz hfs h3,
          fun f hf => by rw [hIs] at hf; cases hf⟩
        rw [h2, hres, erase_resolve_erase_all hO]
    all_goals (rw [hO.has_type _ _ _ _ (wfL vars hT hC _)] at h; simp at h)
  | @refine x t p ht hp hc ih =>
    intro hC h
    have hT : PureTy D ok R B (.RefinementType x t p) := .refine ht hp hc
    rw [hO.has_type _ _ _ _ (wfL vars hT hC v)] at h
    simp only [Bool.and_eq_true, env_bind] at h
    obtain ⟨h1, h2⟩ := h
    have hg : Good (DCtor D) v := has_type_bad hO hQ hW n vars ht hC.left h1
    have hA : O.has_type Q (.Env tenv' vars') v (.RefinementType x t p) = true := by
      rw [hO.has_type _ _ _ _ (wfR vars' hT hC v)]
      simp only [Bool.and_eq_true, env_bind]
      refine ⟨(ih vars vars' hC h1).1, ?_⟩
      have e := hR.1 x p hp v hg [] (fun z hz => .inl (hc z hz)) (fun _ _ h => by cases h) tenv tenv'
        vars vars'
      simp only [List.nil_append] at e
      rw [← e]; exact h2
    refine ⟨hA, fun hI => ?_⟩
    cases hI with
    | erased he => rw [he]; exact hA
    | refine hI => exact (ih vars vars' hC h1).2 hI
  | @tuple ts ht iht =>
    intro hC h
    clear iht
    have hT : PureTy D ok R B (.TupleType ts) := .tuple ht
    cases v
    case TupleV vs =>
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv
        omega
      rw [hO.has_type _ _ _ _ (wfL vars hT hC _)] at h
      simp only [] at h
      have w1 : ∀ ws us, (∀ t ∈ us, PureTy D ok R B t) →
          O.WF (.have_types Q (.Env tenv vars) ws us) :=
        fun ws us hus => have_types_pure_wf hO hQ hW hRw vars hC.left us ws hus
      have hA : O.has_type Q (.Env tenv' vars') (.TupleV vs) (.TupleType ts) = true := by
        rw [hO.has_type _ _ _ _ (wfR vars' hT hC _)]
        simp only []
        have := have_types_mono hO (f := id) w1 (fun ws us hus =>
          have_types_pure_wf hO hQ hW hRw vars' (ECond.right hE hC) _ ws (by simpa using hus))
          vs ts ht (fun w hw t ht' h => (ihs (sizeOf w) (hsz w hw) w (Nat.le_refl _) n vars vars'
            (ht t ht') hC h).1) h
        simpa using this
      refine ⟨hA, fun hI => ?_⟩
      cases hI with
      | erased he => rw [he]; exact hA
      | tuple hI =>
        rw [hO.has_type _ _ _ _ (wfE vars' hT hC _)]
        have := have_types_mono hO (S := fun t => PureTy D ok R B t ∧ InvOk I t) (f := erase)
          (fun ws us hus => w1 ws us (fun t h => (hus t h).1))
          (fun ws us hus => have_types_pure_wf hO hQ hW hRw vars' (ECond.right hE hC) _ ws
            (fun t h => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
              exact pure_erase hE (hus u hu).1))
          vs ts (fun t h => ⟨ht t h, hI t h⟩) (fun w hw t ht' h => (ihs (sizeOf w) (hsz w hw) w
            (Nat.le_refl _) n vars vars' (ht t ht') hC h).2 (hI t ht')) h
        simp only [erase, erase_all_map]
        exact this
    all_goals (rw [hO.has_type _ _ _ _ (wfL vars hT hC _)] at h; simp at h)
  | @set t ht hf ih =>
    intro hC h
    clear ih
    have hT : PureTy D ok R B (.SetType t) := .set ht hf
    cases v
    case SetV base xs =>
      have hsz : ∀ w ∈ xs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.SetV.sizeOf_spec] at hv
        omega
      rw [hO.has_type _ _ _ _ (wfL vars hT hC _)] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hb, hx, hd⟩ := h
      have w1 := fun xs => all_pure_wf hO hQ hW hRw vars ht hC.left xs
      have hA : O.has_type Q (.Env tenv' vars') (.SetV base xs) (.SetType t) = true := by
        rw [hO.has_type _ _ _ _ (wfR vars' hT hC _)]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hb.trans (resolve_erase hO n ht hC), ?_, hd⟩
        exact all_have_type_mono hO w1 (fun xs => all_pure_wf hO hQ hW hRw vars' ht (ECond.right hE hC) xs)
          xs (fun w hw h => (ihs (sizeOf w) (hsz w hw) w (Nat.le_refl _) n vars vars' ht hC h).1) hx
      refine ⟨hA, fun hI => ?_⟩
      cases hI with
      | erased he => rw [he]; exact hA
      | set hI =>
        rw [hO.has_type _ _ _ _ (wfE vars' hT hC _)]
        simp only [erase, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hb.trans ((resolve_erase hO n ht hC).trans (erase_resolve_erase hO tenv' t).symm), ?_, hd⟩
        exact all_have_type_mono hO w1
          (fun xs => all_pure_wf hO hQ hW hRw vars' (pure_erase hE ht) (ECond.right hE hC) xs)
          xs (fun w hw h => (ihs (sizeOf w) (hsz w hw) w (Nat.le_refl _) n vars vars' ht hC h).2 hI) hx
    all_goals (rw [hO.has_type _ _ _ _ (wfL vars hT hC _)] at h; simp at h)
  | @map kt0 t hk hkf ht hf ihk ih =>
    intro hC h
    clear ihk ih
    have hT : PureTy D ok R B (.MapType kt0 t) := .map hk hkf ht hf
    cases v
    case MapV kt vt xs d =>
      have hsz : sizeOf d < sz ∧ ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < sz ∧ sizeOf w < sz := by
        simp only [Value.MapV.sizeOf_spec] at hv
        refine ⟨by omega, fun k w hw => ?_⟩
        have := List.sizeOf_lt_of_mem hw
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      rw [hO.has_type _ _ _ _ (wfL vars hT hC _)] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hk1, hv1⟩, hd, hm, hdist⟩ := h
      have w1 := fun xs => map_pure_wf hO hQ hW hRw vars hk ht hC.left xs
      have hd' := ihs (sizeOf d) hsz.1 d (Nat.le_refl _) n vars vars' ht hC hd
      have ik := fun k w hw h => ihs (sizeOf k) (hsz.2 k w hw).1 k (Nat.le_refl _) n vars vars' hk hC h
      have iv := fun k w hw h => ihs (sizeOf w) (hsz.2 k w hw).2 w (Nat.le_refl _) n vars vars' ht hC h
      have hA : O.has_type Q (.Env tenv' vars') (.MapV kt vt xs d) (.MapType kt0 t) = true := by
        rw [hO.has_type _ _ _ _ (wfR vars' hT hC _)]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hk1.trans (resolve_erase hO n hk hC), hv1.trans (resolve_erase hO n ht hC)⟩, hd'.1,
          ?_, hdist⟩
        exact map_has_type_mono hO w1
          (fun xs => map_pure_wf hO hQ hW hRw vars' hk ht (ECond.right hE hC) xs) xs
          (fun k w hw h => (ik k w hw h).1) (fun k w hw h => (iv k w hw h).1) hm
      refine ⟨hA, fun hI => ?_⟩
      cases hI with
      | erased he => rw [he]; exact hA
      | map hIk hI =>
        rw [hO.has_type _ _ _ _ (wfE vars' hT hC _)]
        simp only [erase, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hk1.trans ((resolve_erase hO n hk hC).trans (erase_resolve_erase hO tenv' kt0).symm),
          hv1.trans ((resolve_erase hO n ht hC).trans (erase_resolve_erase hO tenv' t).symm)⟩,
          hd'.2 hI, ?_, hdist⟩
        exact map_has_type_mono hO w1
          (fun xs => map_pure_wf hO hQ hW hRw vars' (pure_erase hE hk) (pure_erase hE ht)
            (ECond.right hE hC) xs) xs
          (fun k w hw h => (ik k w hw h).2 hIk) (fun k w hw h => (iv k w hw h).2 hI) hm
    all_goals (rw [hO.has_type _ _ _ _ (wfL vars hT hC _)] at h; simp at h)
  | @sigma ps u hps hu hs ihps ihu =>
    intro hC h
    clear ihps ihu
    have hT : PureTy D ok R B (.SigmaType ps u) := .sigma hps hu hs
    cases v
    case TupleV vs =>
      have hsz : ∀ w ∈ vs, sizeOf w < sz := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.TupleV.sizeOf_spec] at hv
        omega
      have hCL := hC.left
      have hCR := ECond.right hE hC
      rw [hO.has_type _ _ _ _ (wfL vars hT hC _)] at h
      simp only [] at h
      have wS : ∀ (qs : List Param) (ws : List Value) (pre : List Binding),
          (∀ p ∈ qs, PureTy D ok R B (baseTy (paramTy p))) → SigOk R (bindIds pre) qs u →
            NPL (DCtor D) pre → O.WF (.sigma_has_type Q (.Env tenv (pre ++ vars)) ws qs u) :=
        fun qs ws pre hq hsg hN => sigma_wf_of hQ hW hRw n hCL (fun _ => True)
          (fun w _ t hb vars => pure_wf hO hQ hW hRw vars hb hCL w) vars u hu qs ws pre hq
          (fun _ _ => trivial) hsg hN
      have wP : ∀ (qs : List Param) (ws : List Value) (pre : List Binding),
          (∀ p ∈ qs, PureTy D ok R B (baseTy (paramTy p))) → SigOk R (bindIds pre) qs u →
            NPL (DCtor D) pre → O.WF (.sigma_has_type Q (.Env tenv' (pre ++ vars')) ws qs u) :=
        fun qs ws pre hq hsg hN => sigma_wf_of hQ hW hRw n hCR (fun _ => True)
          (fun w _ t hb vars => pure_wf hO hQ hW hRw vars hb hCR w) vars' u hu qs ws pre hq
          (fun _ _ => trivial) hsg hN
      have good : ∀ (pre : List Binding) (w : Value) (t : Ty), PureTy D ok R B (baseTy t) →
          O.has_type Q (.Env tenv (pre ++ vars)) w t = true → Good (DCtor D) w :=
        fun pre w t hb h => Classical.byContradiction fun hg => by
          have h0 : O.has_type Q (.Env tenv (pre ++ vars)) w t = false :=
            hO.det (comp_bad_det hQ hW hg n (pre ++ vars) hCL hb)
          rw [h0] at h
          cases h
      have compA : ∀ (pre : List Binding) (w : Value) (t : Ty), sizeOf w < sz →
          PureTy D ok R B (baseTy t) → SigPred R (bindIds pre) t → NPL (DCtor D) pre →
            O.has_type Q (.Env tenv (pre ++ vars)) w t = true →
              O.has_type Q (.Env tenv' (pre ++ vars')) w t = true := by
        intro pre w t hw hb hsp hN h
        cases t with
        | RefinementType y t0 q =>
          have w1 := comp_wf hQ hW hRw n hCL pre vars hN w hb hsp (pure_wf hO hQ hW hRw _ hb hCL w)
          have w2 := comp_wf hQ hW hRw n hCR pre vars' hN w hb hsp (pure_wf hO hQ hW hRw _ hb hCR w)
          simp only [SigPred] at hsp
          simp only [baseTy] at hb
          rw [hO.has_type _ _ _ _ w1] at h
          rw [hO.has_type _ _ _ _ w2]
          simp only [Bool.and_eq_true, env_bind] at h ⊢
          refine ⟨(ihs (sizeOf w) hw w (Nat.le_refl _) n (pre ++ vars) (pre ++ vars') hb hC h.1).1, ?_⟩
          have hg := has_type_bad hO hQ hW n (pre ++ vars) hb hCL h.1
          rw [← hR.1 y q hsp.1 w hg pre hsp.2 hN tenv tenv' vars vars']
          exact h.2
        | _ => exact (ihs (sizeOf w) hw w (Nat.le_refl _) n (pre ++ vars) (pre ++ vars') hb hC h).1
      have sigA : ∀ (qs : List Param) (ws : List Value) (pre : List Binding),
          (∀ p ∈ qs, PureTy D ok R B (baseTy (paramTy p))) → (∀ w ∈ ws, sizeOf w < sz) →
            SigOk R (bindIds pre) qs u → NPL (DCtor D) pre →
              O.sigma_has_type Q (.Env tenv (pre ++ vars)) ws qs u = true →
                O.sigma_has_type Q (.Env tenv' (pre ++ vars')) ws qs u = true := by
        intro qs
        induction qs with
        | nil =>
          intro ws pre hq hw hsg hN h
          rw [hO.sigma_has_type _ _ _ _ _ (wS [] ws pre hq hsg hN)] at h
          rw [hO.sigma_has_type _ _ _ _ _ (wP [] ws pre hq hsg hN)]
          rcases ws with _ | ⟨w, _ | ⟨w2, ws⟩⟩
          · exact h
          · exact compA pre w u (hw w (by simp)) hu hsg hN h
          · exact h
        | cons q qs ih =>
          intro ws pre hq hw hsg hN h
          rw [hO.sigma_has_type _ _ _ _ _ (wS (q :: qs) ws pre hq hsg hN)] at h
          rw [hO.sigma_has_type _ _ _ _ _ (wP (q :: qs) ws pre hq hsg hN)]
          cases q with
          | Param x t =>
          rcases ws with _ | ⟨w, ws⟩
          · exact h
          · simp only [SigOk] at hsg
            have hb : PureTy D ok R B (baseTy t) := by
              simpa [paramTy] using hq (.Param x t) (by simp)
            simp only [Bool.and_eq_true, env_bind] at h ⊢
            have hN' : NPL (DCtor D) (.Binding x w :: pre) := by
              intro y v hm
              rcases List.mem_cons.1 hm with he | hm
              · cases he; exact good pre w t hb h.1
              · exact hN y v hm
            exact ⟨compA pre w t (hw w (by simp)) hb hsg.1 hN h.1,
              ih ws (.Binding x w :: pre) (fun p hp => hq p (by simp [hp]))
                (fun w h => hw w (by simp [h])) hsg.2 hN' h.2⟩
      have hA : O.has_type Q (.Env tenv' vars') (.TupleV vs) (.SigmaType ps u) = true := by
        rw [hO.has_type _ _ _ _ (wfR vars' hT hC _)]
        exact sigA ps vs [] hps hsz hs (fun _ _ h => by cases h) h
      refine ⟨hA, fun hI => ?_⟩
      cases hI with
      | erased he => rw [he]; exact hA
      | sigma hIps hIu =>
        have hwf : ∀ (ws : List Value) (ts : List Ty), (∀ t ∈ ts, PureTy D ok R B t) →
            O.WF (.have_types Q (.Env tenv' vars') ws ts) :=
          fun ws ts h => have_types_pure_wf hO hQ hW hRw vars' hCR ts ws h
        have hpe : ∀ (t : Ty), PureTy D ok R B (baseTy t) → PureTy D ok R B (erase t) :=
          fun t h => by rw [← erase_baseTy]; exact pure_erase hE h
        have hpes : ∀ (qs : List Param), (∀ p ∈ qs, PureTy D ok R B (baseTy (paramTy p))) →
            ∀ t ∈ append_types (erase_params qs) [erase u], PureTy D ok R B t := by
          intro qs hq t ht
          rw [append_types_eq, erase_params_map] at ht
          rcases List.mem_append.1 ht with ht | ht
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
            exact hpe _ (hq p hp)
          · simp only [List.mem_singleton] at ht
            subst ht
            exact hpe u hu
        have compB : ∀ (pre : List Binding) (w : Value) (t : Ty), sizeOf w < sz →
            PureTy D ok R B (baseTy t) → SigPred R (bindIds pre) t → NPL (DCtor D) pre → InvOk I t →
              O.has_type Q (.Env tenv (pre ++ vars)) w t = true →
                O.has_type Q (.Env tenv' vars') w (erase t) = true := by
          intro pre w t hw hb hsp hN hIt h
          cases t with
          | RefinementType y t0 q =>
            have w1 := comp_wf hQ hW hRw n hCL pre vars hN w hb hsp (pure_wf hO hQ hW hRw _ hb hCL w)
            simp only [baseTy] at hb
            rw [hO.has_type _ _ _ _ w1] at h
            simp only [Bool.and_eq_true] at h
            cases hIt with
            | erased he => exact absurd he (erase_ne_refinement _ _ _ _)
            | refine hI0 =>
              exact (ihs (sizeOf w) hw w (Nat.le_refl _) n (pre ++ vars) vars' hb hC h.1).2 hI0
          | _ => exact (ihs (sizeOf w) hw w (Nat.le_refl _) n (pre ++ vars) vars' hb hC h).2 hIt
        have sigB : ∀ (qs : List Param) (ws : List Value) (pre : List Binding),
            (∀ p ∈ qs, PureTy D ok R B (baseTy (paramTy p))) → (∀ w ∈ ws, sizeOf w < sz) →
              SigOk R (bindIds pre) qs u → NPL (DCtor D) pre → (∀ p ∈ qs, InvOk I (paramTy p)) →
                O.sigma_has_type Q (.Env tenv (pre ++ vars)) ws qs u = true →
                  O.have_types Q (.Env tenv' vars') ws (append_types (erase_params qs) [erase u]) =
                    true := by
          intro qs
          induction qs with
          | nil =>
            intro ws pre hq hw hsg hN _ h
            rw [hO.sigma_has_type _ _ _ _ _ (wS [] ws pre hq hsg hN)] at h
            rcases ws with _ | ⟨w, _ | ⟨w2, ws⟩⟩
            · simp at h
            · show O.have_types Q (.Env tenv' vars') [w] [erase u] = true
              rw [hO.have_types _ _ _ _ (hwf [w] [erase u] (by simpa using hpe u hu))]
              simp only [Bool.and_eq_true]
              refine ⟨compB pre w u (hw w (by simp)) hu hsg hN hIu h, ?_⟩
              rw [hO.have_types _ _ _ _ (hwf [] [] (by simp))]
            · simp at h
          | cons q qs ih =>
            intro ws pre hq hw hsg hN hIq h
            rw [hO.sigma_has_type _ _ _ _ _ (wS (q :: qs) ws pre hq hsg hN)] at h
            cases q with
            | Param x t =>
            rcases ws with _ | ⟨w, ws⟩
            · simp at h
            · simp only [SigOk] at hsg
              have hb : PureTy D ok R B (baseTy t) := by
                simpa [paramTy] using hq (.Param x t) (by simp)
              simp only [Bool.and_eq_true, env_bind] at h
              have hN' : NPL (DCtor D) (.Binding x w :: pre) := by
                intro y v hm
                rcases List.mem_cons.1 hm with he | hm
                · cases he; exact good pre w t hb h.1
                · exact hN y v hm
              show O.have_types Q (.Env tenv' vars') (w :: ws)
                (erase t :: append_types (erase_params qs) [erase u]) = true
              rw [hO.have_types _ _ _ _ (hwf (w :: ws) (erase t :: append_types (erase_params qs) [erase u])
                (hpes (.Param x t :: qs) hq))]
              simp only [Bool.and_eq_true]
              exact ⟨compB pre w t (hw w (by simp)) hb hsg.1 hN
                  (by simpa [paramTy] using hIq (.Param x t) (by simp)) h.1,
                ih ws (.Binding x w :: pre) (fun p hp => hq p (by simp [hp]))
                  (fun w h => hw w (by simp [h])) hsg.2 hN' (fun p hp => hIq p (by simp [hp])) h.2⟩
        rw [hO.has_type _ _ _ _ (wfE vars' hT hC _)]
        exact sigB ps vs [] hps hsz hs (fun _ _ h => by cases h) hIps h
    all_goals (rw [hO.has_type _ _ _ _ (wfL vars hT hC _)] at h; simp at h)

/-- A value of a closed type of `PureTy` has the type without its refinements, where these are not in the
arguments of sorts with invariants (`InvOk`), in any environment. -/
theorem has_type_erase (hO : O.Sound) (hQ : SortsIn D I Q) (hW : SortsWF D ok R)
    (hRw : PredWF O D R Q) (hR : PredSame O D R Q Q) (hE : ∀ t, ok t → ok (erase t)) {T : Ty}
    (hT : PureTy D ok R [] T) (hI : InvOk I T) (tenv tenv' : List TypeBinding)
    (vars vars' : List Binding) (v : Value)
    (h : O.has_type Q (.Env tenv vars) v T = true) :
    O.has_type Q (.Env tenv' vars') v (erase T) = true :=
  (has_type_erase_k hO hQ hW hRw hR hE _ v (Nat.le_refl _) 0 vars vars' hT rfl h).2 hI

/-- Fields keep their types where the type parameters are bound as `ECond` says. -/
theorem params_have_types_econd (hO : O.Sound) (hQ : SortsIn D I Q) (hW : SortsWF D ok R)
    (hRw : PredWF O D R Q) (hR : PredSame O D R Q Q) (hE : ∀ t, ok t → ok (erase t)) {n : Nat}
    {tps : List Id} {tA tB : List TypeBinding} (hCb : ECond O Q D ok R I (n + 1) tps tA tB) :
    ∀ (ws : List Value) (gs : List Param) (V V' : List Binding),
      (∀ p ∈ gs, PureTy D ok R tps (paramTy p)) →
        O.params_have_types Q (.Env tA V) ws gs = true →
          O.params_have_types Q (.Env tB V') ws gs = true
  | [], gs, V, V', hgs, h => by
    rw [hO.params_have_types _ _ _ _ (params_pure_wf hO hQ hW hRw hCb.left _ _ _ hgs)] at h
    rw [hO.params_have_types _ _ _ _ (params_pure_wf hO hQ hW hRw (ECond.right hE hCb) _ _ _ hgs)]
    exact h
  | w :: rest, gs, V, V', hgs, h => by
    rw [hO.params_have_types _ _ _ _ (params_pure_wf hO hQ hW hRw hCb.left _ _ _ hgs)] at h
    rw [hO.params_have_types _ _ _ _ (params_pure_wf hO hQ hW hRw (ECond.right hE hCb) _ _ _ hgs)]
    cases gs with
    | nil => exact h
    | cons p gs =>
      cases p with
      | Param x t =>
      simp only [env_bind, Bool.and_eq_true] at h ⊢
      exact ⟨(has_type_erase_k hO hQ hW hRw hR hE (sizeOf w) w (Nat.le_refl _) (n + 1) _ _
          (by simpa [paramTy] using hgs (.Param x t) (by simp)) hCb h.1).1,
        params_have_types_econd hO hQ hW hRw hR hE hCb rest gs _ _ (fun p hp => hgs p (by simp [hp]))
          h.2⟩

/-- The arguments `args2` are of `PureTy`, and, in `Q`, the values of `args` are of them and they erase
alike. -/
inductive ArgsMono (O : Oracle) (Q : Program) (D : Sorts) (ok : Ty → Prop) (R : Id → Expr → Prop)
    (B : List Id) (tenv tenv' : List TypeBinding) : List Ty → List Ty → Prop where
  | nil : ArgsMono O Q D ok R B tenv tenv' [] []
  | cons {t t' : Ty} {ts ts' : List Ty} (hp : PureTy D ok R B t') (hok : ok t')
      (he : erase (O.resolve tenv t) = erase (O.resolve tenv' t'))
      (hv : ∀ w vars vars', O.has_type Q (.Env tenv vars) w t = true →
        O.has_type Q (.Env tenv' vars') w t' = true)
      (hs : ArgsMono O Q D ok R B tenv tenv' ts ts') : ArgsMono O Q D ok R B tenv tenv' (t :: ts) (t' :: ts')

/-- The relation of the arguments at the same position. -/
def ArgRel (O : Oracle) (Q : Program) (D : Sorts) (ok : Ty → Prop) (R : Id → Expr → Prop)
    (B : List Id) (tenv tenv' : List TypeBinding) (t t' : Ty) : Prop :=
  PureTy D ok R B t' ∧ ok t' ∧ erase (O.resolve tenv t) = erase (O.resolve tenv' t') ∧
    ∀ w vars vars', O.has_type Q (.Env tenv vars) w t = true →
      O.has_type Q (.Env tenv' vars') w t' = true

theorem ArgsMono.length {B : List Id} {tenv tenv' : List TypeBinding} :
    ∀ {args args2 : List Ty}, ArgsMono O Q D ok R B tenv tenv' args args2 → args2.length = args.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ _ hs => by simp [hs.length]

theorem ArgsMono.mem_right {B : List Id} {tenv tenv' : List TypeBinding} :
    ∀ {args args2 : List Ty}, ArgsMono O Q D ok R B tenv tenv' args args2 → ∀ t' ∈ args2,
      PureTy D ok R B t' ∧ ok t'
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hp hok _ _ hs, t', h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨hp, hok⟩
    · exact hs.mem_right t' h

theorem lookup_bind₂ {B : List Id} {tenv0 tenv0' : List TypeBinding} : ∀ (tps : List Id) (args args2 : List Ty) (a : Id),
    a ∈ tps → args.length = tps.length → ArgsMono O Q D ok R B tenv0 tenv0' args args2 →
      ∃ t t', t ∈ args ∧ ArgRel O Q D ok R B tenv0 tenv0' t t' ∧
        (∀ tenv, lookup_type (bind_types tps args tenv) a = some (.TypeBinding a t tenv)) ∧
        ∀ tenv, lookup_type (bind_types tps args2 tenv) a = some (.TypeBinding a t' tenv)
  | [], _, _, a, h, _, _ => by simp at h
  | b :: tps, [], _, a, _, hl, _ => by simp at hl
  | b :: tps, t :: args, _, a, h, hl, .cons (t' := t') (ts' := args2) hp hok he hv hrs => by
    by_cases hab : a = b
    · subst hab
      exact ⟨t, t', by simp, ⟨hp, hok, he, hv⟩, fun tenv => by simp [bind_types, lookup_type],
        fun tenv => by simp [bind_types, lookup_type]⟩
    · have h' : a ∈ tps := by simpa [hab] using h
      obtain ⟨u, u', hu, hr, e, e'⟩ := lookup_bind₂ tps args args2 a h' (by simpa using hl) hrs
      exact ⟨u, u', by simp [hu], hr, fun tenv => by simp [bind_types, lookup_type, hab, e tenv],
        fun tenv => by simp [bind_types, lookup_type, hab, e' tenv]⟩

theorem econd_bind₂ {n : Nat} {B tps : List Id} {args args2 : List Ty}
    {tenv tenv' : List TypeBinding} (ha : ∀ t ∈ args, PureTy D ok R B t) (hok : ∀ t ∈ args, ok t)
    (hl : args.length = tps.length) (h2 : ArgsMono O Q D ok R B tenv tenv' args args2)
    (hC : ECond O Q D ok R I n B tenv tenv') :
    ECond O Q D ok R I (n + 1) tps (bind_types tps args tenv) (bind_types tps args2 tenv') := by
  intro a hab
  obtain ⟨t, t', ht, hr, e, e'⟩ := lookup_bind₂ tps args args2 a hab hl h2
  exact ⟨a, t, t', tenv, tenv', B, e tenv, e' tenv', ha t ht, hok t ht, .inr (.inr hr), hC⟩

theorem erase_resolve_mono (hO : O.Sound) {B : List Id} {tenv tenv' : List TypeBinding} :
    ∀ {args args2 : List Ty}, ArgsMono O Q D ok R B tenv tenv' args args2 →
      erase_all (O.resolve_all tenv args) = erase_all (O.resolve_all tenv' args2)
  | _, _, .nil => by rw [hO.resolve_all, hO.resolve_all]
  | t :: _, t' :: ts', .cons _ _ he _ hs => by
    rw [hO.resolve_all, hO.resolve_all tenv' (t' :: ts')]
    simp only [erase_all, he, erase_resolve_mono hO hs]

/-- The values of a sort without invariant are of it at other arguments of `PureTy`, of which, in `Q`, the
values of its arguments are and that erase alike. -/
theorem has_type_adt_mono (hO : O.Sound) (hQ : SortsIn D I Q) (hW : SortsWF D ok R)
    (hRw : PredWF O D R Q) (hR : PredSame O D R Q Q) (hE : ∀ t, ok t → ok (erase t)) {s : Id}
    {tps : List Id} {ctors : List (Id × List Param)} (hs : D s = some (tps, ctors)) (hI : I s = none)
    {n : Nat} {B : List Id} {tenv tenv' : List TypeBinding} (hC : ECond O Q D ok R I n B tenv tenv')
    {args args2 : List Ty} (ha : ∀ t ∈ args, PureTy D ok R B t) (hok : ∀ t ∈ args, ok t)
    (hl : args.length = tps.length) (h2 : ArgsMono O Q D ok R B tenv tenv' args args2)
    (vars vars' : List Binding) (v : Value)
    (h : O.has_type Q (.Env tenv vars) v (.ADTType s args) = true) :
    O.has_type Q (.Env tenv' vars') v (.ADTType s args2) = true := by
  have hT : PureTy D ok R B (.ADTType s args) := .adt hs hl ha hok
  have hT2 : PureTy D ok R B (.ADTType s args2) :=
    .adt hs (h2.length.trans hl) (fun t ht => (h2.mem_right t ht).1) (fun t ht => (h2.mem_right t ht).2)
  cases v
  case ADTV c vtps vs =>
    rw [has_type_adt hO hQ hs _ _ _ _ _ _ (pure_wf hO hQ hW hRw vars hT hC.left _)] at h
    obtain ⟨fs, h1, h3, h4, _⟩ := h
    rw [has_type_adt hO hQ hs _ _ _ _ _ _ (pure_wf hO hQ hW hRw vars' hT2 (ECond.right hE hC) _)]
    exact ⟨fs, h1, h3.trans (erase_resolve_mono hO h2),
      params_have_types_econd hO hQ hW hRw hR hE (econd_bind₂ ha hok hl h2 hC) vs fs [] []
        (hW s tps ctors hs c fs (mem_of_lookup' h1)) h4,
      fun f hf => by rw [hI] at hf; cases hf⟩
  all_goals (rw [hO.has_type _ _ _ _ (pure_wf hO hQ hW hRw vars hT hC.left _)] at h; simp at h)

end

end Inox.Typing
