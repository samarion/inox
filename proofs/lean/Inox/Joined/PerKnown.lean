/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.PerType

/-!
# Datatypes that hold functions, as types that Inox gives by the values of their parts

Besides the types of `knTy`, Inox gives the datatypes of `knSorts` exactly to the values that `PerT`
relates to themselves, and two of their values are the same at every depth exactly where `PerT`
relates them (`has_type_iff_perR`, `same_iff_perR`). The sorts of `knSorts` have no invariant and no
equality of their own, and the fields of their constructors are type parameters, datatypes of
`knSorts` at such types, tuples of these, and types of `knTy` without type parameters: lists and
boxes of functions, but not a stream that comes back to itself through the result of a function,
whose typing needn't be determined.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

mutual
/-- Types of the fields of the sorts of `K` whose type parameters are `X`. -/
def knF (ss : List ADTSort) (S E K X : List Id) : Ty → Bool
  | .TypeParameter x => decide (x ∈ X)
  | .ADTType s tps => decide (s ∈ K) && sortAr ss s tps.length && knFs ss S E K X tps
  | .TupleType Ts => knFs ss S E K X Ts
  | T => Inox.Local.tpFree T && erasedB T && knTy ss S E T
/-- `knF` of each type. -/
def knFs (ss : List ADTSort) (S E K X : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => knF ss S E K X T && knFs ss S E K X Ts
end

theorem knFs_iff {ss : List ADTSort} {S E K X : List Id} : ∀ {Ts : List Ty},
    knFs ss S E K X Ts = true ↔ ∀ T ∈ Ts, knF ss S E K X T = true
  | [] => by simp [knFs]
  | T :: Ts => by simp [knFs, knFs_iff (Ts := Ts)]

/-- The sort `s` is one of `perSorts` without an invariant, and the fields of its constructors are of
`knF` given the sorts `K`. -/
def knSortOk (cs : List Constructor) (ss : List ADTSort) (K : List Id) (s : Id) : Bool :=
  decide (s ∈ perSorts cs ss) && match lookup_sort ss s with
  | .Ok (.Sort _ tparams inv _) => inv.isNone && cs.all fun
    | .Constructor _ s' fs => s' != s ||
        (param_types fs).all (knF ss (shSorts cs ss) (tcvSorts cs ss) K tparams)
  | _ => false

/-- Removes, `k` times, the sorts of `K` that aren't `knSortOk` given `K`. -/
def knSortsIter (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, K => K
  | k + 1, K => knSortsIter cs ss k (K.filter (knSortOk cs ss K))

/-- The sorts that are `knSortOk` given these sorts: the greatest such set, computed from
`perSorts`, and checked. -/
def knSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let K := knSortsIter cs ss (ss.length + 1) (perSorts cs ss)
  if K.all (knSortOk cs ss K) then K else []

theorem knSorts_ok {cs : List Constructor} {ss : List ADTSort} {s : Id} (h : s ∈ knSorts cs ss) :
    knSortOk cs ss (knSorts cs ss) s = true := by
  unfold knSorts at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hall
    rw [ite_eq_left hall]
    exact List.all_eq_true.mp hall s h
  · simp at h

theorem knSorts_per {cs : List Constructor} {ss : List ADTSort} {s : Id} (h : s ∈ knSorts cs ss) :
    s ∈ perSorts cs ss := by
  have h := knSorts_ok h
  simp only [knSortOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

mutual
/-- Types of `knTy`, datatypes of `knSorts` at such types, and tuples and functions of these. -/
def knR (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => knRs cs ss Ts && knR cs ss U
  | .TupleType Ts => knRs cs ss Ts
  | .ADTType s tps => knTy ss (shSorts cs ss) (tcvSorts cs ss) (.ADTType s tps) ||
      (decide (s ∈ knSorts cs ss) && sortAr ss s tps.length && erasedBs tps && knRs cs ss tps)
  | T => knTy ss (shSorts cs ss) (tcvSorts cs ss) T
/-- `knR` of each type. -/
def knRs (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => knR cs ss T && knRs cs ss Ts
end

theorem knRs_iff {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    knRs cs ss Ts = true ↔ ∀ T ∈ Ts, knR cs ss T = true
  | [] => by simp [knRs]
  | T :: Ts => by simp [knRs, knRs_iff (Ts := Ts)]

/-- The types of `knR` in the program. -/
abbrev KnR (P : Program) (T : Ty) : Prop := knR (pCs P) (pSs P) T = true

variable {O : Oracle} {P : Program}

/-- The types of `knTy` are of `knR`. -/
theorem knR_of_kn : ∀ (T : Ty), Kn P T → KnR P T
  | .FunctionType Ts U, h => by
    simp only [Kn, knTy, Bool.and_eq_true, knTys_iff] at h
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff]
    exact ⟨fun T hT => have := List.sizeOf_lt_of_mem hT; knR_of_kn T (h.1 T hT), knR_of_kn U h.2⟩
  | .TupleType Ts, h => by
    simp only [Kn, knTy, knTys_iff] at h
    simp only [KnR, knR, knRs_iff]
    exact fun T hT => have := List.sizeOf_lt_of_mem hT; knR_of_kn T (h T hT)
  | .ADTType _ _, h => by simp only [KnR, knR, h, Bool.true_or]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => h
termination_by T => sizeOf T

/-- The types of `knR` have no refinements. -/
theorem knR_erase : ∀ (T : Ty), KnR P T → erase T = T
  | .FunctionType Ts U, h => by
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at h
    simp only [erase, Ty.FunctionType.injEq]
    exact ⟨erase_all_id fun T hT => have := List.sizeOf_lt_of_mem hT; knR_erase T (h.1 T hT),
      knR_erase U h.2⟩
  | .TupleType Ts, h => by
    simp only [KnR, knR, knRs_iff] at h
    simp only [erase, Ty.TupleType.injEq]
    exact erase_all_id fun T hT => have := List.sizeOf_lt_of_mem hT; knR_erase T (h T hT)
  | .ADTType s tps, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨-, h⟩, -⟩
    · exact knTy_erase _ h
    · simp only [erase, erase_all_of_erasedBs h]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => knTy_erase _ h
termination_by T => sizeOf T

mutual
/-- The types of `knR` are types that `PerT` tells the values of. -/
theorem perTy_of_knR : ∀ (T : Ty), KnR P T → perTy P T = true
  | .FunctionType Ts U, h => by
    simp only [KnR, knR, Bool.and_eq_true] at h
    simp only [perTy, Bool.and_eq_true]
    exact ⟨perTys_of_knR Ts h.1, perTy_of_knR U h.2⟩
  | .TupleType Ts, h => by
    simp only [KnR, knR] at h
    simp only [perTy]
    exact perTys_of_knR Ts h
  | .ADTType s tps, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨⟨hs, -⟩, he⟩, h⟩
    · exact perTy_of_kn _ h
    · simp only [perTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact .inr ⟨⟨knSorts_per hs, he⟩, perTys_of_knR tps h⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => perTy_of_kn _ h
theorem perTys_of_knR : ∀ (Ts : List Ty), knRs (pCs P) (pSs P) Ts = true → perTys P Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [knRs, Bool.and_eq_true] at h
    simp only [perTys, Bool.and_eq_true]
    exact ⟨perTy_of_knR T h.1, perTys_of_knR Ts h.2⟩
end

/-! ## The typing of the fields -/

mutual
theorem erasedB_closed (z : Id) : ∀ (T : Ty), erasedB T = true → occurs_free_type z T = false
  | .TupleType Ts, h => by
    simp only [erasedB] at h; simp only [occurs_free_type, erasedBs_closed z Ts h]
  | .SetType T, h | .BagType T, h => by
    simp only [erasedB] at h; simp only [occurs_free_type, erasedB_closed z T h]
  | .MapType K V, h => by
    simp only [erasedB, Bool.and_eq_true] at h
    simp only [occurs_free_type, erasedB_closed z K h.1, erasedB_closed z V h.2, Bool.or_false]
  | .FunctionType Ts U, h => by
    simp only [erasedB, Bool.and_eq_true] at h
    simp only [occurs_free_type, erasedBs_closed z Ts h.1, erasedB_closed z U h.2, Bool.or_false]
  | .ADTType _ Ts, h => by
    simp only [erasedB] at h; simp only [occurs_free_type, erasedBs_closed z Ts h]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [erasedB] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [occurs_free_type]
theorem erasedBs_closed (z : Id) : ∀ (Ts : List Ty), erasedBs Ts = true → occurs_free_types z Ts = false
  | [], _ => by simp [occurs_free_types]
  | T :: Ts, h => by
    simp only [erasedBs, Bool.and_eq_true] at h
    simp only [occurs_free_types, erasedB_closed z T h.1, erasedBs_closed z Ts h.2, Bool.or_false]
end

mutual
theorem erasedB_dsubst {σ : Id → Option Ty} (hσ : ∀ x U, σ x = some U → erasedB U = true) :
    ∀ (T : Ty), erasedB T = true → erasedB (Inox.TypeSubst.dsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.TypeSubst.dsubst]
    cases h : σ x with
    | none => rfl
    | some U => exact hσ x U h
  | .TupleType Ts, h => by
    simp only [erasedB] at h; simp only [Inox.TypeSubst.dsubst, erasedB, erasedBs_dsubst hσ Ts h]
  | .SetType T, h => by
    simp only [erasedB] at h; simp only [Inox.TypeSubst.dsubst, erasedB, erasedB_dsubst hσ T h]
  | .BagType T, h => by
    simp only [erasedB] at h; simp only [Inox.TypeSubst.dsubst, erasedB, erasedB_dsubst hσ T h]
  | .MapType K V, h => by
    simp only [erasedB, Bool.and_eq_true] at h
    simp only [Inox.TypeSubst.dsubst, erasedB, erasedB_dsubst hσ K h.1, erasedB_dsubst hσ V h.2,
      Bool.and_self]
  | .FunctionType Ts U, h => by
    simp only [erasedB, Bool.and_eq_true] at h
    simp only [Inox.TypeSubst.dsubst, erasedB, erasedBs_dsubst hσ Ts h.1, erasedB_dsubst hσ U h.2,
      Bool.and_self]
  | .ADTType _ Ts, h => by
    simp only [erasedB] at h; simp only [Inox.TypeSubst.dsubst, erasedB, erasedBs_dsubst hσ Ts h]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [erasedB] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .PropType, _ => by simp [Inox.TypeSubst.dsubst, erasedB]
theorem erasedBs_dsubst {σ : Id → Option Ty} (hσ : ∀ x U, σ x = some U → erasedB U = true) :
    ∀ (Ts : List Ty), erasedBs Ts = true → erasedBs (Inox.TypeSubst.dsubsts σ Ts) = true
  | [], _ => by simp [Inox.TypeSubst.dsubsts, erasedBs]
  | T :: Ts, h => by
    simp only [erasedBs, Bool.and_eq_true] at h
    simp only [Inox.TypeSubst.dsubsts, erasedBs, erasedB_dsubst hσ T h.1, erasedBs_dsubst hσ Ts h.2,
      Bool.and_self]
end

mutual
theorem knF_erasedB {ss : List ADTSort} {S E K X : List Id} :
    ∀ (T : Ty), knF ss S E K X T = true → erasedB T = true
  | .TypeParameter _, _ => rfl
  | .ADTType _ tps, h => by
    simp only [knF, Bool.and_eq_true] at h; simp only [erasedB, knFs_erasedBs tps h.2]
  | .TupleType Ts, h => by
    simp only [knF] at h; simp only [erasedB, knFs_erasedBs Ts h]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [knF, Bool.and_eq_true] at h; exact h.1.2
theorem knFs_erasedBs {ss : List ADTSort} {S E K X : List Id} :
    ∀ (Ts : List Ty), knFs ss S E K X Ts = true → erasedBs Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [knFs, Bool.and_eq_true] at h
    simp only [erasedBs, knF_erasedB T h.1, knFs_erasedBs Ts h.2, Bool.and_self]
end

theorem closed_pair (tenv : List TypeBinding) {T : Ty} (h : ∀ z, occurs_free_type z T = false) :
    pair_type tenv tenv [] T T = some [] := by
  obtain ⟨ps, hps, -⟩ :=
    Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tenv) Inox.Equivalent.Diag.nil T
  rw [hps]
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨x, y⟩ := p
    have hf := ((Inox.Equivalent.fr_all (tys1 := tenv) (tys2 := tenv) (sizeOf T + 1)).2 T
      (Nat.lt_succ_self _) [] T) _ hps x y List.mem_cons_self
    exact absurd hf.2.2.1 (by simp [h x])

theorem params_closed {PW : Program} (hTW : O.TypingWF PW) {σ : Id → Option Ty}
    {tenv : List TypeBinding} (hE : Inox.TypeSubst.ERc σ tenv) :
    ∀ {fs : List Param} {vs : List Value} {w : List Binding},
    (∀ F ∈ param_types fs, pair_type tenv tenv [] F F = some []) →
    (Inox.Lowered.ParamsTyped O PW (.Env tenv w) vs fs ↔
      List.Forall₂ (fun v T => O.has_type PW (.Env [] []) v T = true) vs
        ((param_types fs).map (Inox.TypeSubst.dsubst σ)))
  | [], [], _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | [], _ :: _, _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | .Param _ _ :: _, [], _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | .Param x F :: fs, v :: vs, w, h => by
    simp only [param_types, List.mem_cons, forall_eq_or_imp] at h
    simp only [Inox.Lowered.ParamsTyped, param_types, List.map_cons, List.forall₂_cons, env_bind]
    rw [params_closed hTW hE h.2]
    have := Inox.TypeSubst.has_type_dsubst_closed hTW hE w [] v F h.1
    exact and_congr_left fun _ => by rw [show O.has_type PW (.Env tenv w) v F = _ from this]; rfl

/-- The constructors of a sort of `knSorts`. -/
theorem knS_ctor {cs : List Constructor} {ss : List ADTSort} {s : Id} (hs : s ∈ knSorts cs ss)
    {c c0 : Id} {fs : List Param} (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs)) :
    ∃ s0 tparams eq, lookup_sort ss s = .Ok (.Sort s0 tparams none eq) ∧
      ∀ F ∈ param_types fs, knF ss (shSorts cs ss) (tcvSorts cs ss) (knSorts cs ss) tparams F = true := by
  have h := knSorts_ok hs
  simp only [knSortOk, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · next s0 tparams inv eq hl =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, h⟩ := h
    have hF := List.all_eq_true.mp h _ (lookup_ctor_mem' hc)
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at hF
    exact ⟨s0, tparams, eq, hl, hF⟩
  · cases h

theorem lookup_zip_mem : ∀ {ids : List Id} {Us : List Ty} {x : Id} {U : Ty},
    (ids.zip Us).lookup x = some U → U ∈ Us
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: ids, V :: Us, x, U, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (lookup_zip_mem h)

/-- The fields of a constructor of a sort of `knSorts`, at erased type arguments: Inox types them
at the types that `ctorTys` gives. -/
theorem knS_fields {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty}
    (hs : s ∈ knSorts cs ss) (he : erasedBs tps = true) {c c0 s0 : Id} {fs : List Param}
    {tparams : List Id} {eq : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs))
    (hl : lookup_sort ss s = .Ok (.Sort s0 tparams none eq)) (har : tparams.length = tps.length) :
    ∃ Fs, ctorTys cs ss s tps c = some Fs ∧
      (∀ F ∈ param_types fs, pair_type (bind_types tparams tps []) (bind_types tparams tps []) [] F F =
        some []) ∧
      erase_all Fs = (param_types fs).map
        (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))) := by
  obtain ⟨s1, tparams1, eq1, hl1, hF⟩ := knS_ctor hs hc
  rw [hl] at hl1
  cases hl1
  have hσ : ∀ x U, Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []) x = some U →
      erasedB U = true := by
    intro x U h
    rw [Inox.TypeSubst.bindS_bind_types_lookup] at h
    exact erasedBs_iff.1 he U (lookup_zip_mem h)
  refine ⟨(param_types fs).map (esubst fun x => (tparams.zip tps).lookup x),
    by simp [ctorTys, hc, hl, har], fun F hm => closed_pair _ fun z =>
    erasedB_closed z F (knF_erasedB F (hF F hm)), ?_⟩
  rw [show (fun x => (tparams.zip tps).lookup x) = Inox.TypeSubst.bindS Inox.TypeSubst.noS
    (bind_types tparams tps []) from
      funext fun x => (Inox.TypeSubst.bindS_bind_types_lookup tparams tps x).symm]
  generalize param_types fs = l at hF
  induction l with
  | nil => rfl
  | cons F l ih =>
    rw [List.map_cons, List.map_cons, erase_all_cons, ih fun F h => hF F (.tail _ h), esubst,
      erase_tsubst_dsubst (fun _ => rfl) F,
      erase_of_erasedB (erasedB_dsubst hσ F (knF_erasedB F (hF F (.head _))))]

/-- Inox gives a datatype of `knSorts` at erased type arguments to the values of its constructors
whose fields it gives the types that `ctorTys` gives. -/
theorem has_type_knS (hO : O.Sound) (hTW : O.TypingWF P) {s : Id} {tps : List Ty}
    (hs : s ∈ knSorts (pCs P) (pSs P)) (har : sortAr (pSs P) s tps.length = true)
    (he : erasedBs tps = true) (E : List Binding) (v : Value) :
    O.has_type P (.Env [] E) v (.ADTType s tps) = true ↔ ∃ c xs Fs, v = .ADTV c tps xs ∧
      ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
      List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) xs (erase_all Fs) := by
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  rw [Inox.Lowered.has_type_adt hO hTW]
  have hes : erase_all tps = tps := erase_all_of_erasedBs he
  have hcl : ∀ U ∈ tps, pair_type [] [] [] U U = some [] := fun U hU =>
    closed_pair [] fun z => erasedB_closed z U (erasedBs_iff.1 he U hU)
  have key : ∀ {c c0 s0 : Id} {fs : List Param} {tparams : List Id} {eq : Option Id} {vs : List Value},
      lookup_ctor cs c = .Ok (.Constructor c0 s fs) → lookup_sort ss s = .Ok (.Sort s0 tparams none eq) →
      ∃ Fs, ctorTys cs ss s tps c = some Fs ∧
        (Inox.Lowered.ParamsTyped O (.Program fns cs ss is eqs ft) (.Env (bind_types tparams tps []) []) vs fs ↔
          List.Forall₂ (fun v T => O.has_type (.Program fns cs ss is eqs ft) (.Env [] []) v T = true) vs
            (erase_all Fs)) := by
    intro c c0 s0 fs tparams eq vs hc hl
    simp only [sortAr, pSs, hl, beq_iff_eq] at har
    obtain ⟨Fs, hFs, hp, heq⟩ := knS_fields hs he hc hl har
    refine ⟨Fs, hFs, ?_⟩
    rw [params_closed hTW (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tparams tps hcl) hp, ← heq]
  constructor
  · rintro ⟨c, tps', vs, c0, fs, s0, tparams, inv, eq, rfl, hc, hl, rfl, hp, -⟩
    obtain ⟨s1, tparams1, eq1, hl1, -⟩ := knS_ctor hs hc
    rw [show pSs (.Program fns cs ss is eqs ft) = ss from rfl, hl] at hl1
    cases hl1
    obtain ⟨Fs, hFs, h⟩ := key (vs := vs) hc hl
    simp only [env_types, Inox.Bridge.resolve_all_empty hO, hes] at hp ⊢
    exact ⟨c, vs, Fs, rfl, hFs, h.1 hp⟩
  · rintro ⟨c, xs, Fs, rfl, hF, h⟩
    simp only [pCs, pSs] at hF
    match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
    | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
      have hF' := hF
      simp only [ctorTys, hk, hsr] at hF'
      split at hF'
      · rename_i hss
        simp only [Bool.and_eq_true, beq_iff_eq] at hss
        obtain ⟨rfl, -⟩ := hss
        obtain ⟨s1, tparams1, eq1, hl1, -⟩ := knS_ctor hs hk
        simp only [pSs] at hl1
        rw [hsr] at hl1
        cases hl1
        obtain ⟨Fs', hFs', h'⟩ := key (vs := xs) hk hsr
        rw [hF] at hFs'
        cases hFs'
        refine ⟨c, _, xs, c', fl, _, _, _, _, rfl, hk, rfl, ?_, ?_, fun f hf => by cases hf⟩
        · simp only [env_types, Inox.Bridge.resolve_all_empty hO, hes]
        · simp only [env_types]
          exact h'.2 h
      · cases hF'
    | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
    | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

/-! ## Data values related at their datatypes -/

theorem perL_of_fo {S : FnSpec O P} : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, FoTy P T) →
    valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
    canonDs xs = canonDs ys → PerL S Ts xs ys
  | [], [], [], _, _, _, _ => by simp only [PerL]
  | T :: Ts, x :: xs, y :: ys, hT, hx, hy, hc => by
    simp only [valTys, Bool.and_eq_true] at hx hy
    simp only [canonDs, List.cons.injEq] at hc
    exact ⟨perT_of_fo T x y (hT T (.head _)) hx.1 hy.1 hc.1,
      perL_of_fo (fun T h => hT T (.tail _ h)) hx.2 hy.2 hc.2⟩
  | [], _ :: _, _, _, hx, _, _ | _ :: _, [], _, _, hx, _, _ => by simp [valTys] at hx
  | [], [], _ :: _, _, _, hy, _ | _ :: _, _ :: _, [], _, _, hy, _ => by simp [valTys] at hy

/-- Data values related at their datatype, first-order or not. -/
theorem perT_adtV {s c d : Id} {tps t t' : List Ty} {xs ys : List Value} :
    PerT (fnSpec O P) (.ADTType s tps) (.ADTV c t xs) (.ADTV d t' ys) ↔ perTy P (.ADTType s tps) = true ∧
      t = tps ∧ t' = tps ∧ d = c ∧ ∃ Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
        PerL (fnSpec O P) (erase_all Fs) xs ys := by
  cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps)
  · rw [perT_adt hf]
    constructor
    · rintro ⟨hp, c', xs', ys', Fs, e1, e2, hF, h⟩
      simp only [Value.ADTV.injEq] at e1 e2
      obtain ⟨rfl, rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl, rfl⟩ := e2
      exact ⟨hp, rfl, rfl, rfl, Fs, hF, h⟩
    · rintro ⟨hp, rfl, rfl, rfl, Fs, hF, h⟩
      exact ⟨hp, _, _, _, Fs, rfl, rfl, hF, h⟩
  · rw [perT_fo_iff hf (fun _ h => by cases h)]
    have hp : perTy P (.ADTType s tps) = true := by simp [perTy, hf]
    constructor
    · rintro ⟨ha, hb, hc⟩
      simp only [canonD, Value.ADTV.injEq] at hc
      obtain ⟨rfl, -, hc⟩ := hc
      simp only [valTy, Bool.and_eq_true, decide_eq_true_eq] at ha hb
      obtain ⟨rfl, ha⟩ := ha
      obtain ⟨rfl, hb⟩ := hb
      split at ha
      · rename_i Fs hF
        rw [hF] at hb
        exact ⟨hp, rfl, rfl, rfl, Fs, hF, perL_of_fo (foTys_all.1 (ctorTys_foTys hF hf)) ha hb hc⟩
      · cases ha
    · rintro ⟨-, rfl, rfl, rfl, Fs, hF, h⟩
      have tx := perL_tcvl h
      have ty := perL_tcvl (perL_symm h)
      refine ⟨tcv_valTy (.adt hF tx rfl), tcv_valTy (.adt hF ty rfl), ?_⟩
      simp only [canonD, perL_fo (foTys_all.1 (ctorTys_foTys hF hf)) h]

theorem perT_adt_cases {s : Id} {tps : List Ty} {a b : Value} (h : PerS O P (.ADTType s tps) a b) :
    ∃ c xs d ys, a = .ADTV c tps xs ∧ b = .ADTV d tps ys := by
  obtain ⟨c, xs, -, rfl, -⟩ := tcv_adt (perT_tcv _ _ _ h)
  obtain ⟨d, ys, -, rfl, -⟩ := tcv_adt (perT_tcv _ _ _ (perT_symm _ _ _ h))
  exact ⟨c, xs, d, ys, rfl, rfl⟩

/-! ## Types built of datatypes of `knSorts` -/

/-- Types built of datatypes of `knSorts` and tuples from types of `PerOk` without refinements. -/
inductive Built (O : Oracle) (P : Program) : Ty → Prop where
  | ok {T : Ty} (h : PerOk O P T) (he : erasedB T = true) (hp : perTy P T = true) : Built O P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, Built O P T) : Built O P (.TupleType Ts)
  | adt {s : Id} {tps : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P))
      (har : sortAr (pSs P) s tps.length = true) (h : ∀ T ∈ tps, Built O P T) :
      Built O P (.ADTType s tps)

theorem builts_facts {Us : List Ty} (h : ∀ T ∈ Us, erasedB T = true ∧ perTy P T = true) :
    erasedBs Us = true ∧ perTys P Us = true := by
  induction Us with
  | nil => exact ⟨rfl, rfl⟩
  | cons U Us ih =>
    have h1 := h U (.head _)
    have h2 := ih fun T hT => h T (.tail _ hT)
    simp only [erasedBs, perTys, h1.1, h1.2, h2.1, h2.2, Bool.and_self, and_self]

theorem built_facts {T : Ty} (hB : Built O P T) : erasedB T = true ∧ perTy P T = true := by
  induction hB with
  | ok _ he hp => exact ⟨he, hp⟩
  | tuple _ ih =>
    have := builts_facts ih
    simp only [erasedB, perTy, this, and_self]
  | adt hs _ _ ih =>
    have := builts_facts ih
    simp only [erasedB, perTy, this, knSorts_per hs, decide_true, Bool.and_self, Bool.or_true,
      and_self]

mutual
theorem dsubst_tpFree {σ : Id → Option Ty} : ∀ (T : Ty), Inox.Local.tpFree T = true →
    erasedB T = true → Inox.TypeSubst.dsubst σ T = T
  | .TypeParameter _, h, _ => by simp [Inox.Local.tpFree] at h
  | .TupleType Ts, h, he => by
    simp only [Inox.Local.tpFree] at h; simp only [erasedB] at he
    simp only [Inox.TypeSubst.dsubst, dsubsts_tpFree Ts h he]
  | .SetType T, h, he => by
    simp only [Inox.Local.tpFree] at h; simp only [erasedB] at he
    simp only [Inox.TypeSubst.dsubst, dsubst_tpFree T h he]
  | .BagType T, h, he => by
    simp only [Inox.Local.tpFree] at h; simp only [erasedB] at he
    simp only [Inox.TypeSubst.dsubst, dsubst_tpFree T h he]
  | .MapType K V, h, he => by
    simp only [Inox.Local.tpFree, Bool.and_eq_true] at h; simp only [erasedB, Bool.and_eq_true] at he
    simp only [Inox.TypeSubst.dsubst, dsubst_tpFree K h.1 he.1, dsubst_tpFree V h.2 he.2]
  | .FunctionType Ts U, h, he => by
    simp only [Inox.Local.tpFree, Bool.and_eq_true] at h; simp only [erasedB, Bool.and_eq_true] at he
    simp only [Inox.TypeSubst.dsubst, dsubsts_tpFree Ts h.1 he.1, dsubst_tpFree U h.2 he.2]
  | .ADTType _ Ts, h, he => by
    simp only [Inox.Local.tpFree] at h; simp only [erasedB] at he
    simp only [Inox.TypeSubst.dsubst, dsubsts_tpFree Ts h he]
  | .RefinementType _ _ _, _, he | .PiType _ _, _, he | .SigmaType _ _, _, he => by simp [erasedB] at he
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .PropType, _, _ => by simp [Inox.TypeSubst.dsubst]
theorem dsubsts_tpFree {σ : Id → Option Ty} : ∀ (Ts : List Ty), Inox.Local.tpFrees Ts = true →
    erasedBs Ts = true → Inox.TypeSubst.dsubsts σ Ts = Ts
  | [], _, _ => by simp [Inox.TypeSubst.dsubsts]
  | T :: Ts, h, he => by
    simp only [Inox.Local.tpFrees, Bool.and_eq_true] at h
    simp only [erasedBs, Bool.and_eq_true] at he
    simp only [Inox.TypeSubst.dsubsts, dsubst_tpFree T h.1 he.1, dsubsts_tpFree Ts h.2 he.2]
end

theorem lookup_zip_some : ∀ {ids : List Id} {Us : List Ty} {x : Id}, ids.length = Us.length → x ∈ ids →
    ∃ U ∈ Us, (ids.zip Us).lookup x = some U
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | y :: ids, U :: Us, x, hl, hm => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; exact ⟨U, by simp, by simp⟩
    · have hb : (x == y) = false := by simp [hxy]
      obtain ⟨U', hU, he⟩ := lookup_zip_some (by simpa using hl) ((List.mem_cons.mp hm).resolve_left hxy)
      exact ⟨U', by simp [hU], by rw [hb]; exact he⟩

mutual
theorem built_dsubst (hK : ∀ T, Kn P T → PerOk O P T) {σ : Id → Option Ty} {X : List Id}
    (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ Built O P U) : ∀ (F : Ty),
    knF (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X F = true →
      Built O P (Inox.TypeSubst.dsubst σ F)
  | .TypeParameter x, h => by
    simp only [knF, decide_eq_true_eq] at h
    obtain ⟨U, h1, h2⟩ := hσ x h
    simpa only [Inox.TypeSubst.dsubst, h1] using h2
  | .ADTType s tps, h => by
    simp only [knF, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Inox.TypeSubst.dsubst]
    refine .adt h.1.1 (by rw [dsubsts_length]; exact h.1.2) (builts_dsubst hK hσ tps h.2)
  | .TupleType Ts, h => by
    simp only [knF] at h
    simp only [Inox.TypeSubst.dsubst]
    exact .tuple (builts_dsubst hK hσ Ts h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [knF, Bool.and_eq_true] at h
    rw [dsubst_tpFree _ h.1.1 h.1.2]
    exact .ok (hK _ h.2) h.1.2 (perTy_of_kn _ h.2)
theorem builts_dsubst (hK : ∀ T, Kn P T → PerOk O P T) {σ : Id → Option Ty} {X : List Id}
    (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ Built O P U) : ∀ (Ts : List Ty),
    knFs (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X Ts = true →
      ∀ T ∈ Inox.TypeSubst.dsubsts σ Ts, Built O P T
  | [], _ => by simp [Inox.TypeSubst.dsubsts]
  | T :: Ts, h => by
    simp only [knFs, Bool.and_eq_true] at h
    intro U hU
    simp only [Inox.TypeSubst.dsubsts, List.mem_cons] at hU
    rcases hU with rfl | hU
    · exact built_dsubst hK hσ T h.1
    · exact builts_dsubst hK hσ Ts h.2 U hU
end

/-- The fields of the datatypes built of datatypes of `knSorts` are built of them too. -/
theorem built_fields (hK : ∀ T, Kn P T → PerOk O P T) {s c : Id} {tps Fs : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P))
    (h : ∀ T ∈ tps, Built O P T) (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∀ F ∈ erase_all Fs, Built O P F := by
  have he : erasedBs tps = true := erasedBs_iff.2 fun T hT => (built_facts (h T hT)).1
  have hF' := hF
  unfold ctorTys at hF'
  split at hF'
  · rename_i c0 s' fs s0 tparams inv eq hc hl
    split at hF'
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, har⟩ := hcond
      obtain ⟨s1, tparams1, eq1, hl1, hkf⟩ := knS_ctor hs hc
      rw [hl] at hl1
      cases hl1
      obtain ⟨Fs', hFs', -, heq⟩ := knS_fields hs he hc hl har
      rw [hF] at hFs'
      cases hFs'
      rw [heq]
      intro F hm
      obtain ⟨F0, hm0, rfl⟩ := List.mem_map.mp hm
      refine built_dsubst hK (X := tparams) (fun x hx => ?_) F0 (hkf F0 hm0)
      rw [Inox.TypeSubst.bindS_bind_types_lookup]
      obtain ⟨U, hU, e⟩ := lookup_zip_some har hx
      exact ⟨U, e, h U hU⟩
    · cases hF'
  · cases hF'

/-! ## Typing and sameness, value by value -/

/-- What `PerOk` says of the values smaller than `n`. -/
def PerOkN (O : Oracle) (P : Program) (n : Nat) (T : Ty) : Prop :=
  (∀ E v, sizeOf v < n → (O.has_type P (.Env [] E) v T = true ↔ PerT (fnSpec O P) T v v)) ∧
  ∀ a b, sizeOf a < n → O.has_type P (.Env [] []) a T = true → O.has_type P (.Env [] []) b T = true →
    ((∀ k, sameR O P k a b) ↔ PerT (fnSpec O P) T a b)

theorem perOkN_self {n : Nat} (E : List Binding) : ∀ {Ts : List Ty} {xs : List Value},
    (∀ T ∈ Ts, PerOkN O P n T) → (∀ x ∈ xs, sizeOf x < n) →
    (List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) xs Ts ↔ PerL (fnSpec O P) Ts xs xs)
  | [], [], _, _ => by simp [PerL]
  | [], _ :: _, _, _ | _ :: _, [], _, _ => by simp [PerL]
  | T :: Ts, x :: xs, h, hs => by
    simp only [List.forall₂_cons, PerL, (h T (.head _)).1 E x (hs x (.head _)),
      perOkN_self E (fun U hU => h U (.tail _ hU)) (fun y hy => hs y (.tail _ hy))]

theorem perOkN_same {n : Nat} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, PerOkN O P n T) → (∀ x ∈ xs, sizeOf x < n) →
    List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) xs Ts →
    List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) ys Ts →
    ((∀ k, 0 < k → List.Forall₂ (sameR O P k) xs ys) ↔ PerL (fnSpec O P) Ts xs ys)
  | [], [], [], _, _, _, _ => by simp [PerL]
  | T :: Ts, x :: xs, y :: ys, h, hs, hx, hy => by
    simp only [List.forall₂_cons] at hx hy
    simp only [List.forall₂_cons, PerL]
    rw [← perOkN_same (fun U hU => h U (.tail _ hU)) (fun z hz => hs z (.tail _ hz)) hx.2 hy.2,
      ← (h T (.head _)).2 x y (hs x (.head _)) hx.1 hy.1]
    refine ⟨fun hs => ⟨fun k => ?_, fun k hk => (hs k hk).2⟩, fun hs k hk => ⟨hs.1 k, hs.2 k hk⟩⟩
    by_cases hk : 0 < k
    · exact (hs k hk).1
    · exact same_zero (by omega) _ _
  | [], _ :: _, _, _, _, hx, _ | _ :: _, [], _, _, _, hx, _ => by cases hx
  | [], [], _ :: _, _, _, _, hy | _ :: _, _ :: _, [], _, _, _, hy => by cases hy

section
variable (hO : O.Sound) (hTW : O.TypingWF P) (hK : ∀ T, Kn P T → PerOk O P T)
include hO hTW hK

/-- What `PerOk` says of the types built of datatypes of `knSorts`, by the size of the values. -/
theorem built_ok : ∀ (n : Nat) {T : Ty}, Built O P T → PerOkN O P n T := by
  intro n
  induction n with
  | zero => intro T _; exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
  intro T hB
  cases hB with
  | ok h => exact ⟨fun E v _ => h.1 E v, fun a b _ ha hb => h.2 a b ha hb⟩
  | @tuple Ts h =>
    have hc : ∀ T ∈ Ts, PerOkN O P n T := fun T hT => ih (h T hT)
    have self : ∀ E v, sizeOf v < n + 1 → (O.has_type P (.Env [] E) v (.TupleType Ts) = true ↔
        PerT (fnSpec O P) (.TupleType Ts) v v) := by
      intro E v hs
      rw [Inox.Lowered.has_type_tuple hO hTW, perT_tuple]
      constructor
      · rintro ⟨vs, rfl, hv⟩
        simp only [Value.TupleV.sizeOf_spec] at hs
        exact ⟨vs, vs, rfl, rfl, (perOkN_self E hc
          (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)).1 hv⟩
      · rintro ⟨vs, ws, rfl, e, hv⟩
        cases e
        simp only [Value.TupleV.sizeOf_spec] at hs
        exact ⟨vs, rfl, (perOkN_self E hc
          (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)).2 hv⟩
    refine ⟨self, fun a b hs ha hb => ?_⟩
    obtain ⟨xs, rfl, hx⟩ := (Inox.Lowered.has_type_tuple hO hTW).1 ha
    obtain ⟨ys, rfl, hy⟩ := (Inox.Lowered.has_type_tuple hO hTW).1 hb
    simp only [Value.TupleV.sizeOf_spec] at hs
    rw [perT_tuple]
    simp only [Value.TupleV.injEq, exists_and_left, exists_eq_left',
      ← perOkN_same hc (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hx hy]
    refine ⟨fun hs k hk => (same_tuple hk).1 (hs k), fun hs k => ?_⟩
    by_cases hk : 0 < k
    · exact (same_tuple hk).2 (hs k hk)
    · exact same_zero (by omega) _ _
  | @adt s tps hs har h =>
    have he : erasedBs tps = true := erasedBs_iff.2 fun T hT => (built_facts (h T hT)).1
    have hp : perTy P (.ADTType s tps) = true := (built_facts (.adt hs har h)).2
    have hc : ∀ {c Fs}, ctorTys (pCs P) (pSs P) s tps c = some Fs →
        ∀ F ∈ erase_all Fs, PerOkN O P n F := fun hF F hm => ih (built_fields hK hs h hF F hm)
    have self : ∀ E v, sizeOf v < n + 1 → (O.has_type P (.Env [] E) v (.ADTType s tps) = true ↔
        PerT (fnSpec O P) (.ADTType s tps) v v) := by
      intro E v hsz
      rw [has_type_knS hO hTW hs har he]
      constructor
      · rintro ⟨c, xs, Fs, rfl, hF, hx⟩
        simp only [Value.ADTV.sizeOf_spec] at hsz
        exact perT_adtV.2 ⟨hp, rfl, rfl, rfl, Fs, hF, (perOkN_self [] (hc hF)
          (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)).1 hx⟩
      · intro hpv
        obtain ⟨c, xs, d, ys, rfl, e⟩ := perT_adt_cases hpv
        cases e
        obtain ⟨-, -, -, -, Fs, hF, hl⟩ := perT_adtV.1 hpv
        simp only [Value.ADTV.sizeOf_spec] at hsz
        exact ⟨c, xs, Fs, rfl, hF, (perOkN_self [] (hc hF)
          (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)).2 hl⟩
    refine ⟨self, fun a b hsz ha hb => ?_⟩
    obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := (has_type_knS hO hTW hs har he [] _).1 ha
    obtain ⟨d, ys, Fs', rfl, hF', hy⟩ := (has_type_knS hO hTW hs har he [] _).1 hb
    have hse := sort_equality_none_of_cmp hF (perSorts_noEq (knSorts_per hs))
    simp only [Value.ADTV.sizeOf_spec] at hsz
    have hl := perOkN_same (ys := ys) (hc hF) (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hx
    rw [perT_adtV]
    constructor
    · intro hsm
      obtain ⟨rfl, -⟩ := (same_adt Int.one_pos hse).1 (hsm 1)
      rw [hF] at hF'
      cases hF'
      exact ⟨hp, rfl, rfl, rfl, Fs, hF, (hl hy).1 fun k hk => ((same_adt hk hse).1 (hsm k)).2⟩
    · rintro ⟨-, -, -, rfl, Fs'', hF'', hp'⟩
      rw [hF] at hF' hF''
      cases hF'
      cases hF''
      intro k
      by_cases hk : 0 < k
      · exact (same_adt hk hse).2 ⟨rfl, (hl hy).2 hp' k hk⟩
      · exact same_zero (by omega) _ _

/-- `PerOk` of the types built of datatypes of `knSorts`. -/
theorem perOk_built {T : Ty} (h : Built O P T) : PerOk O P T :=
  ⟨fun E v => (built_ok hO hTW hK (sizeOf v + 1) h).1 E v (Nat.lt_succ_self _),
    fun a b ha hb => (built_ok hO hTW hK (sizeOf a + 1) h).2 a b (Nat.lt_succ_self _) ha hb⟩

end

/-! ## The types of `knR` -/

/-- The questions that the type of an admitted closure asks are determined, at the types of
functions of `knR`. -/
structure TypesDetR (O : Oracle) (P : Program) : Prop where
  fn : ∀ {Ts : List Ty} {U : Ty} {f : Value} {E : List Binding}, KnR P (.FunctionType Ts U) →
    admitted O P (.FunctionType Ts U) f = true →
    O.WF (.function_has_type P (.Env [] E) f Ts U) ∧
      O.WF (.function_terminates P (.Env [] E) f Ts) ∧ O.WF (.congruent P f)

theorem TypesDetR.det (h : TypesDetR O P) : TypesDet O P :=
  ⟨fun hT ha => h.fn (knR_of_kn _ hT) ha⟩

section
variable (hO : O.Sound) (hTW : O.TypingWF P) (hD : TypesDetR O P) (hA : ApplyMono O P)
include hO hTW hD hA

theorem perOkR : ∀ (T : Ty), KnR P T → PerOk O P T
  | .FunctionType Ts U, h => by
    have h' := h
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at h'
    exact perOk_fn hO hTW hA (knR_erase _ h) (perTy_of_knR _ h) (fun h5 => hD.fn h h5)
      (fun T hT => have := List.sizeOf_lt_of_mem hT; perOkR T (h'.1 T hT)) (perOkR U h'.2)
  | .TupleType Ts, h => by
    simp only [KnR, knR, knRs_iff] at h
    exact perOk_tuple hO hTW fun T hT => have := List.sizeOf_lt_of_mem hT; perOkR T (h T hT)
  | .ADTType s tps, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knRs_iff] at h
    rcases h with h | ⟨⟨⟨hs, har⟩, he⟩, h⟩
    · exact perOk hO hTW hD.det hA _ h
    · refine perOk_built hO hTW (perOk hO hTW hD.det hA) (.adt hs har fun T hT => ?_)
      have := List.sizeOf_lt_of_mem hT
      exact .ok (perOkR T (h T hT)) (erasedBs_iff.1 he T hT) (perTy_of_knR _ (h T hT))
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    perOk hO hTW hD.det hA _ h
termination_by T => sizeOf T

/-- Inox gives a type of `knR` exactly to the values that are the same as themselves as
functions. -/
theorem has_type_iff_perR {T : Ty} (hT : KnR P T) (E : List Binding) (v : Value) :
    O.has_type P (.Env [] E) v T = true ↔ PerT (fnSpec O P) T v v :=
  (perOkR hO hTW hD hA T hT).1 E v

/-- Two values of a type of `knR` are the same at every depth exactly where they are the same as
functions. -/
theorem same_iff_perR {T : Ty} (hT : KnR P T) {a b : Value}
    (ha : O.has_type P (.Env [] []) a T = true) (hb : O.has_type P (.Env [] []) b T = true) :
    (∀ n, sameR O P n a b) ↔ PerT (fnSpec O P) T a b :=
  (perOkR hO hTW hD hA T hT).2 a b ha hb

end

end Inox.Joined
