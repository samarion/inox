/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Fit

/-!
# `Fit` at the type bindings of generic closures

`fit_at` gives `Fit` of `K_of C` and `sigOf C` at the substitution `env_subst O tys` of type
bindings `tys` whose bound types are erased (`ErTBs`), with the types of elements `teAt C O tys`:
those that `tys` resolves to the types of elements of `sigOf C`. `tysAt_at` relates these to the
encoded type bindings, when the bound types have no bags. With `okTy` asking for types of elements
without type parameters, the bags of the encoder don't change under type bindings, and its literal
bags take the types of elements that the type bindings give them.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- The bound types of type bindings are erased: they have no refinements. -/
def ErTBs (O : Oracle) (tys : List TypeBinding) : Prop :=
  ∀ x y u uenv, lookup_type tys x = some (.TypeBinding y u uenv) → erase (O.resolve uenv u) = O.resolve uenv u

theorem erase_all_app : ∀ (ts us : List Ty),
    erase_all (append_types ts us) = append_types (erase_all ts) (erase_all us)
  | [], _ => rfl
  | t :: ts, us => by simp only [append_types, erase_all, erase_all_app ts us]

section Resolve
variable {O : Oracle} (hO : O.Sound) {tys : List TypeBinding} (htys : ErTBs O tys)
include hO htys
set_option linter.unusedSectionVars false

theorem resolve_all_append : ∀ (ts us : List Ty),
    O.resolve_all tys (append_types ts us) = append_types (O.resolve_all tys ts) (O.resolve_all tys us)
  | [], us => by rw [hO.resolve_all tys []]; rfl
  | t :: ts, us => by
    rw [show append_types (t :: ts) us = t :: append_types ts us from rfl,
      hO.resolve_all tys (t :: append_types ts us), hO.resolve_all tys (t :: ts)]
    dsimp only
    rw [resolve_all_append ts us]
    rfl

mutual
/-- Resolving an erased type is erasing its substitution. -/
theorem resolve_erase_subst : ∀ t : Ty,
    O.resolve tys (erase t) = erase (subst_type (env_subst O tys) t)
  | .TypeParameter x => by
    simp only [erase, subst_type]
    rw [hO.resolve, ctx_type_env_subst]
    dsimp only
    cases hl : lookup_type tys x with
    | none => simp
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      simp only [Option.map_some]
      exact (htys x y u uenv hl).symm
  | .TupleType ts => by
    simp only [erase, subst_type]; rw [hO.resolve]; dsimp only; simp only [resolve_all_erase_subst ts]
  | .ADTType s ts => by
    simp only [erase, subst_type]; rw [hO.resolve]; dsimp only; simp only [resolve_all_erase_subst ts]
  | .SetType t => by simp only [erase, subst_type]; rw [hO.resolve]; dsimp only; simp only [resolve_erase_subst t]
  | .BagType t => by simp only [erase, subst_type]; rw [hO.resolve]; dsimp only; simp only [resolve_erase_subst t]
  | .MapType k v => by
    simp only [erase, subst_type]; rw [hO.resolve]; dsimp only; simp only [resolve_erase_subst k, resolve_erase_subst v]
  | .FunctionType ts u => by
    simp only [erase, subst_type]; rw [hO.resolve]; dsimp only
    simp only [resolve_all_erase_subst ts, resolve_erase_subst u]
  | .RefinementType _ t _ => by simp only [erase, subst_type]; exact resolve_erase_subst t
  | .PiType ps u => by
    simp only [erase, subst_type]; rw [hO.resolve]; dsimp only
    simp only [resolve_params_erase_subst ps, resolve_erase_subst u]
  | .SigmaType ps u => by
    simp only [erase, subst_type]; rw [hO.resolve]; dsimp only
    rw [resolve_all_append hO htys, resolve_params_erase_subst ps, hO.resolve_all tys [_]]
    dsimp only
    rw [hO.resolve_all tys [], resolve_erase_subst u, erase_all_app]
    rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => by simp only [erase, subst_type]; rw [hO.resolve]
theorem resolve_all_erase_subst : ∀ ts : List Ty,
    O.resolve_all tys (erase_all ts) = erase_all (subst_types (env_subst O tys) ts)
  | [] => by simp only [erase_all, subst_types]; rw [hO.resolve_all]
  | t :: ts => by
    simp only [erase_all, subst_types]; rw [hO.resolve_all]; dsimp only
    simp only [resolve_erase_subst t, resolve_all_erase_subst ts]
theorem resolve_params_erase_subst : ∀ ps : List Param,
    O.resolve_all tys (erase_params ps) = erase_all (subst_params (env_subst O tys) ps)
  | [] => by simp only [erase_params, subst_params, erase_all]; rw [hO.resolve_all]
  | .Param _ t :: ps => by
    simp only [erase_params, subst_params, erase_all]; rw [hO.resolve_all]; dsimp only
    simp only [resolve_erase_subst t, resolve_params_erase_subst ps]
end

end Resolve

section Fit
variable {C : Coverage} {R0 : InputRead}

/-- The types of elements at type bindings `tys`: those that `tys` resolves to the types of
elements of `sigOf C`. -/
def teAt (C : Coverage) (O : Oracle) (tys : List TypeBinding) (i : Nat) (T : Ty) : Prop :=
  O.resolve tys T = elemsAt C i

/-- The types of elements at `tys` relate `tys` to its encoding, when the bound types have no
bags. -/
theorem tysAt_at {O : Oracle} (hO : O.Sound) (N : Names) {tys : List TypeBinding}
    (hn : nbTBs N tys = true) : TysAt O N (teAt C O tys) (elemsAt C) tys (encTBs N tys) :=
  .of hO (fun _ _ h => h) ⟨rfl, hn⟩

/-- `Fit` holds of `K_of C` and `sigOf C` for the closures with type bindings `tys` whose bound
types are erased, at the substitution of `tys` and the types of elements as `tys` resolves them,
where the checks hold. -/
theorem fit_at (N : Names) (hel : elemsOk C.plain = true) (hf : fitCheck C R0 = true)
    {gt : List Instance} (hgt : instances_ok R0.program gt gt = true) {O : Oracle} (hO : O.Sound)
    {tys : List TypeBinding} (htys : ErTBs O tys) :
    Fit N (sigOf C) (teAt C O tys) (K_of C) R0.ctors R0.sorts gt (env_subst O tys) := by
  simp only [fitCheck, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨htot, hcmp⟩, hcin⟩, hce⟩, hpe⟩, hinv⟩, hfun⟩, hek⟩, -⟩ := hf
  have hgen : ∀ s, (K_of C).gen s = genOf C s := fun _ => rfl
  refine
    { totalFns := by simpa [sigOf, CSig.sig] using htot
      flatFns := rfl
      ctor := ?_
      inv := ?_
      sel := ?_
      call := ?_
      bagOp := fun t hok => by
        have hc : closedTy (erase t) = true := by
          simp only [K_of, elemOkOf, okTy, Bool.and_eq_true] at hok; exact hok.2
        show O.resolve tys (erase t) = elemsAt C (bagOf C (erase t))
        rw [resolve_closed hO tys _ hc]
        exact (elemsAt_bagOf hel (erase t) (erase_erase t) hok).1.symm
      bagLit := fun base hok => ?_
      bagKind := fun t hok => ?_
      cmp := fun ps h => ?_
      closed := fun x t => fv_erase x t
      fresh := fun x e h => h ▸ freshOf_not_free e
      merge := fun _ h => by cases h
      mergeTys := fun h => by cases h }
  · -- constructors
    intro c s tps fts hcs hfs
    unfold ctor_sort at hcs
    split at hcs
    · rename_i c' s' fields hc
      cases hcs
      obtain ⟨hm, s0, fs0, hk⟩ := lookup_ctor_some hc
      cases hk
      have hin := hcin _ hm
      unfold field_types at hfs
      rw [hc] at hfs
      dsimp only at hfs
      split at hfs
      · rename_i name tparams inv eq hs
        simp only [dite_eq_ite, ↓reduceIte, Option.some.injEq] at hfs
        subst hfs
        simp only [ctorFits] at hin
        refine ⟨fun hg => ?_, fun hg => ?_⟩
        · rw [hgen] at hg
          simp only [hg, Bool.false_eq_true, ↓reduceIte] at hin
          cases hl : C.sig.ctors.lookup c with
          | none => simp [hl] at hin
          | some p =>
            obtain ⟨s'', fs⟩ := p
            simp only [hl, Option.map_some, Option.getD_some, beq_iff_eq] at hin
            subst hin
            obtain ⟨fields', name', tparams', inv', eq', hc', hs', hm', hfo⟩ := entry_of (hce _ (lookup_mem hl))
            rw [hc] at hc'; cases hc'
            rw [hs] at hs'; cases hs'
            refine ⟨fs, hl, ?_⟩
            simp only at hfo
            rw [subst_unmentionedL _ _ _ (hm' rfl), kindsOf_erase,
              pkinds_kind C _ _ (fieldsOf_kinds hfo)]
        · rw [hgen] at hg
          simp only [hg, ↓reduceIte] at hin
          cases hl : C.sig.pctors.lookup c with
          | none => simp [hl] at hin
          | some p =>
            obtain ⟨s'', fs⟩ := p
            simp only [hl, Option.map_some, Option.getD_some, beq_iff_eq] at hin
            subst hin
            obtain ⟨fields', name', tparams', inv', eq', hc', hs', -, hfo⟩ := entry_of (hpe _ (lookup_mem hl))
            rw [hc] at hc'; cases hc'
            rw [hs] at hs'; cases hs'
            refine ⟨fs, hl, ?_⟩
            simp only [ite_true] at hfo
            rw [substFields_snd, pkinds_subst C _ _ _ _ (fieldsOf_kinds hfo)]
      · cases hfs
    · cases hcs
  · -- invariants
    intro s g tps hg
    have hm := lookup_mem (show C.sig.invs.lookup s = some g from hg)
    have hi := hinv _ hm
    simp only [invIn, Bool.and_eq_true, Bool.not_eq_true'] at hi
    obtain ⟨⟨hgs, hta⟩, hi⟩ := hi
    split at hi
    · rename_i k kb hfa
      simp only [Bool.and_eq_true] at hi
      cases kindEq_eq hi.1
      refine ⟨fun _ => ⟨kb, truthOf_sound hi.2, .inr ⟨?_, rfl, fun _ => ?_⟩⟩, fun h => ?_⟩
      · simp only [sigOf, hfa, Option.some_or]
      · simp only [sigOf, hta, Bool.true_or]
      · rw [hgen, hgs] at h; cases h
    · cases hi
  · -- selectors
    intro s tps sel T hT
    unfold selector_type at hT
    split at hT
    · rename_i name tparams inv eq hs
      split at hT
      · rename_i T' rest hst
        split at hT
        · rename_i hsame
          cases hT
          refine ⟨fun _ c fs hc k' hk => ?_, fun _ c fs hc k' hk => ?_⟩
          · obtain ⟨fields, name', tparams', inv', eq', hc', hs', hm', hfo⟩ :=
              entry_of (hce _ (lookup_mem (show C.sig.ctors.lookup c = some (s, fs) from hc)))
            rw [hs] at hs'; cases hs'
            simp only at hfo
            obtain ⟨t, ht, hkt, hmt⟩ := fieldsOf_field hfo hk (hm' rfl)
            have hmem := selector_types_mem (sub := zip_params tparams tps) (lookup_ctor_some hc').1 ht
            rw [hst] at hmem
            rw [← all_same_mem hsame hmem, subst_unmentioned _ _ _ hmt, erase_erase, kindOf_erase,
              pkind_kind C _ _ hkt]
          · obtain ⟨fields, name', tparams', inv', eq', hc', hs', -, hfo⟩ :=
              entry_of (hpe _ (lookup_mem (show C.sig.pctors.lookup c = some (s, fs) from hc)))
            rw [hs] at hs'; cases hs'
            simp only [ite_true] at hfo
            obtain ⟨t, ht, hkt, -⟩ := fieldsOf_field (ys := []) hfo hk (mentionsInL_nil _)
            have hmem := selector_types_mem (sub := zip_params tparams tps) (lookup_ctor_some hc').1 ht
            rw [hst] at hmem
            rw [← all_same_mem hsame hmem, kindOf_erase, pkind_subst C _ _ _ _ hkt]
        · cases hT
      · cases hT
    · cases hT
  · -- calls
    intro g tps nm itps ts u hfi
    obtain ⟨hm, us, ts', u', he⟩ := find_instance_some hfi
    cases he
    have hok := instances_ok_of_mem hgt _ hm
    simp only [instances_ok, InputRead.program, Bool.and_true] at hok
    split at hok
    · rename_i name tparams ids pts r body hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hmf, a0, b0, c0, d0, e0, hfd⟩ := lookup_fun_some hl
      cases hfd
      have hfi := hfun _ hmf
      simp only [funFits, Bool.and_eq_true, List.isEmpty_iff] at hfi
      obtain ⟨⟨htp, hta⟩, hfi⟩ := hfi
      subst htp
      split at hfi
      · rename_i ks k ks' k' hfa hks hk
        simp only [Bool.and_eq_true] at hfi
        cases kindsEq_eq hfi.1
        cases kindEq_eq hfi.2
        refine .inr ⟨?_, ?_⟩
        · have h1 : kindsOf (K_of C) ts = ks := by
            rw [← kindsOf_erase, hok.1.2.1, show zip_params [] itps = [] from rfl, subst_nils,
              erase_all_erase_all, kindsOf_erase, pkinds_kind C _ _ hks]
          have h2 : kindOf (K_of C) u = k := by
            rw [← kindOf_erase, hok.1.2.2, show zip_params [] itps = [] from rfl, subst_nil, erase_erase,
              kindOf_erase, pkind_kind C _ _ hk]
          simp only [sigOf, hfa, Option.some_or, h1, h2]
        · simp only [sigOf, hta, Bool.true_or]
      · cases hfi
    · cases hok
  · -- bag literals
    have hok : okTy C (erase (subst_type (env_subst O tys) base)) = true := by
      simpa only [K_of, elemOkOf, erase_erase] using hok
    refine ⟨?_, refines_erase_self base⟩
    simp only [teAt, K_of, K0]
    rw [resolve_erase_subst hO htys]
    exact (elemsAt_bagOf hel _ (erase_erase _) hok).1.symm
  · -- kinds of bags
    have hok : okTy C (erase t) = true := by simpa only [K_of, elemOkOf, erase_erase] using hok
    have ⟨_, hidx⟩ := elemsAt_bagOf hel (erase t) (erase_erase t) hok
    cases hi : indexOf C (erase t) with
    | some i =>
      obtain ⟨hlt, hm⟩ := hidx i hi
      have h := hek _ hm
      simp only [elemKindIn] at h
      split at h
      · rename_i k hk
        have hk' : Encoded.kindOf (K_of C) t = k := by rw [← kindOf_erase]; exact pkind_kind C _ _ hk
        show BagKind (sigOf C) (bagOf C (erase t)) (Encoded.kindOf (K_of C) t)
        rw [bagOf_index hi, hk']
        simp only [BagKind, sigOf, hlt, ↓reduceIte]
        simp only [Bool.or_eq_true] at h
        exact h.imp kindEq_eq kindEq_eq
      · cases h
    | none =>
      right
      have hlt : ¬ top C + tyCode (erase t) < top C := by omega
      simp only [K_of, K0, bagOf, hi, Option.getD_none, sigOf, ↓reduceIte, elemsAt, hlt, ↓reduceIte,
        Nat.add_sub_cancel_left, tyOfCode_tyCode, erase_erase, kindOf_erase, hok]
  · -- comparisons
    simp [sigOf, CSig.sig, hcmp] at h


end Fit

end Inox.BagInput
