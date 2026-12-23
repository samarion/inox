/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.PolyFns

/-!
# `Fit` with functions with type parameters

`fit_of` takes only inputs whose functions have no type parameters (`funFits`). `fitCheckP` also
takes functions with type parameters of the coverage (`funFitsP`): those whose body checks with
`polyOk`, whose element types don't mention their type parameters (`polyPlain`), and whose
parameters and result have the kinds of the generic entry of the coverage. Their calls are in
`sigOf C` at any type arguments (`polyAt`), so `fit_of_poly` gives `Fit` for any well typed list of
instances whose instances of those functions have as many type arguments as they have type
parameters (`PolyArity`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

variable {C : Coverage} {R0 : InputRead}

theorem freeTPs_append : ∀ ts us : List Ty, freeTPs (append_types ts us) = (freeTPs ts || freeTPs us)
  | [], _ => by simp [append_types, freeTPs]
  | t :: ts, us => by simp only [append_types, freeTPs, freeTPs_append ts us, Bool.or_assoc]

theorem find_instance_key : ∀ {gt : List Instance} {g : Id} {tps : List Ty} {g' : Id} {us ts : List Ty} {u : Ty},
    find_instance gt g tps = some (.Instance g' us ts u) → g' = g ∧ erase_all us = tps
  | [], _, _, _, _, _, _, h => by simp [find_instance] at h
  | .Instance h vs ws w :: gt, g, tps, g', us, ts, u, hf => by
    by_cases hm : h = g ∧ erase_all vs = tps
    · simp only [find_instance, hm, and_self, ↓reduceDIte, Option.some.injEq, Instance.Instance.injEq] at hf
      obtain ⟨rfl, rfl, -, -⟩ := hf
      exact ⟨rfl, hm.2⟩
    · simp only [find_instance, hm, ↓reduceDIte] at hf
      exact find_instance_key hf

/-- The instances of the functions with type parameters of the coverage have as many type arguments
as these have type parameters. -/
def PolyArity (C : Coverage) (gt : List Instance) : Prop :=
  ∀ g us ts u, Instance.Instance g us ts u ∈ gt → ∀ xs, polyOf C g = some xs → us.length = xs.length

theorem PolyArity.nil (C : Coverage) : PolyArity C [] := fun _ _ _ _ h => by cases h

mutual
theorem freeTP_erase : ∀ t : Ty, freeTP (erase t) = freeTP t
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType | .TypeParameter _ => rfl
  | .TupleType ts => by simp only [erase, freeTP, freeTPs_erase ts]
  | .ADTType _ ts => by simp only [erase, freeTP, freeTPs_erase ts]
  | .SetType t => by simp only [erase, freeTP, freeTP_erase t]
  | .BagType t => by simp only [erase, freeTP, freeTP_erase t]
  | .RefinementType _ t _ => by simp only [erase, freeTP, freeTP_erase t]
  | .MapType k v => by simp only [erase, freeTP, freeTP_erase k, freeTP_erase v]
  | .FunctionType ts t => by simp only [erase, freeTP, freeTPs_erase ts, freeTP_erase t]
  | .PiType ps t => by simp only [erase, freeTP, freeTPP_erase ps, freeTP_erase t]
  | .SigmaType ps t => by
    simp only [erase, freeTP, freeTPs_append, freeTPP_erase ps, freeTPs, freeTP_erase t, Bool.or_false]
theorem freeTPs_erase : ∀ ts : List Ty, freeTPs (erase_all ts) = freeTPs ts
  | [] => rfl
  | t :: ts => by simp only [erase_all, freeTPs, freeTP_erase t, freeTPs_erase ts]
theorem freeTPP_erase : ∀ ps : List Param, freeTPs (erase_params ps) = freeTPP ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [erase_params, freeTPs, freeTPP, freeTP_erase t, freeTPP_erase ps]
end

/-- A function of the program has no type parameters and fits as `funFits` asks, or it is a
function with type parameters of the coverage whose element types don't mention them, its entry
of the coverage at the elements of its type parameters is total and has the kinds of the types of
its parameters and result, and the bags of those types are of elements of the coverage. -/
def funFitsP (C : Coverage) (d : FunDef) : Bool :=
  funFits C d || match d with
  | .FunDef g tparams _ pts r _ =>
    polyOk C && polyOf C g == some tparams && polyPlain C g && polyTotal C g &&
      C.sig.funsAt.all (fun e => e.1 != g) && bagsInL C tparams pts && bagsIn C tparams r &&
      match tparamElems C tparams with
      | some js => match C.sig.sig.funs g js, pkinds C [] pts, pkind C [] r with
        | some (ks, k), some ks', some k' => kindsEq ks ks' && kindEq k k'
        | _, _, _ => false
      | none => false

/-- `fitCheck` with the functions of `funFitsP`. -/
def fitCheckP (C : Coverage) (R0 : InputRead) : Bool :=
  fitBase C R0 && R0.funs.all (funFitsP C)

theorem fitCheckP_of (h : fitCheck C R0 = true) : fitCheckP C R0 = true := by
  have hb := fitBase_of h
  simp only [fitCheck, Bool.and_eq_true, List.all_eq_true] at h
  simp only [fitCheckP, hb, Bool.true_and, List.all_eq_true]
  exact fun d hd => by simp [funFitsP, h.1.1.1.2 d hd]

/-- **The calls of functions with type parameters**: where the instances are of `PolyArity`, the calls
of the functions of `funFitsP` are in `sigOf C`. -/
theorem callFit_poly (hf : R0.funs.all (funFitsP C) = true)
    {gt : List Instance} (hgt : instances_ok R0.program gt gt = true) (har : PolyArity C gt) :
    CallFit C gt := by
  have hfun := List.all_eq_true.1 hf
  intro g tps nm itps ts u hfi
  obtain ⟨hm, us, ts', u', he⟩ := find_instance_some hfi
  cases he
  have hkey := (find_instance_key hfi).2
  rw [subst_nils, erase_all_erase_all] at hkey
  have hok := instances_ok_of_mem hgt _ hm
  simp only [instances_ok, InputRead.program, Bool.and_true] at hok
  split at hok
  · rename_i name tparams ids pts r body hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hmf, a0, b0, c0, d0, e0, hfd⟩ := lookup_fun_some hl
    cases hfd
    have hfi' := hfun _ hmf
    simp only [funFitsP, Bool.or_eq_true] at hfi'
    rcases hfi' with hfi' | hfi'
    · simp only [funFits, Bool.and_eq_true, List.isEmpty_iff] at hfi'
      obtain ⟨⟨htp, hta⟩, hfi'⟩ := hfi'
      subst htp
      split at hfi'
      · rename_i ks k ks' k' hfa hks hk
        simp only [Bool.and_eq_true] at hfi'
        cases kindsEq_eq hfi'.1
        cases kindEq_eq hfi'.2
        refine .inr ⟨?_, ?_⟩
        · have h1 : kindsOf (K_of C) ts = ks := by
            rw [← kindsOf_erase, hok.1.2.1, show zip_params [] itps = [] from rfl, subst_nils,
              erase_all_erase_all, kindsOf_erase, pkinds_kind C _ _ hks]
          have h2 : kindOf (K_of C) u = k := by
            rw [← kindOf_erase, hok.1.2.2, show zip_params [] itps = [] from rfl, subst_nil, erase_erase,
              kindOf_erase, pkind_kind C _ _ hk]
          simp only [sigOf, hfa, Option.some_or, h1, h2]
        · simp only [sigOf, hta, Bool.true_or]
      · cases hfi'
    · simp only [Bool.and_eq_true, beq_iff_eq] at hfi'
      obtain ⟨⟨⟨⟨⟨⟨⟨hpo, hpf⟩, hpl⟩, hpt⟩, hfa⟩, hbp⟩, hbr⟩, hfi'⟩ := hfi'
      have hel := polyOk_elems hpo
      have hlen := har _ _ _ _ hm _ hpf
      rcases polyOk_gen hel hpo hpf with hn | ⟨js, ks, k, c, ps, b, b', hP⟩
      · split at hfi'
        · rename_i js' _
          split at hfi'
          · rename_i ks k ks' k' hfs _ _
            rw [hn] at hfs; cases hfs
          · cases hfi'
        · cases hfi'
      · simp only [hP.elems, hP.funs] at hfi'
        split at hfi'
        · rename_i ks' k' hks hk
          simp only [Bool.and_eq_true] at hfi'
          simp only [Option.some.injEq, Prod.mk.injEq] at k'
          obtain ⟨rfl, rfl⟩ := k'
          have e1 := kindsEq_eq hfi'.1
          have e2 := kindEq_eq hfi'.2
          have hE : erase_all tps = erase_all itps := hkey.symm
          have hl' : (erase_all tps).length = tparams.length := by rw [hE, length_erase_all]; exact hlen
          have hpa : polyAt C g tps = some (ks.map (instSub C tparams itps).kind, (instSub C tparams itps).kind k) := by
            simp only [polyAt, hpo, hpl, Bool.true_or, Bool.and_self, ↓reduceIte, hE,
              polyEntry_eq hP hpf, length_erase_all, hlen, instSub_erase]
          have h0 : C.sig.sig.funs g [] = none := by
            cases h0 : C.sig.sig.funs g [] with
            | none => rfl
            | some x =>
              obtain ⟨hl0, -⟩ := hP.others [] x.1 x.2 h0
              exact absurd (List.length_eq_zero_iff.1 hl0.symm) (polyOf_some hpf).1
          have hna : C.sig.sig.funsAt g tps = none := by
            simp only [CSig.sig, entryOf, Option.map_eq_none_iff, List.find?_eq_none, Bool.and_eq_true,
              beq_iff_eq, not_and]
            intro e he hef
            have := List.all_eq_true.1 hfa e he
            simp [hef] at this
          refine .inr ⟨?_, ?_⟩
          · have h1 : kindsOf (K_of C) ts = ks.map (instSub C tparams itps).kind := by
              rw [← kindsOf_erase, hok.1.2.1, kindsOf_erase, kindsOf_subst hel _ _ _ (bagsInL_sound hel _ _ hbp),
                pkinds_kind C _ _ hks, ← e1]
            have h2 : kindOf (K_of C) u = (instSub C tparams itps).kind k := by
              rw [← kindOf_erase, hok.1.2.2, kindOf_erase, kindOf_subst hel _ _ _ (bagsIn_sound hel _ _ hbr),
                pkind_kind C _ _ hk, ← e2]
            show ((C.sig.sig.funs g []).or (C.sig.sig.funsAt g tps)).or (polyAt C g tps) = _
            rw [h0, hna, hpa, h1, h2]; rfl
          · show (C.sig.sig.total g [] || C.sig.sig.totalAt g tps ||
              ((polyAt C g tps).isSome && polyTotal C g)) = true
            rw [hpa, hpt]; simp
        · cases hfi'
  · cases hok

/-- **`Fit` with functions with type parameters**, at instances of `PolyArity`. -/
theorem fit_of_poly (hel : elemsOk C.plain = true) (hf : fitCheckP C R0 = true)
    {gt : List Instance} (hgt : instances_ok R0.program gt gt = true) (har : PolyArity C gt) :
    Fit C.names (sigOf C) (teOf C) (K_of C) R0.ctors R0.sorts gt [] := by
  simp only [fitCheckP, Bool.and_eq_true] at hf
  exact fit_of_with hel hf.1 (callFit_poly hf.2 hgt har)

/-- The instances of every well typed list of instances of the input are of `PolyArity`. -/
def ArityOk (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ gt, instances_ok R0.program gt gt = true → PolyArity C gt

/-- `Fit` at every well typed list of instances of the input, without type bindings: what the
consumers of `fit_of` take. -/
def FitAll (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ gt, instances_ok R0.program gt gt = true →
    Fit C.names (sigOf C) (teOf C) (K_of C) R0.ctors R0.sorts gt []

theorem fitAll_of (hel : elemsOk C.plain = true) (hf : fitCheck C R0 = true) : FitAll C R0 :=
  fun _ hgt => fit_of hel hf hgt

/-- **`FitAll` with functions with type parameters.** -/
theorem fitAll_poly (hel : elemsOk C.plain = true) (hf : fitCheckP C R0 = true) (ha : ArityOk C R0) :
    FitAll C R0 :=
  fun gt hgt => fit_of_poly hel hf hgt (ha gt hgt)

theorem fitBase_of_P (hf : fitCheckP C R0 = true) : fitBase C R0 = true := by
  simp only [fitCheckP, Bool.and_eq_true] at hf; exact hf.1

end Inox.BagInput
