/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.ClosureHook
public import Inox.BagInput.AdmHooksOf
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
# The calls of functions with type parameters at the instances of the input

`fitCheckP` takes a function with type parameters only where the types of the elements of its body
don't mention them (`polyPlain`), since `FnsFit` asks for its calls at any type arguments. A call of
`Fit` is one of an instance of the input, which `instances_ok` types, and a call that the encoder takes
(`callOkOf`): at erased type arguments of `okTy` where the body of the function has elements of types
that mention its type parameters.

`fitCheckQ` also takes these functions (`polyNonPlain`): the call is the call of `polyFuns` at the elements of
its type arguments (`callFit_inst`). The invariants of sorts with type parameters are still of `polyPlain`
(`invsPlainCheck`), since the input may construct such a sort at any type arguments.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- **Functions with type parameters whose bags mention them**: a function of the coverage with type
parameters, as `funFitsP` asks but `polyPlain`. -/
def polyNonPlain (C : Coverage) : FunDef → Bool
  | .FunDef g tparams _ pts r _ =>
    polyOk C && polyOf C g == some tparams && !polyPlain C g && polyTotal C g &&
      C.sig.funsAt.all (fun e => e.1 != g) && bagsInL C tparams pts && bagsIn C tparams r &&
      match tparamElems C tparams with
      | some js => match C.sig.sig.funs g js, pkinds C [] pts, pkind C [] r with
        | some (ks, k), some ks', some k' => kindsEq ks ks' && kindEq k k'
        | _, _, _ => false
      | none => false

/-- A function of the input fits as `funFitsP` asks, or as `polyNonPlain` asks. -/
def funFitsQ (C : Coverage) (d : FunDef) : Bool := funFitsP C d || polyNonPlain C d

/-- **The invariants of sorts with type parameters don't make bags that mention them**: the input may
construct such a sort at any type arguments. -/
def invsPlainCheck (C : Coverage) (R0 : InputRead) : Bool :=
  C.sig.invs.all fun e => !genOf C e.1 || R0.funs.all fun d => match d with
    | .FunDef g _ _ _ _ _ => g != e.2 || funFitsP C d

/-- Whether the definitions of the input `R0` are those of the signature of the coverage, with the kinds
that `K_of C` gives their types, functions with type parameters whose bags mention them included
(`fitAll_polyQ`). -/
def fitCheckQ (C : Coverage) (R0 : InputRead) : Bool :=
  fitBase C R0 && R0.funs.all (funFitsQ C) && invsPlainCheck C R0

section
variable {C : Coverage} {R0 : InputRead}

theorem invFit_of (hi : invsPlainCheck C R0 = true) :
    InvFit C R0 := by
  intro s g hs hg
  refine fnFit_poly fun tparams ids pts r body hl => ?_
  simp only [invsPlainCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hi
  rcases hi _ (lookup_mem hs) with h | h
  · simp [hg] at h
  · have := h _ (lookup_fun_some hl).1
    simpa using this

/-- The type arguments of an instance are those of its type parameters. -/
theorem mem_zip_subst {tparams : List Id} (hnd : tparams.Nodup) : ∀ {us : List Ty},
    us.length = tparams.length → ∀ u ∈ us, ∃ a ∈ tparams, subst_type (zip_params tparams us) (.TypeParameter a) = u := by
  induction tparams with
  | nil => intro us hl u hu; cases us with
    | nil => cases hu
    | cons _ _ => simp at hl
  | cons x xs ih =>
    intro us hl u hu
    cases us with
    | nil => cases hu
    | cons v vs =>
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨x, .head _, by simp [subst_type, zip_params, ctx_type]⟩
      · obtain ⟨a, ha, e⟩ := ih (List.nodup_cons.1 hnd).2 (by simpa using hl) u hu
        have hax : a ≠ x := fun h => (List.nodup_cons.1 hnd).1 (h ▸ ha)
        refine ⟨a, .tail _ ha, ?_⟩
        simp only [subst_type, zip_params, ctx_type, hax, dite_false] at e ⊢
        exact e

/-- The elements of the bags of types of `okTy` are of these types. -/
theorem elemTys_bagOf (hel : elemsOk C.plain = true) : ∀ {tps : List Ty}, (∀ t ∈ tps, elemsAt C (bagOf C t) = t) →
    ElemTys (teOf C) (tps.map (bagOf C)) tps
  | [], _ => .nil
  | t :: _, h => .cons (teOf_eq hel (h t (.head _))) (elemTys_bagOf hel fun t' ht' => h t' (.tail _ ht'))

/-- **The calls of the instances of the input** are in `sigOf C`, for the functions of `funFitsQ`, at
the calls that the encoder takes. -/
theorem callFit_inst (hel : elemsOk C.plain = true)
    (hfun : R0.funs.all (funFitsQ C) = true) {gt : List Inst} (hgt : instances_ok R0.program gt gt = true) :
    CallFit C gt := by
  intro g tps nm itps ts u hc hfi
  obtain ⟨hm, us, ts', u', he, hkey⟩ := find_instance_mem hfi
  cases he
  rw [subst_nils, erase_all_erase_all] at hkey
  obtain ⟨name, tparams, ids, pts, r, body, hl, ht1, ht2⟩ := instDecl_of_all hgt _ hm
  obtain ⟨_, _, _, _, _, _, hl2, hlen⟩ := instances_ok_arity (Inox.Joined.instances_ok_mem hgt _ hm)
  cases hl.symm.trans hl2
  obtain ⟨hmf, _, _, _, _, _, hfd⟩ := lookup_fun_some hl
  cases hfd
  have hfq := List.all_eq_true.1 hfun _ hmf
  simp only [funFitsQ, Bool.or_eq_true] at hfq
  rcases hfq with hfp | hfq
  · exact .inr (callFit_at hgt (fnFit_poly fun _ _ _ _ _ hl' => by rw [hl] at hl'; cases hl'; exact hfp) hfi)
  simp only [polyNonPlain, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true'] at hfq
  obtain ⟨⟨⟨⟨⟨⟨⟨hpo, hpf⟩, hpp⟩, hpt⟩, -⟩, hbp⟩, hbr⟩, hfi'⟩ := hfq
  refine .inl ?_
  have hfit := polyOk_fit hpo
  rcases polyOk_gen hel hpo hpf with hn | ⟨js, ks, k, c, ps, b, b', hP⟩
  · simp only [hn] at hfi'
    split at hfi' <;> simp_all
  simp only [hP.elems, hP.funs] at hfi'
  split at hfi'
  swap
  · cases hfi'
  rename_i ks' k' hks hk
  simp only [Bool.and_eq_true] at hfi'
  simp only [Option.some.injEq, Prod.mk.injEq] at k'
  obtain ⟨rfl, rfl⟩ := k'
  have e1 := kindsEq_eq hfi'.1
  have e2 := kindEq_eq hfi'.2
  -- the type arguments are erased and of `okTy`
  simp only [callOkOf, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, hpf, Option.isNone_some,
    Bool.false_eq_true, false_or, hpp] at hc
  have htps : erase_all tps = tps := tysEq_eq (hc.elim (·.1) (·.1.2))
  have hor : (∀ t ∈ tps, okTy C t = true) ∨ polyPassed C g = true := hc.imp (·.2) (·.1.1.1)
  have hnb : ∀ t ∈ tps, noBag C.names t = true := fun t ht => hc.elim
    (fun h => by have := h.2 t ht; simp only [okTy, Bool.and_eq_true] at this; exact this.1.1.1) (·.2 t ht)
  have hlen' : itps.length = tparams.length := (ids_fit_exactly_length hlen).symm
  have hte : ∀ t ∈ tps, erase t = t := erase_of_mem_erase_all htps
  have hel' : ∀ t ∈ tps, elemsAt C (bagOf C t) = t := fun t ht => (elemsAt_bagOf_nb hel t (hte t ht) (hnb t ht)).1
  have hmap : (tps.map (bagOf C)).map (elemsAt C) = tps := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id tps]
    exact List.map_congr_left fun t ht => hel' t ht
  have hoa : (okArgs C ((tps.map (bagOf C)).map (elemsAt C)) ||
      polyPassed C g && ((tps.map (bagOf C)).map (elemsAt C)).all (noBag C.names)) = true := by
    rw [hmap]
    rcases hor with hok | hpp
    · rw [show okArgs C tps = true from List.all_eq_true.2 hok, Bool.true_or]
    · rw [hpp, List.all_eq_true.2 hnb, Bool.and_self, Bool.or_true]
  have hq : polyQOk C g (tps.map (bagOf C)) = true := polyQOk_canon hel hfit hP hpf fun i hi => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
    rw [quantOf_bagOf_nb hel (hte t ht) (hnb t ht), hel' t ht]
  have hu : C.sig.sig.unint g (tps.map (bagOf C)) = none := by
    cases h' : C.sig.sig.unint g (tps.map (bagOf C)) with
    | none => rfl
    | some x => obtain ⟨ks'', k''⟩ := x; rw [(polyOk_unint hpo h').1] at hpf; cases hpf
  have hlis : (tps.map (bagOf C)).length = tparams.length := by
    rw [List.length_map, ← htps, ← hkey, length_erase_all, hlen']
  have hsub : instSub C tparams ((tps.map (bagOf C)).map (elemsAt C)) = instSub C tparams itps := by
    rw [hmap, ← htps, ← hkey, instSub_erase]
  refine ⟨tps.map (bagOf C), ?_, elemTys_bagOf hel hel', sigOf_total_gen_of hP hpf hpo hlis hoa hu hq
    (by rw [← polyTotal_eq hP hpf]; exact hpt)⟩
  rw [sigOf_funs_gen_of hP hpf hpo hlis hoa hu hq, hsub]
  have h1 : kindsOf (K_of C) ts = ks.map (instSub C tparams itps).kind := by
    rw [← kindsOf_erase, ht1, kindsOf_erase, kindsOf_subst hel _ _ _ (bagsInL_sound hel _ _ hbp),
      pkinds_kind C _ _ hks, ← e1]
  have h2 : kindOf (K_of C) u = (instSub C tparams itps).kind k := by
    rw [← kindOf_erase, ht2, kindOf_erase, kindOf_subst hel _ _ _ (bagsIn_sound hel _ _ hbr),
      pkind_kind C _ _ hk, ← e2]
  rw [h1, h2]

/-- **`Fit` with functions with type parameters whose bags mention them.** -/
theorem fit_of_polyQ (hel : elemsOk C.plain = true) (hf : fitCheckQ C R0 = true) (hU : UnintDecl C R0)
    {gt : List Inst} (hgt : instances_ok R0.program gt gt = true) :
    Fit C.names (sigOf C) (teOf C) (K_of C) R0.ctors R0.sorts gt [] := by
  simp only [fitCheckQ, Bool.and_eq_true] at hf
  exact fit_of_with hel hf.1.1 (invFit_of hf.2) (callFit_inst hel hf.1.2 hgt)
    (ucallFit_of hU (instDecl_of_all hgt))

/-- **`FitAll` with functions with type parameters whose bags mention them.** -/
theorem fitAll_polyQ (hel : elemsOk C.plain = true) (hf : fitCheckQ C R0 = true) (hU : UnintDecl C R0) :
    FitAll C R0 :=
  fun _ hgt => fit_of_polyQ hel hf hU hgt

theorem fitBase_of_Q (hf : fitCheckQ C R0 = true) : fitBase C R0 = true := by
  simp only [fitCheckQ, Bool.and_eq_true] at hf; exact hf.1.1

/-- `fitCheckP` gives `fitCheckQ`, where the invariants of sorts with type parameters are of `funFitsP`. -/
theorem fitCheckQ_of_P (hf : fitCheckP C R0 = true) : fitCheckQ C R0 = true := by
  simp only [fitCheckP, fitCheckQ, Bool.and_eq_true, List.all_eq_true] at hf ⊢
  refine ⟨⟨hf.1, fun d hd => by simp [funFitsQ, hf.2 d hd]⟩, ?_⟩
  simp only [invsPlainCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  intro e _
  refine .inr fun d hd => ?_
  cases d
  simp [hf.2 _ hd]

end

end Inox.BagInput
