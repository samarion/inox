/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AdmissibleIff
public import Inox.Joined.GTCombine
public import Inox.Joined.LamInstances
public import Inox.Joined.LinkCodes
public import Inox.Joined.TypingGraphTy
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Instances of uninterpreted functions

A checker doesn't have the interpretations of the uninterpreted functions of the input, which a model
gives. It reads the calls of these functions at the types that the input declares, as `lamGtU` does. In a
model whose interpretations are of the types of their functions (`InputRead.InterpsTyped`), the body of
each interpretation type checks with instances of the functions that it calls. These instances and those
of the checker make one list that `instances-ok` accepts (`instsOf_ok`), in which the functions that the
checker reads have the same types.
-/

namespace Inox.Joined

open Inox.Semantics

/-- Each instance of the list is one that `instances-ok` accepts with some instances. -/
def EachOk (P : Program) (gt : List Instance) : Prop := ∀ i ∈ gt, ∃ gt0, instances_ok P gt0 [i] = true

theorem eachOk_of_ok {P : Program} {gt : List Instance} (h : instances_ok P gt gt = true) : EachOk P gt :=
  fun i hi => ⟨gt, instances_ok_mem h i hi⟩

theorem eachOk_append {P : Program} {gt1 gt2 : List Instance} (h1 : EachOk P gt1) (h2 : EachOk P gt2) :
    EachOk P (gt1 ++ gt2) := fun i hi => (List.mem_append.mp hi).elim (h1 i) (h2 i)

theorem declTys_of_ok {P : Program} {gt : List Instance} {g : Callee} {tps ts : List Ty} {u : Ty}
    (hc : instances_ok P gt [.Instance g tps ts u] = true) : ∃ d, declTys P g tps = some d := by
  cases P with
  | Program fs cs ss is eqs x =>
  simp only [instances_ok, Bool.and_true] at hc
  cases g <;> simp only [declTys] at hc ⊢ <;> split at hc
  · next h => exact ⟨_, by rw [h]⟩
  · cases hc
  · next h => exact ⟨_, by rw [h]⟩
  · cases hc

/-- `instAgree_shadow`, for instances that are accepted one by one. -/
theorem instAgree_shadow_each {P : Program} {gt1 gt2 : List Instance} (h1 : EachOk P gt1)
    (h2 : EachOk P gt2) : InstAgree (instL gt2) (instL (gt1 ++ gt2)) := by
  intro g tps Ts U h
  rw [instL_append]
  obtain ⟨⟨g2, us, Ts2, U2⟩, hq, hg, hus, hTU⟩ := findInst_some h
  simp only at hg hus hTU
  cases hTU; subst hg
  unfold findInst at h ⊢
  rw [List.find?_append]
  cases hf : (instL gt1).find? (fun q => q.1 == g2 && ebeqs (erase_all q.2.1) tps) with
  | none => simp only [Option.none_or]; exact ⟨Ts, U, h, rfl, rfl⟩
  | some q' =>
    obtain ⟨g1, us1, Ts1, U1⟩ := q'
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, hus1⟩ := hp
    replace hus1 := ebeqs_sound hus1
    have hm1 := List.mem_of_find?_eq_some hf
    refine ⟨Ts1, U1, by simp, ?_⟩
    obtain ⟨i1, hi1, he1⟩ := List.mem_map.mp hm1
    obtain ⟨i2, hi2, he2⟩ := List.mem_map.mp hq
    obtain ⟨a1, b1, c1, d1⟩ := i1
    obtain ⟨a2, b2, c2, d2⟩ := i2
    simp only [Prod.mk.injEq] at he1 he2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he2
    obtain ⟨g1, k1⟩ := h1 _ hi1
    obtain ⟨g2, k2⟩ := h2 _ hi2
    obtain ⟨⟨tparams, pts, r⟩, hl⟩ := declTys_of_ok k1
    have hu := hus1.trans hus.symm
    obtain ⟨e1, e2⟩ := inst_types k1 hl
    obtain ⟨e3, e4⟩ := inst_types k2 ((declTys_erase hu).symm.trans hl)
    rw [e1, e3, e2, e4, erase_all_subst_types_zip tparams hu, erase_subst_type_zip tparams hu]
    exact ⟨rfl, rfl⟩

/-- Instances that are each accepted with a list that `instances-ok` accepts are accepted with one such
list. -/
theorem combine_each {P : Program} : ∀ l : List Instance,
    (∀ i ∈ l, ∃ gt, instances_ok P gt gt = true ∧ instances_ok P gt [i] = true) →
    ∃ gt, instances_ok P gt gt = true ∧ ∀ i ∈ l, instances_ok P gt [i] = true
  | [], _ => ⟨[], by simp [instances_ok], fun _ h => by cases h⟩
  | i :: l, h => by
    obtain ⟨gt1, h1, k1⟩ := h i (.head _)
    obtain ⟨gt2, h2, k2⟩ := combine_each l fun j hj => h j (.tail _ hj)
    refine ⟨gt1 ++ gt2, instances_ok_append h1 h2 (funsOk_of_ok h1), fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact instances_ok_mono (by rw [instL_append]; exact instAgree_append _ _) _ k1
    · exact instances_ok_mono (instAgree_shadow h1 h2 (funsOk_of_ok h1)) _ (k2 j hj)

theorem fit_of_types : ∀ (ps : List Param) {Ts : List Ty}, erase_all (param_types ps) = Ts →
    ids_fit_exactly (param_ids ps) Ts = true
  | [], _, h => by subst h; rfl
  | .Param _ _ :: ps, _, h => by
    subst h
    simp only [param_types, erase_all, param_ids, ids_fit_exactly]
    exact fit_of_types ps rfl

theorem erase_all_subst_none (Ts : List Ty) : erase_all (subst_types [] Ts) = erase_all Ts := by
  rw [subst_types_map]; exact esubsts_none Ts

theorem erase_subst_none (T : Ty) : erase (subst_type [] T) = erase T := by
  rw [subst_type_eq]; exact (congrArg erase (esubst_none T)).trans (erase_erase T)

theorem append_params_nil : ∀ ps : List Param, append_params ps [] = ps
  | [] => rfl
  | _ :: ps => by simp only [append_params, append_params_nil ps]

/-- The body of a closure in the empty environment that the semantics admits at the type `T` type checks
where its parameters are of the types of those of `T`, at the type of the result, with instances that
`instances-ok` accepts. -/
theorem body_of_admissible {O : Oracle} {P : Program} {T : Ty} {ps : List Param} {b : Expr}
    {Ts : List Ty} {U : Ty} (hT : erase T = .FunctionType Ts U)
    (h : admissible O P T (.ClosureV ps b (.Env [] [])) = true) :
    erase_all (param_types ps) = Ts ∧ ∃ gt, instances_ok P gt gt = true ∧
      type_of P gt [] (zip_params (param_ids ps) Ts) b = some U := by
  simp only [admissible, decide_eq_true_eq] at h
  obtain ⟨gt, hg⟩ := h
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hgt, hc⟩ := hg
  have hE := erase_erase T
  rw [hT] at hc hE
  simp only [erase, Ty.FunctionType.injEq] at hE
  simp only [value_checks, value_type, captured_ctx, env_subst, append_params_nil] at hc
  split at hc
  rotate_left
  · cases hc
  rename_i ft hft
  split at hft
  rotate_left
  · cases hft
  rename_i u hu
  cases hft
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [erase, Ty.FunctionType.injEq, erase_all_erase_all,
    erase_all_subst_none, hE] at hc hu
  obtain ⟨⟨h1, h2⟩, -⟩ := hc
  rw [h1] at hu
  refine ⟨h1, gt, hgt, ?_⟩
  obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
  rw [hu]
  rw [type_of_eq fs cs ss is eqs x gt _ b (Nat.lt_succ_self _)] at hu
  rw [← h2, tcE_erased' hu]

/-- The semantics admits a value that Inox gives a type of function values. -/
theorem admissible_of_has_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {vars : List Binding} {T : Ty} {v : Value} (hT : isArrow T = true)
    (h : O.has_type P (.Env [] vars) v T = true) : admissible O P T v = true := by
  cases T <;> simp [isArrow] at hT
  all_goals
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true] at h
      have ha := h.2.2
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_empty hO] at ha
      exact admissible_of_admitted ha
    | _ => simp at h

/-- Where interpretations are of the types of their functions, the instance of an uninterpreted function at
the types that the input declares is accepted, with instances of the functions that its interpretation
calls. -/
theorem unint_inst {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {f : Id} {T : Ty} (hf : (f, [], T) ∈ R.unintTys) {ts : List Ty} {u : Ty}
    (hT : erase T = .FunctionType ts u) : ∃ gt, instances_ok R.program gt gt = true ∧
      instances_ok R.program gt [.Instance (.Uninterpreted f) [] ts u] = true := by
  obtain ⟨ps0, b0, pts0, rt0, hm0⟩ := hit.2.1 f T hf
  obtain ⟨i, hl⟩ := lookup_interpretation_some hm0
  obtain ⟨hm, ps, b, pts, rt, rfl⟩ := lookup_interpretation_mem hl
  obtain ⟨hd, -, hty, -⟩ := hit.2.2 f [] T hf [] ps b pts rt hm rfl
  simp only [List.zip_nil_left, tyAt_nil] at hd hty
  have hE := erase_erase T
  rw [DeclaredAt, hT] at hd
  rw [hT] at hE
  simp only [erase, Ty.FunctionType.injEq] at hE hd
  have hfn : isFnTy T = true := by rw [← isFnTy_erase_eq, hT]; rfl
  obtain ⟨⟨harr, -⟩, -⟩ := has_type_fn_clo hO hTW hfn hty
  have hadm := admissible_of_has_type hO hTW harr (has_type_base hO hTW T hty)
  obtain ⟨h1, gt, hgt, hV⟩ := body_of_admissible ((erase_baseTy T).symm.trans hT) hadm
  have hfit := fit_of_types _ h1
  rw [param_ids_interpParams] at hV hfit
  refine ⟨gt, hgt, ?_⟩
  simp only [instances_ok, InputRead.program, erase_all, hl, instance_body_ok, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, erase_all_subst_none, erase_subst_none]
  refine ⟨⟨hfit, hE.1.trans hd.1, hE.2.trans hd.2⟩, ?_⟩
  simp only [InputRead.program] at hV
  rw [hV]
  simp only [is_type, hE.2, decide_true]

/-- **The instances that a checker reads without interpretations** (`InstsOf`) are among those that
`instances-ok` accepts in a model whose interpretations are of the types of their functions. -/
theorem instsOf_ok {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {gt : List Instance} (h : InstsOf R gt gt) :
    ∃ gt', instances_ok R.program gt' gt' = true ∧ InstAgree (instL gt) (instL gt') := by
  let isU : Instance → Bool := fun
    | .Instance (.Uninterpreted _) _ _ _ => true
    | _ => false
  obtain ⟨gtU, hU, kU⟩ := combine_each (P := R.program) (gt.filter isU) fun i hi => by
    obtain ⟨hi, hu⟩ := List.mem_filter.mp hi
    have := h i hi
    obtain ⟨g, tps, ts, u⟩ := i
    cases g with
    | Defined g => cases hu
    | Uninterpreted f =>
      obtain ⟨rfl, T, hf, hT⟩ := this
      exact unint_inst hO hTW hit hf hT
  have key : ∀ i ∈ gt, instances_ok R.program gt [i] = true ∨ instances_ok R.program gtU [i] = true := by
    intro i hi
    have := h i hi
    obtain ⟨g, tps, ts, u⟩ := i
    cases g with
    | Defined g => exact .inl this
    | Uninterpreted f => exact .inr (kU _ (List.mem_filter.mpr ⟨hi, rfl⟩))
  have he : EachOk R.program gt := fun i hi => (key i hi).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have hA : InstAgree (instL gt) (instL (gt ++ gtU)) := by
    rw [instL_append]; exact instAgree_append _ _
  have hB := instAgree_shadow_each he (eachOk_of_ok hU)
  refine ⟨gt ++ gtU, instances_ok_of_mem fun i hi => ?_, hA⟩
  rcases List.mem_append.mp hi with hi | hi
  · exact (key i hi).elim (instances_ok_mono hA _) (instances_ok_mono hB _)
  · exact instances_ok_mono hB _ (instances_ok_mem hU i hi)

theorem erase_all_map_esubst (σ : Id → Option Ty) : ∀ ts : List Ty,
    erase_all (ts.map (esubst σ)) = erase_all (Inox.Local.tsubsts σ (erase_all ts))
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, erase_all, Inox.Local.tsubsts, erase_all_map_esubst σ ts, esubst]

/-- `InstsOf` accepts the instances of `gtOfU`, with the types that the input declares. -/
theorem gtOfU_insts (R : InputRead) (e : Expr) : ∃ gt : List Instance,
    instL gt = gtOfU R.unintTys R.funs R.ctors R.sorts e ∧ InstsOf R gt gt := by
  suffices keep : ∀ (n : Nat) (GT : List (Callee × List Ty × List Ty × Ty)), ∃ gt : List Instance,
      instL gt = tcGtKeep R.unintTys R.funs R.ctors R.sorts n GT ∧ InstsOf R gt gt from keep _ _
  intro n
  induction n with
  | zero => exact fun _ => ⟨[], rfl, fun _ h => by cases h⟩
  | succ n ih =>
    intro GT
    unfold tcGtKeep
    split
    swap
    · exact ih _
    next h =>
    have hL : instL (GT.map fun (g, tps, ts, u) => Instance.Instance g tps ts u) = GT := by
      simp [instL, List.map_map, Function.comp_def]
    refine ⟨_, hL, fun i hi => ?_⟩
    obtain ⟨⟨g, tps, ts, u⟩, hq, rfl⟩ := List.mem_map.mp hi
    have := List.all_eq_true.mp h _ hq
    cases g with
    | Uninterpreted f =>
      simp only [tcGtOne, declaredBy, Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true, beq_iff_eq] at this
      obtain ⟨rfl, ⟨g, tparams, T⟩, hm, ⟨rfl, rfl⟩, hT⟩ := this
      exact ⟨rfl, T, hm, ebeq_sound hT⟩
    | Defined g =>
      refine instances_ok_of_gtOkB ?_
      simp only [tcGtOne] at this
      simp only [gtOkB, InputRead.program, List.all_cons, List.all_nil, Bool.and_true]
      split at this
      swap
      · cases this
      next nm tparams ids pts r body hl =>
      simp only [Bool.and_eq_true, beq_iff_eq, etysEq, etyEq] at this
      obtain ⟨⟨⟨hlen, hts⟩, hu⟩, hty⟩ := this
      simp only [hl, hL, ctxL_zip, subst_types_eq, subst_type_eq, ← erase_all_map_esubst,
        Bool.and_eq_true]
      exact ⟨⟨⟨ids_fit_exactly_of_length hlen, hts⟩, hu⟩, hty⟩

/-- The instances that the steps of simplifications read are among some that Inox accepts, in a model
whose interpretations are of the types of their functions. -/
theorem stepGt_sub {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (e : Expr) : GTSub R.program (R.stepGt e) := by
  obtain ⟨gt, hL, h⟩ := gtOfU_insts R e
  obtain ⟨gt', h1, h2⟩ := instsOf_ok hO hTW hit h
  exact ⟨_, gtOk_of_instances_ok h1, by rw [InputRead.stepGt, ← hL]; exact h2⟩

end Inox.Joined
