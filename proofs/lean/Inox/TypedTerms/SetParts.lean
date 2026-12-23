/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Clauses
import Inox.Joined.CollGuard
import Inox.Joined.SameTrV

/-!
# The typing of a set from its elements

A set of primitive values is of a type of sets where each of its elements is of the type of the
elements (`setElems_typed`). `SetElems` says so of a term, by the values of its elements in the
model, and holds of the parts of a set: the empty set, a set of one typed element, the union of two
sets of typed elements, a set that a typing symbol says is typed, and a set whose others of one
typed element are so.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

set_option linter.unusedSectionVars false

/-- The kinds of typing symbols whose sets of primitive values are lowered to sets of these. -/
def setSymKind : LK → Bool
  | .mset _ e => e.noFn && kindLe e .any
  | _ => false

theorem setSymKind_noFn {k : LK} (h : setSymKind k = true) : k.noFn = true := by
  cases k <;> simp_all [setSymKind, LK.noFn]

theorem resolve_stripRefs {O : Oracle} (hO : O.Sound) {tenv : List TypeBinding} {p : PK} :
    ∀ {T : Ty}, collPrim (stripRefs T) = some p → erase (O.resolve tenv T) = stripRefs T
  | .RefinementType x U q, h => by
    rw [hO.resolve]
    simp only [erase, stripRefs] at h ⊢
    exact resolve_stripRefs hO h
  | .IntegerType, h | .BooleanType, h | .StringType, h | .BVType _ _, h => by
    simp only [stripRefs] at h ⊢
    rw [resolve_frag (D := []) hO tenv _ (collPrim_frag h).1]
    exact erase_frag (D := []) (collPrim_frag h).1
  | .TupleType _, h | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h | .UnitType, h
  | .CharType, h | .RealType, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h | .PropType, h => by
    simp [stripRefs, collPrim] at h

variable [FunTyping] [FunCodes]

/-- The sets of values of the primitive kind `p`, lowered to themselves, are lowerings at the kind
`k`. -/
def setKind (p : PK) : LK → Bool
  | .mset _ e => Sub p.lk e
  | .any => true
  | _ => false

theorem vk_setKind {K : CMap} {C : Codes} {CT : DCodes} {p : PK} {k : LK} (hk : setKind p k = true)
    {A : Ty} {xs : List Value} (h : ∀ x ∈ xs, p.ofV x) : VK K C k (.SetV A xs) (.SetV A xs) CT := by
  have hs : ∀ {A0 : Option Ty} {e : LK}, Sub p.lk e = true →
      VK K C (.mset A0 e) (.SetV A xs) (.SetV A xs) CT := fun he => by
    simp only [VK]
    exact ⟨fun x hx => ⟨x, hx, vk_sub he (vk_pk.mpr ⟨h x hx, rfl⟩)⟩,
      fun x hx => ⟨x, hx, vk_sub he (vk_pk.mpr ⟨h x hx, rfl⟩)⟩⟩
  cases k <;> simp only [setKind, Bool.false_eq_true] at hk
  · exact vk_sub (k := .mset none p.lk) rfl (hs (by cases p <;> simp [PK.lk, Inox.Lowered.Sub]))
  · exact hs hk

theorem ofV_collPrim {D : List Data} {A : Ty} {p : PK} (h : collPrim A = some p) {v : Value}
    (hv : HasV D v A) : p.ofV v :=
  (collPrim_has (T := fun _ _ => none) (Cd := fun _ _ => False) h hv).2

/-- Primitive values of a type are what their SMT values say. -/
theorem trV_inj_pk {D : List Data} {A : Ty} (h : (collPrim A).isSome = true) {v w : Value}
    (hv : HasV D v A) (hw : HasV D w A) (he : trV D v = trV D w) : v = w := by
  cases A <;> simp only [collPrim, Option.isSome_none, Bool.false_eq_true] at h <;>
    cases v <;> simp only [HasV] at hv <;> cases w <;> simp only [HasV] at hw <;>
    simp only [trV, SmtValue.Numeral.injEq, SmtValue.Boolean.injEq, SmtValue.Binary.injEq,
      SmtValue.Seq.injEq] at he
  · rw [he]
  · rw [he]
  · rw [pack_string_inj (fun c hc => (hv c hc).1) (fun c hc => (hw c hc).1) he]
  · obtain ⟨rfl, rfl, -⟩ := hv
    obtain ⟨rfl, rfl, -⟩ := hw
    rw [he.2]

section
variable {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
include hO hTW

/-- A value of a refinement of a primitive type of the query is a value of that type. -/
theorem hasV_has {D : List Data} {P : Program} {E : Env} {v : Value} {U A : Ty} {p : PK}
    (hp : collPrim A = some p) (hU : stripRefs U = A) (h : O.has_type P E v U = true) :
    HasV D v A :=
  collPrim_hasV hO hp (hU ▸ has_type_stripRefs hO hTW h)

/-- A value of a refinement of a primitive type is a primitive value. -/
theorem ofV_has {P : Program} {E : Env} {v : Value} {U A : Ty} {p : PK} (hp : collPrim A = some p)
    (hU : stripRefs U = A) (h : O.has_type P E v U = true) : p.ofV v :=
  ofV_collPrim (D := []) hp (hasV_has hO hTW hp hU h)
end

variable {D : List Data} {O : Oracle} {P : Program} {M : SmtModel}

/-- The SMT value `s` is that of a value of the type `A` of the query that is of the type `U`. -/
def ElemTyped (D : List Data) (O : Oracle) (P : Program) (E : Env) (U A : Ty) (s : SmtValue) :
    Prop := ∃ x, HasV D x A ∧ trV D x = s ∧ O.has_type P E x U = true

/-- `z` holds a set of values of the type `A` of the query that are of the type `U`. -/
def SetElems (D : List Data) (O : Oracle) (P : Program) (M : SmtModel) (E : Env) (z : SmtTerm)
    (U A : Ty) : Prop :=
  ∃ ws, __smtx_model_eval M z = .Set (setOf (trT D A) ws) ∧ ∀ s ∈ ws, ElemTyped D O P E U A s

theorem elemTyped_ok (hD : DataOk D) {E : Env} {U A : Ty} {ws : List SmtValue}
    (h : ∀ s ∈ ws, ElemTyped D O P E U A s) (uc : SmtUSortDom) :
    ∀ w ∈ ws, __smtx_value_canonical uc w = true ∧ __smtx_typeof_value w = trT D A := by
  intro w hw
  obtain ⟨x, hx, rfl, -⟩ := h w hw
  exact ⟨(agrees_trV hD uc _ _ hx).2, (agrees_trV hD uc _ _ hx).1⟩

theorem setElems_empty {E : Env} {U A : Ty} :
    SetElems D O P M E (.set_empty (trT D A)) U A :=
  ⟨[], eval_set_empty M _, fun _ h => by cases h⟩

theorem setElems_singleton (hD : DataOk D) {E : Env} {U A : Ty} {a : SmtTerm}
    (h : ElemTyped D O P E U A (__smtx_model_eval M a)) :
    SetElems D O P M E (.set_singleton a) U A := by
  have ht := (elemTyped_ok hD (ws := [_]) (by simpa using h) M.usortDom _ (.head _)).2
  refine ⟨[__smtx_model_eval M a], ?_, by simpa using h⟩
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [singleton_eq, ht]

theorem setElems_union (hD : DataOk D) {E : Env} {U A : Ty} {a b : SmtTerm}
    (ha : SetElems D O P M E a U A) (hb : SetElems D O P M E b U A) :
    SetElems D O P M E (.set_union a b) U A := by
  obtain ⟨xs, hx, hxs⟩ := ha
  obtain ⟨ys, hy, hys⟩ := hb
  refine ⟨xs ++ ys, ?_, fun s hs => (List.mem_append.mp hs).elim (hxs s) (hys s)⟩
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [hx, hy]
  exact union_eq M.usortDom _ (elemTyped_ok hD hxs _) (elemTyped_ok hD hys _)

/-- A set is one of typed elements where an element is typed and the others of it are. -/
theorem setElems_rest (hD : DataOk D) {E : Env} {U A : Ty} {z a : SmtTerm}
    (hz : ∃ w, HasV D w (.SetType A) ∧ __smtx_model_eval M z = trV D w)
    (ha : ElemTyped D O P E U A (__smtx_model_eval M a))
    (hr : SetElems D O P M E (.set_minus z (.set_singleton a)) U A) :
    SetElems D O P M E z U A := by
  obtain ⟨w, hw, he⟩ := hz
  obtain ⟨B, xs, rfl, hB, -, hxs⟩ := hasV_set hw
  obtain ⟨ws, hev, hws⟩ := hr
  rw [trV, trVl_eq, hB] at he
  have hok : ∀ w ∈ xs.map (trV D), __smtx_value_canonical M.usortDom w = true ∧
      __smtx_typeof_value w = trT D A := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    exact ⟨(agrees_trV hD M.usortDom _ _ (hxs y hy)).2, (agrees_trV hD M.usortDom _ _ (hxs y hy)).1⟩
  have h1 := elemTyped_ok hD (ws := [__smtx_model_eval M a]) (by simpa using ha) M.usortDom
  rw [__smtx_model_eval.eq_def] at hev
  simp only at hev
  rw [he] at hev
  conv at hev => lhs; arg 2; rw [__smtx_model_eval.eq_def]
  simp only at hev
  rw [singleton_eq, (h1 _ (.head _)).2, minus_eq M.usortDom _ hok h1, SmtValue.Set.injEq] at hev
  have hm := setOf_inj M.usortDom _ (fun w hw => (hok w (List.mem_filter.mp hw).1).1)
    (fun w hw => (elemTyped_ok hD hws _ w hw).1) hev
  refine ⟨_, he, fun s hs => ?_⟩
  by_cases hsa : s = __smtx_model_eval M a
  · rw [hsa]; exact ha
  · exact hws s ((hm s).mp (List.mem_filter.mpr ⟨hs, by simpa using hsa⟩))

section
variable (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
include hO hTW

/-- The elements of a set are typed where the set has the value of a typed set. -/
theorem setElems_of_typed {K : CMap} {C : Codes} {E : Env} {U A : Ty} {p : PK} {z : SmtTerm}
    {k : LK} (hp : collPrim A = some p) (hU : stripRefs U = A) (hk : setSymKind k = true)
    {v v' w : Value} (h : LTyped O P K C E k (.SetType U) v v') (hw : HasV D w (.SetType A))
    (he : __smtx_model_eval M z = trV D w) (hvw : trV D v' = trV D w)
    (hD : DataOk D) : SetElems D O P M E z U A := by
  obtain ⟨b, xs, rfl, -, hxs, -⟩ := (has_type_set hO hTW).mp h.1
  have hprim : ∀ x ∈ xs, p.ofV x := fun x hx => ofV_has hO hTW hp hU (hxs x hx)
  obtain ⟨b', xs', rfl, hsub⟩ : ∃ b' xs', v' = .SetV b' xs' ∧ ∀ x ∈ xs', x ∈ xs := by
    cases k <;> simp only [setSymKind, Bool.false_eq_true, Bool.and_eq_true] at hk
    obtain ⟨b', xs', rfl, -, hm⟩ := vk_set h.2
    refine ⟨b', xs', rfl, fun x' hx' => ?_⟩
    obtain ⟨x, hx, hxx⟩ := hm x' hx'
    rw [vk_prim_eq hxx (isPrim_ofV (hprim x hx)) hk.2]
    exact hx
  obtain ⟨B, ys, rfl, hB, hF, hys⟩ := hasV_set hw
  have hyok : ∀ w ∈ ys.map (trV D), __smtx_value_canonical M.usortDom w = true := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    exact (agrees_trV hD M.usortDom _ _ (hys y hy)).2
  have hxV : ∀ x ∈ xs', HasV D x A := fun x hx =>
    hasV_has hO hTW hp hU (hxs x (hsub x hx))
  rw [trV, trVl_eq, hB] at he
  rw [trV, trVl_eq, trV, trVl_eq, hB, SmtValue.Set.injEq] at hvw
  have hA : trT D (erase b') = trT D A := by
    have h1 := congrArg smt_map_default_leaf hvw
    rw [setOf_leaf, setOf_leaf] at h1
    simpa using h1
  rw [hA] at hvw
  have hxok : ∀ w ∈ xs'.map (trV D), __smtx_value_canonical M.usortDom w = true := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    exact (agrees_trV hD M.usortDom _ _ (hxV y hy)).2
  refine ⟨_, he, fun s hs => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((setOf_inj M.usortDom _ hxok hyok hvw s).mpr hs)
  exact ⟨x, hxV x hx, rfl, hxs x (hsub x hx)⟩

/-- A set of primitive values is of a type of sets where its elements are of the type of the
elements. -/
theorem setElems_typed (hD : DataOk D) {K : CMap} {C : Codes}
    {tenv : List TypeBinding} {bs : List Binding} {U A : Ty} {p : PK}
    {z : SmtTerm} (hp : collPrim A = some p) (hU : stripRefs U = A) {w : Value} (hw : HasV D w (.SetType A))
    (he : __smtx_model_eval M z = trV D w) (h : SetElems D O P M (.Env tenv bs) z U A) :
    ∃ v, __smtx_model_eval M z = trV D v ∧ HasV D v (.SetType A) ∧
      O.has_type P (.Env tenv bs) v (.SetType U) = true ∧
        ∀ k CT, setKind p k = true → VK K C k v v CT := by
  classical
  have hpk : (collPrim A).isSome = true := by rw [hp]; rfl
  obtain ⟨ws, hws, hel⟩ := h
  obtain ⟨B, xs, rfl, hB, hF, hxs⟩ := hasV_set hw
  have hSE : SetEl D A := by simp only [HasV] at hw; exact hw.2.1.2
  have hz := he
  rw [trV, trVl_eq, hB, hws, SmtValue.Set.injEq] at hz
  have hcx : ∀ w ∈ xs.map (trV D), __smtx_value_canonical M.usortDom w = true := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    exact (agrees_trV hD M.usortDom _ _ (hxs y hy)).2
  have hm := setOf_inj M.usortDom _ (fun w hw => (elemTyped_ok hD hel M.usortDom w hw).1) hcx hz
  have hty : ∀ x ∈ xs, O.has_type P (.Env tenv bs) x U = true := by
    intro x hx
    obtain ⟨x', hx', hxe, ht⟩ := hel _ ((hm _).mpr (List.mem_map_of_mem hx))
    rw [← trV_inj_pk hpk hx' (hxs x hx) hxe]
    exact ht
  let ys := dedupTr (fun x => x) xs
  have hsub : ∀ y ∈ ys, y ∈ xs := fun y hy => dedupTr_sub _ hy
  have hAe : erase A = A := erase_frag hF
  have hpy : ∀ y ∈ ys, p.ofV y := fun y hy => ofV_collPrim hp (hxs y (hsub y hy))
  have her : erase (O.resolve tenv U) = A := by
    rw [← hU] at hp ⊢; exact resolve_stripRefs hO hp
  refine ⟨.SetV A ys, ?_, hasV_set_of hF hSE fun y hy => hxs y (hsub y hy),
    (has_type_set hO hTW).mpr ⟨A, ys, rfl, ?_, fun y hy => hty y (hsub y hy), 0, ?_⟩,
    fun _ _ hk => vk_setKind hk hpy⟩
  · rw [he, trV_retag xs hB hF]
    refine (trV_set_eq hD hF hxs fun y hy => hxs y (hsub y hy)).mpr fun s => ?_
    simp only [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := dedupTr_cover (fun x => x) hx
      exact ⟨_, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hsub y hy, rfl⟩
  · simp only [env_types]; rw [her, hAe]
  · rw [distinct_values_pk hO hpy]
    exact congrArg _ (decide_eq_true (by simpa using dedupTr_nodup (fun x => x) xs))

end
end Inox.TypedTerms
