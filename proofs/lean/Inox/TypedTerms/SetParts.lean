/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Clauses
import Inox.Lowered.SetDistinct
import Inox.Joined.SetGuard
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

/-- The kind of the primitive values of a type of the query, but of reals. -/
def pkOf : Ty → Option PK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .BVType s w => some (.bv s w)
  | .StringType => some .str
  | _ => none

/-- The type that a type refines. -/
def primBase : Ty → Ty
  | .RefinementType _ U _ => primBase U
  | T => T

/-- `U` is a primitive type of the query, `A`, or a refinement of it. -/
def primOn (U A : Ty) : Bool := (pkOf A).isSome && tyBeq (primBase U) A

/-- The kinds of sets of the primitive values of `A`, whose lowerings are themselves. -/
def setKind (k : LK) (A : Ty) : Bool :=
  match k with
  | .set (.prim p) | .mset (.prim p) => decide (pkOf A = some p)
  | _ => kindLe k .any

theorem setKind_noFn {k : LK} {A : Ty} (h : setKind k A = true) : k.noFn = true := by
  cases k <;> simp_all [setKind, kindLe, LK.eqB, LK.noFn]

variable [FunTyping] [FunCodes]

theorem ofV_pkOf {D : List Data} {A : Ty} {p : PK} (h : pkOf A = some p) {v : Value}
    (hv : HasV D v A) : p.ofV v := by
  cases A <;> simp only [pkOf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    cases v <;> simp only [HasV] at hv
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨rfl, rfl, -⟩ := hv; exact ⟨_, rfl⟩

theorem isPrim_ofV {p : PK} {v : Value} (h : p.ofV v) : Inox.Encoded.IsPrim v = true := by
  cases p with
  | int => obtain ⟨_, rfl⟩ := h; rfl
  | bool => obtain ⟨_, rfl⟩ := h; rfl
  | real => obtain ⟨_, _, rfl⟩ := h; rfl
  | bv s w => obtain ⟨_, rfl⟩ := h; rfl
  | str => obtain ⟨_, rfl⟩ := h; rfl

/-- Primitive values of a type are what their SMT values say. -/
theorem trV_inj_pk {D : List Data} {A : Ty} (h : (pkOf A).isSome = true) {v w : Value}
    (hv : HasV D v A) (hw : HasV D w A) (he : trV D v = trV D w) : v = w := by
  cases A <;> simp only [pkOf, Option.isSome_none, Bool.false_eq_true] at h <;>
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

theorem has_primBase {P : Program} {E : Env} {v : Value} : ∀ {U : Ty},
    O.has_type P E v U = true → O.has_type P E v (primBase U) = true
  | .RefinementType x U p, h => by
    rw [primBase]
    exact has_primBase ((has_type_ref hO hTW).mp h).1
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by simpa only [primBase] using h

theorem erase_resolve_primBase (tenv : List TypeBinding) : ∀ {U A : Ty}, (pkOf A).isSome = true →
    primBase U = A → erase (O.resolve tenv U) = A
  | .RefinementType x U p, A, hA, h => by
    rw [hO.resolve]
    simp only [erase]
    exact erase_resolve_primBase tenv hA (by simpa only [primBase] using h)
  | .IntegerType, _, _, rfl | .BooleanType, _, _, rfl | .StringType, _, _, rfl
  | .BVType _ _, _, _, rfl => by rw [hO.resolve]; rfl
  | .UnitType, _, hA, rfl | .CharType, _, hA, rfl | .RealType, _, hA, rfl
  | .FPType _ _, _, hA, rfl | .RoundingModeType, _, hA, rfl
  | .TypeParameter _, _, hA, rfl | .TupleType _, _, hA, rfl | .SetType _, _, hA, rfl
  | .BagType _, _, hA, rfl | .MapType _ _, _, hA, rfl
  | .FunctionType _ _, _, hA, rfl | .ADTType _ _, _, hA, rfl | .PiType _ _, _, hA, rfl
  | .SigmaType _ _, _, hA, rfl | .PropType, _, hA, rfl => by simp [primBase, pkOf] at hA

/-- A value of a refinement of a primitive type is a primitive value. -/
theorem ofV_has {P : Program} {E : Env} {v : Value} {U A : Ty} {p : PK} (hp : pkOf A = some p)
    (hU : primBase U = A) (h : O.has_type P E v U = true) : p.ofV v := by
  have h := has_primBase hO hTW h
  rw [hU] at h
  cases A <;> simp only [pkOf, Option.some.injEq, reduceCtorEq] at hp <;> subst hp <;>
    have h := (has_type_prim hO hTW (by simp)).mp h <;> cases v <;>
    simp only [prim_has_type, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨⟨rfl, rfl⟩, -⟩ := h; exact ⟨_, rfl⟩

/-- A value of a refinement of a primitive type of the query is a value of that type. -/
theorem hasV_has {D : List Data} {P : Program} {E : Env} {v : Value} {U A : Ty}
    (hF : FragTy D A) (hp : (pkOf A).isSome = true) (hU : primBase U = A)
    (h : O.has_type P E v U = true) : HasV D v A := by
  have h := has_primBase hO hTW h
  rw [hU] at h
  cases A <;> simp only [pkOf, Option.isSome_none, Bool.false_eq_true] at hp
  case StringType => exact (str_has_type_iff hO).mp h
  all_goals
    have h := (has_type_prim hO hTW (by simp)).mp h
    cases v <;>
      simp only [prim_has_type, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  · trivial
  · trivial
  · simp only [FragTy] at hF
    obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
    rw [pow2_eq (Int.le_of_lt hF)] at h2
    exact ⟨rfl, rfl, hF, h1, h2⟩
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
theorem setElems_of_typed {K : Id → Option Id} {C : Codes} {E : Env} {U A : Ty} {z : SmtTerm}
    {k : LK} (hUA : primOn U A = true) (hk : setKind k A = true) {v v' w : Value}
    (h : LTyped O P K C E k (.SetType U) v v') (hw : HasV D w (.SetType A))
    (he : __smtx_model_eval M z = trV D w) (hvw : trV D v' = trV D w)
    (hD : DataOk D) : SetElems D O P M E z U A := by
  simp only [primOn, Bool.and_eq_true] at hUA
  obtain ⟨hpk, hU⟩ := hUA
  have hU := tyBeq_eq _ _ hU
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hpk
  obtain ⟨b, xs, rfl, -, hxs, -⟩ := (has_type_set hO hTW).mp h.1
  have hprim : ∀ x ∈ xs, p.ofV x := fun x hx => ofV_has hO hTW hp hU (hxs x hx)
  obtain ⟨b', xs', rfl, hsub⟩ : ∃ b' xs', v' = .SetV b' xs' ∧ ∀ x ∈ xs', x ∈ xs := by
    have hv := h.2
    have hr : ∀ {v'}, VR K C (.SetV b xs) v' → ∃ b' xs', v' = .SetV b' xs' ∧ ∀ x ∈ xs', x ∈ xs := by
      intro v' hr
      cases hr with
      | prim hp => simp [Inox.Encoded.IsPrim] at hp
      | set _ _ => exact ⟨_, _, rfl, fun _ h => h⟩
    by_cases hks : ∃ e, k = .set e ∨ k = .mset e
    · obtain ⟨e, b', xs', hke, rfl, -, hm⟩ := vk_set hv hks
      refine ⟨b', xs', rfl, fun x' hx' => ?_⟩
      obtain ⟨x, hx, hxx⟩ := hm x' hx'
      have : VR K C x x' := by
        rcases hke with rfl | rfl <;> (cases e <;> simp only [setKind, kindLe, LK.eqB, Bool.or_self,
          Bool.false_and, Bool.false_eq_true, decide_eq_true_eq] at hk)
        all_goals
          rename_i q
          cases q <;> simpa only [EK.lk, VK] using hxx
      rw [vr_prim this (isPrim_ofV (hprim x hx))]
      exact hx
    · refine hr ?_
      have hk' : kindLe k .any = true := by
        cases k <;> first
          | exact absurd ⟨_, .inl rfl⟩ hks
          | exact absurd ⟨_, .inr rfl⟩ hks
          | exact hk
      exact kindLe_sound hk' hv
  obtain ⟨B, ys, rfl, hB, hF, hys⟩ := hasV_set hw
  have hyok : ∀ w ∈ ys.map (trV D), __smtx_value_canonical M.usortDom w = true := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    exact (agrees_trV hD M.usortDom _ _ (hys y hy)).2
  have hxV : ∀ x ∈ xs', HasV D x A := fun x hx =>
    hasV_has hO hTW hF hpk hU (hxs x (hsub x hx))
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
theorem setElems_typed (hD : DataOk D) {K : Id → Option Id} {C : Codes}
    {tenv : List TypeBinding} {bs : List Binding} {U A : Ty}
    {z : SmtTerm} (hUA : primOn U A = true) {w : Value} (hw : HasV D w (.SetType A))
    (he : __smtx_model_eval M z = trV D w) (h : SetElems D O P M (.Env tenv bs) z U A) :
    ∃ v w', __smtx_model_eval M z = trV D w' ∧ HasV D w' (.SetType A) ∧
      O.has_type P (.Env tenv bs) v (.SetType U) = true ∧ VR K C v w' := by
  classical
  simp only [primOn, Bool.and_eq_true] at hUA
  obtain ⟨hpk, hU⟩ := hUA
  have hU := tyBeq_eq _ _ hU
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hpk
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
  have hpy : ∀ y ∈ ys, p.ofV y := fun y hy => ofV_pkOf hp (hxs y (hsub y hy))
  have her : erase (O.resolve tenv U) = A := erase_resolve_primBase hO hTW tenv hpk hU
  refine ⟨.SetV A ys, .SetV A ys, ?_, hasV_set_of hF hSE fun y hy => hxs y (hsub y hy),
    (has_type_set hO hTW).mpr ⟨A, ys, rfl, ?_, fun y hy => hty y (hsub y hy), 0, ?_⟩,
    VR.set rfl fun y hy => isPrim_ofV (hpy y hy)⟩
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
  · rw [distinct_of_eq hO (κ := fun x => x)
      (fun a ha => pk_noClo (hpy a ha)) fun a ha b hb => value_eq_pk hO (hpy a ha) (hpy b hb)]
    simpa using dedupTr_nodup (fun x => x) xs

end
end Inox.TypedTerms
