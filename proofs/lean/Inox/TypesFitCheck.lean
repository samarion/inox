/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedEncTyping
import Inox.Joined.GTMonoSpec

/-!
# The instances of the encoder's functions

The encoded program checks a value under instances of its functions (`admissible`), which are
monomorphic: `getI` and `invI` are the instances of the encoder's `get` and `inv` at a type of
elements `A`, and `instances_ok` holds of them in a program that defines the encoder's functions
with the parameters and results that the encoder gives them (`HasBagSigs`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-- The instance of `get` at the type of elements `A`. -/
def getI (N : Names) (A : Ty) : Instance :=
  .Instance N.get [A] [.ADTType N.bag [A], A] .IntegerType

/-- The instance of the invariant `inv` of the encoder's datatype at the type of elements `A`. -/
def invI (N : Names) (inv : Id) (A : Ty) : Instance :=
  .Instance inv [A] [.ADTType N.bag [A]] .BooleanType

/-- The program defines the encoder's `get` and `inv` with the parameters and results that the
encoder gives them. -/
def HasBagFns (N : Names) (inv bi : Id) : Program → Prop
  | .Program fs _ _ _ _ _ =>
    lookup_fun fs N.get = .Ok (.FunDef N.get [N.T] [N.b, N.x]
      [.ADTType N.bag [.TypeParameter N.T], .TypeParameter N.T] .IntegerType (getBody N)) ∧
    lookup_fun fs inv = .Ok (.FunDef inv [N.T] [bi] [.ADTType N.bag [.TypeParameter N.T]]
      .BooleanType (invBody N bi))

/-! ## Selectors -/

theorem selector_types_all {s sel : Id} {sub : List Param} {T : Ty} :
    ∀ {cs : List Constructor}, (∀ c fs, Constructor.Constructor c s fs ∈ cs → ∀ t,
      field_type sel fs = some t → erase (subst_type sub t) = T) →
    ∀ u ∈ selector_types cs s sub sel, u = T
  | [], _, u, hu => by simp [selector_types] at hu
  | .Constructor c s2 fs :: cs, h, u, hu => by
    have ih := selector_types_all (cs := cs) (fun c' fs' hm => h c' fs' (List.mem_cons_of_mem _ hm))
    simp only [selector_types] at hu
    split at hu
    · rename_i hs; subst hs
      split at hu
      · rename_i t ht
        rcases List.mem_cons.1 hu with rfl | hu
        · exact h c fs List.mem_cons_self t ht
        · exact ih u hu
      · exact ih u hu
    · exact ih u hu

theorem selector_types_ne {s sel : Id} {sub : List Param} {c : Id} {fs : List Param} {t : Ty} :
    ∀ {cs : List Constructor}, Constructor.Constructor c s fs ∈ cs → field_type sel fs = some t →
    selector_types cs s sub sel ≠ []
  | [], hm, _ => by simp at hm
  | .Constructor c2 s2 fs2 :: cs, hm, ht => by
    simp only [selector_types]
    rcases List.mem_cons.1 hm with h | hm
    · simp only [Constructor.Constructor.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [ht]
    · have := selector_types_ne (sub := sub) hm ht
      split
      · split <;> simp_all
      · exact this

theorem all_same_of {t : Ty} : ∀ {ts : List Ty}, (∀ u ∈ ts, u = t) → all_same_type t ts = true
  | [], _ => rfl
  | u :: ts, h => by
    simp only [all_same_type, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h u List.mem_cons_self, all_same_of fun v hv => h v (List.mem_cons_of_mem _ hv)⟩

/-- A selector of a sort, whose constructors that have it give it the type `T`. -/
theorem selector_type_of {cs : List Constructor} {ss : List ADTSort} {s sel : Id} {tps : List Ty}
    {T : Ty} {id : Id} {tparams : List Id} {inv eq : Option Id}
    (hl : lookup_sort ss s = .Ok (.Sort id tparams inv eq))
    (h : ∀ c fs, Constructor.Constructor c s fs ∈ cs → ∀ t,
      field_type sel fs = some t → erase (subst_type (zip_params tparams tps) t) = T)
    {c : Id} {fs : List Param} {t : Ty} (hm : Constructor.Constructor c s fs ∈ cs)
    (ht : field_type sel fs = some t) :
    selector_type cs ss s tps sel = some T := by
  have hall := selector_types_all h
  have hne := selector_types_ne (sub := zip_params tparams tps) hm ht
  simp only [selector_type, hl]
  rcases hq : selector_types cs s (zip_params tparams tps) sel with _ | ⟨u, rest⟩
  · exact absurd hq hne
  · rw [hq] at hall
    have hu := hall u List.mem_cons_self
    subst hu
    simp [all_same_of fun v hv => hall v (List.mem_cons_of_mem _ hv)]

/-! ## The encoder's datatype -/

/-- The names of the fields of the encoder's constructors are distinct across constructors. -/
def FieldsApart (N : Names) : Prop :=
  N.key ≠ N.op ∧ N.key ≠ N.left ∧ N.key ≠ N.right ∧ N.value ≠ N.op ∧ N.value ≠ N.left ∧
    N.value ≠ N.right

/-- The selectors of the encoder's datatype, at every type of elements. -/
def BagSels (N : Names) (cs : List Constructor) (ss : List ADTSort) : Prop :=
  ∀ A, erase A = A →
    selector_type cs ss N.bag [A] N.left = some (.ADTType N.bag [A]) ∧
    selector_type cs ss N.bag [A] N.right = some (.ADTType N.bag [A]) ∧
    selector_type cs ss N.bag [A] N.op = some .IntegerType ∧
    selector_type cs ss N.bag [A] N.key = some A ∧
    selector_type cs ss N.bag [A] N.value = some .IntegerType

/-- The constructors of the encoder's datatype `bag` are `node`, `elem` and `leaf`. -/
def BagCtors (N : Names) (cs : List Constructor) : Prop :=
  ∀ c fs, Constructor.Constructor c N.bag fs ∈ cs →
    (c = N.node ∧ fs = [.Param N.op .IntegerType, .Param N.left (.ADTType N.bag [.TypeParameter N.T]),
      .Param N.right (.ADTType N.bag [.TypeParameter N.T])]) ∨
    (c = N.elem ∧ fs = [.Param N.key (.TypeParameter N.T), .Param N.value .IntegerType]) ∨
    (c = N.leaf ∧ fs = [])

section
variable {N : Names} {inv bi : Id} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Instance}

theorem lookup_ctor_mem : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d s fs :: cs, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ctor_mem h)

theorem bag_selector' (hN : N.Distinct) (hP : HasBags N (.Program fs cs ss is eqv ft))
    (hS : HasSort N inv bi (.Program fs cs ss is eqv ft)) (hB : BagCtors N cs) (hD : FieldsApart N)
    {A : Ty} (hA : erase A = A) :
    selector_type cs ss N.bag [A] N.left = some (.ADTType N.bag [A]) ∧
    selector_type cs ss N.bag [A] N.right = some (.ADTType N.bag [A]) ∧
    selector_type cs ss N.bag [A] N.op = some .IntegerType ∧
    selector_type cs ss N.bag [A] N.key = some A ∧
    selector_type cs ss N.bag [A] N.value = some .IntegerType := by
  obtain ⟨_, hnode, helem⟩ := hP
  obtain ⟨_, hbag, _⟩ := hS
  have mn := lookup_ctor_mem hnode
  have me := lookup_ctor_mem helem
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hD
  have hT : erase (subst_type (zip_params [N.T] [A]) (.TypeParameter N.T)) = A := by
    simp [subst_type, zip_params, ctx_type, hA]
  have hBT : erase (subst_type (zip_params [N.T] [A]) (.ADTType N.bag [.TypeParameter N.T])) =
      .ADTType N.bag [A] := by
    simp [subst_type, subst_types, zip_params, ctx_type, erase_all, hA]
  refine ⟨selector_type_of hbag ?_ mn (t := .ADTType N.bag [.TypeParameter N.T])
      (by simp [field_type, hN.op_left]),
    selector_type_of hbag ?_ mn (t := .ADTType N.bag [.TypeParameter N.T])
      (by simp [field_type, hN.op_right, hN.left_right]),
    selector_type_of hbag ?_ mn (t := .IntegerType) (by simp [field_type]),
    selector_type_of hbag ?_ me (t := .TypeParameter N.T) (by simp [field_type]),
    selector_type_of hbag ?_ me (t := .IntegerType) (by simp [field_type, hN.key_value])⟩ <;>
  · intro c fs hm t ht
    rcases hB c fs hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [field_type, hN.op_left, hN.op_right, hN.left_right, hN.key_value, Ne.symm hN.op_left,
        Ne.symm hN.op_right, Ne.symm hN.left_right, Ne.symm hN.key_value, d1, d2, d3, d4, d5, d6,
        Ne.symm d1, Ne.symm d2, Ne.symm d3, Ne.symm d4, Ne.symm d5, Ne.symm d6, dite_true, dite_false,
        reduceCtorEq, Option.some.injEq] at ht
    subst ht; first | exact hT | exact hBT | rfl

/-- The selectors of the encoder's datatype at the type of elements `A`. -/
theorem bag_selector (hN : N.Distinct) (hP : HasBags N (.Program fs cs ss is eqv ft))
    (hS : HasSort N inv bi (.Program fs cs ss is eqv ft)) (hB : BagCtors N cs) (hD : FieldsApart N) :
    BagSels N cs ss := by
  intro A hA
  exact bag_selector' hN hP hS hB hD hA

end

section
variable {N : Names} {inv bi : Id} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Instance}

theorem getBody_typed (hN : N.Distinct) (hP : HasBags N (.Program fs cs ss is eqv ft))
    (hsel : BagSels N cs ss) {A : Ty} (hA : erase A = A)
    (hg : find_instance gt N.get [A] = some (getI N A)) :
    type_of (.Program fs cs ss is eqv ft) gt [.Param N.T A] [.Param N.b (.ADTType N.bag [A]), .Param N.x A]
      (getBody N) = some .IntegerType := by
  obtain ⟨_, hnode, helem⟩ := hP
  obtain ⟨hl, hr, ho, hk, hv⟩ := hsel A hA
  simp [getBody, type_of, type_of_list, ctx_type, erase_type, Ne.symm hN.b_x, hN.b_v1,
    hN.b_v2, hN.x_v1, hN.v1_v2, hl, hr, ho, hk, hv, subst_types, subst_type, erase_all, hA, hg, getI,
    erase, is_error, is_type, scalar_type, scalar_2, all_boolean, boolean_of]

theorem invBody_typed (hP : HasBags N (.Program fs cs ss is eqv ft))
    (hsel : BagSels N cs ss) {A : Ty} (hA : erase A = A) :
    type_of (.Program fs cs ss is eqv ft) gt [.Param N.T A] [.Param bi (.ADTType N.bag [A])]
      (invBody N bi) = some .BooleanType := by
  obtain ⟨_, hnode, helem⟩ := hP
  obtain ⟨hl, hr, ho, hk, hv⟩ := hsel A hA
  simp [invBody, type_of, type_of_list, ctx_type, erase_type, hv, erase, erase_all, hA, all_boolean,
    scalar_2, boolean_of, scalar_type]

theorem getI_ok (hN : N.Distinct) (hP : HasBags N (.Program fs cs ss is eqv ft))
    (hsel : BagSels N cs ss) (hF : HasBagFns N inv bi (.Program fs cs ss is eqv ft)) {A : Ty} (hA : erase A = A)
    (hg : find_instance gt N.get [A] = some (getI N A)) :
    instances_ok (.Program fs cs ss is eqv ft) gt [getI N A] = true := by
  have ht := getBody_typed hN hP hsel hA hg
  simp [getI, instances_ok, hF.1, ids_fit_exactly, subst_types, subst_type, zip_params, ctx_type,
    erase_all, erase, hA, is_type, ht]

theorem invI_ok (hP : HasBags N (.Program fs cs ss is eqv ft)) (hsel : BagSels N cs ss)
    (hF : HasBagFns N inv bi (.Program fs cs ss is eqv ft)) {A : Ty} (hA : erase A = A) :
    instances_ok (.Program fs cs ss is eqv ft) gt [invI N inv A] = true := by
  have ht := invBody_typed (gt := gt) (bi := bi) hP hsel hA
  simp [invI, instances_ok, hF.2, ids_fit_exactly, subst_types, subst_type, zip_params, ctx_type,
    erase_all, erase, hA, is_type, ht]

end

end Inox.Encoded
