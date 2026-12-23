/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedEncTyping
import Inox.Joined.GTMonoSpec
import Inox.Joined.GTCombine
import Inox.Joined.Admissible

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

/-- The parts of a program. -/
def progFuns : Program → List FunDef | .Program fs _ _ _ _ _ => fs
def progCtors : Program → List Constructor | .Program _ cs _ _ _ _ => cs
def progSorts : Program → List ADTSort | .Program _ _ ss _ _ _ => ss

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

/-! ## Substitutions without type parameters -/

mutual
theorem erase_subst_nil : ∀ t : Ty, erase (subst_type [] t) = erase t
  | .TypeParameter x => by simp [subst_type, ctx_type]
  | .BagType t => by simp only [subst_type, erase, erase_subst_nil t]
  | .TupleType ts => by simp only [subst_type, erase, erase_substs_nil ts]
  | .SetType t => by simp only [subst_type, erase, erase_subst_nil t]
  | .MapType k v => by simp only [subst_type, erase, erase_subst_nil k, erase_subst_nil v]
  | .FunctionType ts t => by simp only [subst_type, erase, erase_substs_nil ts, erase_subst_nil t]
  | .ADTType _ ts => by simp only [subst_type, erase, erase_substs_nil ts]
  | .RefinementType _ t _ => by simp only [subst_type, erase, erase_subst_nil t]
  | .PiType ps t => by simp only [subst_type, erase, erase_substp_nil ps, erase_subst_nil t]
  | .SigmaType ps t => by
    simp only [subst_type, erase, erase_all_append, erase_substp_nil ps, erase_all, erase_subst_nil t]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => by simp [subst_type]
theorem erase_substs_nil : ∀ ts : List Ty, erase_all (subst_types [] ts) = erase_all ts
  | [] => rfl
  | t :: ts => by simp only [subst_types, erase_all, erase_subst_nil t, erase_substs_nil ts]
theorem erase_substp_nil : ∀ ps : List Param, erase_all (subst_params [] ps) = erase_params ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [subst_params, erase_all, erase_params, erase_subst_nil t, erase_substp_nil ps]
end

/-! ## Instances -/

theorem find_instance_mem {g : Id} {tps : List Ty} : ∀ {gt : List Instance} {i : Instance},
    find_instance gt g tps = some i → i ∈ gt ∧ ∃ us ts u, i = .Instance g us ts u ∧ erase_all us = tps
  | [], _, h => by simp [find_instance] at h
  | .Instance h us ts u :: gt, i, hf => by
    simp only [find_instance] at hf
    split at hf
    · rename_i hc; cases hf; obtain ⟨rfl, rfl⟩ := hc
      exact ⟨List.mem_cons_self, us, ts, u, rfl, rfl⟩
    · obtain ⟨hm, rest⟩ := find_instance_mem hf
      exact ⟨List.mem_cons_of_mem _ hm, rest⟩

/-- An instance that a list of instances that `instances_ok` accepts finds for a function without
type parameters has the erased types of the function. -/
theorem found_types {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Instance}
    (hok : instances_ok (.Program fs cs ss is eqv ft) gt gt = true) {g : Id} {tps : List Ty}
    {nm : Id} {itps ts : List Ty} {u : Ty}
    (hf : find_instance gt g tps = some (.Instance nm itps ts u))
    {nm' : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun fs g = .Ok (.FunDef nm' tparams ids pts r body)) :
    erase_all ts = erase_all (subst_types (zip_params tparams tps) pts) ∧
      erase u = erase (subst_type (zip_params tparams tps) r) := by
  obtain ⟨hm, us, ts', u', he, hus⟩ := find_instance_mem hf
  simp only [Instance.Instance.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  have := Inox.Joined.inst_types (Inox.Joined.instances_ok_mem hok _ hm) hl
  subst hus
  rw [this.1, this.2, Inox.Joined.erase_all_subst_types_zip tparams (erase_all_erase_all _).symm,
    Inox.Joined.erase_subst_type_zip tparams (erase_all_erase_all _).symm]
  exact ⟨rfl, rfl⟩

/-! ## What the typing of encodings needs of the two programs -/

/-- The encoding of a constructor: its fields of the encoded types. -/
def encCtor (N : Names) : Constructor → Constructor
  | .Constructor c s fs => .Constructor c s (encParams N fs)

theorem field_type_enc (N : Names) (sel : Id) : ∀ fs : List Param,
    field_type sel (encParams N fs) = (field_type sel fs).map (encTy N)
  | [] => rfl
  | .Param f t :: fs => by
    simp only [encParams, field_type]
    split <;> simp [field_type_enc N sel fs]

/-- What the typing of the encodings of the input `R0` (functions `fs`, constructors `cs`, sorts
`ss`) needs of the encoded program `Re` (`fs'`, `cs'`, `ss'`), without the instances: the
constructors and sorts of the input are those of the encoded program, of the encoded fields; the
encoder's datatypes and functions are defined as the encoder does; the elements of bags in the
fields and results of the input have an equality; the functions of the input have no type
parameters, and those of the same names in the encoded program have the encoded types; and the
encoded program's functions without type parameters type check under the instances `G0`. -/
structure ProgFit (N : Names) (inv bi eq : Id) (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) (fs' : List FunDef) (cs' : List Constructor) (ss' : List ADTSort)
    (is2 : List Interpretation) (eqv2 : FunctionEquality) (ft2 : FunctionTypes) : Prop where
  ctor : ∀ c k, lookup_ctor cs c = .Ok k → lookup_ctor (cs') c = .Ok (encCtor N k)
  ctorSort : ∀ c d s fl, lookup_ctor cs c = .Ok (.Constructor d s fl) → ∃ srt, lookup_sort ss s = .Ok srt
  sort : ∀ s srt, lookup_sort ss s = .Ok srt → lookup_sort (ss') s = .Ok srt
  sortCtors : ∀ s srt, lookup_sort ss s = .Ok srt → ∀ c fl, Constructor.Constructor c s fl ∈ cs' →
    ∃ fl0, Constructor.Constructor c s fl0 ∈ cs ∧ fl = encParams N fl0
  sortCtors' : ∀ c s fl, Constructor.Constructor c s fl ∈ cs →
    Constructor.Constructor c s (encParams N fl) ∈ cs'
  eqSorts : ∀ s, mem_id s (eq_sorts cs ss) = true → mem_id s (eq_sorts (cs') (ss')) = true
  bagEq : mem_id N.bag (eq_sorts (cs') (ss')) = true
  bagCtors : BagCtors N (cs')
  wrapCtors : ∀ c fl, Constructor.Constructor c N.wbag fl ∈ cs' →
    c = N.wrap ∧ fl = [.Param N.tree (.ADTType N.bag [.TypeParameter N.T])]
  apart : FieldsApart N
  distinct : N.Distinct
  bags : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2)
  bagSort : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2)
  wrap : HasWrap N eq (.Program fs' cs' ss' is2 eqv2 ft2)
  bagFns : HasBagFns N inv bi (.Program fs' cs' ss' is2 eqv2 ft2)
  fieldsEq : ∀ c s fl, Constructor.Constructor c s fl ∈ cs → ∀ x t, Param.Param x t ∈ fl →
    bagsEq ss (eq_sorts cs ss) t = true
  funs : ∀ g nm tparams ids pts r body, lookup_fun fs g = .Ok (.FunDef nm tparams ids pts r body) →
    tparams = [] ∧ bagsEq ss (eq_sorts cs ss) (erase r) = true ∧
    ∃ nm' ids' pts' r' body', lookup_fun (fs') g = .Ok (.FunDef nm' [] ids' pts' r' body') ∧
      erase_all pts' = encTys N (erase_all pts) ∧ erase r' = encTy N (erase r)

theorem field_type_mem {sel : Id} {t : Ty} : ∀ {fs : List Param}, field_type sel fs = some t →
    Param.Param sel t ∈ fs
  | [], h => by simp [field_type] at h
  | .Param f u :: fs, h => by
    simp only [field_type] at h
    split at h
    · rename_i hf; cases h; subst hf; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (field_type_mem h)

theorem selector_types_mem {s sel : Id} {sub : List Param} {u : Ty} : ∀ {cs : List Constructor},
    u ∈ selector_types cs s sub sel →
    ∃ c fs t, Constructor.Constructor c s fs ∈ cs ∧ field_type sel fs = some t ∧ u = erase (subst_type sub t)
  | [], h => by simp [selector_types] at h
  | .Constructor c s2 fs :: cs, h => by
    simp only [selector_types] at h
    have lift : ∀ {c' : Id} {fs' : List Param}, Constructor.Constructor c' s fs' ∈ cs →
        Constructor.Constructor c' s fs' ∈ Constructor.Constructor c s2 fs :: cs :=
      fun hm => List.mem_cons_of_mem _ hm
    split at h
    · rename_i hs; subst hs
      split at h
      · rename_i t ht
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨c, fs, t, List.mem_cons_self, ht, rfl⟩
        · obtain ⟨c', fs', t', hm, h1, h2⟩ := selector_types_mem h
          exact ⟨c', fs', t', lift hm, h1, h2⟩
      · obtain ⟨c', fs', t', hm, h1, h2⟩ := selector_types_mem h
        exact ⟨c', fs', t', lift hm, h1, h2⟩
    · obtain ⟨c', fs', t', hm, h1, h2⟩ := selector_types_mem h
      exact ⟨c', fs', t', lift hm, h1, h2⟩

theorem mem_selector_types {s sel : Id} {sub : List Param} {c : Id} {fs : List Param} {t : Ty} :
    ∀ {cs : List Constructor}, Constructor.Constructor c s fs ∈ cs → field_type sel fs = some t →
    erase (subst_type sub t) ∈ selector_types cs s sub sel
  | [], hm, _ => by simp at hm
  | .Constructor c2 s2 fs2 :: cs, hm, ht => by
    simp only [selector_types]
    rcases List.mem_cons.1 hm with h | hm
    · simp only [Constructor.Constructor.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [ht]
    · have := mem_selector_types (sub := sub) hm ht
      split
      · split <;> simp_all
      · exact this

theorem all_same_mem {t : Ty} : ∀ {ts : List Ty}, all_same_type t ts = true → ∀ u ∈ ts, u = t
  | [], _, u, hu => by simp at hu
  | v :: ts, h, u, hu => by
    simp only [all_same_type, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact all_same_mem h.2 u hu

/-- What `selector_type` gives: the type of the selector in every constructor of the sort that
has it, of which there is one. -/
theorem selector_type_inv {cs : List Constructor} {ss : List ADTSort} {s sel : Id} {tps : List Ty}
    {T : Ty} (h : selector_type cs ss s tps sel = some T) :
    ∃ id tparams inv eq, lookup_sort ss s = .Ok (.Sort id tparams inv eq) ∧
      (∀ c fs, Constructor.Constructor c s fs ∈ cs → ∀ t,
        field_type sel fs = some t → erase (subst_type (zip_params tparams tps) t) = T) ∧
      ∃ c fs t, Constructor.Constructor c s fs ∈ cs ∧ field_type sel fs = some t ∧
        T = erase (subst_type (zip_params tparams tps) t) := by
  unfold selector_type at h
  split at h
  · rename_i id tparams inv eq hl
    split at h
    · rename_i u0 rest hq
      split at h
      · rename_i hall
        cases h
        have hall' := all_same_mem hall
        refine ⟨id, tparams, inv, eq, hl, fun c fs hm t ht => ?_, ?_⟩
        · have hu : erase (subst_type (zip_params tparams tps) t) ∈
              selector_types cs s (zip_params tparams tps) sel := mem_selector_types hm ht
          rw [hq] at hu
          rcases List.mem_cons.1 hu with h | h
          · exact h
          · exact hall' _ h
        · have : T ∈ selector_types cs s (zip_params tparams tps) sel := by rw [hq]; exact List.mem_cons_self
          obtain ⟨c, fs, t, hm, ht, he⟩ := selector_types_mem this
          exact ⟨c, fs, t, hm, ht, he⟩
      · cases h
    · cases h
  · cases h

theorem found_fun {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Instance}
    (hok : instances_ok (.Program fs cs ss is eqv ft) gt gt = true) {g : Id} {tps : List Ty}
    {i : Instance} (hf : find_instance gt g tps = some i) :
    ∃ nm tparams ids pts r body, lookup_fun fs g = .Ok (.FunDef nm tparams ids pts r body) := by
  obtain ⟨hm, us, ts, u, rfl, -⟩ := find_instance_mem hf
  have h := Inox.Joined.instances_ok_mem hok _ hm
  simp only [instances_ok, Bool.and_true] at h
  split at h
  · rename_i nm tparams ids pts r body hl
    exact ⟨nm, tparams, ids, pts, r, body, hl⟩
  · cases h

section Fit
variable {N : Names} {K : EncCfg} {inv bi eq : Id} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}
  {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort} {is2 : List Interpretation}
  {eqv2 : FunctionEquality} {ft2 : FunctionTypes} {gt gt' : List Instance} {U : Ty → Prop}

/-- The instances of the input and the encoded instances, at a function of the input. -/
theorem call_types (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2)
    (hgt : instances_ok (.Program fs cs ss is' eqv ft) gt gt = true)
    (hgt' : instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) gt' gt' = true)
    {g : Id} {tps tps' : List Ty} {nm : Id} {itps ts : List Ty} {u : Ty}
    (hf : find_instance gt g tps = some (.Instance nm itps ts u))
    {nm' : Id} {itps' ts' : List Ty} {u' : Ty}
    (hf' : find_instance gt' g tps' = some (.Instance nm' itps' ts' u')) :
    erase_all ts' = encTys N (erase_all ts) ∧ erase u' = encTy N (erase u) ∧
      bagsEq ss (eq_sorts cs ss) (erase u) = true := by
  obtain ⟨nm0, tparams, ids, pts, r, body, hl⟩ := found_fun hgt hf
  obtain ⟨rfl, heq, nm1, ids', pts', r', body', hl', hp, hr⟩ := hF.funs g _ _ _ _ _ _ hl
  have e := found_types hgt hf hl
  have e' := found_types hgt' hf' hl'
  simp only [zip_params, erase_substs_nil, erase_subst_nil] at e e'
  rw [e.1, e.2, e'.1, e'.2]
  exact ⟨hp, hr, heq⟩

theorem typesFit_of (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2)
    (hgt : instances_ok (.Program fs cs ss is' eqv ft) gt gt = true)
    (hgt' : instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) gt' gt' = true)
    (hcall : ∀ g tps i, find_instance gt g tps = some i →
      ∃ i', find_instance gt' g (encTys N tps) = some i')
    (hget : ∀ T, U T → ∃ i, find_instance gt' N.get [T] = some i)
    (hinv : ∀ T, U T → ∃ i, find_instance gt' inv [T] = some i)
    (hKe : ∀ t, erase t = t → erase (K.elemTy t) = t)
    (hKr : ∀ base, Refines (K.elemTy base) base)
    (hKf : ∀ x e, K.fresh e = x → occurs_free x e = false) :
    TypesFit N K cs ss cs' ss' gt gt' [] U where
  ctor := by
    intro c s h
    simp only [ctor_sort] at h ⊢
    split at h
    · rename_i d s0 fl hl
      cases h
      rw [hF.ctor c _ hl]; rfl
    · cases h
  fields := by
    intro c s tps fts _ h
    simp only [field_types] at h ⊢
    split at h
    · rename_i d s2 fl hl
      rw [hF.ctor c _ hl]
      split at h
      · rename_i id tparams i e hs
        rw [hF.sort s _ hs]
        simp only [encCtor]
        split at h
        · rename_i h2; cases h; subst h2
          simp [param_types_encParams, ← encParams_zip, subst_encTys]
        · cases h
      · cases h
    · cases h
  inv := by
    intro c s tps _ h
    simp only [invariant_ok] at h ⊢
    split at h
    · rename_i id tparams i e hs
      rw [hF.sort s _ hs]
      cases i with
      | none => rfl
      | some f =>
        simp only at h ⊢
        cases hfi : find_instance gt f tps with
        | none => simp [hfi] at h
        | some inst =>
          obtain ⟨nm, itps, ts, r⟩ := inst
          obtain ⟨⟨nm', itps', ts', r'⟩, hfi'⟩ := hcall f tps _ hfi
          obtain ⟨e1, e2, -⟩ := call_types hF hgt hgt' hfi hfi'
          simp only [hfi, hfi', Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          rw [e1, e2, h.1, h.2]
          simp [encTy, encTys]
    · cases h
  sel := by
    intro s tps sel T h
    obtain ⟨id, tparams, i, e, hl, hall, c, fl, t, hm, ht, rfl⟩ := selector_type_inv h
    have hl' := hF.sort s _ hl
    refine selector_type_of hl' (fun c' fl' hm' t' ht' => ?_) (hF.sortCtors' c s fl hm)
      (t := encTy N t) (by rw [field_type_enc, ht]; rfl)
    obtain ⟨fl0, hm0, rfl⟩ := hF.sortCtors s _ hl c' fl' hm'
    rw [field_type_enc] at ht'
    cases ht0 : field_type sel fl0 with
    | none => simp [ht0] at ht'
    | some t0 =>
      simp only [ht0, Option.map_some, Option.some.injEq] at ht'
      subst ht'
      rw [← encParams_zip, erase_subst_enc, hall c' fl0 hm0 t0 ht0, hall c fl hm t ht]
  ctorEq := by
    intro c s h
    simp only [ctor_sort] at h
    split at h
    · rename_i d s0 fl hl
      cases h
      obtain ⟨srt, hs⟩ := hF.ctorSort c _ _ _ hl
      simp only [sort_has_equality, hs, hF.sort _ _ hs]
    · cases h
  hasEq := by
    intro s h
    simp only [sort_has_equality] at h ⊢
    split at h
    · rename_i id tparams i e hs
      rw [hF.sort s _ hs]; exact h
    · cases h
  eqSorts := hF.eqSorts
  arity := by
    intro s ts h
    rw [arity_congr _ _ (encTys_len N ts)]
    simp only [sort_arity_fits] at h ⊢
    split at h
    · rename_i id tparams i e hs
      rw [hF.sort s _ hs]; exact h
    · cases h
  call := by
    intro g tps nm itps ts u hf
    obtain ⟨⟨nm', itps', ts', u'⟩, hf'⟩ := hcall g tps _ hf
    obtain ⟨e1, e2, -⟩ := call_types hF hgt hgt' hf hf'
    exact ⟨nm', itps', ts', u', hf', e1, e2⟩
  selEq := by
    intro s tps sel T h hb
    obtain ⟨id, tparams, i, e, hl, -, c, fl, t, hm, ht, rfl⟩ := selector_type_inv h
    refine bagsEq_erase _ (bagsEq_subst (fun x u hx => bagsEqs_of_mem hb (ctx_type_zip_mem hx)) _ ?_)
    exact hF.fieldsEq c s fl hm sel t (field_type_mem ht)
  callEq := by
    intro g tps nm itps ts u hf
    obtain ⟨nm0, tparams, ids, pts, r, body, hl⟩ := found_fun hgt hf
    obtain ⟨rfl, heq, -⟩ := hF.funs g _ _ _ _ _ _ hl
    have e := found_types hgt hf hl
    simp only [zip_params, erase_subst_nil] at e
    rw [e.2]; exact heq
  subEq := by intro x u h; simp [ctx_type] at h
  treeSel := by
    intro t ht
    have hW := hF.wrap
    simp only [HasWrap] at hW
    obtain ⟨hwrap, hwbag⟩ := hW
    refine selector_type_of hwbag (fun c fl hm t' ht' => ?_) (lookup_ctor_mem hwrap)
      (t := .ADTType N.bag [.TypeParameter N.T]) (by simp [field_type])
    obtain ⟨rfl, rfl⟩ := hF.wrapCtors c fl hm
    simp only [field_type, dite_true, Option.some.injEq] at ht'
    subst ht'
    simp [subst_type, subst_types, zip_params, ctx_type, erase_all, erase_enc, ht]
  treeInv := by
    intro t ht _ hU
    have hS := hF.bagSort
    simp only [HasSort] at hS
    obtain ⟨_, hbag, _⟩ := hS
    obtain ⟨⟨nm, itps, ts, r⟩, hfi⟩ := hinv _ hU
    have hfn := hF.bagFns
    simp only [HasBagFns] at hfn
    have e := found_types hgt' hfi hfn.2
    simp only [invariant_ok, hbag, hfi, Bool.and_eq_true, decide_eq_true_eq]
    rw [e.1, e.2]
    simp [subst_type, subst_types, zip_params, ctx_type, erase, erase_all, erase_enc, ht]
  treeSort := hF.bagEq
  get := by
    intro t ht _ hU
    obtain ⟨⟨nm, itps, ts, r⟩, hfi⟩ := hget _ hU
    have hfn := hF.bagFns
    simp only [HasBagFns] at hfn
    have e := found_types hgt' hfi hfn.1
    refine ⟨nm, itps, ts, r, hfi, ?_, ?_⟩
    · rw [e.1]; simp [subst_type, subst_types, zip_params, ctx_type, erase, erase_all, erase_enc, ht]
    · rw [e.2]; simp [subst_type]
  elemOp := by
    intro t ht _
    rw [erase_subst_nil]; exact hKe t ht
  elemLit := hKr
  fresh := hKf

end Fit

end Inox.Encoded
