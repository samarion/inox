/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedEncTyping
import Inox.DeclaredTypes
import Inox.EncPure
import Inox.Joined.GTMonoSpec
import Inox.Joined.Stuck
import Inox.Joined.GTCombine
import Inox.Joined.InstOk

/-!
# What the two programs give the typing of encodings

`enc_typed` takes the encoded program's constructors, sorts and instances as hypotheses
(`TypesFit`). Here they come from finite conditions on the input and the encoded program
(`ProgFit`), which a check can decide, and from instances of the encoded program built for the
instances of the input (`value_insts`): instances are monomorphic, so the encoder's `get` and `inv`
have instances (`getI`, `invI`) at the types of elements that an encoding uses only (`bagIs`), whose
bodies type check (`getBody_typed`, `invBody_typed`); the functions of the input, which have no
type parameters, have the instances of `G0`, which `ProgFit` asks `instances_ok` to accept, at the
encoded type arguments (`copyI`). `enc_typed_insts` puts them together.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-- The instance of `get` at the type of elements `A`. -/
def getI (N : Names) (A : Ty) : Instance :=
  .Instance N.get [A] [A, .ADTType N.bag [A]] .IntegerType

/-- The instance of the invariant `inv` of the encoder's datatype at the type of elements `A`. -/
def invI (N : Names) (inv : Id) (A : Ty) : Instance :=
  .Instance inv [A] [.ADTType N.bag [A]] .BooleanType

/-- The program defines the encoder's `get` and `inv` with the parameters and results that the
encoder gives them. -/
def HasBagFns (N : Names) (inv bi : Id) : Program → Prop
  | .Program fs _ _ _ _ _ =>
    lookup_fun fs N.get = .Ok (.FunDef N.get [N.T] [N.x, N.b]
      [.TypeParameter N.T, .ADTType N.bag [.TypeParameter N.T]] .IntegerType (getBody N)) ∧
    lookup_fun fs inv = .Ok (.FunDef inv [N.T] [bi] [.ADTType N.bag [.TypeParameter N.T]]
      .BooleanType (invBody N bi))

/-- The program defines the encoder's `equals` on the trees `b1` and `b2` and its `sameOn` on the
trees `keys`, `c1` and `c2`, with the parameters and results that the encoder gives them. -/
def HasEqFns (N : Names) (eq b1 b2 same keys c1 c2 : Id) : Program → Prop
  | .Program fs _ _ _ _ _ =>
    lookup_fun fs eq = .Ok (.FunDef eq [N.T] [b1, b2]
      [.ADTType N.bag [.TypeParameter N.T], .ADTType N.bag [.TypeParameter N.T]] .BooleanType
      (equalsBody N same b1 b2)) ∧
    lookup_fun fs same = .Ok (.FunDef same [N.T] [keys, c1, c2]
      [.ADTType N.bag [.TypeParameter N.T], .ADTType N.bag [.TypeParameter N.T],
        .ADTType N.bag [.TypeParameter N.T]] .BooleanType (sameBody N same keys c1 c2))

/-- The names of `equals`, `sameOn` and their parameters are apart from each other and from `get`
and `inv`. -/
structure EqNames (N : Names) (inv eq b1 b2 same keys c1 c2 : Id) : Prop where
  b12 : b1 ≠ b2
  k1 : keys ≠ c1
  k2 : keys ≠ c2
  c12 : c1 ≠ c2
  sg : same ≠ N.get
  eg : eq ≠ N.get
  se : same ≠ eq
  ei : eq ≠ inv
  si : same ≠ inv

/-- The instance of `equals` at the type of elements `A`. -/
def eqI (N : Names) (eq : Id) (A : Ty) : Instance :=
  .Instance eq [A] [.ADTType N.bag [A], .ADTType N.bag [A]] .BooleanType

/-- The instance of `sameOn` at the type of elements `A`. -/
def sameI (N : Names) (same : Id) (A : Ty) : Instance :=
  .Instance same [A] [.ADTType N.bag [A], .ADTType N.bag [A], .ADTType N.bag [A]] .BooleanType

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
    (hl : lookup_sort ss s = .Ok (.Sort id tparams inv eq)) (ha : same_arity tparams tps = true)
    (h : ∀ c fs, Constructor.Constructor c s fs ∈ cs → ∀ t,
      field_type sel fs = some t → erase (subst_type (zip_params tparams tps) t) = T)
    {c : Id} {fs : List Param} {t : Ty} (hm : Constructor.Constructor c s fs ∈ cs)
    (ht : field_type sel fs = some t) :
    selector_type cs ss s tps sel = some T := by
  have hall := selector_types_all h
  have hne := selector_types_ne (sub := zip_params tparams tps) hm ht
  simp only [selector_type, hl, ha, dite_true]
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
  refine ⟨selector_type_of hbag rfl ?_ mn (t := .ADTType N.bag [.TypeParameter N.T])
      (by simp [field_type, hN.op_left]),
    selector_type_of hbag rfl ?_ mn (t := .ADTType N.bag [.TypeParameter N.T])
      (by simp [field_type, hN.op_right, hN.left_right]),
    selector_type_of hbag rfl ?_ mn (t := .IntegerType) (by simp [field_type]),
    selector_type_of hbag rfl ?_ me (t := .TypeParameter N.T) (by simp [field_type]),
    selector_type_of hbag rfl ?_ me (t := .IntegerType) (by simp [field_type, hN.key_value])⟩ <;>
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
    (hc : comparable_type (comparable_sorts cs ss) A = true)
    (hg : find_instance gt N.get [A] = some (getI N A)) :
    type_of (.Program fs cs ss is eqv ft) gt [.Param N.T A] [.Param N.x A, .Param N.b (.ADTType N.bag [A])]
      (getBody N) = some .IntegerType := by
  obtain ⟨_, hnode, helem⟩ := hP
  obtain ⟨hl, hr, ho, hk, hv⟩ := hsel A hA
  simp [getBody, type_of, type_of_list, ctx_type, erase_type, hN.b_x, hN.b_v1,
    hN.b_v2, hN.x_v1, hN.v1_v2, hl, hr, ho, hk, hv, subst_types, subst_type, erase_all, hA, hg, getI,
    erase, is_error, is_type, scalar_type, scalar_2, boolean_of, comparing, hc,
    comparable_type, all_boolean]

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
    (hd : declared_type ss A = true)
    (hc : comparable_type (comparable_sorts cs ss) A = true)
    (hg : find_instance gt N.get [A] = some (getI N A)) :
    instances_ok (.Program fs cs ss is eqv ft) gt [getI N A] = true := by
  have ht := getBody_typed hN hP hsel hA hc hg
  simp [getI, instances_ok, hF.1, ids_fit_exactly, subst_types, subst_type, zip_params, ctx_type,
    erase_all, erase, hA, is_type, ht, program_sorts, declared_types, hd]

theorem invI_ok (hP : HasBags N (.Program fs cs ss is eqv ft)) (hsel : BagSels N cs ss)
    (hF : HasBagFns N inv bi (.Program fs cs ss is eqv ft)) {A : Ty} (hA : erase A = A)
    (hd : declared_type ss A = true) :
    instances_ok (.Program fs cs ss is eqv ft) gt [invI N inv A] = true := by
  have ht := invBody_typed (gt := gt) (bi := bi) hP hsel hA
  simp [invI, instances_ok, hF.2, ids_fit_exactly, subst_types, subst_type, zip_params, ctx_type,
    erase_all, erase, hA, is_type, ht, program_sorts, declared_types, hd]

theorem sameBody_typed (hsel : BagSels N cs ss)
    {same keys c1 c2 : Id} (hk1 : keys ≠ c1) (hk2 : keys ≠ c2) (h12 : c1 ≠ c2) {A : Ty}
    (hA : erase A = A) (hs : find_instance gt same [A] = some (sameI N same A))
    (hg : find_instance gt N.get [A] = some (getI N A)) :
    type_of (.Program fs cs ss is eqv ft) gt [.Param N.T A]
      [.Param keys (.ADTType N.bag [A]), .Param c1 (.ADTType N.bag [A]), .Param c2 (.ADTType N.bag [A])]
      (sameBody N same keys c1 c2) = some .BooleanType := by
  obtain ⟨hl, hr, -, hk, -⟩ := hsel A hA
  simp [sameBody, type_of, type_of_list, ctx_type, erase_type, Ne.symm hk1,
    Ne.symm hk2, Ne.symm h12, hl, hr, hk, subst_types, subst_type, erase_all, hA, hs, hg,
    sameI, getI, erase, is_error, is_type, all_boolean, comparing, comparable_type]

theorem equalsBody_typed {same b1 b2 : Id} (h12 : b1 ≠ b2) {A : Ty} (hA : erase A = A)
    (hs : find_instance gt same [A] = some (sameI N same A)) :
    type_of (.Program fs cs ss is eqv ft) gt [.Param N.T A]
      [.Param b1 (.ADTType N.bag [A]), .Param b2 (.ADTType N.bag [A])]
      (equalsBody N same b1 b2) = some .BooleanType := by
  simp [equalsBody, type_of, type_of_list, ctx_type, erase_type, Ne.symm h12, subst_types,
    subst_type, erase_all, hA, hs, sameI, erase, all_boolean]

theorem sameI_ok (hsel : BagSels N cs ss)
    {eq b1 b2 same keys c1 c2 : Id} (hE : HasEqFns N eq b1 b2 same keys c1 c2 (.Program fs cs ss is eqv ft))
    (hk1 : keys ≠ c1) (hk2 : keys ≠ c2) (h12 : c1 ≠ c2) {A : Ty} (hA : erase A = A)
    (hd : declared_type ss A = true)
    (hs : find_instance gt same [A] = some (sameI N same A))
    (hg : find_instance gt N.get [A] = some (getI N A)) :
    instances_ok (.Program fs cs ss is eqv ft) gt [sameI N same A] = true := by
  have ht := sameBody_typed (fs := fs) (is := is) (eqv := eqv) (ft := ft) hsel hk1 hk2 h12 hA hs hg
  simp [sameI, instances_ok, hE.2, ids_fit_exactly, subst_types, subst_type, zip_params, ctx_type,
    erase_all, erase, hA, is_type, ht, program_sorts, declared_types, hd]

theorem eqI_ok {eq b1 b2 same keys c1 c2 : Id}
    (hE : HasEqFns N eq b1 b2 same keys c1 c2 (.Program fs cs ss is eqv ft)) (h12 : b1 ≠ b2) {A : Ty}
    (hA : erase A = A)
    (hd : declared_type ss A = true) (hs : find_instance gt same [A] = some (sameI N same A)) :
    instances_ok (.Program fs cs ss is eqv ft) gt [eqI N eq A] = true := by
  have ht := equalsBody_typed (gt := gt) (fs := fs) (cs := cs) (ss := ss) (is := is) (eqv := eqv)
    (ft := ft) (N := N) h12 hA hs
  simp [eqI, instances_ok, hE.1, ids_fit_exactly, subst_types, subst_type, zip_params, ctx_type,
    erase_all, erase, hA, is_type, ht, program_sorts, declared_types, hd]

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
  eqSorts : ∀ s, mem_id s (eq_sorts cs ss true) = true → mem_id s (eq_sorts cs' ss' true) = true
  cmpSorts : ∀ s, mem_id s (comparable_sorts cs ss) = true → mem_id s (comparable_sorts cs' ss') = true
  cmpBag : mem_id N.wbag (comparable_sorts cs' ss') = true
  eqCmp : ∀ s, mem_id s (eq_sorts cs ss true) = true → mem_id s (comparable_sorts cs ss) = true
  eqOwn : ∀ s n ps i e, lookup_sort ss s = .Ok (.Sort n ps i (some e)) →
    ps = [] ∧ mem_id s (comparable_sorts cs ss) = true
  foSorts : ∀ s, sort_has_equality ss s = false → mem_id s (fo_sorts cs ss) = true →
    sort_has_equality ss' s = false ∧ mem_id s (fo_sorts cs' ss') = true
  bagEq : mem_id N.bag (eq_sorts cs' ss' true) = true
  bagCtors : BagCtors N (cs')
  wrapCtors : ∀ c fl, Constructor.Constructor c N.wbag fl ∈ cs' →
    c = N.wrap ∧ fl = [.Param N.tree (.ADTType N.bag [.TypeParameter N.T])]
  apart : FieldsApart N
  distinct : N.Distinct
  bags : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2)
  bagSort : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2)
  wrap : HasWrap N eq (.Program fs' cs' ss' is2 eqv2 ft2)
  bagFns : HasBagFns N inv bi (.Program fs' cs' ss' is2 eqv2 ft2)
  funs : ∀ g nm tparams ids pts r body, lookup_fun fs g = .Ok (.FunDef nm tparams ids pts r body) →
    tparams = [] ∧
    ∃ nm' ids' pts' r' body', lookup_fun (fs') g = .Ok (.FunDef nm' [] ids' pts' r' body') ∧
      erase_all pts' = encTys N (erase_all pts) ∧ erase r' = encTy N (erase r)
  getInv : N.get ≠ inv
  /-- The encoder's `equals` and `sameOn`. -/
  eqFns : ∃ b1 b2 same keys c1 c2, EqNames N inv eq b1 b2 same keys c1 c2 ∧
    HasEqFns N eq b1 b2 same keys c1 c2 (.Program fs' cs' ss' is2 eqv2 ft2)
  /-- Instances of the encoded program's functions, that `instances_ok` accepts, among which one of each
  function of the input that can have an instance. -/
  g0 : ∃ G0 : List Instance, instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) G0 G0 = true ∧
    ∀ g d, lookup_fun fs g = .Ok d → (∃ us ts u, Instance.Instance g us ts u ∈ G0) ∨
      ∃ n, g ∈ Inox.Joined.stuckFns fs cs ss n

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
    ∃ id tparams inv eq, lookup_sort ss s = .Ok (.Sort id tparams inv eq) ∧ same_arity tparams tps = true ∧
      (∀ c fs, Constructor.Constructor c s fs ∈ cs → ∀ t,
        field_type sel fs = some t → erase (subst_type (zip_params tparams tps) t) = T) ∧
      ∃ c fs t, Constructor.Constructor c s fs ∈ cs ∧ field_type sel fs = some t ∧
        T = erase (subst_type (zip_params tparams tps) t) := by
  unfold selector_type at h
  split at h
  · rename_i id tparams inv eq hl
    split at h
    · rename_i ha
      split at h
      · rename_i u0 rest hq
        split at h
        · rename_i hall
          cases h
          have hall' := all_same_mem hall
          refine ⟨id, tparams, inv, eq, hl, ha, fun c fs hm t ht => ?_, ?_⟩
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
    erase_all ts' = encTys N (erase_all ts) ∧ erase u' = encTy N (erase u) := by
  obtain ⟨nm0, tparams, ids, pts, r, body, hl⟩ := found_fun hgt hf
  obtain ⟨rfl, nm1, ids', pts', r', body', hl', hp, hr⟩ := hF.funs g _ _ _ _ _ _ hl
  have e := found_types hgt hf hl
  have e' := found_types hgt' hf' hl'
  simp only [zip_params, erase_substs_nil, erase_subst_nil] at e e'
  rw [e.1, e.2, e'.1, e'.2]
  exact ⟨hp, hr⟩

/-- The field types of the constructors of the input, in the encoded program, at the encoded type
arguments. -/
theorem ProgFit.fieldsEnc (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) {c s : Id}
    {tps fts : List Ty} (h : field_types cs ss s tps c = some fts) :
    field_types cs' ss' s (encTys N tps) c = some (encTys N fts) := by
  simp only [field_types] at h ⊢
  split at h
  · rename_i d s2 fl hl
    rw [hF.ctor c _ hl]
    split at h
    · rename_i id tparams i e hs
      rw [hF.sort s _ hs]
      simp only [encCtor]
      split at h
      · rename_i h2; cases h; obtain ⟨rfl, ha⟩ := h2
        simp [same_arity_encTys, ha, param_types_encParams, ← encParams_zip, subst_encTys]
      · cases h
    · cases h
  · cases h

theorem erase_tps_of_find {gt : List Instance} {g : Id} {tps : List Ty} {i : Instance}
    (h : find_instance gt g tps = some i) : erase_all tps = tps := by
  obtain ⟨-, us, ts, u, -, hus⟩ := find_instance_mem h
  rw [← hus, erase_all_erase_all]

/-- `equality_ok` holds at the erased type arguments. -/
theorem equality_ok_erase {ss : List ADTSort} {gt : List Instance} {s : Id} {tps fts : List Ty}
    (h : equality_ok ss gt s tps fts = true) : equality_ok ss gt s (erase_all tps) fts = true := by
  simp only [equality_ok] at h ⊢
  split at h
  · rename_i e _
    cases e with
    | none => rfl
    | some f =>
      simp only at h ⊢
      cases hfi : find_instance gt f tps with
      | none => simp [hfi] at h
      | some j => rw [erase_tps_of_find hfi]; exact h
  · cases h

/-- The custom equality of a sort of the input has an instance at the encoded types. -/
theorem equality_ok_enc (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2)
    (hgt : instances_ok (.Program fs cs ss is' eqv ft) gt gt = true)
    (hgt' : instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) gt' gt' = true)
    (hcall : ∀ g tps i, find_instance gt g tps = some i →
      ∃ i', find_instance gt' g (encTys N tps) = some i')
    {s : Id} {tps fts fts' : List Ty} (hfe : erase_all fts' = encTys N (erase_all fts))
    (h : equality_ok ss gt s tps fts = true) : equality_ok ss' gt' s (encTys N tps) fts' = true := by
  simp only [equality_ok] at h ⊢
  split at h
  · rename_i id tparams i e hs
    rw [hF.sort s _ hs]
    cases e with
    | none => rfl
    | some f =>
      simp only at h ⊢
      cases hfi : find_instance gt f tps with
      | none => simp [hfi] at h
      | some inst =>
        obtain ⟨nm, itps, ts, r⟩ := inst
        obtain ⟨⟨nm', itps', ts', r'⟩, hfi'⟩ := hcall f tps _ hfi
        obtain ⟨e1, e2⟩ := call_types hF hgt hgt' hfi hfi'
        simp only [hfi, hfi', Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        rw [e1, e2, h.1, h.2, hfe, encTys_append]
        simp [encTy]
  · cases h

/-- The wrapper's sort has its equality at a type whose `equals` instance is the encoder's. -/
theorem wrap_equality_ok (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) {T : Ty}
    (ht : erase T = T) (h : find_instance gt' eq [T] = some (eqI N eq T)) :
    equality_ok ss' gt' N.wbag [T] [.ADTType N.bag [T]] = true := by
  obtain ⟨-, hwbag⟩ := hF.wrap
  simp [equality_ok, hwbag, h, eqI, erase, erase_all, append_types, ht]

/-- The encodings of the types of elements of bags, whose values hold no functions, can be
compared in the encoded program. -/
theorem ProgFit.cmpEnc (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) {t : Ty}
    (hq : eq_type ss (eq_sorts cs ss true) true t = true) (hd : declared_type ss' (encTy N t) = true) :
    comparable_type (comparable_sorts cs' ss') (encTy N t) = true :=
  comparable_encTy hF.cmpBag hF.cmpSorts t (comparable_of_eq hF.sort hF.eqOwn hF.eqCmp t hq hd)

theorem typesFit_of (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2)
    (hgt : instances_ok (.Program fs cs ss is' eqv ft) gt gt = true)
    (hgt' : instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) gt' gt' = true)
    (hcall : ∀ g tps i, find_instance gt g tps = some i →
      ∃ i', find_instance gt' g (encTys N tps) = some i')
    (hUd : ∀ T, U T → declared_type ss' T = true)
    (hget : ∀ T, U T → comparable_type (comparable_sorts cs' ss') T = true →
      ∃ i, find_instance gt' N.get [T] = some i)
    (hinv : ∀ T, U T → comparable_type (comparable_sorts cs' ss') T = true →
      ∃ i, find_instance gt' inv [T] = some i)
    (heq : ∀ T, U T → comparable_type (comparable_sorts cs' ss') T = true →
      find_instance gt' eq [T] = some (eqI N eq T))
    (hKe : ∀ t, erase t = t → erase (K.elemTy t) = t)
    (hKr : ∀ base, Refines (K.elemTy base) base)
    (hKf : ∀ x e, K.fresh e = x → occurs_free x e = false)
    (hKm : ∀ f, K.merge = some f → ∀ k v, erase k = k → erase v = v →
      ∃ nm itps ts u, find_instance gt' f (encTys N (erase_all (subst_types [] [k, v]))) =
        some (.Instance nm itps ts u) ∧
        erase_all ts = [.SetType (encTy N k), .MapType (encTy N k) (encTy N v),
          .MapType (encTy N k) (encTy N v)] ∧ erase u = .MapType (encTy N k) (encTy N v)) :
    TypesFit N K cs ss cs' ss' gt gt' [] U where
  merge := hKm
  ctor := by
    intro c s h
    simp only [ctor_sort] at h ⊢
    split at h
    · rename_i d s0 fl hl
      cases h
      rw [hF.ctor c _ hl]; rfl
    · cases h
  fields := fun c s tps fts _ h => hF.fieldsEnc h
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
          obtain ⟨e1, e2⟩ := call_types hF hgt hgt' hfi hfi'
          simp only [hfi, hfi', Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          rw [e1, e2, h.1, h.2]
          simp [encTy, encTys]
    · cases h
  eqOkC := fun _ _ _ _ _ h => equality_ok_enc hF hgt hgt' hcall (erase_all_enc N _) h
  sel := by
    intro s tps sel T h
    obtain ⟨id, tparams, i, e, hl, hsa, hall, c, fl, t, hm, ht, rfl⟩ := selector_type_inv h
    have hl' := hF.sort s _ hl
    refine selector_type_of hl' (by rw [same_arity_encTys]; exact hsa) (fun c' fl' hm' t' ht' => ?_) (hF.sortCtors' c s fl hm)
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
  cmpSorts := hF.cmpSorts
  cmpBag := hF.cmpBag
  foSorts := hF.foSorts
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
    obtain ⟨e1, e2⟩ := call_types hF hgt hgt' hf hf'
    exact ⟨nm', itps', ts', u', hf', e1, e2⟩
  treeSel := by
    intro t ht
    have hW := hF.wrap
    simp only [HasWrap] at hW
    obtain ⟨hwrap, hwbag⟩ := hW
    refine selector_type_of hwbag rfl (fun c fl hm t' ht' => ?_) (lookup_ctor_mem hwrap)
      (t := .ADTType N.bag [.TypeParameter N.T]) (by simp [field_type])
    obtain ⟨rfl, rfl⟩ := hF.wrapCtors c fl hm
    simp only [field_type, dite_true, Option.some.injEq] at ht'
    subst ht'
    simp [subst_type, subst_types, zip_params, ctx_type, erase_all, erase_enc, ht]
  treeInv := by
    intro t ht hq hU
    have hS := hF.bagSort
    simp only [HasSort] at hS
    obtain ⟨_, hbag, _⟩ := hS
    obtain ⟨⟨nm, itps, ts, r⟩, hfi⟩ := hinv _ hU (hF.cmpEnc hq (hUd _ hU))
    have hfn := hF.bagFns
    simp only [HasBagFns] at hfn
    have e := found_types hgt' hfi hfn.2
    simp only [invariant_ok, hbag, hfi, Bool.and_eq_true, decide_eq_true_eq]
    rw [e.1, e.2]
    simp [subst_type, subst_types, zip_params, ctx_type, erase, erase_all, erase_enc, ht]
  treeSort := hF.bagEq
  eqOk := by
    intro t ht hq hU
    obtain ⟨-, hwbag⟩ := hF.wrap
    simp [equality_ok, hwbag, heq _ hU (hF.cmpEnc hq (hUd _ hU)), eqI, erase, erase_all, append_types, erase_enc, ht]
  get := by
    intro t ht hq hU
    obtain ⟨⟨nm, itps, ts, r⟩, hfi⟩ := hget _ hU (hF.cmpEnc hq (hUd _ hU))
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

/-! ## The instances under which an encoding checks -/

/-- The instances of `get`, `inv`, `equals` and `sameOn` at the types of elements `L`. -/
def bagIs (N : Names) (inv eq same : Id) (L : List Ty) : List Instance :=
  L.flatMap fun A => [getI N A, invI N inv A, eqI N eq A, sameI N same A]

/-- The instance of the encoded program for an instance of the input: that of `G0` of the same
function, at the encoded type arguments. -/
noncomputable def copyI (N : Names) (G0 : List Instance) : Instance → Instance
  | .Instance g us ts u =>
    match G0.find? (fun | .Instance h _ _ _ => decide (h = g)) with
    | some (.Instance _ _ ts0 u0) => .Instance g (encTys N (erase_all us)) ts0 u0
    | none => .Instance g us ts u

theorem funsOk_of_ok {P : Program} {gt : List Instance} :
    ∀ {l : List Instance}, instances_ok P gt l = true → Inox.Joined.FunsOk P l
  | [], _, g, tps, ts, u, hm => by cases hm
  | .Instance g' tps' ts' u' :: l, h, g, tps, ts, u, hm => by
    cases P with
    | Program fs cs ss is eqv ft =>
    simp only [instances_ok, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with he | hm
    · simp only [Instance.Instance.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      have h1 := h.1
      split at h1
      · exact ⟨_, by simpa [Inox.Joined.instFuns] using ‹lookup_fun fs g = _›⟩
      · cases h1
    · exact funsOk_of_ok h.2 g tps ts u hm

theorem find_instance_append_some {g : Id} {tps : List Ty} {i : Instance} :
    ∀ (l1 : List Instance) {l2 : List Instance}, find_instance l2 g tps = some i →
    ∃ j, find_instance (l1 ++ l2) g tps = some j
  | [], _, h => ⟨_, h⟩
  | .Instance h us ts u :: l1, l2, hf => by
    simp only [List.cons_append, find_instance]
    split
    · exact ⟨_, rfl⟩
    · exact find_instance_append_some l1 hf

theorem find_instance_append_left {g : Id} {tps : List Ty} {i : Instance} :
    ∀ {l1 : List Instance} (l2 : List Instance), find_instance l1 g tps = some i →
    find_instance (l1 ++ l2) g tps = some i
  | [], _, h => by simp [find_instance] at h
  | .Instance h us ts u :: l1, l2, hf => by
    simp only [List.cons_append, find_instance] at hf ⊢
    split at hf
    · rw [dite_eq_left_of_eq_true (eq_true ‹_›)]; exact hf
    · rw [dite_eq_right_of_eq_false (eq_false ‹_›)]; exact find_instance_append_left l2 hf

/-- `equality_ok` holds with more instances after. -/
theorem equality_ok_append {ss : List ADTSort} {gt : List Instance} {s : Id} {tps fts : List Ty}
    (gt2 : List Instance) (h : equality_ok ss gt s tps fts = true) :
    equality_ok ss (gt ++ gt2) s tps fts = true := by
  simp only [equality_ok] at h ⊢
  split at h
  · rename_i e _
    cases e with
    | none => rfl
    | some f =>
      simp only at h ⊢
      cases hfi : find_instance gt f tps with
      | none => simp [hfi] at h
      | some j => rw [find_instance_append_left gt2 hfi]; rw [hfi] at h; exact h
  · cases h

section Insts
variable {N : Names} {inv bi eq b1 b2 same keys c1 c2 : Id} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}
  {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort} {is2 : List Interpretation}
  {eqv2 : FunctionEquality} {ft2 : FunctionTypes}

theorem find_instance_cons_eq {g : Id} {us ts : List Ty} {u : Ty} {tps : List Ty}
    (l : List Instance) (h : erase_all us = tps) :
    find_instance (.Instance g us ts u :: l) g tps = some (.Instance g us ts u) := by
  rw [find_instance, dite_eq_left_of_eq_true (eq_true ⟨rfl, h⟩)]

theorem find_instance_cons_ne {g h : Id} {us ts : List Ty} {u : Ty} {tps : List Ty}
    (l : List Instance) (hn : ¬(h = g ∧ erase_all us = tps)) :
    find_instance (.Instance h us ts u :: l) g tps = find_instance l g tps := by
  rw [find_instance, dite_eq_right_of_eq_false (eq_false hn)]

theorem bagIs_cons (B : Ty) (L : List Ty) :
    bagIs N inv eq same (B :: L) =
      getI N B :: invI N inv B :: eqI N eq B :: sameI N same B :: bagIs N inv eq same L := by
  simp [bagIs]

theorem find_instance_skip {g h : Id} {us ts : List Ty} {u : Ty} {tps : List Ty}
    (l : List Instance) (hn : h ≠ g) :
    find_instance (.Instance h us ts u :: l) g tps = find_instance l g tps :=
  find_instance_cons_ne _ fun h' => hn h'.1

theorem bagIs_get (hn : EqNames N inv eq b1 b2 same keys c1 c2) (hgi : N.get ≠ inv) {A : Ty} :
    ∀ {L : List Ty}, (∀ B ∈ L, erase B = B) → A ∈ L →
      find_instance (bagIs N inv eq same L) N.get [A] = some (getI N A)
  | [], _, hm => by cases hm
  | B :: L, hL, hm => by
    have hB := hL B List.mem_cons_self
    rw [bagIs_cons]
    simp only [getI, invI, eqI, sameI] at *
    by_cases hAB : B = A
    · subst hAB; exact find_instance_cons_eq _ (by simp [erase_all, hB])
    · rw [find_instance_cons_ne _ (by simp [erase_all, hB, hAB]), find_instance_skip _ (Ne.symm hgi), find_instance_skip _ (hn.eg), find_instance_skip _ (hn.sg)]
      exact bagIs_get hn hgi (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        ((List.mem_cons.1 hm).resolve_left (Ne.symm hAB))

theorem bagIs_inv (hn : EqNames N inv eq b1 b2 same keys c1 c2) (hgi : N.get ≠ inv) {A : Ty} :
    ∀ {L : List Ty}, (∀ B ∈ L, erase B = B) → A ∈ L →
      find_instance (bagIs N inv eq same L) inv [A] = some (invI N inv A)
  | [], _, hm => by cases hm
  | B :: L, hL, hm => by
    have hB := hL B List.mem_cons_self
    rw [bagIs_cons]
    simp only [getI, invI, eqI, sameI] at *
    rw [find_instance_skip _ (hgi),]
    by_cases hAB : B = A
    · subst hAB; exact find_instance_cons_eq _ (by simp [erase_all, hB])
    · rw [find_instance_cons_ne _ (by simp [erase_all, hB, hAB]), find_instance_skip _ (hn.ei), find_instance_skip _ (hn.si)]
      exact bagIs_inv hn hgi (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        ((List.mem_cons.1 hm).resolve_left (Ne.symm hAB))

theorem bagIs_eq (hn : EqNames N inv eq b1 b2 same keys c1 c2) (hgi : N.get ≠ inv) {A : Ty} :
    ∀ {L : List Ty}, (∀ B ∈ L, erase B = B) → A ∈ L →
      find_instance (bagIs N inv eq same L) eq [A] = some (eqI N eq A)
  | [], _, hm => by cases hm
  | B :: L, hL, hm => by
    have hB := hL B List.mem_cons_self
    rw [bagIs_cons]
    simp only [getI, invI, eqI, sameI] at *
    rw [find_instance_skip _ (Ne.symm hn.eg), find_instance_skip _ (Ne.symm hn.ei),]
    by_cases hAB : B = A
    · subst hAB; exact find_instance_cons_eq _ (by simp [erase_all, hB])
    · rw [find_instance_cons_ne _ (by simp [erase_all, hB, hAB]), find_instance_skip _ (hn.se)]
      exact bagIs_eq hn hgi (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        ((List.mem_cons.1 hm).resolve_left (Ne.symm hAB))

theorem bagIs_same (hn : EqNames N inv eq b1 b2 same keys c1 c2) (hgi : N.get ≠ inv) {A : Ty} :
    ∀ {L : List Ty}, (∀ B ∈ L, erase B = B) → A ∈ L →
      find_instance (bagIs N inv eq same L) same [A] = some (sameI N same A)
  | [], _, hm => by cases hm
  | B :: L, hL, hm => by
    have hB := hL B List.mem_cons_self
    rw [bagIs_cons]
    simp only [getI, invI, eqI, sameI] at *
    rw [find_instance_skip _ (Ne.symm hn.sg), find_instance_skip _ (Ne.symm hn.si), find_instance_skip _ (Ne.symm hn.se),]
    by_cases hAB : B = A
    · subst hAB; exact find_instance_cons_eq _ (by simp [erase_all, hB])
    · rw [find_instance_cons_ne _ (by simp [erase_all, hB, hAB])]
      exact bagIs_same hn hgi (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        ((List.mem_cons.1 hm).resolve_left (Ne.symm hAB))

theorem bagIs_ok (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2)
    (hn : EqNames N inv eq b1 b2 same keys c1 c2)
    (hE : HasEqFns N eq b1 b2 same keys c1 c2 (.Program fs' cs' ss' is2 eqv2 ft2)) {L : List Ty}
    (hL : ∀ B ∈ L, erase B = B) (hL2 : ∀ B ∈ L, comparable_type (comparable_sorts cs' ss') B = true)
    (hL3 : ∀ B ∈ L, declared_type ss' B = true) :
    instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) (bagIs N inv eq same L) (bagIs N inv eq same L) = true := by
  have hsel := bag_selector hF.distinct hF.bags hF.bagSort hF.bagCtors hF.apart
  suffices h : ∀ M : List Ty, (∀ B ∈ M, B ∈ L) →
      instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) (bagIs N inv eq same L) (bagIs N inv eq same M) = true from
    h L fun _ h => h
  intro M hM
  induction M with
  | nil => rfl
  | cons B M ih =>
    have hB := hM B List.mem_cons_self
    have e := hL B hB
    have h1 := getI_ok (gt := bagIs N inv eq same L) hF.distinct hF.bags hsel hF.bagFns e (hL3 B hB) (hL2 B hB)
      (bagIs_get hn hF.getInv hL hB)
    have h2 := invI_ok (gt := bagIs N inv eq same L) hF.bags hsel hF.bagFns e (hL3 B hB)
    have h3 := eqI_ok (gt := bagIs N inv eq same L) hE hn.b12 e (hL3 B hB) (bagIs_same hn hF.getInv hL hB)
    have h4 := sameI_ok (gt := bagIs N inv eq same L) hsel hE hn.k1 hn.k2 hn.c12 e (hL3 B hB)
      (bagIs_same hn hF.getInv hL hB) (bagIs_get hn hF.getInv hL hB)
    have h5 := ih fun C hC => hM C (List.mem_cons_of_mem _ hC)
    rw [bagIs_cons]
    simp only [instances_ok, Bool.and_eq_true] at h1 h2 h3 h4 ⊢
    exact ⟨h1.1, h2.1, h3.1, h4.1, h5⟩

theorem find_instance_of_mem {g : Id} {us ts : List Ty} {u : Ty} {tps : List Ty} :
    ∀ {l : List Instance}, Instance.Instance g us ts u ∈ l → erase_all us = tps →
    ∃ j, find_instance l g tps = some j
  | [], hm, _ => by cases hm
  | .Instance h us' ts' u' :: l, hm, he => by
    by_cases hc : h = g ∧ erase_all us' = tps
    · rw [find_instance, dite_eq_left_of_eq_true (eq_true hc)]; exact ⟨_, rfl⟩
    · rw [find_instance_cons_ne _ hc]
      rcases List.mem_cons.1 hm with h' | hm
      · simp only [Instance.Instance.injEq] at h'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
        exact absurd ⟨rfl, he⟩ hc
      · exact find_instance_of_mem hm he

theorem inst_ok_retarget {P : Program} {gt : List Instance} {g nm : Id} {ids : List Id}
    {pts : List Ty} {r : Ty} {body : Expr} (hl : lookup_fun (Inox.Joined.instFuns P) g =
      .Ok (.FunDef nm [] ids pts r body)) {us us' ts : List Ty} {u : Ty}
    (hd : declared_types (program_sorts P) us = true) (h : instances_ok P gt [.Instance g us' ts u] = true) :
    instances_ok P gt [.Instance g us ts u] = true := by
  cases P with
  | Program fs cs ss is eqv ft =>
  simp only [Inox.Joined.instFuns] at hl
  simp only [instances_ok, hl, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, hd⟩, h.1.1.2⟩, h.1.2⟩, trivial⟩

/-- The type arguments of an instance that `instances_ok` accepts are declared. -/
theorem instances_ok_declared {P : Program} {gt : List Instance} {g : Id} {us ts : List Ty} {u : Ty}
    (h : instances_ok P gt [.Instance g us ts u] = true) : declared_types (program_sorts P) us = true := by
  cases P with
  | Program fs cs ss is eqv ft =>
  simp only [instances_ok, Bool.and_eq_true] at h
  have h := h.1
  split at h
  · simp only [Bool.and_eq_true] at h; exact h.1.1.2
  · cases h

/-- The encodings of declared types are declared in the encoded program. -/
theorem ProgFit.declEnc (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) :
    ∀ t, declared_type ss t = true → declared_type ss' (encTy N t) = true :=
  declared_encTy hF.sort ⟨_, _, _, _, hF.wrap.2⟩

/-- A copy of an instance of a function of the input is accepted with the instances `G0`. -/
theorem copyI_ok (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) {G0 : List Instance}
    (h0 : instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) G0 G0 = true)
    {g : Id} (hhas : ∃ us ts u, Instance.Instance g us ts u ∈ G0) {us ts : List Ty} {u : Ty} {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty}
    {body : Expr} (hl : lookup_fun fs g = .Ok (.FunDef nm tparams ids pts r body))
    (hd : declared_types ss us = true) :
    instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) G0 [copyI N G0 (.Instance g us ts u)] = true ∧
      copyI N G0 (.Instance g us ts u) = .Instance g (encTys N (erase_all us))
        (match G0.find? (fun | .Instance h _ _ _ => decide (h = g)) with
          | some (.Instance _ _ ts0 _) => ts0 | none => ts)
        (match G0.find? (fun | .Instance h _ _ _ => decide (h = g)) with
          | some (.Instance _ _ _ u0) => u0 | none => u) := by
  obtain ⟨-, nm', ids', pts', r', body', hl', -⟩ := hF.funs g _ _ _ _ _ _ hl
  obtain ⟨us0, ts0, u0, hm0⟩ := hhas
  have hsome : (G0.find? (fun | .Instance h _ _ _ => decide (h = g))).isSome := by
    rw [List.find?_isSome]; refine ⟨_, hm0, ?_⟩; simp
  obtain ⟨⟨h1, us1, ts1, u1⟩, hf⟩ := Option.isSome_iff_exists.1 hsome
  have hm1 := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [decide_eq_true_eq] at hp
  subst hp
  simp only [copyI, hf]
  refine ⟨?_, trivial⟩
  refine inst_ok_retarget (P := .Program fs' cs' ss' is2 eqv2 ft2) hl' (us' := us1)
    (declared_encTys hF.sort ⟨_, _, _, _, hF.wrap.2⟩ _ (declared_erase_all _ _ hd)) ?_
  exact Inox.Joined.instances_ok_mem h0 _ hm1

/-- The instances under which the encoding of a value with the instances `gt` of the input checks,
at the types of elements of `L` whose values hold no functions. -/
theorem value_insts (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2) {gt : List Instance}
    (hgt : instances_ok (.Program fs cs ss is' eqv ft) gt gt = true) {L : List Ty}
    (hL : ∀ B ∈ L, erase B = B) (hLd : ∀ B ∈ L, declared_type ss' B = true) :
    ∃ gt', instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) gt' gt' = true ∧
      Inox.Joined.FunsOk (.Program fs' cs' ss' is2 eqv2 ft2) gt' ∧
      (∀ g tps i, find_instance gt g tps = some i → ∃ i', find_instance gt' g (encTys N tps) = some i') ∧
      (∀ A ∈ L, comparable_type (comparable_sorts cs' ss') A = true →
        ∃ i, find_instance gt' N.get [A] = some i) ∧
      (∀ A ∈ L, comparable_type (comparable_sorts cs' ss') A = true →
        ∃ i, find_instance gt' inv [A] = some i) ∧
      (∀ A ∈ L, comparable_type (comparable_sorts cs' ss') A = true →
        find_instance gt' eq [A] = some (eqI N eq A)) := by
  obtain ⟨b1, b2, same, keys, c1, c2, hn, hE⟩ := hF.eqFns
  obtain ⟨G0, h0, hhas⟩ := hF.g0
  let L0 := L.filter (comparable_type (comparable_sorts cs' ss'))
  have hL0 : ∀ B ∈ L0, B ∈ L ∧ comparable_type (comparable_sorts cs' ss') B = true :=
    fun B h => List.mem_filter.1 h
  let copies := gt.map (copyI N G0)
  have hc : ∀ i ∈ gt, instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) G0 [copyI N G0 i] = true ∧
      ∃ g us ts u, i = .Instance g us ts u ∧ ∃ ts' u',
        copyI N G0 i = .Instance g (encTys N (erase_all us)) ts' u' := by
    intro i hi
    obtain ⟨g, us, ts, u⟩ := i
    obtain ⟨d, hd⟩ := funsOk_of_ok hgt g us ts u hi
    obtain ⟨nm, tparams, ids, pts, r, body⟩ := d
    simp only [Inox.Joined.instFuns] at hd
    have hg0 := (hhas g _ hd).resolve_right fun ⟨n, hn⟩ =>
      Inox.Joined.stuckFns_no_instance hgt n g hn _ _ _ hi
    obtain ⟨h1, h2⟩ := copyI_ok hF h0 hg0 (us := us) (ts := ts) (u := u) hd
      (instances_ok_declared (Inox.Joined.instances_ok_mem hgt _ hi))
    exact ⟨h1, g, us, ts, u, rfl, _, _, h2⟩
  have hcopies : ∀ l : List Instance, (∀ i ∈ l, i ∈ gt) →
      instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) (G0 ++ copies) (l.map (copyI N G0)) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i l ih =>
      have e := Inox.Joined.instances_ok_mono (Inox.Joined.instL_append G0 copies ▸
        Inox.Joined.instAgree_append _ _) _ (hc i (hl i List.mem_cons_self)).1
      have e2 := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
      obtain ⟨g, us, ts, u⟩ := copyI N G0 i
      simp only [List.map_cons, instances_ok, Bool.and_eq_true, Bool.and_true] at e e2 ⊢
      exact ⟨e, e2⟩
  have hrest : instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) (G0 ++ copies) (G0 ++ copies) = true := by
    rw [Inox.Joined.instances_ok_append_l, Bool.and_eq_true]
    exact ⟨Inox.Joined.instances_ok_mono (Inox.Joined.instL_append G0 copies ▸
      Inox.Joined.instAgree_append _ _) _ h0, hcopies gt fun _ h => h⟩
  have hb := bagIs_ok hF hn hE (fun B h => hL B (hL0 B h).1) (fun B h => (hL0 B h).2)
    (fun B h => hLd B (hL0 B h).1)
  have hall := Inox.Joined.instances_ok_append hb hrest (funsOk_of_ok hb)
  refine ⟨bagIs N inv eq same L0 ++ (G0 ++ copies), hall, funsOk_of_ok hall, ?_, ?_, ?_, ?_⟩
  · intro g tps i hf
    obtain ⟨hm, us, ts, u, rfl, hus⟩ := find_instance_mem hf
    obtain ⟨-, g', us', ts', u', he, ts1, u1, hcp⟩ := hc _ hm
    simp only [Instance.Instance.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    have hmc : copyI N G0 (.Instance g us ts u) ∈ copies := List.mem_map_of_mem hm
    rw [hcp] at hmc
    obtain ⟨j, hj⟩ := find_instance_of_mem hmc (tps := encTys N tps)
      (by rw [erase_all_enc, erase_all_erase_all, hus])
    obtain ⟨j', hj'⟩ := find_instance_append_some G0 hj
    exact find_instance_append_some _ hj'
  · intro A hA hA2
    exact ⟨_, find_instance_append_left _ (bagIs_get hn hF.getInv (fun B h => hL B (hL0 B h).1)
      (List.mem_filter.2 ⟨hA, hA2⟩))⟩
  · intro A hA hA2
    exact ⟨_, find_instance_append_left _ (bagIs_inv hn hF.getInv (fun B h => hL B (hL0 B h).1)
      (List.mem_filter.2 ⟨hA, hA2⟩))⟩
  · intro A hA hA2
    exact find_instance_append_left _ (bagIs_eq hn hF.getInv (fun B h => hL B (hL0 B h).1)
      (List.mem_filter.2 ⟨hA, hA2⟩))

set_option maxHeartbeats 4000000 in
/-- The type arguments in a pure expression are declared. -/
theorem tysE_declared {ss : List ADTSort} : ∀ n,
    (∀ e : Expr, sizeOf e < n → pure_expr ss e = true → ∀ A ∈ tysE e, declared_type ss A = true) ∧
    (∀ es : List Expr, sizeOf es < n → pure_exprs ss es = true → ∀ A ∈ tysL es, declared_type ss A = true) ∧
    (∀ es : List ExprPair, sizeOf es < n → pure_entries ss es = true →
      ∀ A ∈ tysP es, declared_type ss A = true)
  | 0 => ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  | n + 1 => by
    obtain ⟨IH, IHL, IHP⟩ := tysE_declared (ss := ss) n
    refine ⟨fun e hs h A hA => ?_, fun es hs h A hA => ?_, fun es hs h A hA => ?_⟩
    · cases e <;> simp only [tysE, argTys, pure_expr, List.nil_append, List.mem_append, List.not_mem_nil,
        Bool.and_eq_true, Bool.false_eq_true] at h hA <;> simp at hs <;>
        grind [declared_types_mem]
    · cases es with
      | nil => simp [tysL] at hA
      | cons e es =>
        simp only [tysL, pure_exprs, List.mem_append, Bool.and_eq_true] at h hA
        simp at hs; grind
    · rcases es with _ | ⟨⟨a, b⟩, es⟩
      · simp [tysP] at hA
      · simp only [tysP, pure_entries, List.mem_append, Bool.and_eq_true] at h hA
        simp at hs; grind

/-- The encoding of an expression of the input that type checks under instances `gt` that
`instances_ok` accepts, with no type parameters to substitute, type checks at the encoded type under
instances of the encoded program that `instances_ok` accepts. -/
theorem enc_typed_insts {K : EncCfg} (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2)
    {gt : List Instance} (hgt : instances_ok (.Program fs cs ss is' eqv ft) gt gt = true)
    (hKe : ∀ t, erase t = t → erase (K.elemTy t) = t)
    (hKr : ∀ base, Refines (K.elemTy base) base)
    (hKf : ∀ x e, K.fresh e = x → occurs_free x e = false) (hKm : K.merge = none)
    {ctx : List Param} {e : Expr} {T : Ty}
    (hT : type_of (.Program fs cs ss is' eqv ft) gt [] ctx e = some T) (hg : gapFree N K e = true)
    (hpure : pure_expr ss' (enc N K (.Program fs cs ss is' eqv ft) gt [] ctx e) = true) :
    ∃ gt', instances_ok (.Program fs' cs' ss' is2 eqv2 ft2) gt' gt' = true ∧
      Inox.Joined.FunsOk (.Program fs' cs' ss' is2 eqv2 ft2) gt' ∧
      type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' [] (encParams N ctx)
        (enc N K (.Program fs cs ss is' eqv ft) gt [] ctx e) = some (encTy N T) := by
  let L := (tysE (enc N K (.Program fs cs ss is' eqv ft) gt [] ctx e)).map
    (fun A => erase (subst_type [] A))
  have hL : ∀ B ∈ L, erase B = B := by
    intro B hB
    obtain ⟨A, -, rfl⟩ := List.mem_map.1 hB
    exact erase_erase _
  have hd : ∀ A ∈ tysE (enc N K (.Program fs cs ss is' eqv ft) gt [] ctx e),
      declared_type ss' (erase (subst_type [] A)) = true := fun A hA => by
    rw [erase_subst_nil]
    exact declared_erase _ _ ((tysE_declared _).1 _ (Nat.lt_succ_self _) hpure A hA)
  have hLd : ∀ B ∈ L, declared_type ss' B = true := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hB
    exact hd A hA
  obtain ⟨gt', hok, hfo, hcall, hget, hinv, heq⟩ := value_insts (is' := is') (eqv := eqv) (ft := ft) hF hgt hL
    hLd
  have hTF := typesFit_of (K := K) (U := fun B => declared_type ss' B = true ∧ B ∈ L) hF hgt hok hcall
    (fun _ h => h.1) (fun _ h => hget _ h.2) (fun _ h => hinv _ h.2) (fun _ h => heq _ h.2) hKe hKr hKf
    (fun f h => by simp [hKm] at h)
  refine ⟨gt', hok, hfo, ?_⟩
  have hS := hF.bagSort
  have hW := hF.wrap
  exact enc_typed (sub := []) hTF hF.bags hS hW hT hg
    (fun A hA => ⟨hd A hA, List.mem_map_of_mem hA⟩)

end Insts

end Inox.Encoded
