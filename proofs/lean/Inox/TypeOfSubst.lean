/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypeParams
import Inox.BagInput.PolyFns

/-!
# Typing under a substitution of the type parameters

An expression that has the type `T` at the substitution `s`, under the instances `gt`, has the type
`erase (subst_type σ T)` at a substitution `s'` that is `s` followed by `σ` (`type_of_subst`), under
instances `gt'` that have an instance at the substitution by `σ` of the type arguments of each
instance of `gt` (`Covers`), such as `gt.map (sinst σ)`.

What it takes:
- the annotations of the expression are substituted by `s'` as by `s` and then `σ`, up to erasure
  (`annOk`), which holds for every type when `erase (subst_type s' t) = erase (subst_type σ
  (subst_type s t))`;
- the contexts agree through `erase ∘ subst_type σ` (`CtxRel`);
- the instances of both tables have the types of their functions at their type arguments
  (`SigOk`, from `instances_ok`), and those of `gt` as many type arguments as type parameters
  (`Arity`);
- the signatures of functions and the fields of constructors mention only their own type parameters
  (`closedCheck`);
- the checks that `type_of` makes of the types it computes, which a type parameter passes but its
  image under `σ` may not (`comparing`, `bag_elem_type`, `fo_type`, `eq_types` of the fields of
  constructors of sorts with an equality), pass at the images under `σ` (`cmpE`). The typing of the
  expression at `s'`, under any instances that `instances_ok` accepts, gives it (`cmpE_of_typed`).
-/

namespace Inox.TypeOfSubst

open Inox.Semantics Inox.Encoded Inox.BagInput

/-! ## Types under a substitution -/

/-- A type under the substitution `σ`, erased. -/
def sty (σ : List Param) (t : Ty) : Ty := erase (subst_type σ t)

section Ty
variable (σ : List Param)

theorem sty_erase (t : Ty) : sty σ (erase t) = sty σ t := by
  simp only [sty, Inox.QEquiv.subst_erase]

theorem erase_sty (t : Ty) : erase (sty σ t) = sty σ t := erase_erase _

theorem sty_comp_erase : sty σ ∘ erase = sty σ := funext (sty_erase σ)

theorem erase_comp_sty : erase ∘ sty σ = sty σ := funext (erase_sty σ)

theorem erase_all_substs : ∀ ts : List Ty, erase_all (subst_types σ ts) = ts.map (sty σ)
  | [] => rfl
  | t :: ts => by simp only [subst_types, erase_all, List.map_cons, sty, erase_all_substs ts]

theorem map_sty_erase_all (ts : List Ty) : (erase_all ts).map (sty σ) = ts.map (sty σ) := by
  rw [erase_all_eq_map_erase, List.map_map, sty_comp_erase]

theorem erase_all_map_sty (ts : List Ty) : erase_all (ts.map (sty σ)) = ts.map (sty σ) := by
  rw [erase_all_eq_map_erase, List.map_map, erase_comp_sty]

variable {σ}

set_option linter.unusedSimpArgs false in
@[simp] theorem sty_int : sty σ .IntegerType = .IntegerType := by simp [sty, subst_type, erase]
set_option linter.unusedSimpArgs false in
@[simp] theorem sty_bool : sty σ .BooleanType = .BooleanType := by simp [sty, subst_type, erase]
@[simp] theorem sty_unit : sty σ .UnitType = .UnitType := by simp [sty, subst_type, erase]
@[simp] theorem sty_char : sty σ .CharType = .CharType := by simp [sty, subst_type, erase]
@[simp] theorem sty_real : sty σ .RealType = .RealType := by simp [sty, subst_type, erase]
@[simp] theorem sty_string : sty σ .StringType = .StringType := by simp [sty, subst_type, erase]
@[simp] theorem sty_rm : sty σ .RoundingModeType = .RoundingModeType := by simp [sty, subst_type, erase]
@[simp] theorem sty_prop : sty σ .PropType = .PropType := by simp [sty, subst_type, erase]
set_option linter.unusedSimpArgs false in
@[simp] theorem sty_bv (sg : Bool) (w : Int) : sty σ (.BVType sg w) = .BVType sg w := by
  simp [sty, subst_type, erase]
@[simp] theorem sty_fp (a b : Int) : sty σ (.FPType a b) = .FPType a b := by simp [sty, subst_type, erase]
@[simp] theorem sty_tuple (ts : List Ty) : sty σ (.TupleType ts) = .TupleType (ts.map (sty σ)) := by
  simp only [sty, subst_type, erase, erase_all_substs]
@[simp] theorem sty_adt (s : Id) (ts : List Ty) : sty σ (.ADTType s ts) = .ADTType s (ts.map (sty σ)) := by
  simp only [sty, subst_type, erase, erase_all_substs]
@[simp] theorem sty_set (t : Ty) : sty σ (.SetType t) = .SetType (sty σ t) := by simp only [sty, subst_type, erase]
@[simp] theorem sty_bag (t : Ty) : sty σ (.BagType t) = .BagType (sty σ t) := by simp only [sty, subst_type, erase]
@[simp] theorem sty_map (k v : Ty) : sty σ (.MapType k v) = .MapType (sty σ k) (sty σ v) := by
  simp only [sty, subst_type, erase]
@[simp] theorem sty_fun (ts : List Ty) (t : Ty) :
    sty σ (.FunctionType ts t) = .FunctionType (ts.map (sty σ)) (sty σ t) := by
  simp only [sty, subst_type, erase, erase_all_substs]

/-- A scalar type is its own image. -/
theorem sty_scalar : ∀ {t : Ty}, scalar_type t = true → sty σ t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [scalar_type] at h

theorem scalar_sty : ∀ {t : Ty}, scalar_type t = true → scalar_type (sty σ t) = true := fun h => by
  rw [sty_scalar h]; exact h

/-- A type without type parameters is its erasure under any substitution. -/
theorem sty_noTP {t : Ty} (h : noTP t = true) : sty σ t = erase t := by
  simp only [sty, subst_type_noTP σ [] t h, subst_nil, erase_erase]

/-- The substitution `σ` as the zip of its names and types. -/
theorem zip_self : ∀ σ : List Param,
    zip_params (σ.map fun | .Param x _ => x) (σ.map fun | .Param _ t => t) = σ
  | [] => rfl
  | .Param x t :: σ => by simp only [List.map_cons, zip_params, zip_self σ]

variable (σ)

/-- **A substitution of the type parameters `ys` followed by `σ`** is the substitution of their
images, for types whose type parameters are of `ys`. -/
theorem sty_zip {ys : List Id} {vs : List Ty} (hl : ys.length = vs.length) {T : Ty}
    (h : tpsIn ys T = true) :
    sty σ (subst_type (zip_params ys vs) T) = erase (subst_type (zip_params ys (vs.map (sty σ))) T) := by
  have := subst_comp (σ.map fun | .Param x _ => x) (σ.map fun | .Param _ t => t) hl T h
  rw [zip_self] at this
  exact this

theorem sty_zips {ys : List Id} {vs : List Ty} (hl : ys.length = vs.length) {ts : List Ty}
    (h : tpsInL ys ts = true) :
    (subst_types (zip_params ys vs) ts).map (sty σ) =
      erase_all (subst_types (zip_params ys (vs.map (sty σ))) ts) := by
  have := subst_comp_all (σ.map fun | .Param x _ => x) (σ.map fun | .Param _ t => t) hl ts h
  rw [zip_self, erase_all_substs] at this
  exact this

theorem sty_zipP {ys : List Id} {vs : List Ty} (hl : ys.length = vs.length) {ps : List Param}
    (h : tpsInP ys ps = true) :
    (subst_params (zip_params ys vs) ps).map (sty σ) =
      erase_all (subst_params (zip_params ys (vs.map (sty σ))) ps) := by
  have := subst_comp_params (σ.map fun | .Param x _ => x) (σ.map fun | .Param _ t => t) hl ps h
  rw [zip_self, erase_all_substs] at this
  exact this

end Ty

/-! ## Contexts -/

/-- The contexts `ctx` and `ctx'` agree through `sty σ`, up to erasure. -/
def CtxRel (σ ctx ctx' : List Param) : Prop :=
  ∀ x, (ctx_type ctx' x).map erase = (ctx_type ctx x).map (sty σ)

section Ctx
variable {σ : List Param}

private theorem ctx_type_app (x : Id) : ∀ A c : List Param,
    ctx_type (append_params A c) x = (ctx_type A x).or (ctx_type c x)
  | [], c => by simp [append_params, ctx_type]
  | .Param y t :: A, c => by
    simp only [append_params, ctx_type]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy, ctx_type_app x A c]

theorem CtxRel.cons {ctx ctx' : List Param} (h : CtxRel σ ctx ctx') (y : Id) {t t' : Ty}
    (ht : erase t' = sty σ t) : CtxRel σ (.Param y t :: ctx) (.Param y t' :: ctx') := by
  intro x
  simp only [ctx_type]
  by_cases hxy : x = y
  · simp [hxy, ht]
  · simp only [hxy, ↓reduceDIte]; exact h x

theorem ctxRel_zip (x : Id) : ∀ (ids : List Id) {ts ts' : List Ty}, ts'.map erase = ts.map (sty σ) →
    (ctx_type (zip_params ids ts') x).map erase = (ctx_type (zip_params ids ts) x).map (sty σ)
  | [], _, _, _ => by simp [zip_params, ctx_type]
  | _ :: _, [], [], _ => by simp [zip_params, ctx_type]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | y :: ids, t :: ts, t' :: ts', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [zip_params, ctx_type]
    by_cases hxy : x = y
    · simp [hxy, h.1]
    · simp only [hxy, ↓reduceDIte]; exact ctxRel_zip x ids h.2

theorem CtxRel.append {ctx ctx' : List Param} (h : CtxRel σ ctx ctx') (ids : List Id) {ts ts' : List Ty}
    (hts : ts'.map erase = ts.map (sty σ)) :
    CtxRel σ (append_params (zip_params ids ts) ctx) (append_params (zip_params ids ts') ctx') := by
  intro x
  have hz := ctxRel_zip (σ := σ) x ids hts
  rw [ctx_type_app, ctx_type_app]
  cases h1 : ctx_type (zip_params ids ts) x with
  | some a =>
    rw [h1] at hz
    cases h2 : ctx_type (zip_params ids ts') x with
    | some b => simpa [h2] using hz
    | none => simp [h2] at hz
  | none =>
    rw [h1] at hz
    cases h2 : ctx_type (zip_params ids ts') x with
    | some b => simp [h2] at hz
    | none => simpa using h x

theorem CtxRel.isSome {ctx ctx' : List Param} (h : CtxRel σ ctx ctx') (x : Id) :
    (ctx_type ctx' x).isSome = (ctx_type ctx x).isSome := by
  have := h x
  cases h1 : ctx_type ctx' x <;> cases h2 : ctx_type ctx x <;> simp_all

theorem CtxRel.ctx_vars {ctx ctx' : List Param} (h : CtxRel σ ctx ctx') (e : Expr) :
    ctx_vars ctx' e = ctx_vars ctx e := by
  have hs : ∀ z, is_some_type (ctx_type ctx' z) = is_some_type (ctx_type ctx z) := fun z => by
    have := h.isSome z
    cases h1 : ctx_type ctx' z <;> cases h2 : ctx_type ctx z <;> simp_all [is_some_type]
  unfold Semantics.ctx_vars
  exact decide_eq_decide.2 (by simp only [hs])

end Ctx

/-! ## Instances -/

/-- An instance under the substitution `σ` of its type arguments and types. -/
def sinst (σ : List Param) : Instance → Instance
  | .Instance g us ts u => .Instance g (us.map (sty σ)) (ts.map (sty σ)) (sty σ u)

/-- The functions of a program. -/
def progFuns : Program → List FunDef
  | .Program fs _ _ _ _ _ => fs

/-- Each instance has the types of its function at its type arguments, up to erasure: the part of
`instances_ok` that doesn't type bodies. -/
def SigOk (P : Program) (gt : List Instance) : Prop :=
  ∀ g us ts u, Instance.Instance g us ts u ∈ gt → ∃ nm tps ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tps ids pts r body) ∧
      erase_all ts = erase_all (subst_types (zip_params tps us) pts) ∧
      erase u = erase (subst_type (zip_params tps us) r)

/-- Each instance has as many type arguments as its function has type parameters. -/
def Arity (P : Program) (gt : List Instance) : Prop :=
  ∀ g us ts u, Instance.Instance g us ts u ∈ gt → ∀ nm tps ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tps ids pts r body) → tps.length = us.length

/-- `gt'` has an instance at the image under `σ` of the type arguments of each instance of `gt`. -/
def Covers (σ : List Param) (gt gt' : List Instance) : Prop :=
  ∀ g us ts u, Instance.Instance g us ts u ∈ gt →
    ∃ us' ts' u', Instance.Instance g us' ts' u' ∈ gt' ∧ erase_all us' = us.map (sty σ)

theorem sigOk_of {P : Program} {gt l : List Instance} (h : instances_ok P gt l = true) : SigOk P l := by
  intro g us ts u hm
  have h1 := Joined.instances_ok_mem h _ hm
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  have h2 := h1
  simp only [instances_ok, Bool.and_true] at h2
  split at h2
  · rename_i nm tps ids pts r body hl
    obtain ⟨e1, e2⟩ := Joined.inst_types h1 hl
    exact ⟨nm, tps, ids, pts, r, body, hl, e1, e2⟩
  · cases h2

theorem covers_sinst (σ : List Param) (gt : List Instance) : Covers σ gt (gt.map (sinst σ)) :=
  fun _ us ts u hm => ⟨us.map (sty σ), ts.map (sty σ), sty σ u, List.mem_map.2 ⟨_, hm, rfl⟩,
    erase_all_map_sty σ us⟩

theorem find_instance_spec {g : Id} {K : List Ty} : ∀ {gt : List Instance} {i : Instance},
    find_instance gt g K = some i → ∃ us ts u, i = .Instance g us ts u ∧ i ∈ gt ∧ erase_all us = K
  | [], _, h => by simp [find_instance] at h
  | .Instance h' us ts u :: gt, i, hf => by
    simp only [find_instance] at hf
    split at hf
    · rename_i hc
      cases hf; obtain ⟨rfl, rfl⟩ := hc
      exact ⟨us, ts, u, rfl, List.mem_cons_self, rfl⟩
    · obtain ⟨us, ts, u, rfl, hm, hk⟩ := find_instance_spec hf
      exact ⟨us, ts, u, rfl, List.mem_cons_of_mem _ hm, hk⟩

theorem find_instance_of_mem {g : Id} {us ts : List Ty} {u : Ty} : ∀ {gt : List Instance},
    Instance.Instance g us ts u ∈ gt → ∃ i, find_instance gt g (erase_all us) = some i
  | [], h => by cases h
  | .Instance h' us' ts' u' :: gt, hm => by
    simp only [find_instance]
    split
    · exact ⟨_, rfl⟩
    · rename_i hc
      rcases List.mem_cons.1 hm with he | hm
      · simp only [Instance.Instance.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact absurd ⟨rfl, rfl⟩ hc
      · exact find_instance_of_mem hm

theorem lookup_fun_det {fs : List FunDef} {g : Id} {a b : FunDef} (ha : lookup_fun fs g = .Ok a)
    (hb : lookup_fun fs g = .Ok b) : a = b := by
  rw [ha] at hb; cases hb; rfl

/-- The types of the instance that a table finds at a key are those of its function at the key. -/
theorem sigAt {P : Program} {gt : List Instance} (hs : SigOk P gt) {g : Id} {K : List Ty} {i : Instance}
    (hf : find_instance gt g K = some i) : ∃ us ts u, i = .Instance g us ts u ∧ i ∈ gt ∧
      erase_all us = K ∧ ∃ nm tps ids pts r body,
      lookup_fun (progFuns P) g = .Ok (.FunDef nm tps ids pts r body) ∧
      erase_all ts = erase_all (subst_types (zip_params tps K) pts) ∧
      erase u = erase (subst_type (zip_params tps K) r) := by
  obtain ⟨us, ts, u, rfl, hm, hk⟩ := find_instance_spec hf
  obtain ⟨nm, tps, ids, pts, r, body, hl, e1, e2⟩ := hs g us ts u hm
  refine ⟨us, ts, u, rfl, hm, hk, nm, tps, ids, pts, r, body, hl, ?_, ?_⟩
  · rw [e1, ← hk, erase_subst_erase_all]
  · rw [e2, ← hk, erase_subst_erase]

/-! ## The check of the program -/

/-- The signature of a function and the annotations of its body mention only its type parameters. -/
def fnClosed : FunDef → Bool
  | .FunDef _ tps _ pts r body =>
    tpsInL tps pts && tpsIn tps r && !anyE (fun _ => false) (fun t => !tpsIn tps t) body

/-- The fields of a constructor mention only the type parameters of its sort. -/
def ctorClosed (ss : List ADTSort) : Constructor → Bool
  | .Constructor _ s fields =>
    match lookup_sort ss s with
    | .Ok (.Sort _ tps _ _) => tpsInP tps fields
    | _ => true

/-- **The check of the program**: functions and constructors mention only their own type parameters. -/
def closedCheck : Program → Bool
  | .Program fs cs ss _ _ _ => fs.all fnClosed && cs.all (ctorClosed ss)

theorem lookup_fun_mem : ∀ {fs : List FunDef} {g : Id} {fd : FunDef}, lookup_fun fs g = .Ok fd → fd ∈ fs
  | [], _, _, h => by simp [lookup_fun] at h
  | .FunDef g' _ _ _ _ _ :: fs, g, fd, h => by
    simp only [lookup_fun] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_fun_mem h)

theorem lookup_ctor_mem : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor c' _ _ :: cs, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ctor_mem h)

theorem fnClosed_of {P : Program} (h : closedCheck P = true) {g : Id} {nm : Id} {tps ids : List Id}
    {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun (progFuns P) g = .Ok (.FunDef nm tps ids pts r body)) :
    tpsInL tps pts = true ∧ tpsIn tps r = true ∧
      anyE (fun _ => false) (fun t => !tpsIn tps t) body = false := by
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  simp only [closedCheck, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1 _ (lookup_fun_mem hl)
  simp only [fnClosed, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-! ## Substituted instances -/

section Sub
variable {P : Program} {σ : List Param} {gt gt' : List Instance}

/-- **The instance at the image of a key**: where `gt'` covers `gt` under `σ`, the instance that `gt`
finds at a key `K` has its types, under `σ`, at the instance that `gt'` finds at the image of `K`. -/
theorem find_sub (hs : SigOk P gt) (ha : Arity P gt) (hs' : SigOk P gt') (hc : Covers σ gt gt')
    (hcl : closedCheck P = true) {g : Id} {K : List Ty} {g0 : Id} {us ts : List Ty} {u : Ty}
    (hf : find_instance gt g K = some (.Instance g0 us ts u)) :
    ∃ g1 us' ts' u', find_instance gt' g (K.map (sty σ)) = some (.Instance g1 us' ts' u') ∧
      erase_all ts' = ts.map (sty σ) ∧ erase u' = sty σ u := by
  obtain ⟨us0, ts0, u0, he, hm, hk, nm, tps, ids, pts, r, body, hl, e1, e2⟩ := sigAt hs hf
  simp only [Instance.Instance.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  have hlen : tps.length = K.length := by
    rw [← hk, Inox.BagInput.length_erase_all]; exact ha _ _ _ _ hm _ _ _ _ _ _ hl
  obtain ⟨hpt, hr, -⟩ := fnClosed_of hcl hl
  obtain ⟨us', ts', u', hm', hk'⟩ := hc _ _ _ _ hm
  obtain ⟨i, hi⟩ := find_instance_of_mem hm'
  rw [hk', ← map_sty_erase_all, hk] at hi
  obtain ⟨us1, ts1, u1, rfl, -, hk1, nm', tps', ids', pts', r', body', hl', e1', e2'⟩ := sigAt hs' hi
  cases lookup_fun_det hl hl'
  refine ⟨_, us1, ts1, u1, hi, ?_, ?_⟩
  · rw [e1', ← sty_zips σ hlen hpt, ← map_sty_erase_all, ← e1, map_sty_erase_all]
  · rw [e2', ← sty_zip σ hlen hr, ← sty_erase, ← e2, sty_erase]

end Sub

/-! ## The check of the comparisons -/

/-- The constructors of a program. -/
def progCs : Program → List Constructor
  | .Program _ cs _ _ _ _ => cs

/-- The sorts whose values `comparing` accepts. -/
def progCmp (P : Program) : List Id := comparable_sorts (progCs P) (program_sorts P)

/-- The image of a type compares. -/
def cmpAt (P : Program) (σ : List Param) : Option Ty → Bool
  | some t => comparable_type (progCmp P) (sty σ t)
  | none => true

/-- The image of the type of the elements of a set compares. -/
def setCmp (P : Program) (σ : List Param) : Option Ty → Bool
  | some (.SetType t) => comparable_type (progCmp P) (sty σ t)
  | _ => true

/-- The image of the type of the elements of a bag is one of elements of bags. -/
def bagCmp (P : Program) (σ : List Param) : Option Ty → Bool
  | some (.BagType t) => bag_elem_type P (sty σ t)
  | _ => true

/-- The image of the type of the keys of a map compares. -/
def mapCmp (P : Program) (σ : List Param) : Option Ty → Bool
  | some (.MapType k _) => comparable_type (progCmp P) (sty σ k)
  | _ => true

/-- The image of the type of the keys of a map is first-order. -/
def mapFo (P : Program) (σ : List Param) : Option Ty → Bool
  | some (.MapType k _) => fo_type (program_sorts P) (fo_sorts (progCs P) (program_sorts P)) (sty σ k)
  | _ => true

/-- Where the sort of a constructor has an equality, the images of its fields have equalities. -/
def adtOk (P : Program) (s σ : List Param) (c : Id) (tps : List Ty) : Bool :=
  match ctor_sort (progCs P) c with
  | some s0 =>
    match field_types (progCs P) (program_sorts P) s0 (erase_all (subst_types s tps)) c with
    | some fs => !sort_has_equality (program_sorts P) s0 ||
        eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (fs.map (sty σ))
    | none => true
  | none => true

mutual
/-- **The check of the comparisons**: where `type_of` at `s` checks a type that it computes
(`comparing`, `bag_elem_type`, `fo_type`, the equalities of the fields of a constructor), the image
of that type under `σ` passes the check. `PropAssume`, whose check reads the context as it is, isn't
accepted. -/
noncomputable def cmpE (P : Program) (gt : List Instance) (s σ : List Param) (ctx : List Param) : Expr → Bool
  | .Assume a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Variable _ => true
  | .Let y a1 a2 => cmpE P gt s σ ctx a1 && (match type_of P gt s ctx a1 with
    | some t => cmpE P gt s σ (.Param y t :: ctx) a2
    | none => true)
  | .Application a0 a1 => cmpE P gt s σ ctx a0 && cmpL P gt s σ ctx a1
  | .Lambda a0 a1 =>
    cmpE P gt s σ (append_params (zip_params (param_ids a0) (erase_all (subst_types s (param_types a0)))) ctx) a1
  | .Forall _ _ => true
  | .UninterpretedCall _ _ _ => true
  | .Error => true
  | .FunctionInvocation _ _ a2 => cmpL P gt s σ ctx a2
  | .IfExpr a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2
  | .CharLiteral _ => true
  | .BVLiteral _ _ _ => true
  | .IntegerLiteral _ => true
  | .FractionLiteral _ _ => true
  | .FPLiteral _ _ _ => true
  | .BooleanLiteral _ => true
  | .StringLiteral _ => true
  | .UnitLiteral => true
  | .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway => true
  | .RoundTowardPositive => true
  | .RoundTowardNegative => true
  | .RoundTowardZero => true
  | .ADT c a1 a2 => cmpL P gt s σ ctx a2 && adtOk P s σ c a1
  | .IsConstructor a0 _ => cmpE P gt s σ ctx a0
  | .ADTSelector a0 _ => cmpE P gt s σ ctx a0
  | .Equals a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpAt P σ (type_of P gt s ctx a0)
  | .And a0 => cmpL P gt s σ ctx a0
  | .Or a0 => cmpL P gt s σ ctx a0
  | .Implies a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Not a0 => cmpE P gt s σ ctx a0
  | .StringConcat a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .SubString a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2
  | .StringLength a0 => cmpE P gt s σ ctx a0
  | .Plus a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Minus a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .UMinus a0 => cmpE P gt s σ ctx a0
  | .Times a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Division a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Remainder a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Modulo a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .LessThan a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .GreaterThan a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .LessEquals a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .GreaterEquals a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVNot a0 => cmpE P gt s σ ctx a0
  | .BVAnd a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVOr a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVXor a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVShiftLeft a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVAShiftRight a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVLShiftRight a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .BVNarrowingCast a0 _ => cmpE P gt s σ ctx a0
  | .BVWideningCast a0 _ => cmpE P gt s σ ctx a0
  | .BVUnsignedToSigned a0 => cmpE P gt s σ ctx a0
  | .BVSignedToUnsigned a0 => cmpE P gt s σ ctx a0
  | .BVToInt a0 => cmpE P gt s σ ctx a0
  | .IntToBV _ _ a2 => cmpE P gt s σ ctx a2
  | .FPEquals a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPAdd a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2
  | .FPSub a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2
  | .FPUMinus a0 => cmpE P gt s σ ctx a0
  | .FPFMA a0 a1 a2 a3 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2 && cmpE P gt s σ ctx a3
  | .FPMul a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2
  | .FPDiv a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2
  | .FPAbs a0 => cmpE P gt s σ ctx a0
  | .FPMax a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPMin a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPRound a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .Sqrt a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPCast _ _ a2 a3 => cmpE P gt s σ ctx a2 && cmpE P gt s σ ctx a3
  | .FPFromBinary _ _ a2 => cmpE P gt s σ ctx a2
  | .FPToBV _ _ a2 a3 => cmpE P gt s σ ctx a2 && cmpE P gt s σ ctx a3
  | .FPToReal a0 => cmpE P gt s σ ctx a0
  | .FPLessThan a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPGreaterThan a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPLessEquals a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPGreaterEquals a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .FPIsZero a0 => cmpE P gt s σ ctx a0
  | .FPIsInfinite a0 => cmpE P gt s σ ctx a0
  | .FPIsNaN a0 => cmpE P gt s σ ctx a0
  | .FPIsNegative a0 => cmpE P gt s σ ctx a0
  | .FPIsPositive a0 => cmpE P gt s σ ctx a0
  | .FPIsNormal a0 => cmpE P gt s σ ctx a0
  | .FPIsSubnormal a0 => cmpE P gt s σ ctx a0
  | .Tuple a0 => cmpL P gt s σ ctx a0
  | .TupleSelect a0 _ => cmpE P gt s σ ctx a0
  | .FiniteSet a0 _ => cmpL P gt s σ ctx a0
  | .SetAdd a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .ElementOfSet a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && setCmp P σ (type_of P gt s ctx a1)
  | .SubsetOf a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && setCmp P σ (type_of P gt s ctx a0)
  | .SetIntersection a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && setCmp P σ (type_of P gt s ctx a0)
  | .SetUnion a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1
  | .SetDifference a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && setCmp P σ (type_of P gt s ctx a0)
  | .FiniteBag a0 a1 => cmpPairs P gt s σ ctx a0 && bag_elem_type P (sty σ (subst_type s a1))
  | .BagAdd a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && bagCmp P σ (type_of P gt s ctx a0)
  | .MultiplicityInBag a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && bagCmp P σ (type_of P gt s ctx a1)
  | .BagIntersection a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && bagCmp P σ (type_of P gt s ctx a0)
  | .BagUnion a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && bagCmp P σ (type_of P gt s ctx a0)
  | .BagDifference a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && bagCmp P σ (type_of P gt s ctx a0)
  | .FiniteMap a0 a1 a2 _ =>
    cmpPairs P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && comparable_type (progCmp P) (sty σ (subst_type s a2))
  | .MapApply a0 a1 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && mapCmp P σ (type_of P gt s ctx a0)
  | .MapUpdated a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2 && mapCmp P σ (type_of P gt s ctx a0)
  | .MapMerge a0 a1 a2 => cmpE P gt s σ ctx a0 && cmpE P gt s σ ctx a1 && cmpE P gt s σ ctx a2 && mapFo P σ (type_of P gt s ctx a1)
  | .PropAnd _ => true
  | .PropOr _ => true
  | .PropImplies _ _ => true
  | .PropNot _ => true
  | .PropEquals _ _ => true
  | .PropIf _ _ _ => true
  | .PropAssume _ _ => false
  | .ExtEquals _ _ => true
  | .ExtElementOfSet _ _ => true
  | .ExtSubsetOf _ _ => true
/-- `cmpE` of each expression. -/
noncomputable def cmpL (P : Program) (gt : List Instance) (s σ : List Param) (ctx : List Param) : List Expr → Bool
  | [] => true
  | e :: es => cmpE P gt s σ ctx e && cmpL P gt s σ ctx es
/-- `cmpE` of both expressions of each pair. -/
noncomputable def cmpPairs (P : Program) (gt : List Instance) (s σ : List Param) (ctx : List Param) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => cmpE P gt s σ ctx a && cmpE P gt s σ ctx b && cmpPairs P gt s σ ctx es
end

/-! ## Relations of types -/

/-- Each type that `o` gives, `o'` gives under `σ`. -/
def ORel (σ : List Param) (o o' : Option Ty) : Prop := ∀ t, o = some t → o' = some (sty σ t)

/-- Each list of types that `o` gives, `o'` gives under `σ`. -/
def LRel (σ : List Param) (o o' : Option (List Ty)) : Prop :=
  ∀ ts, o = some ts → o' = some (ts.map (sty σ))

open Classical in
/-- Whether an annotation isn't substituted by `s'` as by `s` and then `σ`, up to erasure. -/
noncomputable def annQ (σ s s' : List Param) (t : Ty) : Bool := !decide (sty s' t = sty σ (subst_type s t))

section Rel
variable {σ : List Param}

theorem orel_scalar_1 {o o' : Option Ty} (h : ORel σ o o') : ORel σ (scalar_1 o) (scalar_1 o') := by
  intro t ht
  cases o with
  | none => simp [scalar_1] at ht
  | some a =>
    simp only [scalar_1] at ht
    split at ht
    · rename_i hs; obtain rfl := Option.some.inj ht; rw [h a rfl]; simp [scalar_1, sty_scalar hs, hs]
    · cases ht

theorem orel_scalar_2 {a a' b b' : Option Ty} (ha : ORel σ a a') (hb : ORel σ b b') :
    ORel σ (scalar_2 a b) (scalar_2 a' b') := by
  intro t ht
  cases a with
  | none => simp [scalar_2] at ht
  | some x =>
  cases b with
  | none => simp [scalar_2] at ht
  | some y =>
    simp only [scalar_2] at ht
    split at ht
    · rename_i hs; obtain rfl := Option.some.inj ht; obtain ⟨hs, rfl⟩ := hs
      rw [ha _ rfl, hb _ rfl]; simp [scalar_2, sty_scalar hs, hs]
    · cases ht

theorem orel_boolean_of {o o' : Option Ty} (h : ORel σ o o') : ORel σ (boolean_of o) (boolean_of o') := by
  intro t ht
  cases o with
  | none => simp [boolean_of] at ht
  | some a =>
    simp only [boolean_of, Option.some.injEq] at ht; subst ht; rw [h a rfl]; simp [boolean_of]

theorem is_type_orel {o o' : Option Ty} (h : ORel σ o o') {u : Ty} (hu : is_type u o = true) :
    is_type (sty σ u) o' = true := by
  cases o with
  | none => simp [is_type] at hu
  | some a => simp only [is_type, decide_eq_true_eq] at hu; subst hu; rw [h a rfl]; simp [is_type]

theorem is_some_orel {o o' : Option Ty} (h : ORel σ o o') (hu : is_some_type o = true) :
    is_some_type o' = true := by
  cases o with
  | none => simp [is_some_type] at hu
  | some a => rw [h a rfl]; rfl

theorem all_boolean_map : ∀ {ts : List Ty}, all_boolean ts = true → all_boolean (ts.map (sty σ)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [all_boolean, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp [all_boolean, all_boolean_map h]

theorem all_same_map {t : Ty} : ∀ {ts : List Ty}, all_same_type t ts = true →
    all_same_type (sty σ t) (ts.map (sty σ)) = true
  | [], _ => rfl
  | u :: ts, h => by
    simp only [all_same_type, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp [all_same_type, all_same_map h]

theorem type_at_map : ∀ (ts : List Ty) (i : Int), type_at (ts.map (sty σ)) i = (type_at ts i).map (sty σ)
  | [], _ => rfl
  | t :: ts, i => by
    simp only [List.map_cons, type_at]
    split <;> simp [type_at_map ts]

theorem erase_type_eq (o : Option Ty) : erase_type o = o.map erase := by cases o <;> rfl

theorem append_types_map (f : Ty → Ty) : ∀ a b : List Ty,
    (append_types a b).map f = append_types (a.map f) (b.map f)
  | [], _ => by simp [append_types]
  | t :: a, b => by simp [append_types, append_types_map f a b]

/-- The annotations `ts`, substituted by `s'`, are those substituted by `s`, under `σ`. -/
theorem ann_map {s s' : List Param} {ts : List Ty} (h : ∀ t ∈ ts, sty s' t = sty σ (subst_type s t)) :
    erase_all (subst_types s' ts) = (erase_all (subst_types s ts)).map (sty σ) := by
  rw [erase_all_substs, erase_all_substs, List.map_map]
  apply List.map_congr_left
  intro t ht
  show sty s' t = sty σ (erase (subst_type s t))
  rw [sty_erase]; exact h t ht

theorem ann_one {s s' : List Param} {t : Ty} (h : sty s' t = sty σ (subst_type s t)) :
    erase (subst_type s' t) = sty σ (erase (subst_type s t)) := by
  rw [sty_erase]; exact h

theorem orel_guard {c c' : Prop} {i : Decidable c} {i' : Decidable c'} (hc : c → c') {x x' : Option Ty}
    (h : ORel σ x x') : ORel σ (if _ : c then x else none) (if _ : c' then x' else none) := by
  intro t ht
  by_cases h1 : c
  · simp only [h1, hc h1, ↓reduceDIte] at ht ⊢; exact h t ht
  · simp only [h1, ↓reduceDIte] at ht; cases ht

theorem is_type_orel' {o o' : Option Ty} (h : ORel σ o o') {U : Ty} (hU : sty σ U = U) :
    is_type U o = true → is_type U o' = true := fun hu => hU ▸ is_type_orel h hu

theorem orel_const {X : Ty} (hX : sty σ X = X) : ORel σ (some X) (some X) := by
  intro t ht; cases ht; rw [hX]

theorem orel_set_op {a a' b b' : Option Ty} (ha : ORel σ a a') (hb : ORel σ b b') :
    ORel σ (set_op_type a b) (set_op_type a' b') := by
  intro t h
  cases a with
  | none => simp [set_op_type] at h
  | some x =>
  cases b with
  | none => cases x <;> simp [set_op_type] at h
  | some y =>
    cases x <;> (try (simp [set_op_type] at h; done))
    cases y <;> (try (simp [set_op_type] at h; done))
    simp only [set_op_type] at h
    split at h
    · rename_i hyx; subst hyx; cases h
      rw [ha _ rfl, hb _ rfl]; simp [set_op_type]
    · cases h

theorem set_op_left {a b : Option Ty} {t : Ty} (h : set_op_type a b = some t) :
    ∃ u, t = .SetType u ∧ a = some (.SetType u) := by
  cases a with
  | none => simp [set_op_type] at h
  | some x =>
  cases b with
  | none => cases x <;> simp [set_op_type] at h
  | some y =>
    cases x <;> (try (simp [set_op_type] at h; done))
    cases y <;> (try (simp [set_op_type] at h; done))
    simp only [set_op_type] at h
    split at h
    · cases h; exact ⟨_, rfl, rfl⟩
    · cases h

end Rel

/-! ## Constructors and sorts -/

theorem tpsInL_params (xs : List Id) : ∀ ps : List Param, tpsInL xs (param_types ps) = tpsInP xs ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [param_types, tpsInL, tpsInP, tpsInL_params xs ps]

theorem field_type_tpsIn {xs : List Id} {sel : Id} : ∀ {fs : List Param} {t : Ty},
    tpsInP xs fs = true → field_type sel fs = some t → tpsIn xs t = true
  | [], _, _, h => by simp [field_type] at h
  | .Param f u :: fs, t, hp, h => by
    simp only [tpsInP, Bool.and_eq_true] at hp
    simp only [field_type] at h
    split at h
    · cases h; exact hp.1
    · exact field_type_tpsIn hp.2 h

theorem ctorClosed_of {P : Program} (h : closedCheck P = true) {k : Constructor} (hk : k ∈ progCs P) :
    ctorClosed (program_sorts P) k = true := by
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  simp only [closedCheck, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 k hk

section Sorts
variable {σ : List Param} {cs : List Constructor} {ss : List ADTSort} (hc : ∀ k ∈ cs, ctorClosed ss k = true)
include hc

theorem selector_types_map {s0 n : Id} {tparams : List Id} {inv eq : Option Id} {tps : List Ty} {sel : Id}
    (hls : lookup_sort ss s0 = .Ok (.Sort n tparams inv eq)) (hl : tparams.length = tps.length) :
    selector_types cs s0 (zip_params tparams (tps.map (sty σ))) sel =
      (selector_types cs s0 (zip_params tparams tps) sel).map (sty σ) := by
  induction cs with
  | nil => rfl
  | cons k cs ih =>
    have ih := ih (fun k hk => hc k (List.mem_cons_of_mem _ hk))
    obtain ⟨d, s2, fs⟩ := k
    have hk := hc _ List.mem_cons_self
    simp only [selector_types]
    by_cases h2 : s2 = s0
    · subst h2
      simp only [ctorClosed, hls] at hk
      simp only [↓reduceDIte]
      cases hf : field_type sel fs with
      | none => simp only; exact ih
      | some t =>
        simp only [List.map_cons, ih, sty_erase]
        rw [sty_zip σ hl (field_type_tpsIn hk hf)]
    · simp only [h2, ↓reduceDIte]; exact ih

theorem selector_type_map {s0 : Id} {tps : List Ty} {sel : Id} {T : Ty}
    (h : selector_type cs ss s0 tps sel = some T) :
    selector_type cs ss s0 (tps.map (sty σ)) sel = some (sty σ T) := by
  unfold selector_type at h ⊢
  split at h
  · rename_i n tparams inv eq hls
    split at h
    · rename_i hsa
      have hl : tparams.length = tps.length := (same_arity_iff _ _).1 hsa
      have hsa' : same_arity tparams (tps.map (sty σ)) = true := by
        rw [same_arity_iff]; simpa using hl
      simp only [hsa', ↓reduceDIte]
      rw [selector_types_map hc hls hl]
      split at h
      · rename_i t rest heq
        rw [heq]
        simp only [List.map_cons]
        split at h
        · rename_i has; cases h; simp only [all_same_map has, ↓reduceDIte]
        · cases h
      · cases h
    · cases h
  · cases h

theorem field_types_map {s0 c : Id} {K fs : List Ty} (h : field_types cs ss s0 K c = some fs) :
    ∃ fs', field_types cs ss s0 (K.map (sty σ)) c = some fs' ∧ erase_all fs' = fs.map (sty σ) := by
  unfold field_types at h ⊢
  split at h
  · rename_i d s2 fields hk
    split at h
    · rename_i n tparams inv eq hls
      split at h
      · rename_i hcond
        cases h
        obtain ⟨rfl, hsa⟩ := hcond
        have hl : tparams.length = K.length := (same_arity_iff _ _).1 hsa
        have hsa' : same_arity tparams (K.map (sty σ)) = true := by
          rw [same_arity_iff]; simpa using hl
        simp only [hsa', and_self, ↓reduceDIte]
        refine ⟨_, rfl, ?_⟩
        have hcl := hc _ (lookup_ctor_mem hk)
        simp only [ctorClosed, hls] at hcl
        rw [sty_zips σ hl (by rw [tpsInL_params]; exact hcl)]
      · cases h
    · cases h
  · cases h

end Sorts

section Checks
variable {P : Program} {σ : List Param} {gt gt' : List Instance}
  (hs : SigOk P gt) (ha : Arity P gt) (hs' : SigOk P gt') (hc : Covers σ gt gt') (hcl : closedCheck P = true)
include hs ha hs' hc hcl

theorem invariant_ok_map {ss : List ADTSort} {s0 : Id} {K : List Ty} (h : invariant_ok ss gt s0 K = true) :
    invariant_ok ss gt' s0 (K.map (sty σ)) = true := by
  unfold invariant_ok at h ⊢
  split at h
  · rename_i n tparams inv eq hls
    split at h
    · rfl
    · split at h
      · rename_i g0 us ts r hf
        obtain ⟨g1, us', ts', u', hf', e1, e2⟩ := find_sub hs ha hs' hc hcl hf
        rw [hf']
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        refine ⟨by rw [e2, ← sty_erase, h.1, sty_bool], ?_⟩
        rw [e1, ← map_sty_erase_all, h.2]; simp
      · cases h
  · cases h

theorem equality_ok_map {ss : List ADTSort} {s0 : Id} {K fs fs' : List Ty} (hfs : erase_all fs' = fs.map (sty σ))
    (h : equality_ok ss gt s0 K fs = true) : equality_ok ss gt' s0 (K.map (sty σ)) fs' = true := by
  unfold equality_ok at h ⊢
  split at h
  · rename_i n tparams inv eq hls
    split at h
    · rfl
    · split at h
      · rename_i g0 us ts r hf
        obtain ⟨g1, us', ts', u', hf', e1, e2⟩ := find_sub hs ha hs' hc hcl hf
        rw [hf']
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        refine ⟨by rw [e2, ← sty_erase, h.1, sty_bool], ?_⟩
        rw [e1, ← map_sty_erase_all, h.2, append_types_map, map_sty_erase_all, hfs]
      · cases h
  · cases h

end Checks

/-! ## Typing under the substitution -/

set_option hygiene false in
/-- Unfold the size, the annotations and the check of the comparisons of an expression. -/
local macro "prep" : tactic => `(tactic| (
  simp at hz
  simp only [anyE, Bool.or_eq_false_iff, Bool.false_or] at ha'
  simp only [cmpE, Bool.and_eq_true] at hc))

section Main
variable {P : Program} {gt gt' : List Instance} {σ s s' : List Param}
  (hs : SigOk P gt) (ha : Arity P gt) (hs' : SigOk P gt') (hcv : Covers σ gt gt')
  (hcl : closedCheck P = true)
include hs ha hs' hcv hcl

set_option maxHeartbeats 10000000 in
/-- The types under a substitution, at expressions below a size. -/
theorem type_of_subst_lt : ∀ n : Nat,
    (∀ e ctx ctx', sizeOf e < n → anyE (fun _ => false) (annQ σ s s') e = false → CtxRel σ ctx ctx' →
      cmpE P gt s σ ctx e = true → ORel σ (type_of P gt s ctx e) (type_of P gt' s' ctx' e)) ∧
    (∀ es ctx ctx', sizeOf es < n → anyL (fun _ => false) (annQ σ s s') es = false →
      CtxRel σ ctx ctx' → cmpL P gt s σ ctx es = true →
      LRel σ (type_of_list P gt s ctx es) (type_of_list P gt' s' ctx' es)) ∧
    (∀ es ctx ctx' k v, sizeOf es < n → anyPairs (fun _ => false) (annQ σ s s') es = false →
      CtxRel σ ctx ctx' → cmpPairs P gt s σ ctx es = true → type_of_pairs P gt s ctx k v es = true →
      type_of_pairs P gt' s' ctx' (sty σ k) (sty σ v) es = true)
  | 0 => ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := type_of_subst_lt n
    refine ⟨fun e ctx ctx' hz ha' hctx hc => ?_, fun es ctx ctx' hz ha' hctx hc => ?_,
      fun es ctx ctx' k v hz ha' hctx hc => ?_⟩
    · have hcs : ∀ k ∈ progCs P, ctorClosed (program_sorts P) k = true := fun k hk => ctorClosed_of hcl hk
      obtain ⟨fs, cs, ss, is', eqv, ft⟩ := P
      simp only [progCs, program_sorts] at hcs
      cases e
      case Assume a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) E1
      case Variable x =>
        intro T h
        simp only [type_of, erase_type_eq] at h ⊢
        obtain ⟨a, ha1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := hctx x
        rw [ha1] at this
        simpa [sty_erase] using this
      case Let y v b =>
        prep
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx v with
        | none => simp [h1] at h
        | some t =>
          simp only [h1] at h hc
          rw [he v ctx ctx' (by omega) ha'.1 hctx hc.1 t h1]
          exact he b _ _ (by omega) ha'.2 (hctx.cons y (erase_sty σ t)) hc.2 T h
      case Application a0 a1 =>
        prep
        have E0 := he a0 ctx ctx' (by omega) ha'.1 hctx hc.1
        have L1 := hl a1 ctx ctx' (by omega) ha'.2 hctx hc.2
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
        rw [E0 t h1]; rw [h1] at h
        cases t <;> (try (simp at h; done))
        rename_i ts u
        simp only [sty_fun]
        simp only at h
        cases h2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp [h2] at h
        | some ats =>
          simp only [h2] at h
          rw [L1 ats h2]
          split at h
          · rename_i hat; subst hat; cases h; simp
          · cases h
      case Lambda a0 a1 =>
        prep
        have hts := ann_map (σ := σ) (s := s) (s' := s') (ts := param_types a0) (fun t ht => by
          have := List.any_eq_false.1 ha'.1 t ht; simpa [annQ] using this)
        have hctx' := hctx.append (param_ids a0) (ts := erase_all (subst_types s (param_types a0)))
          (ts' := erase_all (subst_types s' (param_types a0))) (by rw [hts, List.map_map, erase_comp_sty])
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s
            (append_params (zip_params (param_ids a0) (erase_all (subst_types s (param_types a0)))) ctx) a1 with
        | none => simp [h1] at h
        | some u =>
          simp only [h1, Option.some.injEq] at h; subst h
          rw [he a1 _ _ (by omega) ha'.2 hctx' hc u h1, hts]
          simp
      case Forall a0 a1 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case UninterpretedCall _ a1 a2 =>
        intro T h; simp [type_of] at h
      case Error  =>
        intro T h; simp [type_of] at h
      case FunctionInvocation g a1 a2 =>
        prep
        have L := hl a2 ctx ctx' (by omega) ha'.2 hctx hc
        have hK := ann_map (σ := σ) (s := s) (s' := s') (ts := a1) (fun t ht => by
          have := List.any_eq_false.1 ha'.1 t ht; simpa [annQ] using this)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases hf : find_instance gt g (erase_all (subst_types s a1)) with
        | none => simp [hf] at h
        | some i =>
          obtain ⟨g0, us, ts, u⟩ := i
          obtain ⟨g1, us', ts', u', hf', e1, e2⟩ := find_sub hs ha hs' hcv hcl hf
          simp only [hK, hf']
          simp only [hf] at h
          cases h2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
          | none => simp [h2] at h
          | some ats =>
            simp only [h2] at h
            rw [L ats h2]
            split at h
            · rename_i hat; cases h; subst hat
              simp [e1, map_sty_erase_all, e2, sty_erase]
            · cases h
      case IfExpr a0 a1 a2 =>
        prep
        have Ec := he a0 ctx ctx' (by omega) ha'.1.1 hctx hc.1.1
        intro T h
        simp only [type_of] at h ⊢
        split at h
        · rename_i hb
          have hb' := is_type_orel' Ec (by simp) hb
          simp only [hb', ↓reduceDIte]
          split at h
          · rename_i het; simp only [het, ↓reduceDIte]; exact he a2 ctx ctx' (by omega) ha'.2 hctx hc.2 T h
          · rename_i het
            simp only [het, ↓reduceDIte]
            split at h
            · rename_i hef; simp only [hef, ↓reduceDIte]; exact he a1 ctx ctx' (by omega) ha'.1.2 hctx hc.1.2 T h
            · rename_i hef
              simp only [hef, ↓reduceDIte]
              cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
              | none => simp [h1] at h
              | some a =>
              cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
              | none => simp [h1, h2] at h
              | some b =>
                simp only [h1, h2] at h
                rw [he a1 ctx ctx' (by omega) ha'.1.2 hctx hc.1.2 a h1, he a2 ctx ctx' (by omega) ha'.2 hctx hc.2 b h2]
                split at h
                · rename_i hab; subst hab; cases h; simp
                · cases h
        · cases h
      case CharLiteral _ =>
        intro T h; simp only [type_of] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case BVLiteral _ _ _ =>
        intro T h; simp only [type_of] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case IntegerLiteral _ =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case FractionLiteral _ _ =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case FPLiteral _ _ _ =>
        intro T h; simp only [type_of] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case BooleanLiteral _ =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case StringLiteral _ =>
        intro T h; simp only [type_of] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case UnitLiteral  =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case RoundNearestTiesToEven  =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case RoundNearestTiesToAway  =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case RoundTowardPositive  =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case RoundTowardNegative  =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case RoundTowardZero  =>
        intro T h; simp only [type_of, Option.some.injEq] at h ⊢; subst h; simp
      case ADT c a1 a2 =>
        prep
        have L := hl a2 ctx ctx' (by omega) ha'.2 hctx hc.1
        have hK := ann_map (σ := σ) (s := s) (s' := s') (ts := a1) (fun t ht => by
          have := List.any_eq_false.1 ha'.1 t ht; simpa [annQ] using this)
        have hok := hc.2
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        simp only [hK]
        cases hcs0 : ctor_sort cs c with
        | none => simp [hcs0] at h
        | some s0 =>
          simp only [hcs0] at h ⊢
          cases hft : field_types cs ss s0 (erase_all (subst_types s a1)) c with
          | none => simp [hft] at h
          | some fs0 =>
            simp only [hft] at h
            obtain ⟨fs', hft', hfs⟩ := field_types_map hcs hft
            rw [hft']
            cases h2 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
            | none => simp [h2] at h
            | some ats =>
              simp only [h2] at h
              rw [L ats h2]
              split at h
              · rename_i hcond; cases h
                obtain ⟨⟨⟨hinv, heq⟩, hats⟩, hse⟩ := hcond
                simp only [adtOk, progCs, program_sorts, hcs0, hft] at hok
                have c1 := invariant_ok_map hs ha hs' hcv hcl hinv
                have c2 := equality_ok_map hs ha hs' hcv hcl hfs heq
                have c3 : ats.map (sty σ) = erase_all fs' := by rw [hats, hfs, map_sty_erase_all]
                have c4 : ¬ sort_has_equality ss s0 = true ∨
                    eq_types ss (eq_sorts cs ss true) true (erase_all fs') = true := by
                  rw [hfs]; cases hq : sort_has_equality ss s0 <;> simp_all
                have c5 : sort_has_equality ss s0 = true →
                    eq_types ss (eq_sorts cs ss true) true (erase_all fs') = true := fun hq => by
                  rcases c4 with c4 | c4
                  · exact absurd hq c4
                  · exact c4
                simp [hK, c1, c2, c3] <;> exact c5
              · cases h
      case IsConstructor a0 _ =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case ADTSelector a0 a1 =>
        prep
        have E0 := he a0 ctx ctx' (by omega) ha' hctx hc
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> (try (simp at h; done))
          simp only at h
          simp only [sty_adt]
          exact selector_type_map hcs h
      case Equals a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case And a0 =>
        prep
        have L := hl a0 ctx ctx' (by omega) ha' hctx hc
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some ts =>
          simp only [h1] at h
          rw [L ts h1]
          split at h
          · rename_i hb; cases h; simp [all_boolean_map hb]
          · cases h
      case Or a0 =>
        prep
        have L := hl a0 ctx ctx' (by omega) ha' hctx hc
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some ts =>
          simp only [h1] at h
          rw [L ts h1]
          split at h
          · rename_i hb; cases h; simp [all_boolean_map hb]
          · cases h
      case Implies a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2⟩ => ⟨is_type_orel' E0 (by simp) h1, is_type_orel' E1 (by simp) h2⟩) (orel_const (by simp))
      case Not a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case StringConcat a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2⟩ => ⟨is_type_orel' E0 (by simp) h1, is_type_orel' E1 (by simp) h2⟩) (orel_const (by simp))
      case SubString a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨is_type_orel' E0 (by simp) h1, is_type_orel' E1 (by simp) h2⟩, is_type_orel' E2 (by simp) h3⟩) (orel_const (by simp))
      case StringLength a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_const (by simp))
      case Plus a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case Minus a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case UMinus a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_1 E0
      case Times a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case Division a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case Remainder a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case Modulo a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case LessThan a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case GreaterThan a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case LessEquals a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case GreaterEquals a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case BVNot a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_1 E0
      case BVAnd a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case BVOr a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case BVXor a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case BVShiftLeft a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case BVAShiftRight a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case BVLShiftRight a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case BVNarrowingCast a0 _ =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case BVWideningCast a0 _ =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case BVUnsignedToSigned a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case BVSignedToUnsigned a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case BVToInt a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case IntToBV _ _ a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2⟩ => ⟨h1, is_type_orel' E0 (by simp) h2⟩) (orel_const (by simp))
      case FPEquals a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case FPAdd a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_scalar_2 E1 E2)
      case FPSub a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_scalar_2 E1 E2)
      case FPUMinus a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_1 E0
      case FPFMA a0 a1 a2 a3 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E3 := he a3 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2⟩ => ⟨is_type_orel' E0 (by simp) h1, is_some_orel (orel_scalar_2 E1 E3) h2⟩) (orel_scalar_2 E1 E2)
      case FPMul a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_scalar_2 E1 E2)
      case FPDiv a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_scalar_2 E1 E2)
      case FPAbs a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_1 E0
      case FPMax a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case FPMin a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_scalar_2 E0 E1
      case FPRound a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_scalar_1 E1)
      case Sqrt a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_type_orel' E0 (by simp)) (orel_scalar_1 E1)
      case FPCast _ _ a2 a3 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a3 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2, h3⟩ => ⟨h1, is_type_orel' E0 (by simp) h2, is_some_orel (orel_scalar_1 E1) h3⟩) (orel_const (by simp))
      case FPFromBinary _ _ a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2⟩ => ⟨h1, is_some_orel (orel_scalar_1 E0) h2⟩) (orel_const (by simp))
      case FPToBV _ _ a2 a3 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a3 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (fun ⟨h1, h2, h3⟩ => ⟨h1, is_type_orel' E0 (by simp) h2, is_some_orel (orel_scalar_1 E1) h3⟩) (orel_const (by simp))
      case FPToReal a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_guard (is_some_orel (orel_scalar_1 E0)) (orel_const (by simp))
      case FPLessThan a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case FPGreaterThan a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case FPLessEquals a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case FPGreaterEquals a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_2 E0 E1)
      case FPIsZero a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case FPIsInfinite a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case FPIsNaN a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case FPIsNegative a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case FPIsPositive a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case FPIsNormal a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case FPIsSubnormal a0 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        simp only [type_of]
        exact orel_boolean_of (orel_scalar_1 E0)
      case Tuple a0 =>
        prep
        have L := hl a0 ctx ctx' (by omega) ha' hctx hc
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1, map_tuple_type] at h
        | some ts =>
          simp only [h1, map_tuple_type, Option.some.injEq] at h; subst h
          rw [L ts h1]; simp [map_tuple_type]
      case TupleSelect a0 _ =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some t =>
          rw [E0 t h1]; rw [h1] at h
          cases t <;> simp at h <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [type_at_map]
      case FiniteSet a0 a1 =>
        prep
        have L := hl a0 ctx ctx' (by omega) ha'.1 hctx hc
        have hb : erase (subst_type s' a1) = sty σ (erase (subst_type s a1)) := ann_one (by simpa [annQ] using ha'.2)
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of_list (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp [h1] at h
        | some ats =>
          simp only [h1] at h
          rw [L ats h1]; simp only [hb]
          split at h
          · rename_i hs0; cases h; simp [all_same_map hs0]
          · cases h
      case SetAdd a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case ElementOfSet a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case SubsetOf a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case SetIntersection a0 a1 =>
        prep
        have E0 := he a0 ctx ctx' (by omega) ha'.1 hctx hc.1.1
        have E1 := he a1 ctx ctx' (by omega) ha'.2 hctx hc.1.2
        have hk := hc.2
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases hso : set_op_type (type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0)
            (type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1) with
        | none => simp [comparing_set, hso] at h
        | some t =>
          obtain ⟨u, rfl, hu⟩ := set_op_left hso
          rw [hso] at h
          simp only [comparing_set, comparing] at h
          split at h
          · cases h
            rw [orel_set_op E0 E1 _ hso]
            rw [hu] at hk
            simp only [setCmp, progCmp, progCs, program_sorts] at hk
            simp [comparing_set, comparing, hk]
          · cases h
      case SetUnion a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case SetDifference a0 a1 =>
        prep
        have E0 := he a0 ctx ctx' (by omega) ha'.1 hctx hc.1.1
        have E1 := he a1 ctx ctx' (by omega) ha'.2 hctx hc.1.2
        have hk := hc.2
        clear he hl hp
        intro T h
        simp only [type_of] at h ⊢
        cases hso : set_op_type (type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0)
            (type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1) with
        | none => simp [comparing_set, hso] at h
        | some t =>
          obtain ⟨u, rfl, hu⟩ := set_op_left hso
          rw [hso] at h
          simp only [comparing_set, comparing] at h
          split at h
          · cases h
            rw [orel_set_op E0 E1 _ hso]
            rw [hu] at hk
            simp only [setCmp, progCmp, progCs, program_sorts] at hk
            simp [comparing_set, comparing, hk]
          · cases h
      case FiniteBag a0 a1 =>
        prep
        have hb : erase (subst_type s' a1) = sty σ (erase (subst_type s a1)) := ann_one (by simpa [annQ] using ha'.2)
        have hbe := hc.2
        rw [← sty_erase] at hbe
        intro T h
        simp only [type_of] at h ⊢
        split at h
        · rename_i hcond; cases h
          have hp' := hp a0 ctx ctx' _ _ (by omega) ha'.1 hctx hc.1 hcond.2
          simp only [sty_int] at hp'
          simp only [hb]
          simp [hbe, hp']
        · cases h
      case BagAdd a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case MultiplicityInBag a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case BagIntersection a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case BagUnion a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case BagDifference a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case FiniteMap a0 a1 a2 a3 =>
        prep
        have hk : erase (subst_type s' a2) = sty σ (erase (subst_type s a2)) := ann_one (by simpa [annQ] using ha'.1.2)
        have hv : erase (subst_type s' a3) = sty σ (erase (subst_type s a3)) := ann_one (by simpa [annQ] using ha'.2)
        have E := he a1 ctx ctx' (by omega) ha'.1.1.2 hctx hc.1.2
        have hcmp := hc.2
        rw [← sty_erase] at hcmp
        simp only [progCmp, progCs, program_sorts] at hcmp
        intro T h
        simp only [type_of] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp [h1] at h
        | some v2 =>
          simp only [h1] at h
          rw [E v2 h1]; simp only [hk, hv]
          split at h
          · rename_i hcond
            obtain ⟨hpq, rfl⟩ := hcond
            have hp' := hp a0 ctx ctx' _ _ (by omega) ha'.1.1.1 hctx hc.1.1 hpq
            simp only [comparing] at h ⊢
            split at h
            · cases h; simp [hp', hcmp, hk, hv]
            · cases h
          · cases h
      case MapApply a0 a1 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        simp only [E0 t0 h1, E1 t1 h2]
        simp only [h1, h2] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case MapUpdated a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        cases h3 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp only [h1, h2, h3] at h; (repeat' split at h) <;> simp_all
        | some t2 =>
        simp only [E0 t0 h1, E1 t1 h2, E2 t2 h3]
        simp only [h1, h2, h3] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case MapMerge a0 a1 a2 =>
        prep
        try casesm* _ ∧ _
        have E0 := he a0 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E1 := he a1 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        have E2 := he a2 ctx ctx' (by omega) (by assumption) hctx (by assumption)
        clear he hl hp
        intro T h
        simp only [type_of, set_op_type, bag_op_type, comparing_set, comparing] at h ⊢
        cases h1 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a0 with
        | none => simp only [h1] at h; (repeat' split at h) <;> simp_all
        | some t0 =>
        cases h2 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a1 with
        | none => simp only [h1, h2] at h; (repeat' split at h) <;> simp_all
        | some t1 =>
        cases h3 : type_of (Program.Program fs cs ss is' eqv ft) gt s ctx a2 with
        | none => simp only [h1, h2, h3] at h; (repeat' split at h) <;> simp_all
        | some t2 =>
        simp only [E0 t0 h1, E1 t1 h2, E2 t2 h3]
        simp only [h1, h2, h3] at h
        (repeat' split at h) <;> (try obtain rfl := Option.some.inj h) <;> simp_all [sty_scalar, cmpAt, setCmp, bagCmp, mapCmp, mapFo, progCmp, progCs, program_sorts]
      case PropAnd a0 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case PropOr a0 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case PropImplies a0 a1 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case PropNot a0 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case PropEquals a0 a1 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case PropIf a0 a1 a2 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case PropAssume a0 a1 =>
        simp [cmpE] at hc
      case ExtEquals a0 a1 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case ExtElementOfSet a0 a1 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
      case ExtSubsetOf a0 a1 =>
        intro T h; simp only [type_of, hctx.ctx_vars] at h ⊢
        split at h <;> (try obtain rfl := Option.some.inj h) <;> simp_all
    · cases es with
      | nil => intro ts h; simp only [type_of_list, Option.some.injEq] at h ⊢; subst h; rfl
      | cons e es =>
        simp at hz
        simp only [anyL, Bool.or_eq_false_iff] at ha'
        simp only [cmpL, Bool.and_eq_true] at hc
        intro ts h
        simp only [type_of_list] at h ⊢
        cases h1 : type_of P gt s ctx e with
        | none => simp [h1] at h
        | some t =>
          cases h2 : type_of_list P gt s ctx es with
          | none => simp [h1, h2] at h
          | some ts' =>
            simp only [h1, h2, Option.some.injEq] at h; subst h
            rw [he e ctx ctx' (by omega) ha'.1 hctx hc.1 t h1, hl es ctx ctx' (by omega) ha'.2 hctx hc.2 ts' h2]
            rfl
    · cases es with
      | nil => intro _; simp [type_of_pairs]
      | cons pr es =>
        obtain ⟨a, b⟩ := pr
        simp at hz
        simp only [anyPairs, Bool.or_eq_false_iff] at ha'
        simp only [cmpPairs, Bool.and_eq_true] at hc
        intro h
        simp only [type_of_pairs, Bool.and_eq_true] at h ⊢
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        exact ⟨⟨is_type_orel (he a ctx ctx' (by omega) ha'.1.1 hctx hc.1.1) h1,
          is_type_orel (he b ctx ctx' (by omega) ha'.1.2 hctx hc.1.2) h2⟩,
          hp es ctx ctx' k v (by omega) ha'.2 hctx hc.2 h3⟩

end Main

end Inox.TypeOfSubst
