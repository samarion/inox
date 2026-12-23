/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedEncodes
import Inox.EncTypeLaws

/-!
# What the encoder of typed expressions makes of them has the encoded type

`enc_typed`: an expression of the input that type checks, of the type `T`, without the gaps of
`gapFree`, has an encoding (`TypedEnc.enc`) that type checks in the encoded program at `encTy N T`,
in the encodings of the context and of the substitution of type parameters (`encParams`).

The theorem takes as hypotheses what the encoded program `P` and its instances `gt'` give
(`TypesFit`): the constructors, selectors, invariants and equalities of the sorts of the input,
encoded; the instances of the functions of the input at the encoded type arguments; and the
encoder's own datatypes and functions (`HasBags`, `HasSort`, `HasWrap`, the instances of `get` and
of the invariant of the trees), at the types of the elements of bags, and those of its function
for merges of maps, at the types of the keys and the values. The sort of the encoded bags
has an equality, so that the type checker asks the fields of `Bag(tree)` to have one: the
elements of bags have types with an equality (`bagsEq`), which the theorem asks of the types of
the context, the substitution, the annotations of the expression (`eqElems`), the results of
the instances and the selectors of the input, and shows of the type of the expression.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

theorem subst_params_types (s : List Param) : ∀ ps : List Param,
    subst_params s ps = subst_types s (param_types ps)
  | [] => rfl
  | .Param _ t :: ps => by simp only [subst_params, param_types, subst_types, subst_params_types s ps]

theorem subst_types_append_types (s : List Param) : ∀ ts us : List Ty,
    subst_types s (append_types ts us) = append_types (subst_types s ts) (subst_types s us)
  | [], _ => rfl
  | t :: ts, us => by
    simp only [append_types, subst_types, subst_types_append_types s ts us]

/-- A substitution doesn't read refinements. -/
theorem subst_of_refines (s : List Param) {T A : Ty} (h : Refines T A) :
    subst_type s A = subst_type s T := by
  induction h with
  | refl => rfl
  | refine _ ih => simp only [subst_type]; exact ih
  | tupleCons _ _ ih1 ih2 =>
    simp only [subst_type, subst_types, Ty.TupleType.injEq] at ih2 ⊢; rw [ih1, ih2]
  | bag _ ih => simp only [subst_type, ih]
  | set _ ih => simp only [subst_type, ih]
  | map _ _ ih1 ih2 => simp only [subst_type, ih1, ih2]
  | adt _ ih => simp only [subst_type, Ty.TupleType.injEq] at ih ⊢; rw [ih]
  | fn _ _ ih1 ih2 => simp only [subst_type, Ty.TupleType.injEq] at ih1 ⊢; rw [ih1, ih2]
  | pi _ _ ih1 ih2 =>
    simp only [subst_type, Ty.TupleType.injEq] at ih1 ⊢; rw [subst_params_types, ih1, ih2]
  | sigma _ ih =>
    simp only [subst_type, Ty.TupleType.injEq] at ih ⊢
    rw [← ih, subst_types_append_types, subst_params_types]; rfl

theorem encTy_scalar (N : Names) {t : Ty} (h : scalar_type t = true) : encTy N t = t := by
  cases t <;> simp_all [scalar_type, encTy]

theorem encTys_boolean (N : Names) : ∀ {ts : List Ty}, all_boolean ts = true → encTys N ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [all_boolean, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp [encTys, encTy, encTys_boolean N h]

theorem is_error_of_typed {P : Program} {gt : List Instance} {sub c : List Param} {a : Expr}
    {T : Ty} (h : type_of P gt sub c a = some T) : is_error a = false := by
  cases a <;> try rfl
  cases P; simp [type_of] at h

theorem selector_types_erased {cs : List Constructor} {s : Id} {sub : List Param} {sel : Id} :
    ∀ {t : Ty}, t ∈ selector_types cs s sub sel → erase t = t := by
  induction cs with
  | nil => intro t h; simp [selector_types] at h
  | cons c cs ih =>
    intro t h
    obtain ⟨_, s2, fs⟩ := c
    simp only [selector_types] at h
    split at h
    · split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact erase_erase _
        · exact ih h
      · exact ih h
    · exact ih h

theorem selector_type_erased {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty}
    {sel : Id} {T : Ty} (h : selector_type cs ss s tps sel = some T) : erase T = T := by
  unfold selector_type at h
  split at h
  · split at h
    · split at h
      · cases h; rename_i hsel _; exact selector_types_erased (by rw [hsel]; exact List.mem_cons_self)
      · cases h
    · cases h
  · cases h

theorem type_at_erased : ∀ {ts : List Ty} {i : Int} {T : Ty}, erase_all ts = ts →
    type_at ts i = some T → erase T = T
  | [], _, _, _, h => by simp [type_at] at h
  | t :: ts, i, T, he, h => by
    simp only [erase_all, List.cons.injEq] at he
    simp only [type_at] at h
    split at h
    · cases h; exact he.1
    · exact type_at_erased he.2 h

theorem bagsEqs_of_any {ss : List ADTSort} {es : List Id} : ∀ {ts : List Ty},
    ts.any (fun t => !bagsEq ss es t) = false → bagsEqs ss es ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    simp only [bagsEqs, h.1, bagsEqs_of_any (by simpa using h.2), Bool.and_self]

theorem ctx_type_zip_mem : ∀ {ids : List Id} {ts : List Ty} {x : Id} {u : Ty},
    ctx_type (zip_params ids ts) x = some u → u ∈ ts
  | [], _, _, _, h => by simp [zip_params, ctx_type] at h
  | _ :: _, [], _, _, h => by simp [zip_params, ctx_type] at h
  | y :: ids, t :: ts, x, u, h => by
    simp only [zip_params, ctx_type] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctx_type_zip_mem h)

/-! ## More of the encoder's terms -/

section Blocks2
variable {N : Names} {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort}
  {is2 : List Interpretation} {eqv2 : FunctionEquality} {ft2 : FunctionTypes} {gt' : List Instance}
  {sub' c : List Param} {inv bi eq : Id} {A t : Ty}

theorem var_typed {x : Id} {u : Ty} (h : ctx_type c x = some u) (he : erase u = u) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.Variable x) = some u := by
  rw [type_of]; simp [h, erase_type, he]

theorem int_typed (n : Int) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.IntegerLiteral n) = some .IntegerType := by
  rw [type_of]

theorem bool_typed (b : Bool) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.BooleanLiteral b) = some .BooleanType := by
  rw [type_of]

theorem gt0_typed {m : Expr}
    (hm : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c m = some .IntegerType) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.GreaterThan m (.IntegerLiteral 0)) =
      some .BooleanType := by
  rw [type_of]; simp [hm, int_typed, scalar_2, scalar_type, boolean_of]

theorem ite_typed {d a b : Expr} {T : Ty}
    (hd : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c d = some .BooleanType)
    (ha : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c a = some T)
    (hb : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c b = some T) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.IfExpr d a b) = some T := by
  rw [type_of]; simp [hd, is_type, is_error_of_typed ha, is_error_of_typed hb, ha, hb]

theorem tree_typed {b : Expr}
    (hs : selector_type cs' ss' N.wbag [encTy N t] N.tree = some (.ADTType N.bag [encTy N t]))
    (hb : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c b = some (.ADTType N.wbag [encTy N t])) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (treeOf N b) = some (.ADTType N.bag [encTy N t]) := by
  rw [treeOf, type_of]; simp [hb, hs]

theorem get_typed {nm : Id} {itps ts : List Ty} {u : Ty} {tr x : Expr}
    (hA : erase (subst_type sub' A) = encTy N t)
    (hg : find_instance gt' N.get [encTy N t] = some (.Instance nm itps ts u))
    (hts : erase_all ts = [.ADTType N.bag [encTy N t], encTy N t]) (hu : erase u = .IntegerType)
    (htr : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c tr = some (.ADTType N.bag [encTy N t]))
    (hx : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c x = some (encTy N t)) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.FunctionInvocation N.get [A] [tr, x]) =
      some .IntegerType := by
  rw [type_of]; simp [subst_types, erase_all, hA, hg, type_of_list, htr, hx, hts, hu]

/-- What the program of the constructors `cs` and sorts `ss`, with the instances `gt'`, gives the
encoder's trees of the elements of the type `t`, at the type argument `A`. -/
structure TreeAt (N : Names) (inv bi eq : Id) (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) (is : List Interpretation) (eqv : FunctionEquality) (ft : FunctionTypes)
    (gt' : List Instance) (sub' : List Param) (A t : Ty) : Prop where
  bags : HasBags N (.Program fs cs ss is eqv ft)
  sort : HasSort N inv bi (.Program fs cs ss is eqv ft)
  wrap : HasWrap N eq (.Program fs cs ss is eqv ft)
  subst : erase (subst_type sub' A) = encTy N t
  erased : erase (encTy N t) = encTy N t
  inv : invariant_ok ss gt' N.bag [encTy N t] = true
  eqTree : eq_type ss (eq_sorts cs ss true) true (.ADTType N.bag [encTy N t]) = true
  sel : selector_type cs ss N.wbag [encTy N t] N.tree = some (.ADTType N.bag [encTy N t])
  get : ∃ nm itps ts u, find_instance gt' N.get [encTy N t] = some (.Instance nm itps ts u) ∧
    erase_all ts = [.ADTType N.bag [encTy N t], encTy N t] ∧ erase u = .IntegerType

theorem TreeAt.leaf (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.leaf [A] []) =
      some (.ADTType N.bag [encTy N t]) :=
  leaf_typed h.sort h.subst h.inv

theorem TreeAt.node (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {a l r : Expr}
    (ha : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c a = some .IntegerType)
    (hl : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c l = some (.ADTType N.bag [encTy N t]))
    (hr : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c r = some (.ADTType N.bag [encTy N t])) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.node [A] [a, l, r]) =
      some (.ADTType N.bag [encTy N t]) :=
  node_typed h.bags h.sort h.subst h.erased h.inv ha hl hr

theorem TreeAt.elem (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {k m : Expr}
    (hk : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c k = some (encTy N t))
    (hm : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c m = some .IntegerType) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.elem [A] [k, m]) =
      some (.ADTType N.bag [encTy N t]) :=
  elem_typed h.bags h.sort h.subst h.erased h.inv hk hm

theorem TreeAt.wrapT (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {tr : Expr}
    (htr : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c tr = some (.ADTType N.bag [encTy N t])) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.wrap [A] [tr]) =
      some (.ADTType N.wbag [encTy N t]) :=
  wrap_typed h.wrap h.subst h.erased h.eqTree htr

theorem TreeAt.tree (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t) {b : Expr}
    (hb : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c b = some (.ADTType N.wbag [encTy N t])) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (treeOf N b) = some (.ADTType N.bag [encTy N t]) :=
  tree_typed h.sel hb

theorem TreeAt.getT (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {tr x : Expr}
    (htr : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c tr = some (.ADTType N.bag [encTy N t]))
    (hx : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c x = some (encTy N t)) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.FunctionInvocation N.get [A] [tr, x]) =
      some .IntegerType := by
  obtain ⟨nm, itps, ts, u, hg, hts, hu⟩ := h.get
  exact get_typed h.subst hg hts hu htr hx

/-- The tree of a bag of one element. -/
theorem TreeAt.single (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {e' m' : Expr}
    (he : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c e' = some (encTy N t))
    (hm : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c m' = some .IntegerType) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (singleTree N A e' m') =
      some (.ADTType N.wbag [encTy N t]) := by
  rw [singleTree]
  exact h.wrapT (ite_typed (bool_typed _) h.leaf (h.node (int_typed _) h.leaf
    (ite_typed (gt0_typed hm) (h.elem he hm) h.leaf)))

/-- The tree of a bag of one element of a positive literal multiplicity. -/
theorem TreeAt.singleLit (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {e' : Expr} (n : Int)
    (he : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c e' = some (encTy N t)) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c
      (.ADT N.wrap [A] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [A] [])
        (.ADT N.node [A] [.IntegerLiteral 0, .ADT N.leaf [A] [], .ADT N.elem [A] [e', .IntegerLiteral n]])]) =
      some (.ADTType N.wbag [encTy N t]) :=
  h.wrapT (ite_typed (bool_typed _) h.leaf (h.node (int_typed _) h.leaf (h.elem he (int_typed _))))

/-- The tree of a bag in which the encoder sets the multiplicity of an element. -/
theorem TreeAt.set (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {b x y : Id} (hb : ctx_type c b = some (.ADTType N.wbag [encTy N t]))
    (hx : ctx_type c x = some (encTy N t)) (hy : ctx_type c y = some .IntegerType) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (setTree N A b x y) =
      some (.ADTType N.wbag [encTy N t]) := by
  have eb : erase (Ty.ADTType N.wbag [encTy N t]) = .ADTType N.wbag [encTy N t] := by
    simp [erase, erase_all, h.erased]
  have vb := var_typed (fs' := fs') (cs' := cs') (ss' := ss') (is2 := is2) (eqv2 := eqv2)
    (ft2 := ft2) (gt' := gt') (sub' := sub') hb eb
  have vx := var_typed (fs' := fs') (cs' := cs') (ss' := ss') (is2 := is2) (eqv2 := eqv2)
    (ft2 := ft2) (gt' := gt') (sub' := sub') hx h.erased
  have vy := var_typed (fs' := fs') (cs' := cs') (ss' := ss') (is2 := is2) (eqv2 := eqv2)
    (ft2 := ft2) (gt' := gt') (sub' := sub') hy rfl
  rw [setTree]
  exact h.wrapT (h.node (int_typed _) (h.node (int_typed _) (h.tree vb)
    (h.elem vx (h.getT (h.tree vb) vx))) (ite_typed (gt0_typed vy) (h.elem vx vy) h.leaf))

/-- Adding encoded elements to an encoded bag keeps its type. -/
theorem TreeAt.snocsT (h : TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' sub' A t)
    {K : EncCfg} (hK : ∀ x e, K.fresh e = x → occurs_free x e = false) :
    ∀ (qs : List ExprPair) (acc : Expr),
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c acc = some (.ADTType N.wbag [encTy N t]) →
    (∀ e' m', ExprPair.ExprPair e' m' ∈ qs →
      (∀ c', (∀ z, occurs_free z e' = true → ctx_type c' z = ctx_type c z) →
        type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c' e' = some (encTy N t)) ∧
      (∀ c', (∀ z, occurs_free z m' = true → ctx_type c' z = ctx_type c z) →
        type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c' m' = some .IntegerType)) →
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (snocs N K A acc qs) =
      some (.ADTType N.wbag [encTy N t])
  | [], acc, hacc, _ => hacc
  | .ExprPair e' m' :: qs, acc, hacc, hq => by
    simp only [snocs]
    refine h.snocsT hK qs _ ?_ (fun e2 m2 hm => hq e2 m2 (List.mem_cons_of_mem _ hm))
    obtain ⟨he, hm⟩ := hq e' m' List.mem_cons_self
    obtain ⟨b, hb⟩ : ∃ b, K.fresh (.Tuple [e', m']) = b := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, K.fresh (.Tuple [.Variable b, m']) = x := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, K.fresh (.Tuple [.Variable b, .Variable x]) = y := ⟨_, rfl⟩
    have fb := hK _ _ hb
    have fx := hK _ _ hx
    have fy := hK _ _ hy
    simp only [occurs_free, occurs_free_exprs, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      and_true] at fb fx fy
    simp only [snocStep, hb, hx, hy]
    have he2 := he (.Param b (.ADTType N.wbag [encTy N t]) :: c) (fun z hz => by
      have hne : z ≠ b := fun h => by rw [h] at hz; simp_all
      simp [ctx_type, hne])
    have hm2 := hm (.Param x (encTy N t) :: .Param b (.ADTType N.wbag [encTy N t]) :: c) (fun z hz => by
      have hne : z ≠ b := fun h => by rw [h] at hz; simp_all
      have hnx : z ≠ x := fun h => by rw [h] at hz; simp_all
      simp [ctx_type, hne, hnx])
    have hbx : b ≠ x := fun h => fx.1 (by rw [h])
    have hby : b ≠ y := fun h => fy.1 (by rw [h])
    have hxy : x ≠ y := fun h => fy.2 (by rw [h])
    have st := h.set (c := .Param y .IntegerType :: .Param x (encTy N t) ::
      .Param b (.ADTType N.wbag [encTy N t]) :: c) (b := b) (x := x) (y := y)
      (by simp [ctx_type, hbx, hby]) (by simp [ctx_type, hxy]) (by simp [ctx_type])
    rw [type_of]; simp only [hacc]
    rw [type_of]; simp only [he2]
    rw [type_of]; simp only [hm2]
    exact st

end Blocks2

/-! ## The types at which the encoding instantiates functions and datatypes

The encoded program checks a value under a finite list of instances of its functions, which are
monomorphic, so the encoder's `get` and the invariant of its datatype have instances only at the
types of elements that the encoding of a value uses: those that its calls and constructions are
annotated with (`tysE`). -/

/-- The type arguments of a call or a construction. -/
def argTys : Expr → List Ty
  | .ADT _ tps _ => tps
  | .FunctionInvocation _ tps _ => tps
  | _ => []

mutual
/-- The type arguments of the calls and constructions of an expression. -/
def tysE (e : Expr) : List Ty :=
  argTys e ++ match e with
  | .Assume a0 a1 => tysE a0 ++ tysE a1
  | .Variable _ => []
  | .Let _ a1 a2 => tysE a1 ++ tysE a2
  | .Application a0 a1 => tysE a0 ++ tysL a1
  | .Lambda _ a1 => tysE a1
  | .Forall _ a1 => tysE a1
  | .UninterpretedCall _ _ a2 => tysL a2
  | .Error => []
  | .FunctionInvocation _ _ a2 => tysL a2
  | .IfExpr a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .CharLiteral _ => []
  | .BVLiteral _ _ _ => []
  | .IntegerLiteral _ => []
  | .FractionLiteral _ _ => []
  | .FPLiteral _ _ _ => []
  | .BooleanLiteral _ => []
  | .StringLiteral _ => []
  | .UnitLiteral => []
  | .RoundNearestTiesToEven => []
  | .RoundNearestTiesToAway => []
  | .RoundTowardPositive => []
  | .RoundTowardNegative => []
  | .RoundTowardZero => []
  | .ADT _ _ a2 => tysL a2
  | .IsConstructor a0 _ => tysE a0
  | .ADTSelector a0 _ => tysE a0
  | .Equals a0 a1 => tysE a0 ++ tysE a1
  | .And a0 => tysL a0
  | .Or a0 => tysL a0
  | .Implies a0 a1 => tysE a0 ++ tysE a1
  | .Not a0 => tysE a0
  | .StringConcat a0 a1 => tysE a0 ++ tysE a1
  | .SubString a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .StringLength a0 => tysE a0
  | .Plus a0 a1 => tysE a0 ++ tysE a1
  | .Minus a0 a1 => tysE a0 ++ tysE a1
  | .UMinus a0 => tysE a0
  | .Times a0 a1 => tysE a0 ++ tysE a1
  | .Division a0 a1 => tysE a0 ++ tysE a1
  | .Remainder a0 a1 => tysE a0 ++ tysE a1
  | .Modulo a0 a1 => tysE a0 ++ tysE a1
  | .LessThan a0 a1 => tysE a0 ++ tysE a1
  | .GreaterThan a0 a1 => tysE a0 ++ tysE a1
  | .LessEquals a0 a1 => tysE a0 ++ tysE a1
  | .GreaterEquals a0 a1 => tysE a0 ++ tysE a1
  | .BVNot a0 => tysE a0
  | .BVAnd a0 a1 => tysE a0 ++ tysE a1
  | .BVOr a0 a1 => tysE a0 ++ tysE a1
  | .BVXor a0 a1 => tysE a0 ++ tysE a1
  | .BVShiftLeft a0 a1 => tysE a0 ++ tysE a1
  | .BVAShiftRight a0 a1 => tysE a0 ++ tysE a1
  | .BVLShiftRight a0 a1 => tysE a0 ++ tysE a1
  | .BVNarrowingCast a0 _ => tysE a0
  | .BVWideningCast a0 _ => tysE a0
  | .BVUnsignedToSigned a0 => tysE a0
  | .BVSignedToUnsigned a0 => tysE a0
  | .BVToInt a0 => tysE a0
  | .IntToBV _ _ a2 => tysE a2
  | .FPEquals a0 a1 => tysE a0 ++ tysE a1
  | .FPAdd a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .FPSub a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .FPUMinus a0 => tysE a0
  | .FPFMA a0 a1 a2 a3 => tysE a0 ++ tysE a1 ++ tysE a2 ++ tysE a3
  | .FPMul a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .FPDiv a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .FPAbs a0 => tysE a0
  | .FPMax a0 a1 => tysE a0 ++ tysE a1
  | .FPMin a0 a1 => tysE a0 ++ tysE a1
  | .FPRound a0 a1 => tysE a0 ++ tysE a1
  | .Sqrt a0 a1 => tysE a0 ++ tysE a1
  | .FPCast _ _ a2 a3 => tysE a2 ++ tysE a3
  | .FPFromBinary _ _ a2 => tysE a2
  | .FPToBV _ _ a2 a3 => tysE a2 ++ tysE a3
  | .FPToReal a0 => tysE a0
  | .FPLessThan a0 a1 => tysE a0 ++ tysE a1
  | .FPGreaterThan a0 a1 => tysE a0 ++ tysE a1
  | .FPLessEquals a0 a1 => tysE a0 ++ tysE a1
  | .FPGreaterEquals a0 a1 => tysE a0 ++ tysE a1
  | .FPIsZero a0 => tysE a0
  | .FPIsInfinite a0 => tysE a0
  | .FPIsNaN a0 => tysE a0
  | .FPIsNegative a0 => tysE a0
  | .FPIsPositive a0 => tysE a0
  | .FPIsNormal a0 => tysE a0
  | .FPIsSubnormal a0 => tysE a0
  | .Tuple a0 => tysL a0
  | .TupleSelect a0 _ => tysE a0
  | .FiniteSet a0 _ => tysL a0 ++ []
  | .SetAdd a0 a1 => tysE a0 ++ tysE a1
  | .ElementOfSet a0 a1 => tysE a0 ++ tysE a1
  | .SubsetOf a0 a1 => tysE a0 ++ tysE a1
  | .SetIntersection a0 a1 => tysE a0 ++ tysE a1
  | .SetUnion a0 a1 => tysE a0 ++ tysE a1
  | .SetDifference a0 a1 => tysE a0 ++ tysE a1
  | .FiniteBag a0 _ => tysP a0 ++ []
  | .BagAdd a0 a1 => tysE a0 ++ tysE a1
  | .MultiplicityInBag a0 a1 => tysE a0 ++ tysE a1
  | .BagIntersection a0 a1 => tysE a0 ++ tysE a1
  | .BagUnion a0 a1 => tysE a0 ++ tysE a1
  | .BagDifference a0 a1 => tysE a0 ++ tysE a1
  | .FiniteMap a0 a1 _ _ => tysP a0 ++ tysE a1 ++ []
  | .MapApply a0 a1 => tysE a0 ++ tysE a1
  | .MapUpdated a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .MapMerge a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .PropAnd a0 => tysL a0
  | .PropOr a0 => tysL a0
  | .PropImplies a0 a1 => tysE a0 ++ tysE a1
  | .PropNot a0 => tysE a0
  | .PropEquals a0 a1 => tysE a0 ++ tysE a1
  | .PropIf a0 a1 a2 => tysE a0 ++ tysE a1 ++ tysE a2
  | .PropAssume a0 a1 => tysE a0 ++ tysE a1
  | .ExtEquals a0 a1 => tysE a0 ++ tysE a1
  | .ExtElementOfSet a0 a1 => tysE a0 ++ tysE a1
  | .ExtSubsetOf a0 a1 => tysE a0 ++ tysE a1
def tysL : List Expr → List Ty
  | [] => []
  | e :: es => tysE e ++ tysL es
def tysP : List ExprPair → List Ty
  | [] => []
  | .ExprPair a b :: es => tysE a ++ tysE b ++ tysP es
end

/-! ## The hypotheses -/

/-- What the typing of encodings needs of the constructors `cs` and sorts `ss` of the input, of
the instances `gt` of its functions, of the substitution `sub` of type parameters, of the encoded
program's constructors `cs'`, sorts `ss'` and instances `gt'`, and of the encoder's configuration
`K`. `es` are the sorts of the input with an equality, by their fields (`eq_sorts`). -/
structure TypesFit (N : Names) (K : EncCfg) (cs : List Constructor) (ss : List ADTSort)
    (cs' : List Constructor) (ss' : List ADTSort) (gt gt' : List Instance) (sub : List Param)
    (U : Ty → Prop) : Prop where
  /-- The constructors of the input are those of the encoded program, of the encoded fields. -/
  ctor : ∀ c s, ctor_sort cs c = some s → ctor_sort cs' c = some s
  fields : ∀ c s tps fts, ctor_sort cs c = some s → field_types cs ss s tps c = some fts →
    field_types cs' ss' s (encTys N tps) c = some (encTys N fts)
  inv : ∀ c s tps, ctor_sort cs c = some s → invariant_ok ss gt s tps = true →
    invariant_ok ss' gt' s (encTys N tps) = true
  sel : ∀ s tps sel T, selector_type cs ss s tps sel = some T →
    selector_type cs' ss' s (encTys N tps) sel = some (encTy N T)
  /-- The equalities of the sorts are kept. -/
  ctorEq : ∀ c s, ctor_sort cs c = some s → sort_has_equality ss' s = sort_has_equality ss s
  hasEq : ∀ s, sort_has_equality ss s = true → sort_has_equality ss' s = true
  eqSorts : ∀ s, mem_id s (eq_sorts cs ss true) = true → mem_id s (eq_sorts cs' ss' true) = true
  arity : ∀ s ts, sort_arity_fits ss s ts = true → sort_arity_fits ss' s (encTys N ts) = true
  /-- The instances of the input have encoded counterparts. -/
  call : ∀ g tps nm itps ts u, find_instance gt g tps = some (.Instance nm itps ts u) →
    ∃ nm' itps' ts' u', find_instance gt' g (encTys N tps) = some (.Instance nm' itps' ts' u') ∧
      erase_all ts' = encTys N (erase_all ts) ∧ erase u' = encTy N (erase u)
  /-- The elements of bags in the types of the input have an equality. -/
  selEq : ∀ s tps sel T, selector_type cs ss s tps sel = some T →
    bagsEqs ss (eq_sorts cs ss true) tps = true → bagsEq ss (eq_sorts cs ss true) T = true
  callEq : ∀ g tps nm itps ts u, find_instance gt g tps = some (.Instance nm itps ts u) →
    bagsEq ss (eq_sorts cs ss true) (erase u) = true
  subEq : ∀ x u, ctx_type sub x = some u → bagsEq ss (eq_sorts cs ss true) u = true
  /-- The encoder's trees, at the types of elements with an equality. -/
  treeSel : ∀ t, erase t = t →
    selector_type cs' ss' N.wbag [encTy N t] N.tree = some (.ADTType N.bag [encTy N t])
  treeInv : ∀ t, erase t = t → groundEq ss (eq_sorts cs ss true) t = true → U (encTy N t) →
    invariant_ok ss' gt' N.bag [encTy N t] = true
  treeSort : mem_id N.bag (eq_sorts cs' ss' true) = true
  get : ∀ t, erase t = t → groundEq ss (eq_sorts cs ss true) t = true → U (encTy N t) →
    ∃ nm itps ts u, find_instance gt' N.get [encTy N t] = some (.Instance nm itps ts u) ∧
      erase_all ts = [.ADTType N.bag [encTy N t], encTy N t] ∧ erase u = .IntegerType
  /-- The types that the encoder gives the elements of the trees are those of the elements, once
  substituted and erased; the variables that it binds are fresh. -/
  elemOp : ∀ t, erase t = t → groundEq ss (eq_sorts cs ss true) t = true →
    erase (subst_type sub (K.elemTy t)) = t
  elemLit : ∀ base, Refines (K.elemTy base) base
  fresh : ∀ x e, K.fresh e = x → occurs_free x e = false
  /-- The encoder's function of merges of maps, at the encoded types of the keys and the values. -/
  merge : ∀ f, K.merge = some f → ∀ k v, erase k = k → erase v = v →
    ∃ nm itps ts u, find_instance gt' f (encTys N (erase_all (subst_types sub [k, v]))) =
      some (.Instance nm itps ts u) ∧
      erase_all ts = [.SetType (encTy N k), .MapType (encTy N k) (encTy N v),
        .MapType (encTy N k) (encTy N v)] ∧ erase u = .MapType (encTy N k) (encTy N v)

/-- A literal bag whose elements have no equality. -/
def litNoEq (ss : List ADTSort) (es : List Id) : Expr → Bool
  | .FiniteBag _ base => !groundEq ss es base
  | _ => false

/-- The elements of bags in the types that annotate the expression, and of its literal bags, have
an equality. -/
def eqElems (ss : List ADTSort) (es : List Id) (e : Expr) : Bool :=
  !anyE (litNoEq ss es) (fun t => !bagsEq ss es t) e

theorem encSingle_of_not_lit {N : Names} {K : EncCfg} {A : Ty} {m e' m' : Expr}
    (h : ∀ n, m ≠ .IntegerLiteral n) :
    encSingle N K A m e' m' = .Let (K.fresh m') e' (singleTree N A (.Variable (K.fresh m')) m') := by
  cases m <;> first | rfl | exact absurd rfl (h _)

theorem fv_encSingle_e {N : Names} {K : EncCfg} {A : Ty} {m e' m' : Expr} {x : Id}
    (h : occurs_free x e' = true) : occurs_free x (encSingle N K A m e' m') = true := by
  by_cases hl : ∃ n, m = .IntegerLiteral n
  · obtain ⟨n, rfl⟩ := hl
    by_cases hn : 0 < n
    · simp [encSingle, hn, occurs_free, occurs_free_exprs, h]
    · simp [encSingle, hn, occurs_free, h]
  · rw [encSingle_of_not_lit (fun n h' => hl ⟨n, h'⟩)]; simp [occurs_free, h]

theorem fv_encSingle_m {N : Names} {K : EncCfg} (hK : ∀ x e, K.fresh e = x → occurs_free x e = false)
    {A : Ty} {m e' m' : Expr} {x : Id} (h : occurs_free x m' = true)
    (hl : ∀ n, m = .IntegerLiteral n → m' = .IntegerLiteral n) :
    occurs_free x (encSingle N K A m e' m') = true := by
  by_cases hl' : ∃ n, m = .IntegerLiteral n
  · obtain ⟨n, rfl⟩ := hl'
    rw [hl n rfl] at h; simp [occurs_free] at h
  · rw [encSingle_of_not_lit (fun n h' => hl' ⟨n, h'⟩)]
    have hf := hK _ _ (rfl : K.fresh m' = _)
    have hne : x ≠ K.fresh m' := fun h' => by rw [h'] at h; simp_all
    simp [occurs_free, singleTree, occurs_free_exprs, h, hne]

/-! ## Every encoding has the encoded type -/

section Main
variable {N : Names} {K : EncCfg} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}
  {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort}
  {is2 : List Interpretation} {eqv2 : FunctionEquality} {ft2 : FunctionTypes}
  {gt gt' : List Instance} {sub : List Param} {inv bi eq : Id} {U : Ty → Prop}

/-- The trees of the elements of a type `t` with an equality, erased. -/
theorem TypesFit.treeAt (hF : TypesFit N K cs ss cs' ss' gt gt' sub U)
    (hP : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2))
    (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hW : HasWrap N eq (.Program fs' cs' ss' is2 eqv2 ft2)) {A t : Ty} (ht : erase t = t)
    (hq : groundEq ss (eq_sorts cs ss true) t = true)
    (hA : erase (subst_type (encParams N sub) A) = encTy N t) (hU : U (encTy N t)) :
    TreeAt N inv bi eq fs' cs' ss' is2 eqv2 ft2 gt' (encParams N sub) A t where
  bags := hP
  sort := hS
  wrap := hW
  subst := hA
  erased := by rw [erase_enc, ht]
  inv := hF.treeInv t ht hq hU
  eqTree := by
    obtain ⟨_, hbag, _⟩ := hS
    obtain ⟨_, hwbag⟩ := hW
    have hw : sort_has_equality ss' N.wbag = true := by simp [sort_has_equality, hwbag]
    have := eq_type_encTy (N := N) hw hF.hasEq hF.eqSorts hF.arity t (eq_of_groundEq t hq)
    simp [eq_type, eq_types, sort_has_equality, hbag, hF.treeSort, sort_arity_fits, ids_fit, this]
  sel := hF.treeSel t ht
  get := hF.get t ht hq hU

/-- The type of the elements of the trees of an operation on bags. -/
theorem TypesFit.opElem (hF : TypesFit N K cs ss cs' ss' gt gt' sub U) {t : Ty} (ht : erase t = t)
    (hq : groundEq ss (eq_sorts cs ss true) t = true) :
    erase (subst_type (encParams N sub) (encTy N (K.elemTy t))) = encTy N t := by
  rw [erase_subst_enc, hF.elemOp t ht hq]

/-- The type of the elements of the trees of a literal. -/
theorem TypesFit.litElem (hF : TypesFit N K cs ss cs' ss' gt gt' sub U) (base : Ty) :
    erase (subst_type (encParams N sub) (encTy N (K.elemTy base))) = encTy N (erase (subst_type sub base)) := by
  rw [erase_subst_enc, subst_of_refines sub (hF.elemLit base)]

/-- The free variables of the elements of a bag are free in its encoding. -/
theorem fv_snocs_pair {K : EncCfg} (hK : ∀ x e, K.fresh e = x → occurs_free x e = false) {A : Ty}
    {z : Id} : ∀ (l : List ExprPair) (acc : Expr) (e' m' : Expr), ExprPair.ExprPair e' m' ∈ l →
    (occurs_free z e' = true ∨ occurs_free z m' = true) → occurs_free z (snocs N K A acc l) = true
  | [], _, _, _, hm, _ => by simp at hm
  | .ExprPair a b :: l, acc, e', m', hm, hz => by
    simp only [snocs]
    rcases List.mem_cons.1 hm with h | h
    · simp only [ExprPair.ExprPair.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      apply fv_snocs_mono
      have fb := hK _ _ (rfl : K.fresh (.Tuple [e', m']) = _)
      have fx := hK _ _ (rfl : K.fresh (.Tuple [.Variable (K.fresh (.Tuple [e', m'])), m']) = _)
      simp only [occurs_free, occurs_free_exprs, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        and_true] at fb fx
      rcases hz with hz | hz
      · have hne : z ≠ K.fresh (.Tuple [e', m']) := fun h => by rw [h] at hz; simp_all
        simp [snocStep, occurs_free, hz, hne]
      · have hne : z ≠ K.fresh (.Tuple [e', m']) := fun h => by rw [h] at hz; simp_all
        have hnx : z ≠ K.fresh (.Tuple [.Variable (K.fresh (.Tuple [e', m'])), m']) :=
          fun h => by rw [h] at hz; simp_all
        simp [snocStep, occurs_free, hz, hne, hnx]
    · exact fv_snocs_pair hK l _ e' m' h hz

theorem mem_encPairs {P : Program} {ctx : List Param} {e' m' : Expr} : ∀ {l : List ExprPair},
    ExprPair.ExprPair e' m' ∈ encPairs N K P gt sub ctx l →
    ∃ e m, ExprPair.ExprPair e m ∈ l ∧ e' = enc N K P gt sub ctx e ∧ m' = enc N K P gt sub ctx m
  | [], h => by simp [encPairs] at h
  | .ExprPair a b :: l, h => by
    simp only [encPairs, List.mem_cons, ExprPair.ExprPair.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨a, b, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨e, m, hm, h1, h2⟩ := mem_encPairs h
      exact ⟨e, m, List.mem_cons_of_mem _ hm, h1, h2⟩

theorem U_of {U : Ty → Prop} {s : List Param} {L : List Ty} {A T : Ty}
    (hU : ∀ A ∈ L, U (erase (subst_type s A))) (hA : erase (subst_type s A) = T) (hm : A ∈ L) : U T :=
  hA ▸ hU A hm

theorem tys_encSingle_A {A0 : Ty} {m e' m' : Expr} : A0 ∈ tysE (encSingle N K A0 m e' m') := by
  unfold encSingle
  split
  · split <;> simp [tysE, argTys, singleTree]
  · simp [tysE, argTys, singleTree]

theorem tys_encPairs {P : Program} (ctx : List Param) {A : Ty} {a b : Expr} : ∀ {es : List ExprPair},
    ExprPair.ExprPair a b ∈ es →
    (A ∈ tysE (enc N K P gt sub ctx a) ∨ A ∈ tysE (enc N K P gt sub ctx b)) →
    A ∈ tysP (encPairs N K P gt sub ctx es)
  | [], h, _ => by simp at h
  | .ExprPair c d :: es, h, hz => by
    simp only [List.mem_cons, ExprPair.ExprPair.injEq] at h
    simp only [encPairs, tysP, List.mem_append]
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .inl hz
    · exact .inr (tys_encPairs ctx h hz)

theorem tys_snocs_mono {A A0 : Ty} :
    ∀ (l : List ExprPair) (acc : Expr), A ∈ tysE acc → A ∈ tysE (snocs N K A0 acc l)
  | [], _, h => h
  | .ExprPair e' m' :: l, acc, h => tys_snocs_mono l _ (by simp [snocStep, tysE, h])

theorem tys_snocs_pair {A A0 : Ty} : ∀ (l : List ExprPair) (acc : Expr) (e' m' : Expr),
    ExprPair.ExprPair e' m' ∈ l → (A ∈ tysE e' ∨ A ∈ tysE m') → A ∈ tysE (snocs N K A0 acc l)
  | [], _, _, _, hm, _ => by simp at hm
  | .ExprPair a b :: l, acc, e', m', hm, hz => by
    simp only [snocs]
    rcases List.mem_cons.1 hm with h | h
    · simp only [ExprPair.ExprPair.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      apply tys_snocs_mono
      rcases hz with hz | hz <;> simp [snocStep, tysE, hz]
    · exact tys_snocs_pair l _ e' m' h hz

theorem tys_encSingle_e {A A0 : Ty} {m e' m' : Expr} (h : A ∈ tysE e') :
    A ∈ tysE (encSingle N K A0 m e' m') := by
  unfold encSingle
  split
  · split <;> simp [tysE, tysL, h]
  · simp [tysE, h]

theorem tys_encSingle_m {A A0 : Ty} {m e' m' : Expr} (h : A ∈ tysE m')
    (hl : ∀ n, m = .IntegerLiteral n → m' = .IntegerLiteral n) :
    A ∈ tysE (encSingle N K A0 m e' m') := by
  unfold encSingle
  split
  · rename_i n; rw [hl n rfl] at h; simp [tysE, argTys] at h
  · simp [singleTree, tysE, tysL, h]

theorem tys_encBag {P : Program} {ctx : List Param} (es : List ExprPair) {base : Ty} :
    encTy N (K.elemTy base) ∈ tysE (enc N K P gt sub ctx (.FiniteBag es base)) := by
  rcases es with _ | ⟨⟨e, m⟩, _ | ⟨q, qs⟩⟩
  · simp [enc, tysE, argTys]
  · simp only [enc]; exact tys_encSingle_A
  · simp only [enc]; exact tys_snocs_mono _ _ tys_encSingle_A

/-- The annotated types whose bags have elements without an equality. -/
abbrev bagsNoEq (ss : List ADTSort) (es : List Id) : Ty → Bool := fun t => !bagsEq ss es t

set_option hygiene false in
/-- The typing of the encoding of a subexpression, by the hypothesis of induction. -/
macro "iht" a:term:max h:term:max : term => `(IH $a (by simp at hs; omega) ctx _ ctx' $h
  (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; simp [hg])
  (by simp only [anyE, litNoEq, Bool.or_eq_false_iff, Bool.false_or] at hq; simp [hq])
  hctx (fun x hx => hag x (by simp [enc, encL, occurs_free, occurs_free_exprs, treeOf, hx]))
  (fun A hA => hU A (by simp [enc, encL, tysE, tysL, tysP, argTys, treeOf, hA])))

set_option hygiene false in
/-- The typing of the encodings of a list of subexpressions. -/
macro "ihtl" a:term:max h:term:max : term => `(IHL $a (by simp at hs; omega) _ $h
  (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; simp [hg])
  (by simp only [anyE, litNoEq, Bool.or_eq_false_iff, Bool.false_or] at hq; simp [hq])
  (fun x hx => hag x (by simp [enc, encL, occurs_free, occurs_free_exprs] at hx ⊢; simp [hx]))
  (fun A hA => hU A (by simp [enc, encL, tysE, tysL, argTys] at hA ⊢; simp [hA])))

set_option hygiene false in
/-- An operator of two scalar operands. -/
macro "sc2" a:ident b:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
  obtain ⟨g1, g2, ea⟩ := iht $a ha
  obtain ⟨-, -, eb⟩ := iht $b hb
  refine ⟨g1, g2, ?_⟩
  rw [encTy_scalar N hsc] at ea eb ⊢
  simp only [enc]; rw [type_of]; simp [ea, eb, scalar_2, hsc]))

set_option hygiene false in
/-- An operator of one scalar operand. -/
macro "sc1" a:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  obtain ⟨ha, hsc⟩ := scalar_1_inv hT
  obtain ⟨g1, g2, ea⟩ := iht $a ha
  refine ⟨g1, g2, ?_⟩
  rw [encTy_scalar N hsc] at ea ⊢
  simp only [enc]; rw [type_of]; simp [ea, scalar_1, hsc]))

set_option hygiene false in
/-- A comparison of two scalar operands. -/
macro "cmp2" a:ident b:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
  obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
  obtain ⟨-, -, ea⟩ := iht $a ha
  obtain ⟨-, -, eb⟩ := iht $b hb
  refine ⟨rfl, rfl, ?_⟩
  rw [encTy_scalar N hsc] at ea eb
  simp only [enc]; rw [type_of]; simp [ea, eb, scalar_2, hsc, boolean_of, encTy]))

set_option hygiene false in
/-- A test of one scalar operand. -/
macro "test1" a:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
  obtain ⟨ha, hsc⟩ := scalar_1_inv ht
  obtain ⟨-, -, ea⟩ := iht $a ha
  refine ⟨rfl, rfl, ?_⟩
  rw [encTy_scalar N hsc] at ea
  simp only [enc]; rw [type_of]; simp [ea, scalar_1, hsc, boolean_of, encTy]))

set_option hygiene false in
/-- An operator of a rounding mode and two scalar operands. -/
macro "rnd2" r:ident a:ident b:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  split at hT
  · rename_i hr
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    obtain ⟨-, -, er⟩ := iht $r (is_type_inv hr)
    obtain ⟨g1, g2, ea⟩ := iht $a ha
    obtain ⟨-, -, eb⟩ := iht $b hb
    refine ⟨g1, g2, ?_⟩
    rw [encTy_scalar N hsc] at ea eb ⊢
    simp only [encTy] at er
    simp only [enc]; rw [type_of]; simp [er, ea, eb, scalar_2, hsc, is_type]
  · cases hT))

set_option hygiene false in
/-- An operator of a rounding mode and a scalar operand. -/
macro "rnd1" r:ident a:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  split at hT
  · rename_i hr
    obtain ⟨ha, hsc⟩ := scalar_1_inv hT
    obtain ⟨-, -, er⟩ := iht $r (is_type_inv hr)
    obtain ⟨g1, g2, ea⟩ := iht $a ha
    refine ⟨g1, g2, ?_⟩
    rw [encTy_scalar N hsc] at ea ⊢
    simp only [encTy] at er
    simp only [enc]; rw [type_of]; simp [er, ea, scalar_1, hsc, is_type]
  · cases hT))

set_option hygiene false in
/-- A literal. -/
macro "lit" : tactic => `(tactic| (
  simp only [type_of, Option.some.injEq] at hT; subst hT
  refine ⟨rfl, rfl, ?_⟩
  simp only [enc]; rw [type_of]; rfl))

set_option hygiene false in
/-- A literal that the typing checks. -/
macro "litc" : tactic => `(tactic| (
  simp only [type_of] at hT
  split at hT
  · rename_i hh; cases hT; refine ⟨rfl, rfl, ?_⟩; simp only [enc]; rw [type_of]; simp only [hh, dite_true]; rfl
  · cases hT))

set_option hygiene false in
/-- An operation on bit-vectors that keeps or changes their width. -/
macro "bv1" a:ident : tactic => `(tactic| (
  simp only [type_of] at hT
  cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx $a with
  | none => simp [ha] at hT
  | some t =>
    cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
    subst hT
    obtain ⟨-, -, ea⟩ := iht $a ha
    refine ⟨rfl, rfl, ?_⟩
    simp only [encTy] at ea
    simp only [enc]; rw [type_of]; simp [ea, encTy]))

set_option maxHeartbeats 8000000 in
/-- The encodings of types that are all `t` are all the encoding of `t`. -/
theorem all_same_encTys {N : Names} {t : Ty} : ∀ {ts : List Ty}, all_same_type t ts = true →
    all_same_type (encTy N t) (encTys N ts) = true
  | [], _ => by simp [encTys, all_same_type]
  | u :: rest, h => by
    simp only [all_same_type, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h2⟩ := h
    simp [encTys, all_same_type, all_same_encTys h2]

/-- The pairs that `f` maps to pairs of the types `k'` and `v'` have those types. -/
theorem pairs_typed {N : Names} {K : EncCfg} {P P' : Program} {gt gt' : List Instance}
    {sub sub' ctx ctx' : List Param} {k' v' : Ty}
    : ∀ {l : List ExprPair},
    (∀ a b, ExprPair.ExprPair a b ∈ l → type_of P' gt' sub' ctx' (enc N K P gt sub ctx a) = some k' ∧
      type_of P' gt' sub' ctx' (enc N K P gt sub ctx b) = some v') →
    type_of_pairs P' gt' sub' ctx' k' v' (encPairs N K P gt sub ctx l) = true
  | [], _ => by simp [encPairs, type_of_pairs]
  | .ExprPair a b :: l, h => by
    obtain ⟨h1, h2⟩ := h a b (by simp)
    simp only [encPairs, type_of_pairs, h1, h2, is_type, decide_true, Bool.and_self, Bool.true_and]
    exact pairs_typed (fun a b hm => h a b (List.mem_cons_of_mem _ hm))

theorem enc_typed_lt (hF : TypesFit N K cs ss cs' ss' gt gt' sub U)
    (hP : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2))
    (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hW : HasWrap N eq (.Program fs' cs' ss' is2 eqv2 ft2)) : ∀ n (e : Expr),
    sizeOf e < n → ∀ (ctx : List Param) (T : Ty) (ctx' : List Param),
    type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T → anyE (gapE K) (nbq N) e = false →
    anyE (litNoEq ss (eq_sorts cs ss true)) (bagsNoEq ss (eq_sorts cs ss true)) e = false →
    (∀ x t, ctx_type ctx x = some t → bagsEq ss (eq_sorts cs ss true) t = true) →
    (∀ x, occurs_free x (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) = true →
      ctx_type ctx' x = ctx_type (encParams N ctx) x) →
    (∀ A ∈ tysE (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e),
      U (erase (subst_type (encParams N sub) A))) →
    erase T = T ∧ bagsEq ss (eq_sorts cs ss true) T = true ∧
      type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' (encParams N sub) ctx'
        (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) = some (encTy N T) := by
  have hw : sort_has_equality ss' N.wbag = true := by
    obtain ⟨_, hwbag⟩ := hW; simp [sort_has_equality, hwbag]
  intro n
  induction n with
  | zero => intro e h; omega
  | succ n IH =>
  intro e hs ctx T ctx' hT hg hq hctx hag hU
  have IHL : ∀ (es : List Expr), sizeOf es < n → ∀ (ts : List Ty),
      type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es = some ts → anyL (gapE K) (nbq N) es = false →
      anyL (litNoEq ss (eq_sorts cs ss true)) (bagsNoEq ss (eq_sorts cs ss true)) es = false →
      (∀ x, occurs_free_exprs x (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es) = true →
        ctx_type ctx' x = ctx_type (encParams N ctx) x) →
      (∀ A ∈ tysL (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es),
        U (erase (subst_type (encParams N sub) A))) →
      erase_all ts = ts ∧ bagsEqs ss (eq_sorts cs ss true) ts = true ∧
      type_of_list (.Program fs' cs' ss' is2 eqv2 ft2) gt' (encParams N sub) ctx'
        (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es) = some (encTys N ts) := by
    intro es
    induction es with
    | nil =>
      intro _ ts h _ _ _ _
      simp only [type_of_list, Option.some.injEq] at h; subst h
      simp [erase_all, bagsEqs, encL, type_of_list, encTys]
    | cons a es ih =>
      intro hs' ts h hg' hq' hA' hU'
      simp only [type_of_list] at h
      cases ht : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
      | none => simp [ht] at h
      | some t =>
        cases hus : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
        | none => simp [ht, hus] at h
        | some us =>
          simp only [ht, hus, Option.some.injEq] at h
          subst h
          simp only [anyL, Bool.or_eq_false_iff] at hg' hq'
          simp only [List.cons.sizeOf_spec] at hs'
          obtain ⟨g1, g2, e1⟩ := IH a (by omega) ctx t ctx' ht hg'.1 hq'.1 hctx
            (fun x hx => hA' x (by simp [encL, occurs_free_exprs, hx]))
            (fun A hA => hU' A (by simp [encL, tysL, hA]))
          obtain ⟨g3, g4, e2⟩ := ih (by omega) us hus hg'.2 hq'.2
            (fun x hx => hA' x (by simp [encL, occurs_free_exprs, hx]))
            (fun A hA => hU' A (by simp [encL, tysL, hA]))
          refine ⟨by simp [erase_all, g1, g3], by simp [bagsEqs, g2, g4], ?_⟩
          simp only [encL, type_of_list, e1, e2, encTys]
  cases e with
  | Plus a b => sc2 a b
  | Minus a b => sc2 a b
  | Times a b => sc2 a b
  | Division a b => sc2 a b
  | Remainder a b => sc2 a b
  | Modulo a b => sc2 a b
  | BVAnd a b => sc2 a b
  | BVOr a b => sc2 a b
  | BVXor a b => sc2 a b
  | BVShiftLeft a b => sc2 a b
  | BVAShiftRight a b => sc2 a b
  | BVLShiftRight a b => sc2 a b
  | FPMax a b => sc2 a b
  | FPMin a b => sc2 a b
  | UMinus a => sc1 a
  | BVNot a => sc1 a
  | FPUMinus a => sc1 a
  | FPAbs a => sc1 a
  | LessThan a b => cmp2 a b
  | LessEquals a b => cmp2 a b
  | GreaterThan a b => cmp2 a b
  | GreaterEquals a b => cmp2 a b
  | FPEquals a b => cmp2 a b
  | FPLessThan a b => cmp2 a b
  | FPGreaterThan a b => cmp2 a b
  | FPLessEquals a b => cmp2 a b
  | FPGreaterEquals a b => cmp2 a b
  | FPIsZero a => test1 a
  | FPIsInfinite a => test1 a
  | FPIsNaN a => test1 a
  | FPIsNegative a => test1 a
  | FPIsPositive a => test1 a
  | FPIsNormal a => test1 a
  | FPIsSubnormal a => test1 a
  | FPAdd r a b => rnd2 r a b
  | FPSub r a b => rnd2 r a b
  | FPMul r a b => rnd2 r a b
  | FPDiv r a b => rnd2 r a b
  | FPRound r a => rnd1 r a
  | Sqrt r a => rnd1 r a
  | FPFMA r a b c =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2
      obtain ⟨ha', hc, -⟩ := scalar_2_inv ht
      rw [ha] at ha'; cases ha'
      obtain ⟨-, -, er⟩ := iht r (is_type_inv hr.1)
      obtain ⟨g1, g2, ea⟩ := iht a ha
      obtain ⟨-, -, eb⟩ := iht b hb
      obtain ⟨-, -, ec⟩ := iht c hc
      refine ⟨g1, g2, ?_⟩
      rw [encTy_scalar N hsc] at ea eb ec ⊢
      simp only [encTy] at er
      simp only [enc]; rw [type_of]; simp [er, ea, eb, ec, scalar_2, hsc, is_type, is_some_type]
    · cases hT
  | FPCast ex m r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      obtain ⟨-, -, er⟩ := iht r (is_type_inv hr.1)
      obtain ⟨-, -, ea⟩ := iht a ha
      refine ⟨rfl, rfl, ?_⟩
      rw [encTy_scalar N hsc] at ea
      simp only [encTy] at er
      simp only [enc]; rw [type_of]; simp [er, ea, scalar_1, hsc, is_type, is_some_type, encTy]
    · cases hT
  | FPToBV w sg r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      obtain ⟨-, -, er⟩ := iht r (is_type_inv hr.1)
      obtain ⟨-, -, ea⟩ := iht a ha
      refine ⟨rfl, rfl, ?_⟩
      rw [encTy_scalar N hsc] at ea
      simp only [encTy] at er
      simp only [enc]; rw [type_of]; simp [er, ea, scalar_1, hsc, is_type, is_some_type, encTy]
    · cases hT
  | FPFromBinary ex m a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      obtain ⟨-, -, ea⟩ := iht a ha
      refine ⟨rfl, rfl, ?_⟩
      rw [encTy_scalar N hsc] at ea
      simp only [enc]; rw [type_of]; simp [ea, scalar_1, hsc, is_some_type, encTy]
    · cases hT
  | FPToReal a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      obtain ⟨-, -, ea⟩ := iht a ha
      refine ⟨rfl, rfl, ?_⟩
      rw [encTy_scalar N hsc] at ea
      simp only [enc]; rw [type_of]; simp [ea, scalar_1, hsc, is_some_type, encTy]
    · cases hT
  | IntegerLiteral v => lit
  | BooleanLiteral v => lit
  | UnitLiteral => lit
  | CharLiteral v => litc
  | FPLiteral a b d => litc
  | BVLiteral a b d => litc
  | FractionLiteral a b => lit
  | StringLiteral a => litc
  | RoundNearestTiesToEven => lit
  | RoundNearestTiesToAway => lit
  | RoundTowardPositive => lit
  | RoundTowardNegative => lit
  | RoundTowardZero => lit
  | Variable x =>
    simp only [type_of] at hT
    cases h : ctx_type ctx x with
    | none => simp [erase_type, h] at hT
    | some t =>
      simp only [erase_type, h, Option.some.injEq] at hT; subst hT
      refine ⟨erase_erase t, bagsEq_erase t (hctx x t h), ?_⟩
      have hx := hag x (by simp [enc, occurs_free])
      simp only [enc]; rw [type_of]
      simp [hx, ctx_type_encParams, h, erase_type, erase_enc]
  | Equals a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [ha, hb] at hT
      | some u =>
        simp only [ha, hb] at hT
        split at hT
        · cases hT; rename_i h; subst h
          obtain ⟨-, -, ea⟩ := iht a ha
          obtain ⟨-, -, eb⟩ := iht b hb
          refine ⟨rfl, rfl, ?_⟩
          simp only [enc]; rw [type_of]; simp [ea, eb, encTy]
        · cases hT
  | Not a =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      obtain ⟨-, -, ea⟩ := iht a ha
      refine ⟨rfl, rfl, ?_⟩
      simp only [encTy] at ea
      simp only [enc]; rw [type_of]; simp [ea, encTy]
  | Implies a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      obtain ⟨-, -, ea⟩ := iht a (is_type_inv h.1)
      obtain ⟨-, -, eb⟩ := iht b (is_type_inv h.2)
      refine ⟨rfl, rfl, ?_⟩
      simp only [encTy] at ea eb
      simp only [enc]; rw [type_of]; simp [ea, eb, is_type, encTy]
    · cases hT
  | Assume p b =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      obtain ⟨-, -, ep⟩ := iht p (is_type_inv h)
      obtain ⟨g1, g2, eb⟩ := iht b hT
      refine ⟨g1, g2, ?_⟩
      simp only [encTy] at ep
      simp only [enc]; rw [type_of]; simp [ep, eb, is_type]
    · cases hT
  | StringConcat a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      obtain ⟨-, -, ea⟩ := iht a (is_type_inv h.1)
      obtain ⟨-, -, eb⟩ := iht b (is_type_inv h.2)
      refine ⟨rfl, rfl, ?_⟩
      simp only [encTy] at ea eb
      simp only [enc]; rw [type_of]; simp [ea, eb, is_type, encTy]
    · cases hT
  | StringLength a =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      obtain ⟨-, -, ea⟩ := iht a (is_type_inv h)
      refine ⟨rfl, rfl, ?_⟩
      simp only [encTy] at ea
      simp only [enc]; rw [type_of]; simp [ea, is_type, encTy]
    · cases hT
  | SubString a b d =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      obtain ⟨-, -, ea⟩ := iht a (is_type_inv h.1.1)
      obtain ⟨-, -, eb⟩ := iht b (is_type_inv h.1.2)
      obtain ⟨-, -, ed⟩ := iht d (is_type_inv h.2)
      refine ⟨rfl, rfl, ?_⟩
      simp only [encTy] at ea eb ed
      simp only [enc]; rw [type_of]; simp [ea, eb, ed, is_type, encTy]
    · cases hT
  | IntToBV w sg a =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      obtain ⟨-, -, ea⟩ := iht a (is_type_inv h)
      refine ⟨rfl, rfl, ?_⟩
      simp only [encTy] at ea
      simp only [enc]; rw [type_of]; simp [ea, is_type, encTy]
    · cases hT
  | BVNarrowingCast a w => bv1 a
  | BVWideningCast a w => bv1 a
  | BVUnsignedToSigned a => bv1 a
  | BVSignedToUnsigned a => bv1 a
  | BVToInt a => bv1 a
  | IfExpr d a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hc
      obtain ⟨-, -, ed⟩ := iht d (is_type_inv hc)
      simp only [encTy] at ed
      split at hT
      · rename_i he
        cases a <;> simp [is_error] at he
        obtain ⟨g1, g2, eb⟩ := iht b hT
        refine ⟨g1, g2, ?_⟩
        simp only [enc]; rw [type_of]; simp [ed, is_type, is_error, eb]
      · split at hT
        · rename_i he
          cases b <;> simp [is_error] at he
          obtain ⟨g1, g2, ea⟩ := iht a hT
          refine ⟨g1, g2, ?_⟩
          simp only [enc]; rw [type_of]
          simp [ed, is_type, is_error_of_typed ea, ea, show is_error Expr.Error = true from rfl]
        · cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
          | none => simp [ha] at hT
          | some t =>
            cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
            | none => simp [ha, hb] at hT
            | some u =>
              simp only [ha, hb] at hT
              split at hT
              · cases hT; rename_i h; subst h
                obtain ⟨g1, g2, ea⟩ := iht a ha
                obtain ⟨-, -, eb⟩ := iht b hb
                refine ⟨g1, g2, ?_⟩
                simp only [enc]; rw [type_of]
                simp [ed, is_type, is_error_of_typed ea, is_error_of_typed eb, ea, eb]
              · cases hT
    · cases hT
  | Let y v b =>
    simp only [type_of] at hT
    cases hv : type_of (.Program fs cs ss is' eqv ft) gt sub ctx v with
    | none => simp [hv] at hT
    | some t =>
      simp only [hv] at hT
      obtain ⟨gv1, gv2, ev⟩ := iht v hv
      have eb := IH b (by simp at hs; omega) _ T (.Param y (encTy N t) :: ctx') hT
        (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; simp [hg])
        (by simp only [anyE, litNoEq, Bool.or_eq_false_iff, Bool.false_or] at hq; simp [hq])
        (fun x u hx => by
          simp only [ctx_type] at hx
          split at hx
          · cases hx; exact gv2
          · exact hctx x u hx)
        (fun x hx => by
          simp only [encParams, ctx_type]
          by_cases hxy : x = y
          · simp [hxy]
          · simp only [hxy, dite_false]
            exact hag x (by simp [enc, hv, occurs_free, hxy, hx]))
        (fun A hA => hU A (by simp [enc, hv, tysE, hA]))
      obtain ⟨g1, g2, eb⟩ := eb
      refine ⟨g1, g2, ?_⟩
      simp only [enc, hv]; rw [type_of]; simp [ev, eb]
  | And es =>
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => simp [hts] at hT
    | some ts =>
      simp only [hts] at hT
      split at hT
      · cases hT; rename_i hb
        obtain ⟨-, -, ets⟩ := ihtl es hts
        refine ⟨rfl, rfl, ?_⟩
        rw [encTys_boolean N hb] at ets
        simp only [enc]; rw [type_of]; simp [ets, hb, encTy]
      · cases hT
  | Or es =>
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => simp [hts] at hT
    | some ts =>
      simp only [hts] at hT
      split at hT
      · cases hT; rename_i hb
        obtain ⟨-, -, ets⟩ := ihtl es hts
        refine ⟨rfl, rfl, ?_⟩
        rw [encTys_boolean N hb] at ets
        simp only [enc]; rw [type_of]; simp [ets, hb, encTy]
      · cases hT
  | Tuple es =>
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => simp [hts, map_tuple_type] at hT
    | some ts =>
      simp only [hts, map_tuple_type, Option.some.injEq] at hT; subst hT
      obtain ⟨g1, g2, ets⟩ := ihtl es hts
      refine ⟨by simp [erase, g1], by simp [bagsEq, g2], ?_⟩
      simp only [enc]; rw [type_of]; simp [ets, map_tuple_type, encTy]
  | TupleSelect a i =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i ts
      split at hT
      · rename_i hi
        obtain ⟨g1, g2, ea⟩ := iht a ha
        simp only [erase, Ty.TupleType.injEq] at g1
        simp only [bagsEq] at g2
        refine ⟨type_at_erased g1 hT, bagsEqs_type_at g2 hT, ?_⟩
        simp only [encTy] at ea
        simp only [enc]; rw [type_of]; simp [ea, hi, type_at_encTys, hT]
      · cases hT
  | Application f es =>
    simp only [type_of] at hT
    cases hf : type_of (.Program fs cs ss is' eqv ft) gt sub ctx f with
    | none => simp [hf] at hT
    | some t =>
      cases t <;> simp only [hf, reduceCtorEq] at hT
      rename_i ts u
      cases hes : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
      | none => simp [hes] at hT
      | some ats =>
        simp only [hes] at hT
        split at hT
        · cases hT; rename_i h; subst h
          obtain ⟨g1, g2, ef⟩ := iht f hf
          obtain ⟨-, -, ees⟩ := ihtl es hes
          simp only [erase, Ty.FunctionType.injEq] at g1
          simp only [bagsEq, Bool.and_eq_true] at g2
          refine ⟨g1.2, g2.2, ?_⟩
          simp only [encTy] at ef
          simp only [enc]; rw [type_of]; simp [ef, ees]
        · cases hT
  | IsConstructor a ctor =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      obtain ⟨-, -, ea⟩ := iht a ha
      refine ⟨rfl, rfl, ?_⟩
      simp only [encTy] at ea
      simp only [enc]; rw [type_of]; simp [ea, encTy]
  | ADTSelector a sel =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i s tps
      obtain ⟨-, g2, ea⟩ := iht a ha
      simp only [bagsEq] at g2
      refine ⟨selector_type_erased hT, hF.selEq s tps sel T hT g2, ?_⟩
      simp only [encTy] at ea
      simp only [enc]; rw [type_of]; simp [ea, hF.sel s tps sel T hT]
  | FiniteSet es base =>
    simp only [type_of] at hT
    cases hts : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
    | none => simp [hts] at hT
    | some ts =>
      simp only [hts] at hT
      split at hT
      · rename_i hall
        cases hT
        have hq0 := hq
        simp only [anyE, litNoEq, Bool.false_or, Bool.or_eq_false_iff, Bool.not_eq_false'] at hq0
        have hg0 := hg
        simp only [anyE, gapE, Bool.false_or, Bool.or_eq_false_iff] at hg0
        have hb : bagsEq ss (eq_sorts cs ss true) base = true := by simpa [bagsNoEq] using hq0.2
        simp only [Expr.FiniteSet.sizeOf_spec] at hs
        obtain ⟨-, -, el⟩ := IHL es (by omega) ts hts hg0.1 hq0.1
          (fun x hx => hag x (by simp [enc, occurs_free, hx]))
          (fun A hA => hU A (by simp [enc, tysE, hA]))
        refine ⟨by simp [erase, erase_erase], ?_, ?_⟩
        · simp only [bagsEq]; exact bagsEq_erase _ (bagsEq_subst hF.subEq _ hb)
        · simp only [enc]; rw [type_of]
          simp only [el, erase_subst_enc, all_same_encTys hall, dite_true, encTy]
      · cases hT
  | FiniteMap es d kt vt =>
    simp only [type_of] at hT
    cases hd : type_of (.Program fs cs ss is' eqv ft) gt sub ctx d with
    | none => simp [hd] at hT
    | some v =>
      simp only [hd] at hT
      split at hT
      · cases hT; rename_i h
        obtain ⟨hpr, rfl⟩ := h
        have hq0 := hq
        simp only [anyE, litNoEq, Bool.false_or, Bool.or_eq_false_iff, Bool.not_eq_false'] at hq0
        have hg0 := hg
        simp only [anyE, gapE, Bool.false_or, Bool.or_eq_false_iff] at hg0
        simp only [Expr.FiniteMap.sizeOf_spec] at hs
        obtain ⟨-, -, ed⟩ := IH d (by omega) ctx _ ctx' hd hg0.1.1.2 hq0.1.1.2 hctx
          (fun x hx => hag x (by simp [enc, occurs_free, hx]))
          (fun A hA => hU A (by simp [enc, tysE, hA]))
        have hb : bagsEq ss (eq_sorts cs ss true) kt = true ∧ bagsEq ss (eq_sorts cs ss true) vt = true := by
          exact ⟨by simpa [bagsNoEq] using hq0.1.2, by simpa [bagsNoEq] using hq0.2⟩
        refine ⟨by simp [erase, erase_erase], ?_, ?_⟩
        · simp only [bagsEq, Bool.and_eq_true]
          exact ⟨bagsEq_erase _ (bagsEq_subst hF.subEq _ hb.1), bagsEq_erase _ (bagsEq_subst hF.subEq _ hb.2)⟩
        · simp only [enc]; rw [type_of]
          have hp' := pairs_typed (P' := .Program fs' cs' ss' is2 eqv2 ft2) (gt' := gt')
              (sub' := encParams N sub) (ctx' := ctx')
              (k' := encTy N (erase (subst_type sub kt))) (v' := encTy N (erase (subst_type sub vt)))
              (fun a b hm => by
            obtain ⟨ha, hb'⟩ := pairs_mem hpr hm
            obtain ⟨ga, gb⟩ := anyPairs_mem hg0.1.1.1 hm
            obtain ⟨qa, qb⟩ := anyPairs_mem hq0.1.1.1 hm
            have hsz := sizeOf_pair_mem hm
            have hfa : ∀ z, occurs_free_entries z (encPairs N K (.Program fs cs ss is' eqv ft) gt sub ctx es) =
                true → ctx_type ctx' z = ctx_type (encParams N ctx) z :=
              fun z hz => hag z (by simp [enc, occurs_free, hz])
            have hUa : ∀ A ∈ tysP (encPairs N K (.Program fs cs ss is' eqv ft) gt sub ctx es),
                U (erase (subst_type (encParams N sub) A)) :=
              fun A hA => hU A (by simp [enc, tysE, hA])
            exact ⟨(IH a (by omega) ctx _ ctx' (is_type_inv ha) ga qa hctx
                (fun z hz => hfa z (occurs_encPairs ctx hm (.inl hz)))
                (fun A hA => hUa A (tys_encPairs ctx hm (.inl hA)))).2.2,
              (IH b (by omega) ctx _ ctx' (is_type_inv hb') gb qb hctx
                (fun z hz => hfa z (occurs_encPairs ctx hm (.inr hz)))
                (fun A hA => hUa A (tys_encPairs ctx hm (.inr hA)))).2.2⟩)
          simp [ed, hp', erase_subst_enc, encTy]
      · cases hT
  | SetAdd a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i t
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        simp only [hb] at hT
        split at hT
        · cases hT; rename_i h; subst h
          obtain ⟨g1, g2, ea⟩ := iht a ha
          obtain ⟨-, -, eb⟩ := iht b hb
          refine ⟨g1, g2, ?_⟩
          simp only [encTy] at ea
          simp only [enc]; rw [type_of]; simp [ea, eb, encTy]
        · cases hT
  | ElementOfSet a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some u =>
      simp only [ha] at hT
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some t =>
        cases t <;> simp only [hb, reduceCtorEq] at hT
        rename_i t
        split at hT
        · cases hT; rename_i h; subst h
          obtain ⟨-, -, ea⟩ := iht a ha
          obtain ⟨-, -, eb⟩ := iht b hb
          refine ⟨rfl, rfl, ?_⟩
          simp only [encTy] at eb
          simp only [enc]; rw [type_of]; simp [ea, eb, encTy]
        · cases hT
  | SubsetOf a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i t
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        cases u <;> simp only [hb, reduceCtorEq] at hT
        rename_i u
        split at hT
        · cases hT; rename_i h; subst h
          obtain ⟨-, -, ea⟩ := iht a ha
          obtain ⟨-, -, eb⟩ := iht b hb
          refine ⟨rfl, rfl, ?_⟩
          simp only [encTy] at ea eb
          simp only [enc]; rw [type_of]; simp [ea, eb, encTy]
        · cases hT
  | SetIntersection a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := set_op_type_inv hT
    obtain ⟨g1, g2, ea⟩ := iht a ha
    obtain ⟨-, -, eb⟩ := iht b hb
    refine ⟨g1, g2, ?_⟩
    simp only [encTy] at ea eb ⊢
    simp only [enc]; rw [type_of]; simp [ea, eb, set_op_type]
  | SetUnion a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := set_op_type_inv hT
    obtain ⟨g1, g2, ea⟩ := iht a ha
    obtain ⟨-, -, eb⟩ := iht b hb
    refine ⟨g1, g2, ?_⟩
    simp only [encTy] at ea eb ⊢
    simp only [enc]; rw [type_of]; simp [ea, eb, set_op_type]
  | SetDifference a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := set_op_type_inv hT
    obtain ⟨g1, g2, ea⟩ := iht a ha
    obtain ⟨-, -, eb⟩ := iht b hb
    refine ⟨g1, g2, ?_⟩
    simp only [encTy] at ea eb ⊢
    simp only [enc]; rw [type_of]; simp [ea, eb, set_op_type]
  | MapApply a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i k v
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        simp only [hb] at hT
        split at hT
        · cases hT; rename_i h; subst h
          obtain ⟨g1, g2, ea⟩ := iht a ha
          obtain ⟨-, -, eb⟩ := iht b hb
          simp only [erase, Ty.MapType.injEq] at g1
          simp only [bagsEq, Bool.and_eq_true] at g2
          refine ⟨g1.2, g2.2, ?_⟩
          simp only [encTy] at ea
          simp only [enc]; rw [type_of]; simp [ea, eb]
        · cases hT
  | MapUpdated a b d =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i k v
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        cases hd : type_of (.Program fs cs ss is' eqv ft) gt sub ctx d with
        | none => simp [hb, hd] at hT
        | some w =>
          simp only [hb, hd] at hT
          split at hT
          · cases hT; rename_i h; obtain ⟨rfl, rfl⟩ := h
            obtain ⟨g1, g2, ea⟩ := iht a ha
            obtain ⟨-, -, eb⟩ := iht b hb
            obtain ⟨-, -, ed⟩ := iht d hd
            refine ⟨g1, g2, ?_⟩
            simp only [encTy] at ea ⊢
            simp only [enc]; rw [type_of]; simp [ea, eb, ed]
          · cases hT
  | ADT ctor tps args =>
    simp only [type_of] at hT
    cases hcs : ctor_sort cs ctor with
    | none => simp [hcs] at hT
    | some s =>
      cases hfs : field_types cs ss s (erase_all (subst_types sub tps)) ctor with
      | none => simp [hcs, hfs] at hT
      | some fts =>
        cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
        | none => simp [hcs, hfs, hats] at hT
        | some ats =>
          simp only [hcs, hfs, hats] at hT
          split at hT
          · cases hT; rename_i h
            obtain ⟨⟨hinv, hat⟩, heq⟩ := h
            obtain ⟨-, -, eargs⟩ := ihtl args hats
            have hb : bagsEqs ss (eq_sorts cs ss true) tps = true := bagsEqs_of_any (by
              simp only [anyE, litNoEq, Bool.or_eq_false_iff, Bool.false_or] at hq; exact hq.1)
            refine ⟨by simp [erase, erase_all_erase_all], ?_, ?_⟩
            · simp only [bagsEq]; exact bagsEqs_erase _ (bagsEqs_subst hF.subEq _ hb)
            · subst hat
              have heq' : ¬ sort_has_equality ss' s = true ∨
                  eq_types ss' (eq_sorts cs' ss' true) true (encTys N fts) = true := by
                rw [hF.ctorEq ctor s hcs]
                rcases heq with h | h
                · exact .inl h
                · exact .inr (eq_types_encTys hw hF.hasEq hF.eqSorts hF.arity _ h)
              simp only [enc]; rw [type_of]
              simp only [eraseAll_subst_enc, hF.ctor ctor s hcs, hF.fields ctor s _ fts hcs hfs, eargs,
                hF.inv ctor s _ hcs hinv, erase_all_enc, encTy, true_and]
              simp only [Bool.not_eq_true] at heq'
              simp only [dite_eq_ite, ite_eq_left_iff, reduceCtorEq, imp_false, not_and, not_or,
                Bool.not_eq_true]
              intro _ _; rcases heq' with h | h <;> simp_all
          · cases hT
  | FunctionInvocation g tps args =>
    simp only [type_of] at hT
    cases hfi : find_instance gt g (erase_all (subst_types sub tps)) with
    | none => simp [hfi] at hT
    | some inst =>
      obtain ⟨nm, itps, ts, u⟩ := inst
      cases hats : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx args with
      | none => simp [hfi, hats] at hT
      | some ats =>
        simp only [hfi, hats] at hT
        split at hT
        · cases hT; rename_i h; subst h
          obtain ⟨-, -, eargs⟩ := ihtl args hats
          obtain ⟨nm', itps', ts', u', hfi', hts', hu'⟩ := hF.call g _ nm itps ts u hfi
          refine ⟨erase_erase u, hF.callEq g _ nm itps ts u hfi, ?_⟩
          simp only [enc]; rw [type_of]
          simp [eraseAll_subst_enc, hfi', eargs, hts', hu']
        · cases hT
  | Forall _ _ => simp [anyE, gapE] at hg
  | PropAnd _ => simp [anyE, gapE] at hg
  | PropOr _ => simp [anyE, gapE] at hg
  | PropImplies _ _ => simp [anyE, gapE] at hg
  | PropNot _ => simp [anyE, gapE] at hg
  | PropEquals _ _ => simp [anyE, gapE] at hg
  | PropIf _ _ _ => simp [anyE, gapE] at hg
  | PropAssume _ _ => simp [anyE, gapE] at hg
  | ExtEquals _ _ => simp [anyE, gapE] at hg
  | ExtElementOfSet _ _ => simp [anyE, gapE] at hg
  | ExtSubsetOf _ _ => simp [anyE, gapE] at hg
  | MapMerge m a b =>
    cases hK : K.merge with
    | none =>
      simp only [anyE, gapE, Bool.false_or] at hg
      simp only [enc, hK] at hag hU ⊢
      simp only [type_of] at hT
      cases hm : type_of (.Program fs cs ss is' eqv ft) gt sub ctx m with
      | none => simp [hm] at hT
      | some t0 =>
        cases t0 <;> simp only [hm, reduceCtorEq] at hT
        rename_i k0
        cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
        | none => simp [ha] at hT
        | some t1 =>
          cases t1 <;> simp only [ha, reduceCtorEq] at hT
          rename_i k v
          cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
          | none => simp [hb] at hT
          | some t2 =>
            cases t2 <;> simp only [hb, reduceCtorEq] at hT
            rename_i k2 v2
            split at hT
            · cases hT; rename_i h; obtain ⟨⟨h1, h2⟩, h3⟩ := h; subst k0 k2 v2
              obtain ⟨-, -, em⟩ := iht m hm
              obtain ⟨g1, g2, ea⟩ := iht a ha
              obtain ⟨-, -, eb⟩ := iht b hb
              refine ⟨g1, g2, ?_⟩
              simp only [encTy] at em ea eb ⊢
              rw [type_of]
              simp [em, ea, eb]
            · cases hT
    | some f =>
      simp only [anyE, gapE, Bool.false_or] at hg
      simp only [enc, hK] at hag hU ⊢
      simp only [type_of] at hT
      cases hm : type_of (.Program fs cs ss is' eqv ft) gt sub ctx m with
      | none => simp [hm] at hT
      | some t0 =>
        cases t0 <;> simp only [hm, reduceCtorEq] at hT
        rename_i k0
        cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
        | none => simp [ha] at hT
        | some t1 =>
          cases t1 <;> simp only [ha, reduceCtorEq] at hT
          rename_i k v
          cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
          | none => simp [hb] at hT
          | some t2 =>
            cases t2 <;> simp only [hb, reduceCtorEq] at hT
            rename_i k2 v2
            split at hT
            · cases hT; rename_i h; obtain ⟨⟨h1, h2⟩, h3⟩ := h; subst k0 k2 v2
              obtain ⟨-, -, em⟩ := iht m hm
              obtain ⟨g1, g2, ea⟩ := iht a ha
              obtain ⟨-, -, eb⟩ := iht b hb
              refine ⟨g1, g2, ?_⟩
              simp only [erase, Ty.MapType.injEq] at g1
              obtain ⟨nm, itps, ts, u, hfi, hts, hu⟩ := hF.merge f hK k v g1.1 g1.2
              simp only [encTy] at em ea eb ⊢
              have htps : erase_all (subst_types (encParams N sub) (mergeTys N
                  (.Program fs cs ss is' eqv ft) gt sub ctx a)) =
                  encTys N (erase_all (subst_types sub [k, v])) := by
                rw [← eraseAll_subst_enc]; simp [mergeTys, ha, g1.1, g1.2, encTys]
              rw [type_of]
              simp [htps, hfi, type_of_list, em, ea, eb, hts, hu]
            · cases hT
  | UninterpretedCall _ _ _ => simp [type_of] at hT
  | Error => simp [type_of] at hT
  | Lambda ps b =>
    simp only [type_of] at hT
    cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub (append_params (zip_params (param_ids ps)
        (erase_all (subst_types sub (param_types ps)))) ctx) b with
    | none => simp [hb] at hT
    | some u =>
      simp only [hb, Option.some.injEq] at hT; subst hT
      have hlen := param_tys_length sub ps
      have hlen' : (param_ids ps).length = (encTys N (erase_all (subst_types sub (param_types ps)))).length := by
        rw [encTys_len]; exact hlen
      have hpb : bagsEqs ss (eq_sorts cs ss true) (param_types ps) = true := bagsEqs_of_any (by
        simp only [anyE, litNoEq, Bool.or_eq_false_iff, Bool.false_or] at hq; exact hq.1)
      have hXb := bagsEqs_erase _ (bagsEqs_subst hF.subEq _ hpb)
      obtain ⟨g1, g2, eb⟩ := IH b (by simp at hs; omega) _ u
        (append_params (zip_params (param_ids ps) (encTys N (erase_all (subst_types sub (param_types ps))))) ctx')
        hb (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; exact hg.2)
        (by simp only [anyE, litNoEq, Bool.or_eq_false_iff, Bool.false_or] at hq; exact hq.2)
        (fun x t hx => by
          rw [ctx_type_zip x _ _ ctx hlen] at hx
          split at hx
          · exact bagsEqs_of_mem hXb (ctx_type_zip_mem hx)
          · exact hctx x t hx)
        (fun x hx => by
          rw [ctx_type_zip x _ _ ctx' hlen', encParams_append, encParams_zip, ctx_type_zip x _ _ _ hlen']
          split
          · rfl
          · rename_i hxi
            have hm : mem_id x (param_ids ps) = false := Bool.eq_false_iff.2 (fun h => hxi (mem_id_iff.1 h))
            exact hag x (by simp [enc, occurs_free, param_ids_encParams, hm, hx]))
        (fun A hA => hU A (by simp [enc, tysE, hA]))
      refine ⟨by simp [erase, erase_all_erase_all, g1], by simp [bagsEq, hXb, g2], ?_⟩
      simp only [enc]; rw [type_of]
      simp [param_ids_encParams, param_types_encParams, subst_encTys, erase_all_enc, eb, encTy]
  | BagUnion a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := bag_op_type_inv hT
    obtain ⟨g1, g2, ea⟩ := iht a ha
    obtain ⟨-, -, eb⟩ := iht b hb
    simp only [erase, Ty.BagType.injEq] at g1
    simp only [bagsEq, Bool.and_eq_true] at g2
    have hTA := hF.treeAt hP hS hW g1 g2.1 (hF.opElem g1 g2.1)
      (U_of hU (hF.opElem g1 g2.1) (by simp [enc, bagElemTy, ha, tysE, tysL, argTys]))
    refine ⟨by simp [erase, g1], by simp [bagsEq, g2.1, g2.2], ?_⟩
    simp only [enc, bagElemTy, ha]
    simp only [encTy] at ea eb ⊢
    exact hTA.wrapT (hTA.node (int_typed _) (hTA.tree ea) (hTA.tree eb))
  | BagIntersection a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := bag_op_type_inv hT
    obtain ⟨g1, g2, ea⟩ := iht a ha
    obtain ⟨-, -, eb⟩ := iht b hb
    simp only [erase, Ty.BagType.injEq] at g1
    simp only [bagsEq, Bool.and_eq_true] at g2
    have hTA := hF.treeAt hP hS hW g1 g2.1 (hF.opElem g1 g2.1)
      (U_of hU (hF.opElem g1 g2.1) (by simp [enc, bagElemTy, ha, tysE, tysL, argTys]))
    refine ⟨by simp [erase, g1], by simp [bagsEq, g2.1, g2.2], ?_⟩
    simp only [enc, bagElemTy, ha]
    simp only [encTy] at ea eb ⊢
    exact hTA.wrapT (hTA.node (int_typed _) (hTA.tree ea) (hTA.tree eb))
  | BagDifference a b =>
    simp only [type_of] at hT
    obtain ⟨t, ha, hb, rfl⟩ := bag_op_type_inv hT
    obtain ⟨g1, g2, ea⟩ := iht a ha
    obtain ⟨-, -, eb⟩ := iht b hb
    simp only [erase, Ty.BagType.injEq] at g1
    simp only [bagsEq, Bool.and_eq_true] at g2
    have hTA := hF.treeAt hP hS hW g1 g2.1 (hF.opElem g1 g2.1)
      (U_of hU (hF.opElem g1 g2.1) (by simp [enc, bagElemTy, ha, tysE, tysL, argTys]))
    refine ⟨by simp [erase, g1], by simp [bagsEq, g2.1, g2.2], ?_⟩
    simp only [enc, bagElemTy, ha]
    simp only [encTy] at ea eb ⊢
    exact hTA.wrapT (hTA.node (int_typed _) (hTA.tree ea) (hTA.tree eb))
  | BagAdd a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq] at hT
      rename_i t
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some u =>
        simp only [hb] at hT
        split at hT
        · cases hT; rename_i h; obtain ⟨h, -⟩ := h; subst h
          obtain ⟨g1, g2, ea⟩ := iht a ha
          obtain ⟨-, -, eb⟩ := iht b hb
          simp only [erase, Ty.BagType.injEq] at g1
          simp only [bagsEq, Bool.and_eq_true] at g2
          have hTA := hF.treeAt hP hS hW g1 g2.1 (hF.opElem g1 g2.1)
            (U_of hU (hF.opElem g1 g2.1) (by simp [enc, bagElemTy, ha, tysE, tysL, argTys]))
          refine ⟨by simp [erase, g1], by simp [bagsEq, g2.1, g2.2], ?_⟩
          simp only [enc, bagElemTy, ha]
          simp only [encTy] at ea ⊢
          exact hTA.wrapT (hTA.node (int_typed _) (hTA.tree ea) (hTA.elem eb (int_typed _)))
        · cases hT
  | MultiplicityInBag a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some u =>
      simp only [ha] at hT
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [hb] at hT
      | some t =>
        cases t <;> simp only [hb, reduceCtorEq] at hT
        rename_i t
        split at hT
        · cases hT; rename_i h; obtain ⟨h, -⟩ := h; subst h
          obtain ⟨ga, -, ea⟩ := iht a ha
          obtain ⟨x0, hx0⟩ : ∃ x0, K.fresh (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx b) = x0 :=
            ⟨_, rfl⟩
          have fx0 := hF.fresh _ _ hx0
          obtain ⟨g1, g2, eb⟩ := IH b (by simp at hs; omega) ctx _ (.Param x0 (encTy N u) :: ctx') hb
            (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; simp [hg])
            (by simp only [anyE, litNoEq, Bool.or_eq_false_iff, Bool.false_or] at hq; simp [hq])
            hctx (fun z hz => by
              have hne : z ≠ x0 := fun h => by rw [h] at hz; simp_all
              simp only [ctx_type, hne, dite_false]
              exact hag z (by simp [enc, occurs_free, occurs_free_exprs, treeOf, hz, hx0, hne]))
            (fun A hA => hU A (by simp [enc, tysE, tysL, argTys, treeOf, hA]))
          simp only [erase, Ty.BagType.injEq] at g1
          simp only [bagsEq, Bool.and_eq_true] at g2
          have hTA := hF.treeAt hP hS hW g1 g2.1 (hF.opElem g1 g2.1)
            (U_of hU (hF.opElem g1 g2.1) (by simp [enc, bagElemTy, hb, tysE, tysL, argTys]))
          refine ⟨rfl, rfl, ?_⟩
          simp only [enc, bagElemTy, hb, hx0]
          simp only [encTy] at eb ⊢
          rw [type_of]; simp only [ea]
          exact hTA.getT (hTA.tree eb) (var_typed (by simp [ctx_type]) (by rw [erase_enc, ga]))
        · cases hT
  | FiniteBag es base =>
    simp only [type_of] at hT
    split at hT
    · rename_i hp
      cases hT
      have hq0 := hq
      simp only [anyE, litNoEq, bagsNoEq, Bool.or_eq_false_iff, Bool.not_eq_false'] at hq0
      obtain ⟨heq0, hpq, hb0⟩ := hq0
      have hg0 := hg
      simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg0
      have ht : erase (erase (subst_type sub base)) = erase (subst_type sub base) := erase_erase _
      have heq : groundEq ss (eq_sorts cs ss true) (erase (subst_type sub base)) = true :=
        groundEq_erase _ (groundEq_subst sub _ heq0)
      have hTA := hF.treeAt hP hS hW ht heq (hF.litElem base)
        (U_of hU (hF.litElem base) (tys_encBag _))
      refine ⟨by simp [erase, erase_erase], by
        simp [bagsEq, heq, bagsEq_erase _ (bagsEq_subst hF.subEq _ hb0)], ?_⟩
      simp only [encTy]
      rcases es with _ | ⟨⟨e, m⟩, rest⟩
      · simp only [enc]; exact hTA.wrapT hTA.leaf
      · have hpe : enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.FiniteBag (.ExprPair e m :: rest) base) =
            snocs N K (encTy N (K.elemTy base))
              (encSingle N K (encTy N (K.elemTy base)) m (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
                (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m))
              (encPairs N K (.Program fs cs ss is' eqv ft) gt sub ctx rest) := by
          cases rest <;> simp [enc, snocs, encPairs]
        rw [hpe] at hag hU ⊢
        have hU1 : ∀ A ∈ tysE (encSingle N K (encTy N (K.elemTy base)) m
            (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
            (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m)),
            U (erase (subst_type (encParams N sub) A)) := fun A hA => hU A (tys_snocs_mono _ _ hA)
        have hag1 : ∀ x, occurs_free x (encSingle N K (encTy N (K.elemTy base)) m
            (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
            (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m)) = true →
            ctx_type ctx' x = ctx_type (encParams N ctx) x := fun x hx => hag x (fv_snocs_mono _ _ hx)
        simp only [type_of_pairs, Bool.and_eq_true] at hp
        obtain ⟨-, ⟨hpe1, hpm1⟩, hrest⟩ := hp
        simp only [anyPairs, Bool.or_eq_false_iff] at hpq hg0
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec, Expr.FiniteBag.sizeOf_spec] at hs
        obtain ⟨-, -, ee⟩ := IH e (by omega) ctx _ ctx' (is_type_inv hpe1) hg0.1.1.1 hpq.1.1 hctx
          (fun x hx => hag1 x (fv_encSingle_e hx))
          (fun A hA => hU1 A (tys_encSingle_e hA))
        have hacc : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' (encParams N sub) ctx'
            (encSingle N K (encTy N (K.elemTy base)) m (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e)
              (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m)) =
            some (.ADTType N.wbag [encTy N (erase (subst_type sub base))]) := by
          by_cases hl : ∃ k, m = .IntegerLiteral k
          · obtain ⟨k, rfl⟩ := hl
            by_cases hk : 0 < k
            · simp only [encSingle, hk, ite_true]
              exact hTA.singleLit k ee
            · simp only [encSingle, hk, ite_false]
              rw [type_of]; simp only [ee]
              exact hTA.single (var_typed (by simp [ctx_type]) hTA.erased) (int_typed _)
          · rw [encSingle_of_not_lit (fun n h' => hl ⟨n, h'⟩)]
            obtain ⟨x0, hx0⟩ : ∃ x0, K.fresh (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx m) = x0 :=
              ⟨_, rfl⟩
            have fx0 := hF.fresh _ _ hx0
            obtain ⟨-, -, em⟩ := IH m (by omega) ctx _ (.Param x0 (encTy N (erase (subst_type sub base))) :: ctx')
              (is_type_inv hpm1) hg0.1.1.2 hpq.1.2 hctx (fun z hz => by
                have hne : z ≠ x0 := fun h => by rw [h] at hz; simp_all
                simp only [ctx_type, hne, dite_false]
                exact hag1 z (fv_encSingle_m hF.fresh hz (fun n h => by subst h; simp [enc])))
              (fun A hA => hU1 A (tys_encSingle_m hA (fun n h => by subst h; simp [enc])))
            rw [hx0, type_of]; simp only [ee]
            simp only [encTy] at em
            exact hTA.single (var_typed (by simp [ctx_type]) hTA.erased) em
        refine hTA.snocsT hF.fresh _ _ hacc (fun e2' m2' hmem => ?_)
        obtain ⟨e2, m2, hm2, rfl, rfl⟩ := mem_encPairs hmem
        obtain ⟨he2, hm2'⟩ := pairs_mem hrest hm2
        obtain ⟨ge2, gm2⟩ := anyPairs_mem hg0.1.2 hm2
        obtain ⟨qe2, qm2⟩ := anyPairs_mem hpq.2 hm2
        have hsz := sizeOf_pair_mem hm2
        constructor
        · intro c' hc'
          exact (IH e2 (by omega) ctx _ c' (is_type_inv he2) ge2 qe2 hctx (fun z hz => by
            rw [hc' z hz]; exact hag z (fv_snocs_pair hF.fresh _ _ _ _ hmem (.inl hz)))
            (fun A hA => hU A (tys_snocs_pair _ _ _ _ hmem (.inl hA)))).2.2
        · intro c' hc'
          exact (IH m2 (by omega) ctx _ c' (is_type_inv hm2') gm2 qm2 hctx (fun z hz => by
            rw [hc' z hz]; exact hag z (fv_snocs_pair hF.fresh _ _ _ _ hmem (.inr hz)))
            (fun A hA => hU A (tys_snocs_pair _ _ _ _ hmem (.inr hA)))).2.2
    · cases hT

/-- `enc_typed_lt` at the encodings of the context: the encoding of an expression of the type `T`
has the type `encTy N T` in the encoded program. -/
theorem enc_typed (hF : TypesFit N K cs ss cs' ss' gt gt' sub U)
    (hP : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2))
    (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hW : HasWrap N eq (.Program fs' cs' ss' is2 eqv2 ft2)) {ctx : List Param} {e : Expr} {T : Ty}
    (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T) (hg : gapFree N K e = true)
    (hq : eqElems ss (eq_sorts cs ss true) e = true)
    (hctx : ∀ x t, ctx_type ctx x = some t → bagsEq ss (eq_sorts cs ss true) t = true)
    (hU : ∀ A ∈ tysE (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e),
      U (erase (subst_type (encParams N sub) A))) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' (encParams N sub) (encParams N ctx)
      (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) = some (encTy N T) :=
  (enc_typed_lt hF hP hS hW _ e (Nat.lt_succ_self _) ctx T _ hT (by simpa [gapFree] using hg)
    (by simpa [eqElems] using hq) hctx (fun _ _ => rfl) hU).2.2

end Main

end Inox.Encoded
