import Inox.Founded
import Inox.Typing

/-!
# Typed values pass the value checks, and checked values are typed

`admissible` (the value checks of `semantics.md`, up to equivalence) and the types of values
(`has-type`) agree outside of closures, at types where both look at the same things:

- a value that has a type is admissible at it (`admissible_of_has_type`), where the type, its type
  parameters resolved, has outside of function types no propositions, no sigma types and no
  unbound type parameters, and its datatypes, and the fields of their sorts, have as many type
  arguments as their sorts have type parameters (`shaped` at `Shape.plain`, `FieldsShaped`).
  Function values are admissible since the types of closures ask that they be `admitted`, which a
  well-founded typing (`Oracle.TypingWF`) turns into admissible. The other values are equivalent
  to values that are checked: those with closures replaced by the equivalent closures that are,
  distinct alike where the oracle respects equivalence (`Oracle.Respects`);
- conversely, a value admissible at a type without function types, refinements and sigma types
  (`Shape.bare`), whose sorts have no invariants (`NoInvariants`), has the type
  (`has_type_of_admissible`): the value that it is equivalent to and that is checked has it, and
  equivalent values have the same types.

The value checks of the parts of a value are each under their own instances, which combine into
one list (`Combines`, which `Inox.Joined.combine_checks` gives).
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle}

/-! ## Shapes of types -/

/-- What a shape of types allows: function and pi types (whose values the shape doesn't look
into), propositions, refinements. -/
structure Shape where
  fns : Bool
  props : Bool
  refs : Bool

/-- The shape of the types at which typed values are admissible. -/
def Shape.plain : Shape := ⟨true, false, true⟩

/-- The shape of the types at which admissible values are typed. -/
def Shape.bare : Shape := ⟨false, true, false⟩

/-- A sort of `ss` named `s` has `n` type parameters. -/
def arity (ss : List ADTSort) (s : Id) (n : Nat) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => tparams.length == n
  | _ => false

mutual
/-- The type is of the shape `k`, has no type parameters but those of `X` and no sigma types, and
its datatypes have as many type arguments as their sorts in `ss` have type parameters, outside of
function types. -/
def shaped (ss : List ADTSort) (k : Shape) (X : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TypeParameter x => decide (x ∈ X)
  | .TupleType ts => shaped_all ss k X ts
  | .SetType u => shaped ss k X u
  | .BagType u => shaped ss k X u
  | .MapType u w => shaped ss k X u && shaped ss k X w
  | .FunctionType _ _ => k.fns
  | .PiType _ _ => k.fns
  | .ADTType s ts => arity ss s ts.length && shaped_all ss k X ts
  | .RefinementType _ u _ => k.refs && shaped ss k X u
  | .PropType => k.props
  | .SigmaType _ _ => false
def shaped_all (ss : List ADTSort) (k : Shape) (X : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => shaped ss k X t && shaped_all ss k X ts
end

/-- The sorts of a program. -/
def progSorts : Program → List ADTSort
  | .Program _ _ ss _ _ _ => ss

/-- The constructors of a program. -/
def progCtors : Program → List Constructor
  | .Program _ cs _ _ _ _ => cs

/-- The fields of every constructor of `P` are of the shape `k`, with the type parameters of its
sort. -/
def FieldsShaped (P : Program) (k : Shape) : Prop :=
  ∀ c c1 s fields s3 tparams inv eqf, lookup_ctor (progCtors P) c = .Ok (.Constructor c1 s fields) →
    lookup_sort (progSorts P) s = .Ok (.Sort s3 tparams inv eqf) →
    shaped_all (progSorts P) k tparams (param_types fields) = true

/-- No sort of a constructor of `P` has an invariant. -/
def NoInvariants (P : Program) : Prop :=
  ∀ c c1 s fields s3 tparams inv eqf, lookup_ctor (progCtors P) c = .Ok (.Constructor c1 s fields) →
    lookup_sort (progSorts P) s = .Ok (.Sort s3 tparams inv eqf) → inv = none

/-- Values that are each checked under instances that `instances-ok` accepts are checked together
under one list of these, as `Inox.Joined.combine_checks` gives (`instances-ok` accepts only
instances of functions of the program). -/
def Combines (O : Oracle) (P : Program) : Prop :=
  ∀ ps : List (Ty × Value),
    (∀ p ∈ ps, ∃ gt, instances_ok P gt gt = true ∧ value_checks O P gt (erase p.1) p.2 = true) →
    ∃ gt, instances_ok P gt gt = true ∧ ∀ p ∈ ps, value_checks O P gt (erase p.1) p.2 = true

theorem shaped_all_iff {ss : List ADTSort} {k : Shape} {X : List Id} :
    ∀ ts : List Ty, shaped_all ss k X ts = true ↔ ∀ t ∈ ts, shaped ss k X t = true
  | [] => by simp [shaped_all]
  | t :: ts => by simp [shaped_all, shaped_all_iff ts]

/-! ## Resolution -/

section
variable (hO : O.Sound)
include hO

theorem resolve_all_map (tys : List TypeBinding) :
    ∀ ts : List Ty, O.resolve_all tys ts = ts.map (O.resolve tys)
  | [] => by rw [hO.resolve_all]; rfl
  | t :: ts => by rw [hO.resolve_all]; simp only [resolve_all_map tys ts, List.map]

mutual
theorem resolve_nil : ∀ t : Ty, O.resolve [] t = t
  | .TypeParameter x => by rw [hO.resolve]; rfl
  | .TupleType ts => by rw [hO.resolve]; simp only [resolve_all_nil ts]
  | .SetType u => by rw [hO.resolve]; simp only [resolve_nil u]
  | .BagType u => by rw [hO.resolve]; simp only [resolve_nil u]
  | .MapType u w => by rw [hO.resolve]; simp only [resolve_nil u, resolve_nil w]
  | .FunctionType ts u => by rw [hO.resolve]; simp only [resolve_all_nil ts, resolve_nil u]
  | .ADTType _ ts => by rw [hO.resolve]; simp only [resolve_all_nil ts]
  | .RefinementType _ u _ => by rw [hO.resolve]; simp only [resolve_nil u]
  | .PiType ps u => by rw [hO.resolve]; simp only [resolve_params_nil ps, resolve_nil u]
  | .SigmaType ps u => by rw [hO.resolve]; simp only [resolve_params_nil ps, resolve_nil u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]
theorem resolve_all_nil : ∀ ts : List Ty, O.resolve_all [] ts = ts
  | [] => by rw [hO.resolve_all]
  | t :: ts => by rw [hO.resolve_all]; simp only [resolve_nil t, resolve_all_nil ts]
theorem resolve_params_nil : ∀ ps : List Param, O.resolve_params [] ps = ps
  | [] => by rw [hO.resolve_params]
  | .Param x t :: ps => by rw [hO.resolve_params]; simp only [resolve_nil t, resolve_params_nil ps]
end

/-- Type parameters of `X` resolve, in `tys`, to types of the shape. -/
def BindsShaped (O : Oracle) (ss : List ADTSort) (k : Shape) (X : List Id)
    (tys : List TypeBinding) : Prop :=
  ∀ x ∈ X, ∃ y u uenv, lookup_type tys x = some (.TypeBinding y u uenv) ∧
    shaped ss k [] (O.resolve uenv u) = true

mutual
/-- A type of the shape, whose type parameters resolve to types of the shape, resolves to one. -/
theorem shaped_resolve {ss : List ADTSort} {k : Shape} {X : List Id} {tys : List TypeBinding}
    (hb : BindsShaped O ss k X tys) : ∀ t : Ty, shaped ss k X t = true →
      shaped ss k [] (O.resolve tys t) = true
  | .TypeParameter x, h => by
    obtain ⟨y, u, uenv, hl, hs⟩ := hb x (by simpa [shaped] using h)
    rw [hO.resolve]; simp only [hl]; exact hs
  | .TupleType ts, h => by
    rw [hO.resolve]; simp only [shaped] at h ⊢; exact shaped_resolve_all hb ts h
  | .SetType u, h => by
    rw [hO.resolve]; simp only [shaped] at h ⊢; exact shaped_resolve hb u h
  | .BagType u, h => by
    rw [hO.resolve]; simp only [shaped] at h ⊢; exact shaped_resolve hb u h
  | .MapType u w, h => by
    rw [hO.resolve]; simp only [shaped, Bool.and_eq_true] at h ⊢
    exact ⟨shaped_resolve hb u h.1, shaped_resolve hb w h.2⟩
  | .FunctionType ts u, h => by rw [hO.resolve]; simpa [shaped] using h
  | .PiType ps u, h => by rw [hO.resolve]; simpa [shaped] using h
  | .ADTType s ts, h => by
    rw [hO.resolve]; simp only [shaped, Bool.and_eq_true] at h ⊢
    refine ⟨?_, shaped_resolve_all hb ts h.2⟩
    rw [resolve_all_map hO, List.length_map]; exact h.1
  | .RefinementType x u p, h => by
    rw [hO.resolve]; simp only [shaped, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, shaped_resolve hb u h.2⟩
  | .SigmaType _ _, h => by simp [shaped] at h
  | .PropType, h => by rw [hO.resolve]; exact h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    rw [hO.resolve]; rfl
theorem shaped_resolve_all {ss : List ADTSort} {k : Shape} {X : List Id} {tys : List TypeBinding}
    (hb : BindsShaped O ss k X tys) : ∀ ts : List Ty, shaped_all ss k X ts = true →
      shaped_all ss k [] (O.resolve_all tys ts) = true
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, h => by
    rw [hO.resolve_all]; simp only [shaped_all, Bool.and_eq_true] at h ⊢
    exact ⟨shaped_resolve hb t h.1, shaped_resolve_all hb ts h.2⟩
end

end

/-- The type parameters of a sort, bound to as many type arguments, are bound to these. -/
theorem lookup_bind_types {tys : List TypeBinding} :
    ∀ (tparams : List Id) (args : List Ty), tparams.length = args.length → ∀ x ∈ tparams,
      ∃ y a, a ∈ args ∧ lookup_type (bind_types tparams args tys) x = some (.TypeBinding y a tys)
  | [], _, _, x, hx => by simp at hx
  | _ :: _, [], h, _, _ => by simp at h
  | p :: ps, a :: as, h, x, hx => by
    simp only [bind_types, lookup_type]
    by_cases e : x = p
    · subst e; exact ⟨x, a, .head _, by simp⟩
    · simp only [e, dite_false]
      obtain ⟨y, b, hb, hl⟩ := lookup_bind_types ps as (by simpa using h) x
        (by simpa [e] using hx)
      exact ⟨y, b, .tail _ hb, hl⟩

theorem bindsShaped_bind (hO : O.Sound) {ss : List ADTSort} {k : Shape} {tys : List TypeBinding}
    {tparams : List Id} {args : List Ty} (hl : tparams.length = args.length)
    (ha : shaped_all ss k [] (O.resolve_all tys args) = true) :
    BindsShaped O ss k tparams (bind_types tparams args tys) := by
  intro x hx
  obtain ⟨y, a, hm, e⟩ := lookup_bind_types tparams args hl x hx
  refine ⟨y, a, tys, e, ?_⟩
  rw [resolve_all_map hO] at ha
  exact (shaped_all_iff _).1 ha _ (List.mem_map_of_mem hm)

/-! ## Erasure of substitutions -/

mutual
/-- The erasure of a substitution depends only on the erasures of the types that it substitutes. -/
theorem erase_subst_congr {σ σ' : List Param}
    (h : ∀ x, (ctx_type σ x).map erase = (ctx_type σ' x).map erase) :
    ∀ t : Ty, erase (subst_type σ t) = erase (subst_type σ' t)
  | .TypeParameter x => by
    have hx := h x
    simp only [subst_type]
    cases h1 : ctx_type σ x <;> cases h2 : ctx_type σ' x <;> simp [h1, h2] at hx ⊢
    · exact hx
  | .TupleType ts => by simp only [subst_type, erase, erase_substs_congr h ts]
  | .SetType u => by simp only [subst_type, erase, erase_subst_congr h u]
  | .BagType u => by simp only [subst_type, erase, erase_subst_congr h u]
  | .MapType u w => by simp only [subst_type, erase, erase_subst_congr h u, erase_subst_congr h w]
  | .FunctionType ts u => by
    simp only [subst_type, erase, erase_substs_congr h ts, erase_subst_congr h u]
  | .ADTType _ ts => by simp only [subst_type, erase, erase_substs_congr h ts]
  | .RefinementType _ u _ => by simp only [subst_type]; exact erase_subst_congr h u
  | .PiType ps u => by
    simp only [subst_type, erase, erase_subst_params_congr h ps, erase_subst_congr h u]
  | .SigmaType ps u => by
    simp only [subst_type, erase, erase_all_append, erase_subst_params_congr h ps, erase_all,
      erase_subst_congr h u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => rfl
theorem erase_substs_congr {σ σ' : List Param}
    (h : ∀ x, (ctx_type σ x).map erase = (ctx_type σ' x).map erase) :
    ∀ ts : List Ty, erase_all (subst_types σ ts) = erase_all (subst_types σ' ts)
  | [] => rfl
  | t :: ts => by simp only [subst_types, erase_all, erase_subst_congr h t, erase_substs_congr h ts]
theorem erase_subst_params_congr {σ σ' : List Param}
    (h : ∀ x, (ctx_type σ x).map erase = (ctx_type σ' x).map erase) :
    ∀ ps : List Param, erase_all (subst_params σ ps) = erase_all (subst_params σ' ps)
  | [] => rfl
  | .Param _ t :: ps => by
    simp only [subst_params, erase_all, erase_subst_congr h t, erase_subst_params_congr h ps]
end

theorem ctx_type_zip_erase : ∀ (xs : List Id) (us : List Ty) (x : Id),
    (ctx_type (zip_params xs us) x).map erase = (ctx_type (zip_params xs (erase_all us)) x).map erase
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | y :: ys, u :: us, x => by
    simp only [zip_params, erase_all, ctx_type]
    by_cases e : x = y
    · simp [e, erase_erase]
    · simp only [e, dite_false]; exact ctx_type_zip_erase ys us x

theorem env_subst_bind (O : Oracle) (tys : List TypeBinding) :
    ∀ (xs : List Id) (args : List Ty),
      env_subst O (bind_types xs args tys) = zip_params xs (args.map (O.resolve tys))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, a :: as => by simp only [bind_types, env_subst, zip_params, List.map, env_subst_bind O tys xs as]

/-- The erasure of a field type with the type parameters of its sort bound to type arguments is
that of the field type with the erased type arguments substituted. -/
theorem erase_field (hO : O.Sound) (tys : List TypeBinding) (tparams : List Id) (args : List Ty)
    (f : Ty) :
    erase (subst_type (zip_params tparams (erase_all (O.resolve_all tys args))) f) =
      erase (O.resolve (bind_types tparams args tys) f) := by
  rw [← erase_subst_resolve hO, env_subst_bind, ← resolve_all_map hO]
  exact (erase_subst_congr (ctx_type_zip_erase tparams _) f).symm

/-! ## Checks of lists -/

section
variable {P : Program} {gt : List Instance}

theorem values_check_of : ∀ (ts : List Ty) (vs : List Value), ts.length = vs.length →
    (∀ p ∈ ts.zip vs, value_checks O P gt (erase p.1) p.2 = true) →
    values_check O P gt (erase_all ts) vs = true
  | [], [], _, _ => by simp [erase_all, values_check]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | t :: ts, v :: vs, hl, h => by
    simp only [erase_all, values_check, Bool.and_eq_true]
    exact ⟨h (t, v) (.head _), values_check_of ts vs (by simpa using hl)
      fun p hp => h p (.tail _ hp)⟩

theorem all_check_of {u : Ty} : ∀ xs : List Value, (∀ x ∈ xs, value_checks O P gt u x = true) →
    all_check O P gt u xs = true
  | [], _ => by simp [all_check]
  | x :: xs, h => by
    simp only [all_check, Bool.and_eq_true]
    exact ⟨h x (.head _), all_check_of xs fun y hy => h y (.tail _ hy)⟩

theorem bag_check_of {u : Ty} : ∀ xs : List BagEntry,
    (∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ value_checks O P gt u x = true) →
    bag_check O P gt u xs = true
  | [], _ => by simp [bag_check]
  | .BagEntry x n :: xs, h => by
    simp only [bag_check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h x n (.head _), bag_check_of xs fun y m hy => h y m (.tail _ hy)⟩

theorem map_check_of {k w : Ty} : ∀ xs : List MapEntry,
    (∀ a b, MapEntry.MapEntry a b ∈ xs →
      value_checks O P gt k a = true ∧ value_checks O P gt w b = true) →
    map_check O P gt k w xs = true
  | [], _ => by simp [map_check]
  | .MapEntry a b :: xs, h => by
    simp only [map_check, Bool.and_eq_true]
    exact ⟨h a b (.head _), map_check_of xs fun c d hy => h c d (.tail _ hy)⟩

end

/-! ## Answers of lists -/

section
variable (hT : O.Answered) {P : Program}
include hT

theorem answer_true {q : Question} (h : O.answer q = true) (hq : ¬q.IsExt) :
    O.rhsWith O.answer q = true := hT.answer (hT.wf h hq) ▸ h

theorem have_types_true : ∀ {env : Env} {vs : List Value} {ts : List Ty},
    O.answer (.have_types P env vs ts) = true →
    ts.length = vs.length ∧ ∀ p ∈ ts.zip vs, O.answer (.has_type P env p.2 p.1) = true
  | _, [], [], _ => by simp
  | _, [], _ :: _, h => by
    have := answer_true hT h (by simp [Question.IsExt]); simp [Oracle.rhsWith] at this
  | _, _ :: _, [], h => by
    have := answer_true hT h (by simp [Question.IsExt]); simp [Oracle.rhsWith] at this
  | env, v :: vs, t :: ts, h => by
    have h' := answer_true hT h (by simp [Question.IsExt])
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h'
    obtain ⟨hl, hr⟩ := have_types_true h'.2
    refine ⟨by simp [hl], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h'.1
    · exact hr p hp

theorem params_have_types_true : ∀ {tys : List TypeBinding} {vars : List Binding}
    {vs : List Value} {ps : List Param},
    O.answer (.params_have_types P (.Env tys vars) vs ps) = true →
    ps.length = vs.length ∧ ∀ p ∈ (param_types ps).zip vs,
      ∃ vars', O.answer (.has_type P (.Env tys vars') p.2 p.1) = true
  | _, _, [], [], _ => by simp
  | _, _, [], _ :: _, h => by
    have := answer_true hT h (by simp [Question.IsExt]); simp [Oracle.rhsWith] at this
  | _, _, _ :: _, [], h => by
    have := answer_true hT h (by simp [Question.IsExt]); simp [Oracle.rhsWith] at this
  | tys, vars, v :: vs, .Param x t :: ps, h => by
    have h' := answer_true hT h (by simp [Question.IsExt])
    simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at h'
    obtain ⟨hl, hr⟩ := params_have_types_true h'.2
    refine ⟨by simp [hl], fun p hp => ?_⟩
    simp only [param_types, List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨vars, h'.1⟩
    · exact hr p hp

theorem all_have_type_true : ∀ {env : Env} {xs : List Value} {u : Ty},
    O.answer (.all_have_type P env xs u) = true → ∀ x ∈ xs, O.answer (.has_type P env x u) = true
  | _, [], _, _ => by simp
  | env, x :: xs, u, h => by
    have h' := answer_true hT h (by simp [Question.IsExt])
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h'
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h'.1
    · exact all_have_type_true h'.2 y hy

theorem bag_has_type_true : ∀ {env : Env} {xs : List BagEntry} {u : Ty},
    O.answer (.bag_has_type P env xs u) = true →
    ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ O.answer (.has_type P env x u) = true
  | _, [], _, _ => by simp
  | env, .BagEntry x n :: xs, u, h => by
    have h' := answer_true hT h (by simp [Question.IsExt])
    simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at h'
    intro y m hy
    rcases List.mem_cons.mp hy with e | hy
    · cases e; exact h'.1
    · exact bag_has_type_true h'.2 y m hy

theorem map_has_type_true : ∀ {env : Env} {xs : List MapEntry} {k w : Ty},
    O.answer (.map_has_type P env xs k w) = true →
    ∀ a b, MapEntry.MapEntry a b ∈ xs →
      O.answer (.has_type P env a k) = true ∧ O.answer (.has_type P env b w) = true
  | _, [], _, _, _ => by simp
  | env, .MapEntry a b :: xs, k, w, h => by
    have h' := answer_true hT h (by simp [Question.IsExt])
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h'
    intro c d hy
    rcases List.mem_cons.mp hy with e | hy
    · cases e; exact h'.1
    · exact map_has_type_true h'.2 c d hy

end

theorem param_types_length : ∀ ps : List Param, (param_types ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_types, param_types_length ps]

theorem subst_types_map (σ : List Param) : ∀ ts : List Ty, subst_types σ ts = ts.map (subst_type σ)
  | [] => rfl
  | t :: ts => by simp only [subst_types, List.map, subst_types_map σ ts]

theorem admissible_iff {P : Program} {t : Ty} {v : Value} :
    admissible O P t v = true ↔ ∃ w gt, equiv_value v w = true ∧ instances_ok P gt gt = true ∧
      value_checks O P gt (erase t) w = true := by
  unfold admissible; simp only [decide_eq_true_eq, Bool.and_eq_true]

theorem admissible_congr {P : Program} {t u : Ty} {v : Value} (h : erase t = erase u) :
    admissible O P t v = admissible O P u v := by
  unfold admissible; rw [h]

theorem admissible_nil_of {P : Program} {t : Ty} {v : Value}
    (h : value_checks O P [] (erase t) v = true) : admissible O P t v = true :=
  admissible_iff.2 ⟨v, [], Inox.Equivalent.eqv_refl v, by simp [instances_ok], h⟩

/-- The value is checked at the type under instances that `instances-ok` accepts. -/
def Checked (O : Oracle) (P : Program) (t : Ty) (w : Value) : Prop :=
  ∃ gt, instances_ok P gt gt = true ∧ value_checks O P gt (erase t) w = true

/-! ## Witnesses of admissible parts -/

section
variable {P : Program} (hC : Combines O P)
include hC

/-- Values each admissible at their types are equivalent to values checked together at the list of
these types. -/
theorem values_witness : ∀ (ts : List Ty) (vs : List Value), ts.length = vs.length →
    (∀ p ∈ ts.zip vs, admissible O P p.1 p.2 = true) →
    ∃ ws gt, equiv_values vs ws = true ∧ instances_ok P gt gt = true ∧
      values_check O P gt (erase_all ts) ws = true := by
  have step : ∀ (ts : List Ty) (vs : List Value), ts.length = vs.length →
      (∀ p ∈ ts.zip vs, admissible O P p.1 p.2 = true) →
      ∃ ws, equiv_values vs ws = true ∧ ts.length = ws.length ∧
        ∀ q ∈ ts.zip ws, Checked O P q.1 q.2 := by
    intro ts
    induction ts with
    | nil =>
      intro vs hl _
      cases vs with
      | nil => exact ⟨[], by simp, rfl, by simp⟩
      | cons => simp at hl
    | cons t ts ih =>
      intro vs hl h
      cases vs with
      | nil => simp at hl
      | cons v vs =>
        obtain ⟨w, gt, he, hok, hc⟩ := admissible_iff.1 (h (t, v) (.head _))
        obtain ⟨ws, hes, hl', hq⟩ := ih vs (by simpa using hl) fun p hp => h p (.tail _ hp)
        refine ⟨w :: ws, by simp [he, hes], by simp [hl'], fun q hq' => ?_⟩
        rw [List.zip_cons_cons] at hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · exact ⟨gt, hok, hc⟩
        · exact hq q hq'
  intro ts vs hl h
  obtain ⟨ws, hes, hl', hq⟩ := step ts vs hl h
  obtain ⟨gt, hok, hc⟩ := hC _ hq
  exact ⟨ws, gt, hes, hok, values_check_of ts ws hl' hc⟩

/-- `values_witness`, at the images of types. -/
theorem values_witness_map (g : Ty → Ty) (ts : List Ty) (vs : List Value)
    (hl : ts.length = vs.length) (h : ∀ p ∈ ts.zip vs, admissible O P (g p.1) p.2 = true) :
    ∃ ws gt, equiv_values vs ws = true ∧ instances_ok P gt gt = true ∧
      values_check O P gt (erase_all (ts.map g)) ws = true :=
  values_witness hC (ts.map g) vs (by simp [hl]) fun p hp => by
    rw [List.zip_map_left] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h q hq

theorem all_witness {u : Ty} (xs : List Value) (h : ∀ x ∈ xs, admissible O P u x = true) :
    ∃ ws gt, equiv_values xs ws = true ∧ instances_ok P gt gt = true ∧
      all_check O P gt (erase u) ws = true := by
  have step : ∀ xs : List Value, (∀ x ∈ xs, admissible O P u x = true) →
      ∃ ws, equiv_values xs ws = true ∧ ∀ w ∈ ws, Checked O P u w := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], by simp, by simp⟩
    | cons x xs ih =>
      intro h
      obtain ⟨w, gt, he, hok, hc⟩ := admissible_iff.1 (h x (.head _))
      obtain ⟨ws, hes, hq⟩ := ih fun y hy => h y (.tail _ hy)
      refine ⟨w :: ws, by simp [he, hes], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨gt, hok, hc⟩
      · exact hq y hy
  obtain ⟨ws, hes, hq⟩ := step xs h
  obtain ⟨gt, hok, hc⟩ := hC (ws.map fun w => (u, w)) fun p hp => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp
    exact hq w hw
  exact ⟨ws, gt, hes, hok, all_check_of ws fun w hw => hc _ (List.mem_map_of_mem hw)⟩

theorem bag_witness {u : Ty} (xs : List BagEntry)
    (h : ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ admissible O P u x = true) :
    ∃ ys gt, equiv_bag xs ys = true ∧ instances_ok P gt gt = true ∧
      bag_check O P gt (erase u) ys = true := by
  have step : ∀ xs : List BagEntry,
      (∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ admissible O P u x = true) →
      ∃ ys, equiv_bag xs ys = true ∧
        ∀ y m, BagEntry.BagEntry y m ∈ ys → 0 < m ∧ Checked O P u y := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], by simp, by simp⟩
    | cons e xs ih =>
      obtain ⟨x, n⟩ := e
      intro h
      obtain ⟨hn, hx⟩ := h x n (.head _)
      obtain ⟨w, gt, he, hok, hc⟩ := admissible_iff.1 hx
      obtain ⟨ys, hes, hq⟩ := ih fun y m hy => h y m (.tail _ hy)
      refine ⟨.BagEntry w n :: ys, by simp [he, hes], fun y m hy => ?_⟩
      rcases List.mem_cons.1 hy with e | hy
      · cases e; exact ⟨hn, gt, hok, hc⟩
      · exact hq y m hy
  obtain ⟨ys, hes, hq⟩ := step xs h
  obtain ⟨gt, hok, hc⟩ := hC (ys.map fun e => match e with | .BagEntry y _ => (u, y)) fun p hp => by
    obtain ⟨⟨y, m⟩, hy, rfl⟩ := List.mem_map.1 hp
    exact (hq y m hy).2
  exact ⟨ys, gt, hes, hok, bag_check_of ys fun y m hy =>
    ⟨(hq y m hy).1, hc _ (List.mem_map_of_mem (f := fun e => match e with
      | .BagEntry y _ => (u, y)) hy)⟩⟩

theorem map_witness {k w : Ty} (xs : List MapEntry) (d : Value)
    (h : ∀ a b, MapEntry.MapEntry a b ∈ xs → admissible O P k a = true ∧ admissible O P w b = true)
    (hd : admissible O P w d = true) :
    ∃ ys d' gt, equiv_map xs ys = true ∧ equiv_value d d' = true ∧ instances_ok P gt gt = true ∧
      map_check O P gt (erase k) (erase w) ys = true ∧ value_checks O P gt (erase w) d' = true := by
  have step : ∀ xs : List MapEntry,
      (∀ a b, MapEntry.MapEntry a b ∈ xs → admissible O P k a = true ∧ admissible O P w b = true) →
      ∃ ys, equiv_map xs ys = true ∧
        ∀ a b, MapEntry.MapEntry a b ∈ ys → Checked O P k a ∧ Checked O P w b := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], by simp, by simp⟩
    | cons e xs ih =>
      obtain ⟨a, b⟩ := e
      intro h
      obtain ⟨ha, hb⟩ := h a b (.head _)
      obtain ⟨a', gt, he, hok, hc⟩ := admissible_iff.1 ha
      obtain ⟨b', gt', he', hok', hc'⟩ := admissible_iff.1 hb
      obtain ⟨ys, hes, hq⟩ := ih fun c e hy => h c e (.tail _ hy)
      refine ⟨.MapEntry a' b' :: ys, by simp [he, he', hes], fun c e hy => ?_⟩
      rcases List.mem_cons.1 hy with e | hy
      · cases e; exact ⟨⟨gt, hok, hc⟩, ⟨gt', hok', hc'⟩⟩
      · exact hq c e hy
  obtain ⟨ys, hes, hq⟩ := step xs h
  obtain ⟨d', gd, hde, hdok, hdc⟩ := admissible_iff.1 hd
  let f : MapEntry → List (Ty × Value) := fun e => match e with | .MapEntry a b => [(k, a), (w, b)]
  obtain ⟨gt, hok, hc⟩ := hC ((w, d') :: ys.flatMap f) fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨gd, hdok, hdc⟩
    obtain ⟨⟨a, b⟩, hy, hp⟩ := List.mem_flatMap.1 hp
    simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (hq a b hy).1
    · exact (hq a b hy).2
  exact ⟨ys, d', gt, hes, hde, hok, map_check_of ys fun a b hy =>
    ⟨hc (k, a) (.tail _ (List.mem_flatMap.2 ⟨_, hy, by simp [f]⟩)),
      hc (w, b) (.tail _ (List.mem_flatMap.2 ⟨_, hy, by simp [f]⟩))⟩, hc _ (.head _)⟩

end

/-! ## Distinct values, up to equivalence -/

section
variable {P : Program} (hR : O.Respects)
include hR

theorem distinct_equiv {n : Int} : ∀ {xs ys : List Value}, equiv_values xs ys = true →
    distinct_values O P n xs = distinct_values O P n ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [Inox.Equivalent.values_cons, Bool.and_eq_true] at h
    simp only [distinct_values]
    rw [Inox.Equivalent.has_closure_eqv h.1, Inox.Equivalent.set_contains_eq hR h.2 h.1,
      distinct_equiv h.2]

open Classical in
/-- Lists of equivalent values are distinct alike. -/
theorem distinct_ok_equiv {xs ys : List Value} (h : equiv_values xs ys = true)
    {_ : Decidable (∃ fuel : Int, decide (distinct_values O P fuel xs = .Ok true) = true)}
    {_ : Decidable (∃ fuel : Int, decide (distinct_values O P fuel ys = .Ok true) = true)}
    (hd : decide (∃ fuel : Int, decide (distinct_values O P fuel xs = .Ok true) = true) = true) :
    decide (∃ fuel : Int, decide (distinct_values O P fuel ys = .Ok true) = true) = true := by
  rw [decide_eq_true_iff] at hd ⊢
  obtain ⟨f, hf⟩ := hd
  exact ⟨f, by rw [← distinct_equiv hR h]; exact hf⟩

theorem distinct_equiv' {xs ys : List Value} (h : equiv_values xs ys = true) :
    ∀ n, distinct_values O P n xs = distinct_values O P n ys := fun _ => distinct_equiv hR h

end

theorem bag_elems_equiv : ∀ {xs ys : List BagEntry}, equiv_bag xs ys = true →
    equiv_values (bag_elems xs) (bag_elems ys) = true
  | [], [], _ => by simp [bag_elems]
  | [], _ :: _, h => by simp at h
  | .BagEntry _ _ :: _, [], h => by simp at h
  | .BagEntry x n :: xs, .BagEntry y m :: ys, h => by
    simp only [Inox.Equivalent.bag_cons, Bool.and_eq_true] at h
    simp only [bag_elems, Inox.Equivalent.values_cons, Bool.and_eq_true]
    exact ⟨h.1.2, bag_elems_equiv h.2⟩

theorem map_keys_equiv : ∀ {xs ys : List MapEntry}, equiv_map xs ys = true →
    equiv_values (map_keys xs) (map_keys ys) = true
  | [], [], _ => by simp [map_keys]
  | [], _ :: _, h => by simp at h
  | .MapEntry _ _ :: _, [], h => by simp at h
  | .MapEntry k v :: xs, .MapEntry l w :: ys, h => by
    simp only [Inox.Equivalent.map_cons, Bool.and_eq_true] at h
    simp only [map_keys, Inox.Equivalent.values_cons, Bool.and_eq_true]
    exact ⟨h.1.1, map_keys_equiv h.2⟩

/-! ## Typed values are admissible -/

section
variable (hO : O.Sound) (hR : O.Respects) {P : Program} (hT : O.TypingWF P) (hC : Combines O P)
  (hF : FieldsShaped P .plain)
include hO hR hT hC hF

theorem admissible_of_rhs : ∀ (n m : Nat) (env : Env) (v : Value) (t : Ty),
    sizeOf v < n → sizeOf env + sizeOf t < m →
    shaped (progSorts P) .plain [] (O.resolve (env_types env) t) = true →
    O.rhsWith O.answer (.has_type P env v t) = true →
    admissible O P (O.resolve (env_types env) t) v = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ihn =>
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; omega
  | succ m ihm =>
  intro env v t hn hm hs h
  have IH : ∀ env' v' t', sizeOf v' < sizeOf v →
      shaped (progSorts P) .plain [] (O.resolve (env_types env') t') = true →
      O.answer (.has_type P env' v' t') = true →
      admissible O P (O.resolve (env_types env') t') v' = true :=
    fun env' v' t' hv hs' h' => ihn _ env' v' t' (by omega) (Nat.lt_succ_self _) hs'
      (answer_true hT.toAnswered h' (by simp [Question.IsExt]))
  cases t
  case TypeParameter x =>
    cases hl : lookup_type (env_types env) x with
    | none => rw [hO.resolve] at hs; simp [hl, shaped] at hs
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      rw [Oracle.rhsWith_tparam _ hl] at h
      have e : O.resolve (env_types env) (.TypeParameter x) = O.resolve uenv u := by
        rw [hO.resolve]; simp only [hl]
      rw [e] at hs ⊢
      exact ihm (.Env uenv []) v u hn (by have := Oracle.tparam_sizeOf hl; omega) hs h
  case TupleType ts =>
    cases v
    case TupleV vs =>
      simp only [Oracle.rhsWith] at h
      obtain ⟨hl, hp⟩ := have_types_true hT.toAnswered h
      rw [hO.resolve] at hs ⊢
      dsimp only at hs ⊢
      simp only [shaped] at hs
      rw [resolve_all_map hO] at hs ⊢
      obtain ⟨ws, gt, hes, hok, hc⟩ := values_witness_map hC (O.resolve (env_types env)) ts vs hl
        fun p hp' => IH env p.2 p.1
          (by have := List.sizeOf_lt_of_mem (List.of_mem_zip hp').2
              simp only [Value.TupleV.sizeOf_spec]; omega)
          ((shaped_all_iff _).1 hs _ (List.mem_map_of_mem (List.of_mem_zip hp').1)) (hp p hp')
      exact admissible_iff.2 ⟨.TupleV ws, gt, by simp only [equiv_value]; exact hes, hok,
        by simp only [erase, value_checks]; exact hc⟩
    all_goals simp [Oracle.rhsWith] at h
  case SetType u =>
    cases v
    case SetV base xs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      obtain ⟨hb, ha, hd⟩ := h
      rw [hO.resolve] at hs ⊢
      dsimp only at hs ⊢
      simp only [shaped] at hs
      have hx := all_have_type_true hT.toAnswered ha
      obtain ⟨ws, gt, hes, hok, hc⟩ := all_witness hC xs fun x hx' =>
        IH env x u (by have := List.sizeOf_lt_of_mem hx'
                       simp only [Value.SetV.sizeOf_spec]; omega) hs (hx x hx')
      refine admissible_iff.2 ⟨.SetV base ws, gt, by simp [equiv_value, hes], hok, ?_⟩
      simp only [erase, value_checks, Bool.and_eq_true]
      refine ⟨⟨by rw [erase_erase]; exact hb, hc⟩, ?_⟩
      exact distinct_ok_equiv hR hes hd
    all_goals simp [Oracle.rhsWith] at h
  case BagType u =>
    cases v
    case BagV base xs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      obtain ⟨hb, ha, hd⟩ := h
      rw [hO.resolve] at hs ⊢
      dsimp only at hs ⊢
      simp only [shaped] at hs
      have hx := bag_has_type_true hT.toAnswered ha
      have hxs : ∀ x k, BagEntry.BagEntry x k ∈ xs →
          0 < k ∧ admissible O P (O.resolve (env_types env) u) x = true := by
        intro x k hx'
        have := List.sizeOf_lt_of_mem hx'
        simp only [BagEntry.BagEntry.sizeOf_spec] at this
        exact ⟨(hx x k hx').1,
          IH env x u (by simp only [Value.BagV.sizeOf_spec]; omega) hs (hx x k hx').2⟩
      obtain ⟨ys, gt, hes, hok, hc⟩ := bag_witness hC xs hxs
      refine admissible_iff.2 ⟨.BagV base ys, gt, by simp [equiv_value, hes], hok, ?_⟩
      simp only [erase, value_checks, Bool.and_eq_true]
      refine ⟨⟨by rw [erase_erase]; exact hb, hc⟩, ?_⟩
      exact distinct_ok_equiv hR (bag_elems_equiv hes) hd
    all_goals simp [Oracle.rhsWith] at h
  case MapType k w =>
    cases v
    case MapV kt vt xs d =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      obtain ⟨⟨hk, hw⟩, hdt, ha, hd⟩ := h
      rw [hO.resolve] at hs ⊢
      dsimp only at hs ⊢
      simp only [shaped, Bool.and_eq_true] at hs
      have hx := map_has_type_true hT.toAnswered ha
      obtain ⟨ys, d', gt, hes, hde, hok, hc, hdc⟩ := map_witness hC xs d
        (fun a b he => by
          have := List.sizeOf_lt_of_mem he
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          exact ⟨IH env a k (by simp only [Value.MapV.sizeOf_spec]; omega) hs.1 (hx a b he).1,
            IH env b w (by simp only [Value.MapV.sizeOf_spec]; omega) hs.2 (hx a b he).2⟩)
        (IH env d w (by simp only [Value.MapV.sizeOf_spec]; omega) hs.2 hdt)
      refine admissible_iff.2 ⟨.MapV kt vt ys d', gt, by simp [equiv_value, hes, hde], hok, ?_⟩
      simp only [erase, value_checks, Bool.and_eq_true]
      refine ⟨⟨⟨by rw [erase_erase]; exact hk, by rw [erase_erase]; exact hw⟩, hc, hdc⟩, ?_⟩
      exact distinct_ok_equiv hR (map_keys_equiv hes) hd
    all_goals simp [Oracle.rhsWith] at h
  case FunctionType ts u =>
    cases v
    case ClosureV ps b cenv =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      have := h.2.2
      rwa [hT.admitted] at this
    all_goals simp [Oracle.rhsWith] at h
  case PiType ps u =>
    cases v
    case ClosureV qs b cenv =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      have := h.2.2
      rwa [hT.admitted] at this
    all_goals simp [Oracle.rhsWith] at h
  case RefinementType x u p =>
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    rw [hO.resolve] at hs ⊢
    dsimp only at hs ⊢
    simp only [shaped, Bool.and_eq_true] at hs
    have := ihm env v u hn (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) hs.2
      (answer_true hT.toAnswered h.1 (by simp [Question.IsExt]))
    rwa [admissible_congr (t := .RefinementType x (O.resolve (env_types env) u) p)
      (u := O.resolve (env_types env) u) rfl]
  case PropType => rw [hO.resolve] at hs; simp [shaped, Shape.plain] at hs
  case SigmaType => rw [hO.resolve] at hs; simp [shaped] at hs
  case ADTType s args =>
    cases v
    case ADTV c tps vs =>
      cases P with
      | Program fs cs ss is eqs ft =>
      simp only [Oracle.rhsWith] at h
      rcases hc : lookup_ctor cs c with ⟨⟨c1, s2, fields⟩⟩ | _ | _ <;>
        simp only [hc, Bool.false_eq_true] at h
      rcases hsrt : lookup_sort ss s with ⟨⟨s3, tparams, inv, eqf⟩⟩ | _ | _ <;>
        simp only [hsrt, Bool.false_eq_true] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hp, -⟩ := h
      rw [hO.resolve] at hs ⊢
      dsimp only at hs ⊢
      simp only [shaped, Bool.and_eq_true, arity, progSorts, hsrt, beq_iff_eq] at hs
      obtain ⟨har, hsa⟩ := hs
      have hlen : tparams.length = args.length := by rw [har, resolve_all_map hO, List.length_map]
      obtain ⟨hl, hpp⟩ := params_have_types_true hT.toAnswered hp
      have hfs := hF c c1 s fields s3 tparams inv eqf hc hsrt
      have hb := bindsShaped_bind hO hlen hsa
      obtain ⟨ws, gt, hes, hok, hcs⟩ := values_witness_map hC
          (subst_type (zip_params tparams (erase_all (O.resolve_all (env_types env) args))))
          (param_types fields) vs (by rw [param_types_length, hl]) fun p hp' => by
        obtain ⟨vars', ha⟩ := hpp p hp'
        have := IH (.Env (bind_types tparams args (env_types env)) vars') p.2 p.1
          (by have := List.sizeOf_lt_of_mem (List.of_mem_zip hp').2
              simp only [Value.ADTV.sizeOf_spec]; omega)
          (shaped_resolve hO hb _ ((shaped_all_iff _).1 hfs _ (List.of_mem_zip hp').1)) ha
        rw [admissible_congr (erase_field hO (env_types env) tparams args p.1)]; exact this
      refine admissible_iff.2 ⟨.ADTV c (erase_all (O.resolve_all (env_types env) args)) ws, gt, by simp [equiv_value, hes], hok, ?_⟩
      simp only [erase, value_checks, field_types, hc, hsrt, dite_true, Bool.true_and,
        erase_all_erase_all, decide_true]
      rw [subst_types_map]; exact hcs
    all_goals simp [Oracle.rhsWith] at h
  all_goals
    rw [hO.resolve]
    dsimp only
    apply admissible_nil_of
    simp only [Oracle.rhsWith] at h
    simp only [erase, value_checks]
    exact h


/-- A value that has a type, of the shape `Shape.plain` once its type parameters are resolved,
is admissible at the resolved type. -/
theorem admissible_of_has_type {env : Env} {v : Value} {t : Ty}
    (hs : shaped (progSorts P) .plain [] (O.resolve (env_types env) t) = true)
    (h : O.has_type P env v t = true) : admissible O P (O.resolve (env_types env) t) v = true :=
  admissible_of_rhs hO hR hT hC hF _ _ env v t (Nat.lt_succ_self _) (Nat.lt_succ_self _) hs
    (answer_true hT.toAnswered (q := .has_type P env v t) h (by simp [Question.IsExt]))

/-- A value that has a type of the shape `Shape.plain`, without type parameters, is admissible at
it. -/
theorem admissible_of_has_type_nil {vars : List Binding} {v : Value} {t : Ty}
    (hs : shaped (progSorts P) .plain [] t = true) (h : O.has_type P (.Env [] vars) v t = true) :
    admissible O P t v = true := by
  have := admissible_of_has_type hO hR hT hC hF (env := .Env [] vars) (by simpa [env_types, resolve_nil hO]) h
  simpa [env_types, resolve_nil hO] using this

end

/-! ## Admissible values are typed -/

/-- Equivalent values have the same types. -/
theorem sq_equiv {v w : Value} (h : equiv_value v w = true) (Q : Program) (env : Env) (t : Ty) :
    QEquiv.SQ (.has_type Q env v t) (.has_type Q env w t) := by
  obtain ⟨tys, vars⟩ := env
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys)
    Inox.Equivalent.Diag.nil t
  exact .inr (.step (.has_type h ⟨tys, tys, vars, vars, [], rfl, rfl, ps, hps,
    Inox.Equivalent.Rel.same hd fun x =>
      Inox.Equivalent.lookup_refl vars x fun v _ => Inox.Equivalent.eqv_refl v⟩))

theorem has_type_equiv (hT : O.Answered) {v w : Value} (h : equiv_value v w = true) {Q : Program}
    {env : Env} {t : Ty} : O.has_type Q env v t = O.has_type Q env w t :=
  hT.respecting _ _ (sq_equiv h Q env t)

section
variable (hO : O.Sound) {P : Program} (hF : FieldsShaped P .bare) (hI : NoInvariants P)
include hO hF hI

theorem det_of_checks (gt : List Instance) : ∀ (n m : Nat) (env : Env) (v : Value) (t : Ty),
    sizeOf v < n → sizeOf env + sizeOf t < m →
    shaped (progSorts P) .bare [] (O.resolve (env_types env) t) = true →
    value_checks O P gt (erase (O.resolve (env_types env) t)) v = true →
    O.Det (.has_type P env v t) true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ihn =>
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; omega
  | succ m ihm =>
  intro env v t hn hm hs h
  have IH : ∀ env' v' t', sizeOf v' < sizeOf v →
      shaped (progSorts P) .bare [] (O.resolve (env_types env') t') = true →
      value_checks O P gt (erase (O.resolve (env_types env') t')) v' = true →
      O.Det (.has_type P env' v' t') true :=
    fun env' v' t' hv hs' h' => ihn _ env' v' t' (by omega) (Nat.lt_succ_self _) hs' h'
  cases t
  case TypeParameter x =>
    cases hl : lookup_type (env_types env) x with
    | none => rw [hO.resolve] at hs; simp [hl, shaped] at hs
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      have e : O.resolve (env_types env) (.TypeParameter x) = O.resolve uenv u := by
        rw [hO.resolve]; simp only [hl]
      rw [e] at hs h
      exact Oracle.Det.tparam hl
        (ihm (.Env uenv []) v u hn (by have := Oracle.tparam_sizeOf hl; omega) hs h)
  case TupleType ts =>
    rw [hO.resolve] at hs h
    dsimp only at hs h
    simp only [shaped] at hs
    rw [resolve_all_map hO] at hs h
    cases v
    case TupleV vs =>
      simp only [erase, value_checks] at h
      have hd : ∀ (ts : List Ty) (vs' : List Value), (∀ x ∈ vs', x ∈ vs) →
          shaped_all (progSorts P) .bare [] (ts.map (O.resolve (env_types env))) = true →
          values_check O P gt (erase_all (ts.map (O.resolve (env_types env)))) vs' = true →
          O.Det (.have_types P env vs' ts) true := by
        intro ts
        induction ts with
        | nil =>
          intro vs' _ _ h
          cases vs' with
          | nil => exact Oracle.Det.have_types_nil
          | cons => simp [values_check] at h
        | cons t ts ih =>
          intro vs' hsub hs h
          cases vs' with
          | nil => simp [values_check] at h
          | cons x xs =>
            simp only [List.map, erase_all, values_check, shaped_all, Bool.and_eq_true] at h hs
            exact Oracle.Det.have_types_cons
              (IH env x t (by have := List.sizeOf_lt_of_mem (hsub x (.head _))
                              simp only [Value.TupleV.sizeOf_spec]; omega) hs.1 h.1)
              (ih xs (fun y hy => hsub y (.tail _ hy)) hs.2 h.2)
      have hd := hd ts vs (fun _ h => h) hs h
      exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hd]
    all_goals simp [erase, value_checks] at h
  case SetType u =>
    rw [hO.resolve] at hs h
    dsimp only at hs h
    simp only [shaped] at hs
    cases v
    case SetV base xs =>
      simp only [erase, value_checks, Bool.and_eq_true] at h
      obtain ⟨⟨hb, ha⟩, hd⟩ := h
      have hall : ∀ ys : List Value, (∀ y ∈ ys, y ∈ xs) →
          all_check O P gt (erase (O.resolve (env_types env) u)) ys = true →
          O.Det (.all_have_type P env ys u) true := by
        intro ys
        induction ys with
        | nil => intro _ _; exact Oracle.Det.leaf fun _ _ => rfl
        | cons y ys ih =>
          intro hsub h
          simp only [all_check, Bool.and_eq_true] at h
          have h1 := IH env y u (by have := List.sizeOf_lt_of_mem (hsub y (.head _))
                                    simp only [Value.SetV.sizeOf_spec]; omega) hs h.1
          have h2 := ih (fun z hz => hsub z (.tail _ hz)) h.2
          exact Oracle.Det.step fun qa hqa => by
            simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2, Bool.and_self]
      have hd' := hall xs (fun _ h => h) ha
      rw [erase_erase] at hb
      exact Oracle.Det.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa _ _ hd', hb, hd, Bool.and_self]
    all_goals simp [erase, value_checks] at h
  case BagType u =>
    rw [hO.resolve] at hs h
    dsimp only at hs h
    simp only [shaped] at hs
    cases v
    case BagV base xs =>
      simp only [erase, value_checks, Bool.and_eq_true] at h
      obtain ⟨⟨hb, ha⟩, hd⟩ := h
      have hall : ∀ ys : List BagEntry, (∀ y ∈ ys, y ∈ xs) →
          bag_check O P gt (erase (O.resolve (env_types env) u)) ys = true →
          O.Det (.bag_has_type P env ys u) true := by
        intro ys
        induction ys with
        | nil => intro _ _; exact Oracle.Det.leaf fun _ _ => rfl
        | cons e ys ih =>
          obtain ⟨y, k⟩ := e
          intro hsub h
          simp only [bag_check, Bool.and_eq_true] at h
          have h1 := IH env y u (by have := List.sizeOf_lt_of_mem (hsub _ (.head _))
                                    simp only [BagEntry.BagEntry.sizeOf_spec] at this
                                    simp only [Value.BagV.sizeOf_spec]; omega) hs h.1.2
          have h2 := ih (fun z hz => hsub z (.tail _ hz)) h.2
          exact Oracle.Det.step fun qa hqa => by
            simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2, h.1.1, Bool.and_self]
      have hd' := hall xs (fun _ h => h) ha
      rw [erase_erase] at hb
      exact Oracle.Det.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa _ _ hd', hb, hd, Bool.and_self]
    all_goals simp [erase, value_checks] at h
  case MapType k w =>
    rw [hO.resolve] at hs h
    dsimp only at hs h
    simp only [shaped, Bool.and_eq_true] at hs
    cases v
    case MapV kt vt xs d =>
      simp only [erase, value_checks, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hk, hw⟩, ha, hdc⟩, hd⟩ := h
      have hall : ∀ ys : List MapEntry, (∀ y ∈ ys, y ∈ xs) →
          map_check O P gt (erase (O.resolve (env_types env) k))
            (erase (O.resolve (env_types env) w)) ys = true →
          O.Det (.map_has_type P env ys k w) true := by
        intro ys
        induction ys with
        | nil => intro _ _; exact Oracle.Det.leaf fun _ _ => rfl
        | cons e ys ih =>
          obtain ⟨a, b⟩ := e
          intro hsub h
          simp only [map_check, Bool.and_eq_true] at h
          have := List.sizeOf_lt_of_mem (hsub _ (.head _))
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          have h1 := IH env a k (by simp only [Value.MapV.sizeOf_spec]; omega) hs.1 h.1.1
          have h2 := IH env b w (by simp only [Value.MapV.sizeOf_spec]; omega) hs.2 h.1.2
          have h3 := ih (fun z hz => hsub z (.tail _ hz)) h.2
          exact Oracle.Det.step fun qa hqa => by
            simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2, hqa _ _ h3, Bool.and_self]
      have hd' := hall xs (fun _ h => h) ha
      have hd2 := IH env d w (by simp only [Value.MapV.sizeOf_spec]; omega) hs.2 hdc
      rw [erase_erase] at hk hw
      exact Oracle.Det.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa _ _ hd', hqa _ _ hd2, hk, hw, hd, Bool.and_self]
    all_goals simp [erase, value_checks] at h
  case ADTType s args =>
    rw [hO.resolve] at hs h
    dsimp only at hs h
    cases v
    case ADTV c vtps xs =>
      cases P with
      | Program fs cs ss is eqs ft =>
      simp only [shaped, Bool.and_eq_true, arity, progSorts] at hs
      obtain ⟨har, hsa⟩ := hs
      simp only [erase, value_checks, field_types] at h
      rcases hc : lookup_ctor cs c with ⟨⟨c1, s2, fields⟩⟩ | _ | _ <;>
        simp only [hc, Bool.false_eq_true] at h
      rcases hsrt : lookup_sort ss s with ⟨⟨s3, tparams, inv, eqf⟩⟩ | _ | _ <;>
        simp only [hsrt, Bool.false_eq_true] at h
      by_cases e : s2 = s
      case neg => simp [e] at h
      subst e
      simp only [dite_true, Bool.and_eq_true, decide_eq_true_eq, erase_all_erase_all] at h
      obtain ⟨rfl, h⟩ := h
      simp only [hsrt, beq_iff_eq] at har
      have hlen : tparams.length = args.length := by rw [har, resolve_all_map hO, List.length_map]
      have hfs := hF c c1 s2 fields s3 tparams inv eqf hc hsrt
      have hb := bindsShaped_bind hO hlen hsa
      have hpar : ∀ (fl : List Param) (ys : List Value) (vars : List Binding),
          (∀ y ∈ ys, y ∈ xs) → shaped_all ss .bare tparams (param_types fl) = true →
          values_check O (.Program fs cs ss is eqs ft) gt (erase_all (subst_types
            (zip_params tparams (erase_all (O.resolve_all (env_types env) args)))
            (param_types fl))) ys = true →
          O.Det (.params_have_types (.Program fs cs ss is eqs ft)
            (.Env (bind_types tparams args (env_types env)) vars) ys fl) true := by
        intro fl
        induction fl with
        | nil =>
          intro ys vars _ _ h
          cases ys with
          | nil => exact Oracle.Det.params_nil
          | cons => simp [param_types, subst_types, values_check] at h
        | cons f fl ih =>
          obtain ⟨x, fty⟩ := f
          intro ys vars hsub hs h
          cases ys with
          | nil => simp [param_types, subst_types, values_check] at h
          | cons y ys =>
            simp only [param_types, subst_types, erase_all, values_check, shaped_all,
              Bool.and_eq_true] at h hs
            have h1 : value_checks O (.Program fs cs ss is eqs ft) gt
                (erase (O.resolve (bind_types tparams args (env_types env)) fty)) y = true := by
              rw [← erase_field hO]; exact h.1
            exact Oracle.Det.params_cons
              (IH (.Env (bind_types tparams args (env_types env)) vars) y fty
                (by have := List.sizeOf_lt_of_mem (hsub y (.head _))
                    simp only [Value.ADTV.sizeOf_spec]; omega)
                (shaped_resolve hO hb _ hs.1) h1)
              (ih ys (.Binding x y :: vars) (fun z hz => hsub z (.tail _ hz)) hs.2 h.2)
      exact Oracle.Det.adt hc hsrt rfl (hpar fields xs [] (fun _ h => h) hfs h) fun f hf => by
        have := hI c c1 s2 fields s3 tparams inv eqf hc hsrt
        subst this; cases hf
    all_goals simp [erase, value_checks] at h
  case PropType =>
    rw [hO.resolve] at h
    dsimp only at h
    cases v
    case PropV e env' => exact Oracle.Det.leaf fun _ _ => rfl
    all_goals simp [erase, value_checks] at h
  case FunctionType => rw [hO.resolve] at hs; simp [shaped, Shape.bare] at hs
  case PiType => rw [hO.resolve] at hs; simp [shaped, Shape.bare] at hs
  case RefinementType => rw [hO.resolve] at hs; simp [shaped, Shape.bare] at hs
  case SigmaType => rw [hO.resolve] at hs; simp [shaped] at hs
  all_goals
    rw [hO.resolve] at h
    dsimp only at h
    simp only [erase, value_checks] at h
    exact Oracle.Det.leaf fun _ _ => by simp only [Oracle.rhsWith]; exact h

/-- A value equivalent to one checked at a type of the shape `Shape.bare`, once its type
parameters are resolved, has the type. -/
theorem has_type_of_admissible (hT : O.Answered) {env : Env} {v : Value} {t : Ty}
    (hs : shaped (progSorts P) .bare [] (O.resolve (env_types env) t) = true)
    (h : admissible O P (O.resolve (env_types env) t) v = true) : O.has_type P env v t = true := by
  obtain ⟨w, gt, he, -, hc⟩ := admissible_iff.1 h
  have hd := det_of_checks hO hF hI gt _ _ env w t (Nat.lt_succ_self _) (Nat.lt_succ_self _) hs hc
  rw [has_type_equiv hT he]
  exact hO.det hd

/-- A value admissible at a type of the shape `Shape.bare`, without type parameters, has the
type. -/
theorem has_type_of_admissible_nil (hT : O.Answered) {vars : List Binding} {v : Value} {t : Ty}
    (hs : shaped (progSorts P) .bare [] t = true) (h : admissible O P t v = true) :
    O.has_type P (.Env [] vars) v t = true :=
  has_type_of_admissible hO hF hI hT (env := .Env [] vars) (by simpa [env_types, resolve_nil hO])
    (by simpa [env_types, resolve_nil hO])

end

end Inox.Joined
