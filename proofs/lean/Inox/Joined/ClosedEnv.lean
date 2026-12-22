/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Founded

/-!
# Typing at closed types, in environments of variables that they don't mention

A type whose refinements are pure predicates of their own variables and of the parameters of the
dependent types of function values, and of the components of the dependent pairs, that they are in
(`closedDep`) types the same values whatever
the other variables of the environment are. As answers, this is a question of the oracle in an
environment `pre ++ E` that is determined where the same question in `pre` is
(`det_closed_drop`), which `Oracle.Det.map` gives from the definitions of the questions, as the
definition of the one in `pre` is that of the one in `pre ++ E` with the questions it consults
moved to `pre` too.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The predicate mentions no variable other than those of `xs`. -/
def pureIn (xs : List Id) : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | .Variable z => xs.contains z
  | .Not a => pureIn xs a
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .Equals a b | .Implies a b | .Assume a b => pureIn xs a && pureIn xs b
  | .IfExpr a b c => pureIn xs a && pureIn xs b && pureIn xs c
  | .And es | .Or es => pureIns xs es
  | .TupleSelect a _ | .ADTSelector a _ | .IsConstructor a _ => pureIn xs a
  -- a call evaluates by its arguments and the types of the environment
  | .FunctionInvocation _ _ args => pureIns xs args
  | _ => false
where
  /-- `pureIn` of each expression. -/
  pureIns (xs : List Id) : List Expr → Bool
  | [] => true
  | e :: es => pureIn xs e && pureIns xs es

theorem pureIns_mem {xs : List Id} : ∀ {es : List Expr} {a : Expr}, pureIn.pureIns xs es = true →
    a ∈ es → pureIn xs a = true
  | e :: es, a, h, ha => by
    simp only [pureIn.pureIns, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact pureIns_mem h.2 ha

mutual
/-- The type has no refinements, nor dependent types, so it mentions no variable. -/
def tyNoRef : Ty → Bool
  | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => false
  | .TupleType ts | .ADTType _ ts => tyNoRefs ts
  | .FunctionType ts u => tyNoRefs ts && tyNoRef u
  | .SetType a | .BagType a => tyNoRef a
  | .MapType a b => tyNoRef a && tyNoRef b
  | _ => true

/-- `tyNoRef` of each type. -/
def tyNoRefs : List Ty → Bool
  | [] => true
  | t :: ts => tyNoRef t && tyNoRefs ts
end

/-- The type arguments of the calls of a predicate of `pureIn` mention no variable. -/
def argsNoRef : Expr → Bool
  | .Not a => argsNoRef a
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .Equals a b | .Implies a b | .Assume a b => argsNoRef a && argsNoRef b
  | .IfExpr a b c => argsNoRef a && argsNoRef b && argsNoRef c
  | .And es | .Or es => argsNoRefs es
  | .TupleSelect a _ | .ADTSelector a _ | .IsConstructor a _ => argsNoRef a
  | .FunctionInvocation _ tps args => tyNoRefs tps && argsNoRefs args
  | _ => true
where
  /-- `argsNoRef` of each expression. -/
  argsNoRefs : List Expr → Bool
  | [] => true
  | e :: es => argsNoRef e && argsNoRefs es

theorem argsNoRefs_mem : ∀ {es : List Expr} {a : Expr}, argsNoRef.argsNoRefs es = true →
    a ∈ es → argsNoRef a = true
  | e :: es, a, h, ha => by
    simp only [argsNoRef.argsNoRefs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact argsNoRefs_mem h.2 ha

section Congr
variable {O : Oracle} {P : Program} {fuel : Int} {env1 env2 : Env}

variable {qa : Question → Bool}

end Congr

/-- The refinements of the type mention their own variables, those of the parameters of the
dependent types of function values and of the components of the dependent pairs they are in, and
`xs` only, also through the type arguments
of their calls. -/
def closedDep : Nat → List Id → Ty → Bool
  | 0, _, _ => false
  | n + 1, xs, T => match T with
    | .RefinementType y B p => pureIn (y :: xs) p && argsNoRef p && closedDep n xs B
    | .FunctionType Ts U => Ts.all (closedDep n xs) && closedDep n xs U
    | .PiType [] U => closedDep n xs U
    | .PiType (.Param x T :: ps) U => closedDep n xs T && closedDep n (x :: xs) (.PiType ps U)
    | .TupleType Ts => Ts.all (closedDep n xs)
    | .SetType A | .BagType A => closedDep n xs A
    | .MapType K V => closedDep n xs K && closedDep n xs V
    | .ADTType _ Ts => Ts.all (closedDep n xs)
    | .SigmaType [] U => closedDep n xs U
    | .SigmaType (.Param x T :: ps) U => closedDep n xs T && closedDep n (x :: xs) (.SigmaType ps U)
    | _ => true

/-- `closedDep` of a type without dependent pairs: a variable of a type of
dependent pairs is read by the types of its components (`sigPlain`). -/
def closedIn : Nat → List Id → Ty → Bool
  | 0, _, _ => false
  | n + 1, xs, T => match T with
    | .RefinementType y B p => pureIn (y :: xs) p && argsNoRef p && closedIn n xs B
    | .FunctionType Ts U => Ts.all (closedIn n xs) && closedIn n xs U
    | .PiType [] U => closedIn n xs U
    | .PiType (.Param x T :: ps) U => closedIn n xs T && closedIn n (x :: xs) (.PiType ps U)
    | .TupleType Ts => Ts.all (closedIn n xs)
    | .SetType A | .BagType A => closedIn n xs A
    | .MapType K V => closedIn n xs K && closedIn n xs V
    | .ADTType _ Ts => Ts.all (closedIn n xs)
    | .SigmaType _ _ => false
    | _ => true

/-- A type of `closedIn` is of `closedDep`. -/
theorem closedDep_of_closedIn : ∀ (n : Nat) (xs : List Id) (T : Ty), closedIn n xs T = true →
    closedDep n xs T = true
  | 0, _, _, h => by simp [closedIn] at h
  | n + 1, xs, T, h => by
    have ih := closedDep_of_closedIn n
    have hl : ∀ Ts : List Ty, Ts.all (closedIn n xs) = true → Ts.all (closedDep n xs) = true :=
      fun Ts h => List.all_eq_true.mpr fun T hT => ih xs T (List.all_eq_true.mp h T hT)
    unfold closedIn at h
    unfold closedDep
    split at h <;> (try simp only [Bool.and_eq_true] at h ⊢)
    · exact ⟨h.1, ih _ _ h.2⟩
    · exact ⟨hl _ h.1, ih _ _ h.2⟩
    · exact ih _ _ h
    · exact ⟨ih _ _ h.1, ih _ _ h.2⟩
    · exact hl _ h
    · exact ih _ _ h
    · exact ih _ _ h
    · exact ⟨ih _ _ h.1, ih _ _ h.2⟩
    · exact hl _ h
    · cases h
    · split
      all_goals first
        | rfl
        | (exfalso; simp_all; done)
        | (exfalso; simp_all; rename_i hh; exact hh _ _ _ _ rfl rfl rfl rfl)

/-- The identifiers of bindings. -/
def bIds (bs : List Binding) : List Id := bs.map fun | .Binding x _ => x

/-- The environment is that of the variables `pre ++ E`, without types, where `pre` binds `xs`. -/
def Here (E : List Binding) (env : Env) (xs : List Id) : Prop :=
  ∃ pre, env = .Env [] (pre ++ E) ∧ ∀ x ∈ xs, x ∈ bIds pre


theorem append_env_eq : ∀ (bs vs : List Binding), append_env bs vs = bs ++ vs
  | [], _ => rfl
  | _ :: bs, vs => by simp [append_env, append_env_eq bs vs]

/-! ## The questions consulted by the definitions of questions of `CQ` -/

section
variable {E : List Binding} {P : Program} {pre : List Binding} {xs : List Id}
  (hx : ∀ x ∈ xs, x ∈ bIds pre)
include hx

theorem here : Here E (.Env [] (pre ++ E)) xs := ⟨pre, rfl, hx⟩

end

/-! ## Closed types mention no variable -/

theorem occurs_free_types_iff {z : Id} :
    ∀ ts : List Ty, occurs_free_types z ts = true ↔ ∃ t ∈ ts, occurs_free_type z t = true
  | [] => by simp [occurs_free_types]
  | t :: ts => by
    simp only [occurs_free_types, Bool.or_eq_true, occurs_free_types_iff ts, List.mem_cons,
      exists_eq_or_imp]

mutual
theorem fv_tyNoRef (z : Id) : ∀ t : Ty, tyNoRef t = true → occurs_free_type z t = false
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [tyNoRef] at h; simp only [occurs_free_type]; exact fv_tyNoRefs z ts h
  | .FunctionType ts u, h => by
    simp only [tyNoRef, Bool.and_eq_true] at h
    simp only [occurs_free_type, fv_tyNoRefs z ts h.1, fv_tyNoRef z u h.2, Bool.or_self]
  | .SetType a, h | .BagType a, h => by
    simp only [tyNoRef] at h; simp only [occurs_free_type]; exact fv_tyNoRef z a h
  | .MapType a b, h => by
    simp only [tyNoRef, Bool.and_eq_true] at h
    simp only [occurs_free_type, fv_tyNoRef z a h.1, fv_tyNoRef z b h.2, Bool.or_self]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [tyNoRef] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [occurs_free_type]

theorem fv_tyNoRefs (z : Id) : ∀ ts : List Ty, tyNoRefs ts = true → occurs_free_types z ts = false
  | [], _ => by simp [occurs_free_types]
  | t :: ts, h => by
    simp only [tyNoRefs, Bool.and_eq_true] at h
    simp only [occurs_free_types, fv_tyNoRef z t h.1, fv_tyNoRefs z ts h.2, Bool.or_self]
end

theorem occurs_free_exprs_mem {z : Id} : ∀ {es : List Expr}, occurs_free_exprs z es = true →
    ∃ a ∈ es, occurs_free z a = true
  | e :: es, h => by
    simp only [occurs_free_exprs, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨e, by simp, h⟩
    · obtain ⟨a, ha, hfa⟩ := occurs_free_exprs_mem h
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

/-- The variables of a predicate of `pureIn xs` whose calls' type arguments mention none are
of `xs`. -/
theorem fv_pureIn {xs : List Id} {z : Id} :
    ∀ e, pureIn xs e = true → argsNoRef e = true → occurs_free z e = true → z ∈ xs := by
  intro e
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | _ n ih =>
  cases e with
  | Variable y =>
    intro hp _ hf
    simp only [pureIn, List.contains_iff_mem] at hp
    simp only [occurs_free, decide_eq_true_eq] at hf
    exact hf ▸ hp
  | Not a =>
    intro hp ha hf
    simp only [pureIn] at hp; simp only [argsNoRef] at ha; simp only [occurs_free] at hf
    exact ih _ (by subst hn; simp) a rfl hp ha hf
  | Plus a b | Minus a b | Times a b | LessThan a b | GreaterThan a b | LessEquals a b
  | GreaterEquals a b | Equals a b | Implies a b | Assume a b =>
    intro hp ha hf
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, Bool.or_eq_true] at hf
    rcases hf with hf | hf
    · exact ih _ (by subst hn; simp; omega) a rfl hp.1 ha.1 hf
    · exact ih _ (by subst hn; simp; omega) b rfl hp.2 ha.2 hf
  | IfExpr a b c =>
    intro hp ha hf
    simp only [pureIn, Bool.and_eq_true] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, Bool.or_eq_true] at hf
    rcases hf with hf | hf | hf
    · exact ih _ (by subst hn; simp; omega) a rfl hp.1.1 ha.1.1 hf
    · exact ih _ (by subst hn; simp; omega) b rfl hp.1.2 ha.1.2 hf
    · exact ih _ (by subst hn; simp; omega) c rfl hp.2 ha.2 hf
  | FunctionInvocation f tps args =>
    intro hp ha hf
    simp only [pureIn] at hp
    simp only [argsNoRef, Bool.and_eq_true] at ha
    simp only [occurs_free, fv_tyNoRefs z tps ha.1, Bool.false_or] at hf
    obtain ⟨a, hm, hfa⟩ := occurs_free_exprs_mem hf
    exact ih _ (by subst hn; have := List.sizeOf_lt_of_mem hm; simp; omega) a rfl
      (pureIns_mem hp hm) (argsNoRefs_mem ha.2 hm) hfa
  | And es | Or es =>
    intro hp ha hf
    simp only [pureIn] at hp
    simp only [argsNoRef] at ha
    simp only [occurs_free] at hf
    obtain ⟨a, hm, hfa⟩ := occurs_free_exprs_mem hf
    exact ih _ (by subst hn; have := List.sizeOf_lt_of_mem hm; simp; omega) a rfl
      (pureIns_mem hp hm) (argsNoRefs_mem ha hm) hfa
  | TupleSelect a _ | ADTSelector a _ | IsConstructor a _ =>
    intro hp ha hf
    simp only [pureIn] at hp; simp only [argsNoRef] at ha; simp only [occurs_free] at hf
    exact ih _ (by subst hn; simp; omega) a rfl hp ha hf
  | IntegerLiteral _ | BooleanLiteral _ => intro _ _ hf; simp [occurs_free] at hf
  | _ => intro hp; simp [pureIn] at hp

/-- The variables of a type of `closedDep n xs` are of `xs`. -/
theorem fv_closedDep {z : Id} : ∀ (n : Nat) (xs : List Id) (T : Ty), closedDep n xs T = true →
    occurs_free_type z T = true → z ∈ xs
  | 0, _, _, h, _ => by simp [closedDep] at h
  | n + 1, xs, T, h, hf => by
    have hl : ∀ ts : List Ty, ts.all (closedDep n xs) = true → occurs_free_types z ts = true →
        z ∈ xs := fun ts ha hf => by
      obtain ⟨t, ht, hft⟩ := (occurs_free_types_iff ts).1 hf
      exact fv_closedDep n xs t (List.all_eq_true.1 ha t ht) hft
    cases T with
    | RefinementType y B p =>
      simp only [closedDep, Bool.and_eq_true] at h
      simp only [occurs_free_type, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hf
      rcases hf with hf | ⟨hne, hf⟩
      · exact fv_closedDep n xs B h.2 hf
      · have := fv_pureIn p h.1.1 h.1.2 hf
        simpa [hne] using this
    | FunctionType Ts U =>
      simp only [closedDep, Bool.and_eq_true] at h
      simp only [occurs_free_type, Bool.or_eq_true] at hf
      rcases hf with hf | hf
      · exact hl Ts h.1 hf
      · exact fv_closedDep n xs U h.2 hf
    | PiType ps U | SigmaType ps U =>
      cases ps with
      | nil =>
        simp only [closedDep] at h
        simp only [occurs_free_type, occurs_free_params, Bool.false_or, param_ids, mem_id,
          Bool.not_false, Bool.true_and] at hf
        exact fv_closedDep n xs U h hf
      | cons q ps =>
        obtain ⟨x, T⟩ := q
        simp only [closedDep, Bool.and_eq_true] at h
        have hr := fv_closedDep n (x :: xs) _ h.2 (z := z)
        simp only [occurs_free_type, occurs_free_params, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not, param_ids, mem_id] at hf hr
        rcases hf with (hf | ⟨hne, hf⟩) | ⟨hm, hf⟩
        · exact fv_closedDep n xs T h.1 hf
        · simpa [hne] using hr (.inl hf)
        · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hm
          simpa [hm.1] using hr (.inr ⟨hm.2, hf⟩)
    | TupleType Ts =>
      simp only [closedDep] at h; simp only [occurs_free_type] at hf; exact hl Ts h hf
    | ADTType s Ts =>
      simp only [closedDep] at h; simp only [occurs_free_type] at hf; exact hl Ts h hf
    | SetType A | BagType A =>
      simp only [closedDep] at h; simp only [occurs_free_type] at hf
      exact fv_closedDep n xs A h hf
    | MapType K V =>
      simp only [closedDep, Bool.and_eq_true] at h
      simp only [occurs_free_type, Bool.or_eq_true] at hf
      rcases hf with hf | hf
      · exact fv_closedDep n xs K h.1 hf
      · exact fv_closedDep n xs V h.2 hf
    | _ => simp [occurs_free_type] at hf

/-- Typings at a type of `closedDep n []` are equivalent questions in all environments of the
same types. -/
theorem sq_has_type_closedDep {P : Program} {n : Nat} {T : Ty} (hT : closedDep n [] T = true)
    {tys : List TypeBinding} {E E' : List Binding} {v : Value} :
    QEquiv.SQ (.has_type P (.Env tys E) v T) (.has_type P (.Env tys E') v T) := by
  obtain ⟨ps, h, -⟩ := Equivalent.refl_type (Equivalent.TEq.self tys) Equivalent.Diag.nil T
  refine .inr (.step (.has_type (Equivalent.eqv_refl v) ⟨tys, tys, E, E', [], rfl, rfl, ps, h, ?_⟩))
  intro x y qs _ hm
  have hx := ((Equivalent.fr_all _).2 T (Nat.lt_succ_self _) [] T ps h x y
    (hm _ (by simp [pair_var] at *; subst_vars; simp))).2.2.1
  exact absurd (fv_closedDep n [] T hT hx) (by simp)

/-- The variables of a type of `closedIn n xs` are of `xs`. -/
theorem fv_closedIn {z : Id} (n : Nat) (xs : List Id) (T : Ty) (h : closedIn n xs T = true) :
    occurs_free_type z T = true → z ∈ xs :=
  fv_closedDep n xs T (closedDep_of_closedIn n xs T h)

/-- `sq_has_type_closedDep` of a type of `closedIn`. -/
theorem sq_has_type_closed {P : Program} {n : Nat} {T : Ty} (hT : closedIn n [] T = true)
    {tys : List TypeBinding} {E E' : List Binding} {v : Value} :
    QEquiv.SQ (.has_type P (.Env tys E) v T) (.has_type P (.Env tys E') v T) :=
  sq_has_type_closedDep (closedDep_of_closedIn n [] T hT)

/-- A value of a type whose refinements mention no variable is of it without the variables,
as an oracle that answers equivalent questions alike types it. -/
theorem has_type_closedC {O : Oracle} {P' : Program} (hT : O.TypingWF P') {P : Program}
    {E : List Binding} {v : Value} {T : Ty} {n : Nat} (hc : closedIn n [] T = true)
    (ht : O.has_type P (.Env [] E) v T = true) : O.has_type P (.Env [] []) v T = true := by
  have := hT.respecting _ _ (sq_has_type_closed (P := P) (v := v) (tys := []) (E := E) (E' := []) hc)
  simp only [Oracle.answer] at this
  rw [← this]; exact ht

end Inox.Joined
