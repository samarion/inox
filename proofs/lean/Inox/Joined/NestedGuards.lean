/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FnTyErase
import Inox.Joined.ParamGuards

/-!
# The refinements inside the types of the parameters

`Inox.Joined.ParamGuards` reads the refinements at the top of the type of a parameter. This module
reads those inside it too: in the components of tuples and in the results of function types, at any
nesting. Values of one class at the erased type (`CSame`) are of the same types (`has_type_csame`),
where the types are of `TyOk`: the predicates of their refinements type check, and the types of
the parameters of their function types are decided (`ArgsOk`), and, where function types are
partial, the value has the results that determination gives it (`DetVals`). The value need only be
of the erased type. The types of the parameters are decided where they are primitive types, their
tuples, or refinements of decided types by determined predicates (`argOk_prim`, `argOk_tuple`,
`argOk_ref`). Dependent function and tuple types, and contracts in the type arguments of datatypes
and collections, aren't covered.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Simplified Inox.Classes

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping]
attribute [local instance] FunCodes.classes

section Lists
variable {O : Oracle} {P : Program}

theorem relTs_symm : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (CSame O P) Ts xs ys →
    RelTs (CSame O P) Ts ys xs
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => ⟨.symm h, relTs_symm t⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem relTs_trans : ∀ {Ts : List Ty} {xs ys zs : List Value}, RelTs (CSame O P) Ts xs ys →
    RelTs (CSame O P) Ts ys zs → RelTs (CSame O P) Ts xs zs
  | [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h, t⟩, ⟨h', t'⟩ => ⟨.trans h h', relTs_trans t t'⟩
  | [], _ :: _, _, _, h, _ | [], [], _ :: _, _, h, _ | _ :: _, [], _, _, h, _
  | _ :: _, _ :: _, [], _, h, _ => h.elim
  | [], [], [], _ :: _, _, h | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

theorem relTs_of_cstepL : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    TRL O P Ts ys xs → TRL O P Ts xs xs → TRL O P Ts ys ys → RelTs (CSame O P) Ts xs ys
  | _, _, _, .nil, _, _, _ => trivial
  | _, _, _, .cons h t, h2, h3, h4 => by
    obtain ⟨h2, t2⟩ := trl_inv h2
    obtain ⟨h3, t3⟩ := trl_inv h3
    obtain ⟨h4, t4⟩ := trl_inv h4
    exact ⟨.step ⟨h, h2, h3, h4⟩, relTs_of_cstepL t t2 t3 t4⟩

theorem relTs_self : ∀ {Ts : List Ty} {xs : List Value}, TRL O P Ts xs xs →
    RelTs (CSame O P) Ts xs xs := fun h => relTs_of_cstepL h h h h

/-- The components of tuples of one class are of one class. -/
theorem relTs_of_csame_tuple {Ts : List Ty} {a b : Value} (h : CSame O P (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelTs (CSame O P) Ts xs ys := by
  induction h with
  | step h =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨xs, ys, rfl, rfl, hxy⟩ := tr_tuple_cases h1
    exact ⟨xs, ys, rfl, rfl,
      relTs_of_cstepL hxy (tr_tuple_inv h2) (tr_tuple_inv h3) (tr_tuple_inv h4)⟩
  | symm _ ih =>
    obtain ⟨xs, ys, h1, h2, h⟩ := ih
    exact ⟨ys, xs, h2, h1, relTs_symm h⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨xs, ys, h1, h2, h⟩ := ih1
    obtain ⟨ys', zs, h2', h3, h'⟩ := ih2
    rw [h2] at h2'
    cases h2'
    exact ⟨xs, zs, h1, h3, relTs_trans h h'⟩

end Lists

/-- For a program whose function types are partial: the function values of `V` have the values that
determination gives them: applied to values of `V`, a value that they have with any answers that
agree with determination, they have with those of the oracle, and it is of `V`. Evaluation reads
the answers at assumptions of propositions only, so this leaves out function values that assume a
proposition that isn't determined. Function types that aren't partial need none of this: their
values have results with the oracle's answers. -/
structure DetVals (O : Oracle) (P : Program) (V : Value → Prop) : Prop where
  tuple : ∀ {xs : List Value}, V (.TupleV xs) → ∀ x ∈ xs, V x
  app : ∀ {f : Value} {vs : List Value} {qa : Question → Bool} {n : Int} {r : Value}, V f →
    (∀ x ∈ vs, V x) → O.ConsistentC qa → apply_with O qa P true n f vs = .Ok r →
      apply O P true n f vs = .Ok r ∧ V r

/-- The types `As` of the parameters of a function type are decided in `vars`: whether arguments
are of them is determined, and arguments of them are of `V`, of the erased types, and related to
themselves by the typed relation. -/
def ArgsOk (O : Oracle) (P : Program) (V : Value → Prop) (vars : List Binding) (As : List Ty) :
    Prop :=
  ∀ vs, O.WFC (.have_types P (.Env [] vars) vs As) ∧
    (O.have_types P (.Env [] vars) vs As = true →
      O.have_types P (.Env [] vars) vs (erase_all As) = true ∧
        TRL O P (erase_all As) vs vs ∧ (Typing.PartialFns P → ∀ x ∈ vs, V x))

mutual
/-- The types whose refinements, in the components of tuples and the results of function types too,
have predicates that type check in `Γ`, and whose function types have parameters of decided types.
The other types are those without refinements inside. -/
def TyOk (O : Oracle) (P : Program) (V : Value → Prop)
    (GT : List (Id × List Ty × List Ty × Ty)) (Γ : List (Id × Ty)) (vars : List Binding) :
    Ty → Prop
  | .RefinementType x B p =>
    TyOk O P V GT Γ vars B ∧ tcE (pCs P) (pSs P) GT [] ((x, B) :: Γ) p = some .BooleanType
  | .TupleType Ts => TyOks O P V GT Γ vars Ts
  | .FunctionType As U => ArgsOk O P V vars As ∧ TyOk O P V GT Γ vars U
  | T => erase T = T
/-- `TyOk` of each type. -/
def TyOks (O : Oracle) (P : Program) (V : Value → Prop)
    (GT : List (Id × List Ty × List Ty × Ty)) (Γ : List (Id × Ty)) (vars : List Binding) :
    List Ty → Prop
  | [] => True
  | T :: Ts => TyOk O P V GT Γ vars T ∧ TyOks O P V GT Γ vars Ts
end

/-- The type `T` of a parameter is decided in `vars`: whether a value is of it is determined, and a
value of it is of the erased type, and related to itself by the typed relation. -/
def ArgOk (O : Oracle) (P : Program) (vars : List Binding) (T : Ty) : Prop :=
  ∀ v, O.WFC (.has_type P (.Env [] vars) v T) ∧ (O.has_type P (.Env [] vars) v T = true →
    O.has_type P (.Env [] vars) v (erase T) = true ∧ TR O P (erase T) v v)

section Args
variable {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program}
  {vars : List Binding}

include hO hTW in
/-- The types of parameters are decided together where each is. -/
theorem argsOk_of_each {V : Value → Prop} : ∀ {As : List Ty}, (∀ T ∈ As, ArgOk O P vars T) →
    (Typing.PartialFns P → ∀ T ∈ As, ∀ v, O.has_type P (.Env [] vars) v T = true → V v) →
      ArgsOk O P V vars As
  | [], _, _, [] => ⟨⟨_, hTW.detC_of_det Oracle.Det.have_types_nil⟩, fun _ =>
      ⟨(have_types_iff hO hTW).mpr .nil, .nil, fun _ _ h => by cases h⟩⟩
  | [], _, _, _ :: _ => ⟨⟨_, hTW.detC_of_det (Oracle.Det.leaf fun _ _ => rfl)⟩, fun h => by
      cases (have_types_iff hO hTW).mp h⟩
  | _ :: _, _, _, [] => ⟨⟨_, hTW.detC_of_det (Oracle.Det.leaf fun _ _ => rfl)⟩, fun h => by
      cases (have_types_iff hO hTW).mp h⟩
  | T :: Ts, hT, hV, v :: vs => by
    obtain ⟨⟨b1, h1⟩, h1'⟩ := hT T List.mem_cons_self v
    obtain ⟨⟨b2, h2⟩, h2'⟩ := argsOk_of_each (V := V)
      (fun U hU => hT U (List.mem_cons_of_mem _ hU))
      (fun hP U hU => hV hP U (List.mem_cons_of_mem _ hU)) vs
    refine ⟨⟨b1 && b2, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2]⟩, fun h => ?_⟩
    cases (have_types_iff hO hTW).mp h with
    | cons h hs =>
      obtain ⟨e, t⟩ := h1' h
      obtain ⟨es, ts, hvs⟩ := h2' ((have_types_iff hO hTW).mpr hs)
      refine ⟨?_, .cons t ts, fun hP x hx => ?_⟩
      · simp only [erase_all]
        exact (have_types_iff hO hTW).mpr (.cons e ((have_types_iff hO hTW).mp es))
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hV hP T List.mem_cons_self _ h
        · exact hvs hP x hx

include hO hTW in
/-- The primitive types are decided. -/
theorem argOk_prim {T : Ty} (hT : primArg T = true ∨ T = .IntegerType) : ArgOk O P vars T := by
  intro v
  have hd : ∃ β, O.Det (.has_type P (.Env [] vars) v T) β := by
    rcases hT with hT | rfl
    · cases T <;> simp only [primArg, Bool.false_eq_true] at hT <;>
        exact ⟨_, Oracle.Det.leaf fun _ _ => rfl⟩
    · exact ⟨_, Oracle.Det.leaf fun _ _ => rfl⟩
  obtain ⟨β, hd⟩ := hd
  refine ⟨⟨β, hTW.detC_of_det hd⟩, fun h => ?_⟩
  have he : erase T = T := by
    rcases hT with hT | rfl
    · cases T <;> simp_all [primArg, erase]
    · simp [erase]
  rw [he]
  refine ⟨h, .base ?_⟩
  have hr := (hTW.detC_of_det hd).rhs hTW.consistentC
  rw [show β = true from (hTW.detC _ _ (hTW.detC_of_det hd)).symm.trans h] at hr
  rcases hT with hT | rfl
  · cases T <;> simp only [primArg, Bool.false_eq_true] at hT <;> cases v <;>
      simp_all [Oracle.rhsWith, baseV]
  · cases v <;> simp_all [Oracle.rhsWith, baseV]

include hO hTW in
/-- The types of tuples of decided types are decided. -/
theorem argOk_tuple {Ts : List Ty} (hT : ∀ T ∈ Ts, ArgOk O P vars T) :
    ArgOk O P vars (.TupleType Ts) := by
  intro v
  have hA := argsOk_of_each hO hTW (V := fun _ => True) hT fun _ _ _ _ _ => trivial
  constructor
  · cases v with
    | TupleV xs =>
      obtain ⟨β, hβ⟩ := (hA xs).1
      exact ⟨β, hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ hβ]⟩
    | _ => exact ⟨_, hTW.detC_of_det (Oracle.Det.leaf fun _ _ => rfl)⟩
  · intro h
    obtain ⟨xs, rfl, hxs⟩ := (has_type_tuple hO hTW).mp h
    obtain ⟨e, t, -⟩ := (hA xs).2 ((have_types_iff hO hTW).mpr hxs)
    simp only [erase]
    exact ⟨(has_type_tuple hO hTW).mpr ⟨xs, rfl, (have_types_iff hO hTW).mp e⟩, .tuple t⟩

include hO hTW in
/-- The refinements of decided types by predicates that are determined on their values are
decided. -/
theorem argOk_ref {x : Id} {B : Ty} {p : Expr} (hB : ArgOk O P vars B)
    (hp : ∀ v, O.has_type P (.Env [] vars) v B = true →
      O.WFC (.holds P (env_bind (.Env [] vars) x v) p)) :
    ArgOk O P vars (.RefinementType x B p) := by
  intro v
  obtain ⟨⟨β, hβ⟩, hB⟩ := hB v
  constructor
  · cases β with
    | false => exact ⟨false, hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ hβ, Bool.false_and]⟩
    | true =>
      obtain ⟨γ, hγ⟩ := hp v (hTW.detC _ _ hβ)
      exact ⟨γ, hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ hβ, hqa.2 _ _ hγ, Bool.true_and]⟩
  · intro h
    simp only [erase]
    exact hB ((has_type_ref hO hTW).mp h).1

end Args

section Typing
variable {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program}
  {V : Value → Prop} (hV : Typing.PartialFns P → DetVals O P V)
  {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
  {vars : List Binding} (hE : TEnv O P Γ vars vars)

include hO hTW in
/-- The results of the applications of a function value of an erased type to arguments of the
erased types of its parameters are of the erased type of its result. -/
theorem erased_apply {f : Value} {As : List Ty} {U : Ty}
    (h : O.has_type P (.Env [] vars) f (erase (.FunctionType As U)) = true) {vs : List Value}
    {n : Int} {r : Value} (ha : apply O P true n f vs = .Ok r)
    (hvs : O.have_types P (.Env [] vars) vs (erase_all As) = true) :
    O.has_type P (.Env [] vars) r (erase U) = true := by
  simp only [erase] at h
  obtain ⟨_, _, _, _, _, hf, _⟩ := (has_type_fn hO hTW).mp h
  exact function_has_type_apply hO hTW hf ha hvs

include hO hTW hV in
/-- A result that a function value of an erased type has with any answers that agree with
determination it has with those of the oracle: it terminates with these, and answers with more
`true` keep the result, or its function types are partial and it is of `V`. -/
theorem apply_of_consistent {f : Value} {As : List Ty} {U : Ty} (hA : ArgsOk O P V vars As)
    (hVf : Typing.PartialFns P → V f)
    (h : O.has_type P (.Env [] vars) f (erase (.FunctionType As U)) = true) {vs : List Value}
    (hvs : O.have_types P (.Env [] vars) vs As = true) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) {n : Int} {r : Value} (ha : apply_with O qa P true n f vs = .Ok r) :
    ∃ m, apply O P true m f vs = .Ok r := by
  by_cases hP : Typing.PartialFns P
  · exact ⟨n, ((hV hP).app (hVf hP) (((hA vs).2 hvs).2.2 hP) hqa ha).1⟩
  · simp only [erase] at h
    obtain ⟨_, _, _, _, -, _, ht, _⟩ := (has_type_fn hO hTW).mp h
    have he := (hTW.det hO (q := .function_terminates _ _ _ _) ht).rhs hTW.consistentC
    obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
    cases ft with
    | PartialFunctions => exact absurd rfl hP
    | TotalFunctions =>
      simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at he
      rcases he vs with h1 | ⟨m, r', h1⟩
      · have h2 := ((hA vs).2 hvs).1
        rw [show O.answer (.have_types _ _ vs _) = O.have_types _ _ vs _ from rfl, h2] at h1
        cases h1
      · have h1 : apply_with O O.answer (.Program fns cs ss is eqs .TotalFunctions)
            true m f vs = .Ok r' := by simpa using h1
        classical
        let qa1 : Question → Bool := fun q => qa q || O.answer q
        have hag : AgreeGuard qa qa1 := by
          constructor <;> intro Q env p <;> simp only [qa1] <;> symm <;>
            rw [Bool.or_eq_left_iff_imp] <;> intro hq <;>
            exact hqa.2 _ _ (hTW.true_detC _ (by simp [Question.IsExt]) hq)
        have h2 : apply_with O qa (.Program fns cs ss is eqs .TotalFunctions) true m f vs =
            .Ok r' := by
          rw [apply_with_congr' (fun _ => hag)]
          exact apply_with_ok_mono (fun q hq => by simp [qa1, hq]) h1
        cases Inox.BridgeWith.apply_ok_unique hO ha h2
        exact ⟨m, by rwa [apply_with_answer'] at h1⟩

include hO hTW hV in
/-- A function value of the erased type whose applications to arguments of the types `As`, which
are decided, have results of the type `U` is of the function type. -/
theorem has_type_fn_of_results {f : Value} {As : List Ty} {U : Ty} (hA : ArgsOk O P V vars As)
    (hVf : Typing.PartialFns P → V f)
    (h : O.has_type P (.Env [] vars) f (erase (.FunctionType As U)) = true)
    (hr : ∀ vs n r, O.have_types P (.Env [] vars) vs As = true → apply O P true n f vs = .Ok r →
      O.has_type P (.Env [] vars) r U = true) :
    O.has_type P (.Env [] vars) f (.FunctionType As U) = true := by
  have h0 := h
  simp only [erase] at h
  obtain ⟨ps, b, cenv, rfl, hps, hf, ht, hadm⟩ := (has_type_fn hO hTW).mp h
  simp only [env_types, resolve_all_empty hO, resolve_empty hO, erase_all_erase_all] at hps hadm
  refine (has_type_fn hO hTW).mpr ⟨ps, b, cenv, rfl, ?_, ?_, ?_, ?_⟩
  · simpa only [env_types, resolve_all_empty hO] using hps
  · have hd : O.DetC QEquiv.SQ (.function_has_type P (.Env [] vars) (.ClosureV ps b cenv)
        (erase_all As) (erase U)) true := hTW.det hO hf
    refine hTW.detC (.function_has_type P (.Env [] vars) (.ClosureV ps b cenv) As U) true
      (hTW.step fun qa hqa => ?_)
    have he := hd.rhs hqa
    simp only [Oracle.rhsWith, decide_eq_true_eq] at he ⊢
    intro vs n r
    have he := he vs n r
    simp only [env_types, env_vars, resolve_all_empty hO, resolve_empty hO, erase_all_erase_all,
      erase_erase] at he ⊢
    by_cases ha : apply_with O qa P true n (.ClosureV ps b cenv) vs = .Ok r
    · simp only [ha, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at he ⊢
      refine ⟨he.1, ?_⟩
      obtain ⟨β, hβ⟩ := (hA vs).1
      rw [hqa.2 _ _ hβ]
      cases β with
      | false => rfl
      | true =>
        have hvs := hTW.detC _ _ hβ
        obtain ⟨m, ha'⟩ := apply_of_consistent hO hTW hV hA hVf h0 hvs hqa ha
        have := hr vs m r hvs ha'
        rw [hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _) this)]
        rfl
    · simp [ha]
  · obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
    cases ft with
    | PartialFunctions =>
      exact Inox.Typing.function_terminates_of_partial hO (by simp [Inox.Typing.PartialFns])
    | TotalFunctions =>
      have hd := hTW.det hO (q := .function_terminates _ _ _ _) ht
      refine hTW.detC (.function_terminates _ _ _ As) true (hTW.step fun qa hqa => ?_)
      have he := hd.rhs hqa
      simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at he ⊢
      intro vs
      rcases he vs with h1 | h1
      · obtain ⟨β, hβ⟩ := (hA vs).1
        rw [hqa.2 _ _ hβ]
        cases β with
        | false => exact .inl rfl
        | true =>
          have := ((hA vs).2 (hTW.detC _ _ hβ)).1
          rw [hqa.2 _ _ (hTW.det hO (q := .have_types _ _ _ _) this)] at h1
          cases h1
      · exact .inr h1
  · simp only [env_types, resolve_empty hO]
    rw [admitted_erase (show erase (.FunctionType As U) =
      erase (.FunctionType (erase_all As) (erase U)) by
        simp only [erase, erase_all_erase_all, erase_erase])]
    exact hadm

include hO hTW hGT hE in
/-- A predicate that type checks holds of all values of one class, or of none. -/
theorem holds_csame {x : Id} {B : Ty} {p : Expr}
    (hp : tcE (pCs P) (pSs P) GT [] ((x, B) :: Γ) p = some .BooleanType) {a b : Value}
    (h : CSame O P (erase B) a b) :
    O.holds P (env_bind (.Env [] vars) x a) p = true ↔
      O.holds P (env_bind (.Env [] vars) x b) p = true := by
  induction h with
  | step h =>
    exact ⟨holds_tr hO hTW hGT tyAgree_nil hE hp h.1,
      holds_tr hO hTW hGT tyAgree_nil hE hp h.2.1⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

include hO hTW hV hGT hE in
mutual
/-- Values of one class at the erased type are of the same types: a value of the erased type is of
`T` where a value of its class is, for the types of `TyOk`, whose refinements may be at the top, in
the components of tuples and in the results of function types. -/
theorem has_type_csame : ∀ (T : Ty), TyOk O P V GT Γ vars T → ∀ {u v : Value},
    (Typing.PartialFns P → V v) →
    CSame O P (erase T) u v → O.has_type P (.Env [] vars) u T = true →
      O.has_type P (.Env [] vars) v (erase T) = true → O.has_type P (.Env [] vars) v T = true
  | .RefinementType x B p, hT, u, v, hv0, h, hu, hv => by
    simp only [TyOk] at hT
    simp only [erase] at h hv
    rw [has_type_ref hO hTW] at hu ⊢
    exact ⟨has_type_csame B hT.1 hv0 h hu.1 hv,
      (holds_csame hO hTW hGT hE hT.2 h).mp hu.2⟩
  | .TupleType Ts, hT, u, v, hv0, h, hu, hv => by
    simp only [TyOk] at hT
    simp only [erase] at h hv
    obtain ⟨xs, ys, rfl, rfl, hxy⟩ := relTs_of_csame_tuple h
    obtain ⟨_, e, hu⟩ := (has_type_tuple hO hTW).mp hu
    cases e
    obtain ⟨_, e, hv⟩ := (has_type_tuple hO hTW).mp hv
    cases e
    exact (has_type_tuple hO hTW).mpr ⟨ys, rfl,
      have_types_csame Ts hT (fun hP => (hV hP).tuple (hv0 hP)) hxy hu hv⟩
  | .FunctionType As U, hT, u, v, hv0, h, hu, hv => by
    simp only [TyOk] at hT
    refine has_type_fn_of_results hO hTW hV hT.1 hv0 hv fun vs n r hvs ha => ?_
    simp only [erase] at h
    obtain ⟨he, hs, hvV⟩ := (hT.1 vs).2 hvs
    have hr0 := fun hP => ((hV hP).app (hv0 hP) (hvV hP) hTW.consistentC
      (by rw [apply_with_answer']; exact ha)).2
    obtain ⟨m, r', ha', hr⟩ := csame_apply hO (.symm h) (relTs_self hs) ha
    obtain ⟨_, _, _, _, _, hf, _⟩ := (has_type_fn hO hTW).mp hu
    exact has_type_csame U hT.2 hr0 (.symm hr) (function_has_type_apply hO hTW hf ha' hvs)
      (erased_apply hO hTW hv ha he)
  | .IntegerType, hT, _, _, _, _, _, hv | .BooleanType, hT, _, _, _, _, _, hv
  | .UnitType, hT, _, _, _, _, _, hv | .CharType, hT, _, _, _, _, _, hv
  | .RealType, hT, _, _, _, _, _, hv
  | .StringType, hT, _, _, _, _, _, hv | .BVType _ _, hT, _, _, _, _, _, hv
  | .FPType _ _, hT, _, _, _, _, _, hv | .RoundingModeType, hT, _, _, _, _, _, hv
  | .TypeParameter _, hT, _, _, _, _, _, hv | .SetType _, hT, _, _, _, _, _, hv
  | .BagType _, hT, _, _, _, _, _, hv | .MapType _ _, hT, _, _, _, _, _, hv
  | .ADTType _ _, hT, _, _, _, _, _, hv | .PropType, hT, _, _, _, _, _, hv
  | .PiType _ _, hT, _, _, _, _, _, hv | .SigmaType _ _, hT, _, _, _, _, _, hv => by
    simp only [TyOk] at hT
    rwa [hT] at hv
/-- `has_type_csame` position by position. -/
theorem have_types_csame : ∀ (Ts : List Ty), TyOks O P V GT Γ vars Ts → ∀ {us vs : List Value},
    (Typing.PartialFns P → ∀ x ∈ vs, V x) →
    RelTs (CSame O P) (erase_all Ts) us vs →
    List.Forall₂ (fun v t => O.has_type P (.Env [] vars) v t = true) us Ts →
    List.Forall₂ (fun v t => O.has_type P (.Env [] vars) v t = true) vs (erase_all Ts) →
      List.Forall₂ (fun v t => O.has_type P (.Env [] vars) v t = true) vs Ts
  | [], _, us, vs, _, _, _, hv => by
    simp only [erase_all] at hv
    cases hv; exact .nil
  | T :: Ts, hT, us, vs, hvs0, h, hu, hv => by
    simp only [TyOks] at hT
    simp only [erase_all] at h hv
    cases hu with
    | cons hu hus => cases hv with
      | cons hv hvs =>
        exact .cons (has_type_csame T hT.1 (fun hP => hvs0 hP _ List.mem_cons_self) h.1 hu hv)
          (have_types_csame Ts hT.2 (fun hP x hx => hvs0 hP x (List.mem_cons_of_mem _ hx)) h.2 hus
            hvs)
end

include hO hTW hV hGT hE in
/-- The lowering of an argument of the erased type of `T` determines its typing at `T`, of `TyOk`,
where it determines its class: the refinements inside `T` are read too. -/
theorem lowDecides_nested {D : List Data} {K : Id → Option Id} {C : Codes} {k : LK} {T : Ty}
    (hT : TyOk O P V GT Γ vars T) {v v' : Value}
    (hv : Typing.PartialFns P → V v)
    (hb : O.has_type P (.Env [] vars) v (erase T) = true)
    (h : ∀ u u', LTyped O P K C (.Env [] vars) k T u u' → trV D u' = trV D v' →
      u = v ∨ CSame O P (erase T) u v) :
    LowDecides D O P K C (.Env [] vars) k T v v' := by
  intro u u' hu he
  rcases h u u' hu he with rfl | h
  · exact hu.1
  · exact has_type_csame hO hTW hV hGT hE T hT hv h hu.1 hb

end Typing

end Inox.Joined
