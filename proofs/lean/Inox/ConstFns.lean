/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FnApply
import Inox.Joined.Admissible
import Inox.Lowered.TypingOf

/-!
# The functions of constants of the encoded program

A program admits the functions whose body is a literal, whatever its oracle (`inert_expr`), if they
type check. Where such a function of the encoded program type checks at what the encoder makes of a
type of functions of the input, the function of the same constant with the parameters of that type is
of the type in the input, and relates to it (`const_back`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.QEquiv
open Inox.Joined hiding Names

section
variable {O : Oracle} {Ps P : Program} {N : Names}
  {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
  {Ko : Value → Prop} {S : Sig}

/-- The types of the parameters that a closure is checked at are those that it resolves them to. -/
theorem subst_resolve (hO : O.SoundRest) (tys : List TypeBinding) (ts : List Ty) :
    erase_all (subst_types (env_subst O tys) ts) = erase_all (O.resolve_all tys ts) := by
  rw [Intended.soundRest_resolve_all_eq hO, tyAgree_erase_all (tyAgree_env_subst hO tys),
    subst_types_eq]

theorem param_types_zip : ∀ {ids : List Id} {ts : List Ty}, ids.length = ts.length →
    param_types (zip_params ids ts) = ts ∧ param_ids (zip_params ids ts) = ids
  | [], [], _ => ⟨rfl, rfl⟩
  | x :: ids, t :: ts, h => by
    have := param_types_zip (ids := ids) (ts := ts) (by simpa using h)
    simp [zip_params, param_types, param_ids, this.1, this.2]

theorem param_ids_types : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_types, param_ids_types ps]

theorem erase_all_length : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, erase_all_length ts]

theorem encTys_length : ∀ ts : List Ty, (encTys N ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [encTys, encTys_length ts]

theorem resolve_all_length (hO : O.Sound) (tys : List TypeBinding) :
    ∀ ts : List Ty, (O.resolve_all tys ts).length = ts.length
  | [] => by rw [hO.resolve_all]
  | _ :: ts => by rw [hO.resolve_all]; simp [resolve_all_length hO tys ts]

/-- The type of a constant (`constVal`). -/
def constTy : Expr → Ty
  | .BooleanLiteral _ => .BooleanType
  | .UnitLiteral => .UnitType
  | _ => .IntegerType

open Classical in
/-- What the checks of a function of a constant say of its type. -/
theorem const_checks (hO : O.SoundRest) {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vars : List Binding} {w : Value} {k : Kind} (hb : constVal b = some (w, k)) {ts : List Ty}
    {u : Ty} (h : admissible O P (.FunctionType ts u) (.ClosureV ps b (.Env tys vars)) = true) :
    erase_all (O.resolve_all tys (param_types ps)) = erase_all ts ∧ erase u = constTy b := by
  unfold admissible at h
  obtain ⟨gt, hg⟩ := of_decide_eq_true h
  simp only [erase, value_checks, value_type, Bool.and_eq_true] at hg
  replace hg := hg.2
  split at hg
  · next ft hft =>
    have hg := of_decide_eq_true ((Bool.and_eq_true _ _).mp hg).1
    split at hft
    · split at hft
      · next U hU =>
        cases hft
        simp only [erase, Ty.FunctionType.injEq, Inox.Semantics.erase_erase] at hg
        have e := hg.1
        rw [subst_resolve hO] at e
        simp only [Inox.Semantics.erase_all_erase_all] at e
        refine ⟨e, hg.2.symm.trans ?_⟩
        obtain ⟨_, _, _, _, _, _⟩ := P
        cases b <;> simp only [constVal, reduceCtorEq] at hb <;> simp only [type_of] at hU <;>
          cases hU <;> rfl
      · cases hft
    · cases hft
  · cases hg

open Classical in
/-- A function without a body doesn't type check. -/
theorem error_checks {ps : List Param} {e : Env} {ts : List Ty} {u : Ty}
    (h : admissible O P (.FunctionType ts u) (.ClosureV ps .Error e) = true) : False := by
  obtain ⟨tys, vars⟩ := e
  unfold admissible at h
  obtain ⟨gt, hg⟩ := of_decide_eq_true h
  obtain ⟨_, _, _, _, _, _⟩ := P
  simp only [erase, value_checks, value_type, type_of, Bool.and_eq_true] at hg
  replace hg := hg.2
  split at hg
  · next hft => split at hft <;> cases hft
  · cases hg

theorem inert_cases {b : Expr} (h : inert_expr b = true) :
    b = .Error ∨ ∃ w k, constVal b = some (w, k) := by
  cases b <;> simp only [inert_expr, Bool.false_eq_true] at h
  all_goals first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩

theorem const_typed (hO : O.Sound) (hT : O.Answered) {b : Expr} {w : Value} {k : Kind}
    (h : constVal b = some (w, k)) (Q : Program) (env : Env) :
    O.has_type Q env w (constTy b) = true := by
  refine hT.has_type_up hO ?_
  cases b <;> simp only [constVal, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    simp only [constTy, Oracle.rhsWith, prim_has_type]

open Classical in
/-- A function of a constant whose parameters are of the types `ts` type checks. -/
theorem const_admissible (hO : O.Sound) {b : Expr} {w : Value} {k : Kind}
    (h : constVal b = some (w, k)) {ps : List Param} {ts : List Ty}
    (hp : param_types ps = ts) (hts : erase_all ts = ts) :
    admissible O Ps (.FunctionType ts (constTy b)) (.ClosureV ps b (.Env [] [])) = true := by
  have e := subst_resolve hO.toSoundRest [] (param_types ps)
  rw [Inox.Bridge.resolve_all_empty hO, hp, hts] at e
  have hcb : erase (constTy b) = constTy b := by cases b <;> rfl
  unfold admissible
  refine decide_eq_true ⟨[], ?_⟩
  obtain ⟨_, _, _, _, _, _⟩ := Ps
  have ht : ∀ sub ctx, type_of (.Program ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) [] sub ctx b = some (constTy b) := by
    intro sub ctx
    cases b <;> simp only [constVal, reduceCtorEq] at h <;> simp only [type_of, constTy]
  simp only [instances_ok, erase, value_checks, value_type, captured_ctx, captured_check, ht, hts,
    hcb, hp, e, Bool.and_true, decide_true]

open Classical in
/-- Where a function of a constant of the encoded program type checks at what the encoder makes of a
type of functions, a function of the type in the input relates to it. -/
theorem const_back (hO : O.Sound) (hT : O.Answered) {ts : List Ty} {u : Ty} {ks : List Kind}
    {k : Kind} (ht : erase (.FunctionType ts u) = .FunctionType ts u)
    (hty : S.cmpArgs ks = true → ArgTy S N (fun i T => T = T0 i) (.TupleType ts) (.tuple ks))
    (hk : ∀ b w k', constVal b = some (w, k') → u = constTy b → k = k')
    {ps : List Param} {b : Expr} {e : Env} (hb : inert_expr b = true)
    (h : admissible O P (encTy N (.FunctionType ts u)) (.ClosureV ps b e) = true) :
    ∃ f, O.has_type Ps (.Env [] []) f (.FunctionType ts u) = true ∧
      Rel O P N R E T0 Ko S (.fn ks k) f (.ClosureV ps b e) := by
  obtain ⟨tys, vars⟩ := e
  simp only [erase, Ty.FunctionType.injEq] at ht
  rw [encTy] at h
  rcases inert_cases hb with rfl | ⟨w, k', hw⟩
  · exact (error_checks h).elim
  obtain ⟨h1, h2⟩ := const_checks hO.toSoundRest hw h
  rw [erase_enc, ht.2] at h2
  rw [erase_all_enc, ht.1] at h1
  have hu : u = constTy b := by
    cases b <;> simp only [constVal, reduceCtorEq] at hw <;> simp only [constTy] at h2 ⊢ <;>
      cases u <;> simp only [encTy, reduceCtorEq] at h2 ⊢
  cases hk b w k' hw hu
  subst hu
  have hl : (param_ids ps).length = ts.length := by
    have := congrArg List.length h1
    rwa [erase_all_length, resolve_all_length hO, encTys_length, ← param_ids_types] at this
  obtain ⟨p1, p2⟩ := param_types_zip hl
  refine ⟨.ClosureV (zip_params (param_ids ps) ts) b (.Env [] []), ?_, .const hw p2 ?_ fun hc => ?_⟩
  · refine (Inox.Lowered.has_type_fn hO hT).2 ⟨_, _, _, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [env_types, p1]
    · refine hT.detC (.function_has_type ..) _ (hT.step fun qa hqa => ?_)
      simp only [Oracle.rhsWith, env_types, Inox.Bridge.resolve_empty hO]
      refine decide_eq_true ?_
      intro vs n r
      by_cases happ : apply_with O qa Ps true n (.ClosureV (zip_params (param_ids ps) ts) b (.Env [] []))
          vs = .Ok r
      · rw [← fapply_with] at happ
        obtain ⟨-, _, -, rfl⟩ := const_apply hw happ
        have q : ∀ env, qa (.has_type Ps env w (constTy b)) = true := fun env =>
          hqa.2 _ _ (hT.det hO (const_typed hO hT hw Ps env))
        have hcb : erase (constTy b) = constTy b := by cases b <;> rfl
        simp [q, hcb]
      · simp [happ]
    · refine hT.detC (.function_terminates ..) _ (hT.step fun qa hqa => ?_)
      obtain ⟨_, _, _, _, _, ft⟩ := Ps
      cases ft with
      | PartialFunctions => rfl
      | TotalFunctions =>
        simp only [Oracle.rhsWith, decide_eq_true_eq]
        intro vs
        by_cases hlen : vs.length = ts.length
        · obtain ⟨bs, hbs⟩ := Inox.Typing.bind_all_of_length (param_ids ps) vs (hlen.trans hl.symm)
          have e : ∀ Q, apply_with O qa Q true 1 (.ClosureV (zip_params (param_ids ps) ts) b (.Env [] [])) vs =
              .Ok w := fun Q => (fapply_with qa Q 1 _ vs).symm.trans
            (const_eval hw (by omega) (by rw [p2]; exact hbs))
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact .inr ⟨1, w, e _⟩
        · simp [hqa.2 _ _ ((Inox.Typing.have_types_len_det vs ts hlen).detC sq_equivalence hT.rhs_sq)]
    · rw [env_types, Inox.Bridge.resolve_empty hO]
      have := const_admissible (O := O) (Ps := Ps) hO hw p1 ht.1
      unfold admitted
      simp only [this, hb, Bool.true_or, Bool.and_self]
  · rw [p1, Inox.Bridge.resolve_all_empty hO, ht.1]
    exact h1
  · rw [p1, Inox.Bridge.resolve_empty hO]
    simp only [erase, ht.1]
    exact hty hc

end

end Inox.Encoded
