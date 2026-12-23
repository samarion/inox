/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.CollLow
import Inox.Joined.OpenTyping

/-!
# The contracts inside a type

Values of one class at the erased type are of the same types (`has_type_csame`): where one of them
is of a type with refinements in the components of tuples and of dependent tuples and in the
results of function types and of dependent function types, at any nesting, so is the other, if it
is of the erased type. The premises are of the type only (`CtOk`): its predicates type check.

The two values are related twice, by the classes of the oracle and by those of the answers that
hold wherever determination doesn't say otherwise (`openAns`). The first alone isn't enough: a
function value may assume a proposition that isn't determined, so that it has no result with the
oracle's answers, and still has results with other answers that agree with determination, which its
typing speaks of. A result with any such answers is a result with those of `openAns`, the largest.

Where function types are partial, the results of two functions of one class are then related with
`openAns` only, and a refinement of such a result is one of a first-order type, whose classes don't
depend on the answers (`sameO_fo_oracle`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered Inox.Local

set_option linter.unusedSectionVars false
variable {O : Oracle} {P : Program}

/-- The oracle whose answers hold wherever determination doesn't say otherwise. -/
noncomputable def openO (O : Oracle) : Oracle := O.withAnswers (openAns O)

/-- Values of a first-order type of one class are of one class with every oracle. -/
theorem sameO_fo_oracle {O' : Oracle} {T : Ty}
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true) {a b : Value} (h : SameO O P T a b) :
    SameO O' P T a b := by
  have hc := sameW_fo (Ws := (· = O)) rfl hT h
  have ha := tr_valTy (sameO_self h).1
  have hb := tr_valTy (sameO_self h).2
  exact sameO_tr (.perm hT ha hb hc) (.perm hT hb ha hc.symm) (.perm hT ha ha rfl) (.perm hT hb hb rfl)

/-- Values of type-checked closures are of their own class, with every oracle. -/
theorem relTs_tcvl {O' : Oracle} : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs →
    RelTs (SameO O' P) Ts xs xs
  | _, _, .nil => trivial
  | _, _, .cons h t => ⟨sameO_refl (tcv_tr (tcv_oracle h)), relTs_tcvl t⟩

/-- The variables that the components of a dependent tuple are typed in, the last one first. -/
def sctx (Γ : List (Id × Ty)) : List Param → List (Id × Ty)
  | [] => Γ
  | .Param x T :: ps => sctx ((x, T) :: Γ) ps

mutual
/-- The types whose predicates type check in `Γ`, and that have refinements at the top, in the
components of tuples and in those of dependent tuples only: typings at them that aren't
determined to be false are such in all environments of one class (`open_env`). -/
def EnvOk (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) (Γ : List (Id × Ty)) : Ty → Prop
  | .RefinementType x B p => EnvOk P GT Γ B ∧
    tcE (pCs P) (pSs P) GT [] ((x, B) :: Γ) p = some .BooleanType ∧
    tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase B) = true
  | .TupleType Ts => EnvOks P GT Γ Ts
  | .SigmaType ps U => EnvOkP P GT Γ ps ∧ EnvOk P GT (sctx Γ ps) U
  | T => erase T = T
/-- `EnvOk` of each type. -/
def EnvOks (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) (Γ : List (Id × Ty)) :
    List Ty → Prop
  | [] => True
  | T :: Ts => EnvOk P GT Γ T ∧ EnvOks P GT Γ Ts
/-- `EnvOk` of the types of parameters, each in the variables of those before it. -/
def EnvOkP (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) (Γ : List (Id × Ty)) :
    List Param → Prop
  | [] => True
  | .Param x T :: ps => EnvOk P GT Γ T ∧
    tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true ∧ EnvOkP P GT ((x, T) :: Γ) ps
end

theorem mem_erase_all_of : ∀ {Ts : List Ty} {T : Ty}, T ∈ Ts → erase T ∈ erase_all Ts
  | _ :: _, _, .head _ => by simp only [erase_all]; exact .head _
  | _ :: _, _, .tail _ h => by simp only [erase_all]; exact .tail _ (mem_erase_all_of h)

section Open
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- A value whose typing isn't determined to be false is of type-checked closures. -/
theorem tcv_of_open {T : Ty} {E : List Binding} {v : Value}
    (hT : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
    (h : openAns O (.has_type P (.Env [] E) v T) = true) : TCV O P (erase T) v := by
  have h := open_type hTW h
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have := tcv_of_typed hO hTW v [] T E (by rw [QEquiv.resolveT_nil]; exact hT) h
  rwa [QEquiv.resolveT_nil] at this

theorem tcvl_of_open {Ts : List Ty} {E : List Binding} {vs : List Value}
    (hT : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) (erase_all Ts) = true)
    (h : openAns O (.have_types P (.Env [] E) vs Ts) = true) : TCVL O P (erase_all Ts) vs := by
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have := tcvl_of_types hTW (tenv := []) (fun x _ T hm hs =>
    tcv_of_typed hO hTW x [] T E (by
      rw [QEquiv.resolveT_nil]; exact tcvTys_all.mp hT _ (mem_erase_all_of hm)) (open_type hTW hs)) h
  rwa [QEquiv.resolveA_nil] at this

variable {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
include hGT

/-- A predicate that type checks, and holds in an environment with `openAns`, evaluates to
`true` there. -/
theorem evals_of_open {Γ : List (Id × Ty)} {p : Expr} {E : List Binding}
    (hp : tcE (pCs P) (pSs P) GT [] Γ p = some .BooleanType) (hE : TEnv (openO O) P Γ E E)
    (h : openAns O (.holds P (.Env [] E) p) = true) : Evals (openO O) P E p := by
  have h := open_holds hTW h
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨n, v, hv, hh⟩ := h
  rw [Inox.QEquiv.eval_with_eq] at hv
  have hR := runs_withAnswers (P := P) hO (openAns_consistent hTW)
  obtain ⟨N, w, hw, -⟩ := tr_congr hR.rest hR.mono n GT hGT [] _ p _ [] _ _ hp hE tyAgree_nil _ hv
  obtain ⟨-, hb⟩ := tr_scalar hw (.inr (.inl rfl))
  cases v <;> simp [baseV] at hb
  simp only [value_holds_with] at hh
  subst hh
  exact ⟨n, hv⟩

omit hGT in
/-- A predicate that evaluates to `true` with `openAns` isn't determined not to hold. -/
theorem open_of_evals {p : Expr} {E : List Binding} (h : Evals (openO O) P E p) :
    openAns O (.holds P (.Env [] E) p) = true := by
  obtain ⟨n, h⟩ := h
  refine open_of_rhs hTW ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨n, _, by rw [Inox.QEquiv.eval_with_eq]; exact h, by simp [value_holds_with]⟩

/-- A predicate that type checks holds where it evaluates to `true`. -/
theorem holds_iff_evals {Γ : List (Id × Ty)} {p : Expr} {E : List Binding}
    (hp : tcE (pCs P) (pSs P) GT [] Γ p = some .BooleanType) (hE : TEnv O P Γ E E) :
    O.holds P (.Env [] E) p = true ↔ Evals O P E p := by
  constructor
  · intro h
    rw [(hTW.so hO).holds _ _ _ (hTW.wf (q := .holds _ _ _) h)] at h
    simp only [decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨n, v, hv, hh⟩ := h
    obtain ⟨N, w, hw, -⟩ := tr_congr hO.toSoundRest (callMono_of_sound hO) n GT hGT [] _ p _ []
      _ _ hp hE tyAgree_nil _ hv
    obtain ⟨-, hb⟩ := tr_scalar hw (.inr (.inl rfl))
    cases v <;> simp [baseV] at hb
    simp only [value_holds] at hh
    subst hh
    exact ⟨n, hv⟩
  · rintro ⟨n, h⟩
    exact hTW.holds_of_eval_true hO h

mutual
/-- Typings that aren't determined to be false are such in all environments of one class. -/
theorem open_env : ∀ (T : Ty) {Γ : List (Id × Ty)}, EnvOk P GT Γ T → ∀ {E1 E2 : List Binding}
    {v : Value}, CEnv (openO O) P Γ E1 E2 → openAns O (.has_type P (.Env [] E1) v T) = true →
      openAns O (.has_type P (.Env [] E2) v T) = true
  | .RefinementType x B p, Γ, hT, E1, E2, v, hE, h => by
    simp only [EnvOk] at hT
    have h := open_type hTW h
    refine open_of_rhs hTW ?_
    simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at h ⊢
    have hv := tcv_tr (tcv_oracle (O' := openO O) (tcv_of_open hO hTW hT.2.2 h.1))
    have hE' := cenv_cons hE x (sameO_refl hv)
    exact ⟨open_env B hT.1 hE h.1, open_of_evals hO hTW
      ((evals_cenv (runs_withAnswers hO (openAns_consistent hTW)) hGT hT.2.1 hE').1
        (evals_of_open hO hTW hGT hT.2.1 (cenv_self hE').1 h.2))⟩
  | .TupleType Ts, Γ, hT, E1, E2, v, hE, h => by
    simp only [EnvOk] at hT
    have h := open_type hTW h
    refine open_of_rhs hTW ?_
    simp only [Oracle.rhsWith] at h ⊢
    cases v <;> simp only [Bool.false_eq_true] at h ⊢
    exact open_envs Ts hT hE h
  | .SigmaType ps U, Γ, hT, E1, E2, v, hE, h => by
    simp only [EnvOk] at hT
    have h := open_type hTW h
    refine open_of_rhs hTW ?_
    simp only [Oracle.rhsWith] at h ⊢
    cases v <;> simp only [Bool.false_eq_true] at h ⊢
    exact open_envS ps U hT.1 (fun hE => open_env U hT.2 hE) hE h
  | .IntegerType, _, hT, E1, E2, v, _, h | .BooleanType, _, hT, E1, E2, v, _, h
  | .UnitType, _, hT, E1, E2, v, _, h | .CharType, _, hT, E1, E2, v, _, h
  | .RealType, _, hT, E1, E2, v, _, h | .StringType, _, hT, E1, E2, v, _, h
  | .BVType _ _, _, hT, E1, E2, v, _, h | .FPType _ _, _, hT, E1, E2, v, _, h
  | .RoundingModeType, _, hT, E1, E2, v, _, h | .TypeParameter _, _, hT, E1, E2, v, _, h
  | .SetType _, _, hT, E1, E2, v, _, h | .BagType _, _, hT, E1, E2, v, _, h
  | .MapType _ _, _, hT, E1, E2, v, _, h | .ADTType _ _, _, hT, E1, E2, v, _, h
  | .FunctionType _ _, _, hT, E1, E2, v, _, h | .PiType _ _, _, hT, E1, E2, v, _, h
  | .PropType, _, hT, E1, E2, v, _, h => by
    simp only [EnvOk] at hT
    exact open_erased_env hO hTW hT E1 E2 h
/-- `open_env` position by position. -/
theorem open_envs : ∀ (Ts : List Ty) {Γ : List (Id × Ty)}, EnvOks P GT Γ Ts →
    ∀ {E1 E2 : List Binding} {vs : List Value}, CEnv (openO O) P Γ E1 E2 →
      openAns O (.have_types P (.Env [] E1) vs Ts) = true →
        openAns O (.have_types P (.Env [] E2) vs Ts) = true
  | [], Γ, hT, E1, E2, vs, hE, h => by
    have h := open_types hTW h
    refine open_of_rhs hTW ?_
    cases vs <;> simp only [Oracle.rhsWith] at h ⊢; exact h
  | T :: Ts, Γ, hT, E1, E2, vs, hE, h => by
    simp only [EnvOks] at hT
    have h := open_types hTW h
    refine open_of_rhs hTW ?_
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h ⊢
      exact ⟨open_env T hT.1 hE h.1, open_envs Ts hT.2 hE h.2⟩
/-- `open_env` of the components of a dependent tuple. -/
theorem open_envS : ∀ (ps : List Param) (U : Ty) {Γ : List (Id × Ty)}, EnvOkP P GT Γ ps →
    (∀ {E1 E2 : List Binding} {v : Value}, CEnv (openO O) P (sctx Γ ps) E1 E2 →
      openAns O (.has_type P (.Env [] E1) v U) = true →
        openAns O (.has_type P (.Env [] E2) v U) = true) →
    ∀ {E1 E2 : List Binding} {vs : List Value}, CEnv (openO O) P Γ E1 E2 →
      openAns O (.sigma_has_type P (.Env [] E1) vs ps U) = true →
        openAns O (.sigma_has_type P (.Env [] E2) vs ps U) = true
  | [], U, Γ, _, hU, E1, E2, vs, hE, h => by
    have h := open_sigma hTW h
    refine open_of_rhs hTW ?_
    rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h ⊢
    exact hU hE h
  | .Param x T :: ps, U, Γ, hT, hU, E1, E2, vs, hE, h => by
    simp only [EnvOkP] at hT
    have h := open_sigma hTW h
    refine open_of_rhs hTW ?_
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at h ⊢
      have hv := tcv_tr (tcv_oracle (O' := openO O) (tcv_of_open hO hTW hT.2.1 h.1))
      exact ⟨open_env T hT.1 hE h.1,
        open_envS ps U hT.2.2 hU (cenv_cons hE x (sameO_refl hv)) h.2⟩
end

/-- `open_env` of the arguments of a dependent function. -/
theorem open_envP : ∀ (ps : List Param) {Γ : List (Id × Ty)}, EnvOkP P GT Γ ps →
    ∀ {E1 E2 : List Binding} {vs : List Value}, CEnv (openO O) P Γ E1 E2 →
      openAns O (.params_have_types P (.Env [] E1) vs ps) = true →
        openAns O (.params_have_types P (.Env [] E2) vs ps) = true
  | [], Γ, hT, E1, E2, vs, hE, h => by
    have h := open_params hTW h
    refine open_of_rhs hTW ?_
    cases vs <;> simp only [Oracle.rhsWith] at h ⊢; exact h
  | .Param x T :: ps, Γ, hT, E1, E2, vs, hE, h => by
    simp only [EnvOkP] at hT
    have h := open_params hTW h
    refine open_of_rhs hTW ?_
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at h ⊢
      have hv := tcv_tr (tcv_oracle (O' := openO O) (tcv_of_open hO hTW hT.2.1 h.1))
      exact ⟨open_env hO hTW hGT T hT.1 hE h.1,
        open_envP ps hT.2.2 (cenv_cons hE x (sameO_refl hv)) h.2⟩

end Open

/-! ## Contracts in results -/

mutual
/-- The types whose contracts say the same of all values of one class at the erased type
(`has_type_csame`): their predicates type check in `Γ`, and the parameters of their function types
are of types whose values their typings tell. With `both`, the values are related with the
oracle's answers too, and not only with those of `openAns`: a refinement of a result of a partial
function is one of a first-order type. With `same`, the values are typed in one environment: the
components of a dependent tuple are typed in two. -/
def CtOk (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) (both same : Bool)
    (Γ : List (Id × Ty)) : Ty → Prop
  | .RefinementType x B p => CtOk P GT both same Γ B ∧
    tcE (pCs P) (pSs P) GT [] ((x, B) :: Γ) p = some .BooleanType ∧
    (both = true ∨ foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase B) = true)
  | .TupleType Ts => CtOks P GT both same Γ Ts
  | .FunctionType As U => (same = true ∨ EnvOks P GT Γ As) ∧ domOks (totalFns P) As ∧
    tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) (erase_all As) = true ∧
    CtOk P GT (totalFns P) same Γ U
  | .PiType ps U => (same = true ∨ EnvOkP P GT Γ ps) ∧ domOkP (totalFns P) ps ∧
    tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) (erase_params ps) = true ∧
    CtOk P GT (totalFns P) same ((param_ids ps).zip (param_types ps) ++ Γ) U
  | .SigmaType ps U => CtOkP P GT both same Γ ps ∧
    CtOk P GT both (same && ps.isEmpty) (sctx Γ ps) U
  | T => erase T = T
/-- `CtOk` of each type. -/
def CtOks (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) (both same : Bool)
    (Γ : List (Id × Ty)) : List Ty → Prop
  | [] => True
  | T :: Ts => CtOk P GT both same Γ T ∧ CtOks P GT both same Γ Ts
/-- `CtOk` of the components of a dependent tuple but the last. -/
def CtOkP (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) (both same : Bool)
    (Γ : List (Id × Ty)) : List Param → Prop
  | [] => True
  | .Param x T :: ps => CtOk P GT both same Γ T ∧
    (both = true ∨ foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase T) = true) ∧
    CtOkP P GT both false ((x, T) :: Γ) ps
end

/-- Arguments of type-checked closures, bound to the parameters of their types, keep the class of
environments. -/
theorem cenv_bind {Γ : List (Id × Ty)} {E1 E2 : List Binding} (h : CEnv O P Γ E1 E2) :
    ∀ {ps : List Param} {vs : List Value} {bs : List Binding},
      TCVL O P (erase_all (param_types ps)) vs → bind_all (param_ids ps) vs = .Ok bs →
      CEnv O P ((param_ids ps).zip (param_types ps) ++ Γ) (append_env bs E1) (append_env bs E2)
  | [], [], bs, _, hb => by
    simp only [param_ids, bind_all] at hb; cases hb
    simpa [param_ids, param_types, append_env] using h
  | [], _ :: _, _, _, hb | .Param _ _ :: _, [], _, _, hb => by simp [param_ids, bind_all] at hb
  | .Param x T :: ps, v :: vs, bs, hv, hb => by
    simp only [param_types, erase_all] at hv
    cases hv with | cons hv hvs =>
    simp only [param_ids, bind_all] at hb
    split at hb
    · rename_i bs1 hbs
      cases hb
      simp only [param_ids, param_types, List.zip_cons_cons, List.cons_append, append_env]
      exact cenv_cons (cenv_bind h hvs hbs) x (sameO_refl (tcv_tr hv))
    all_goals cases hb

/-- The components of tuples of one class are of one class. -/
theorem relTs_of_tuple {Ts : List Ty} {xs ys : List Value}
    (h : SameO O P (.TupleType Ts) (.TupleV xs) (.TupleV ys)) : RelTs (SameO O P) Ts xs ys := by
  obtain ⟨_, _, e1, e2, h⟩ := sameW_tuple_inv (Ws := (· = O)) rfl h
  cases e1; cases e2; exact h

/-- Typings at erased types don't depend on the environment. -/
theorem types_erased_env (hTW : O.TypingWF P) {E1 E2 : List Binding} :
    ∀ {vs : List Value} {Ts : List Ty}, erase_all Ts = Ts →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E1) v T = true) vs Ts →
        List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs Ts
  | _, _, _, .nil => .nil
  | _, _, he, .cons h hs => by
    simp only [erase_all, List.cons.injEq] at he
    exact .cons ((hTW.respecting _ _ (sq_erased he.1 E1 E2 _)).symm.trans h)
      (types_erased_env hTW he.2 hs)

section Main
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- A result with answers that agree with determination is one with those of `openAns`. -/
theorem apply_openO {qa : Question → Bool} (hqa : O.ConsistentC qa) {n : Int} {f : Value}
    {vs : List Value} {r : Value} (h : apply_with O qa P true n f vs = .Ok r) :
    apply (openO O) P true n f vs = .Ok r := by
  rw [openO, ← Inox.QEquiv.apply_with_eq]
  exact apply_with_ok_mono (fun _ => openAns_of hqa) h

/-- Function values `u` and `v` of one class, `v` of a function type without refinements: where
`v` has a result with answers that agree with determination, at arguments that aren't determined
not to be of the types of the parameters, `u` has one of its class with `openAns`; the result of
`v` is of the type of the results, and where functions are total, the two are of one class with
the oracle's answers too. -/
theorem results_csame {As : List Ty} {U : Ty} {u v : Value} {E : List Binding}
    (hM : SameO (openO O) P (.FunctionType (erase_all As) (erase U)) u v)
    (hS : totalFns P = true → SameO O P (.FunctionType (erase_all As) (erase U)) u v)
    (hf : O.function_has_type P (.Env [] E) v (erase_all As) (erase U) = true)
    (ht : O.function_terminates P (.Env [] E) v (erase_all As) = true)
    {vs : List Value} (hvs : TCVL O P (erase_all As) vs)
    (ho : openAns O (.have_types P (.Env [] E) vs (erase_all As)) = true)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {n : Int} {r : Value}
    (ha : apply_with O qa P true n v vs = .Ok r) :
    ∃ m r', apply_with O (openAns O) P true m u vs = .Ok r' ∧ SameO (openO O) P (erase U) r' r ∧
      (totalFns P = true → SameO O P (erase U) r' r) ∧
      O.has_type P (.Env [] E) r (erase U) = true := by
  have hR := runs_withAnswers (P := P) hO (openAns_consistent hTW)
  have haM := apply_openO hO hTW hqa ha
  obtain ⟨m, r', ha', hr⟩ := sameO_apply hR (.symm hM) (relTs_tcvl hvs) haM
  refine ⟨m, r', by rw [Inox.QEquiv.apply_with_eq]; exact ha', .symm hr, fun hP => ?_,
    fn_result hTW hqa hf ha ho⟩
  obtain ⟨n0, r0, h0⟩ := fn_terminates_open hTW hTW.consistentC hP ht ho
  have h0M := apply_openO hO hTW hTW.consistentC h0
  obtain rfl := hR.uniq h0M haM
  rw [apply_with_answer'] at h0
  obtain ⟨m1, r1, h1, hr1⟩ := sameO_apply (runs_of_sound hO hTW) (.symm (hS hP))
    (relTs_tcvl hvs) h0
  have h1M := apply_openO hO hTW hTW.consistentC (by rw [apply_with_answer']; exact h1)
  obtain rfl := hR.uniq h1M ha'
  exact .symm hr1

variable {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
include hGT

mutual
/-- **Values of one class at the erased type are of the same types.** A value `v` of the erased
type is of `T` where a value `u` of its class is, for the types of `CtOk`. The environments of the
two may differ in the values of one class, with which the components of dependent tuples are
typed. -/
theorem has_type_csame : ∀ (T : Ty) {both same : Bool} {Γ : List (Id × Ty)},
    CtOk P GT both same Γ T → (totalFns P = true → both = true) → ∀ {E1 E2 : List Binding}
    {u v : Value}, (same = true → E1 = E2) → CEnv O P Γ E1 E2 → CEnv (openO O) P Γ E1 E2 →
    SameO (openO O) P (erase T) u v → (both = true → SameO O P (erase T) u v) →
    O.has_type P (.Env [] E1) u T = true → O.has_type P (.Env [] E2) v (erase T) = true →
      O.has_type P (.Env [] E2) v T = true
  | .RefinementType x B p, both, same, Γ, hT, hb, E1, E2, u, v, hs, hE, hEM, hM, hS, hu, hv => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv
    rw [has_type_ref hO hTW] at hu ⊢
    refine ⟨has_type_csame B hT.1 hb hs hE hEM hM hS hu.1 hv, ?_⟩
    have hc : SameO O P (erase B) u v := hT.2.2.elim hS fun h => sameO_fo_oracle h hM
    have hE' := cenv_cons hE x hc
    have hself := cenv_self hE'
    simp only [env_bind] at hu ⊢
    exact (holds_iff_evals hO hTW hGT hT.2.1 hself.2).2
      ((evals_cenv (runs_of_sound hO hTW) hGT hT.2.1 hE').1
        ((holds_iff_evals hO hTW hGT hT.2.1 hself.1).1 hu.2))
  | .TupleType Ts, both, same, Γ, hT, hb, E1, E2, u, v, hs, hE, hEM, hM, hS, hu, hv => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv
    obtain ⟨xs, rfl, hu'⟩ := (has_type_tuple hO hTW).mp hu
    obtain ⟨ys, rfl, hv'⟩ := (has_type_tuple hO hTW).mp hv
    exact (has_type_tuple hO hTW).mpr ⟨ys, rfl, have_types_csame Ts hT hb hs hE hEM
      (relTs_of_tuple hM) (fun h => relTs_of_tuple (hS h)) hu' hv'⟩
  | .SigmaType ps U, both, same, Γ, hT, hb, E1, E2, u, v, hs, hE, hEM, hM, hS, hu, hv => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv
    obtain ⟨xs, rfl, hu'⟩ := (has_type_sigma hO hTW).mp hu
    obtain ⟨ys, rfl, hv'⟩ := (has_type_tuple hO hTW).mp hv
    exact (has_type_sigma hO hTW).mpr ⟨ys, rfl, sigma_csame ps U hT.1 hb
      (fun hs => has_type_csame U hT.2 hb hs) hs hE hEM
      (relTs_of_tuple hM) (fun h => relTs_of_tuple (hS h)) hu' hv'⟩
  | .FunctionType As U, both, same, Γ, hT, hb, E1, E2, u, v, hs, hE, hEM, hM, hS, hu, hv => by
    simp only [CtOk] at hT
    obtain ⟨hAs, hA, hAt, hU⟩ := hT
    simp only [erase] at hM hS hv
    obtain ⟨_, _, _, _, -, hfu, -⟩ := (has_type_fn hO hTW).mp hu
    obtain ⟨qs, b, cenv, rfl, hq, hf, ht, hcg, hadm⟩ := (has_type_fn hO hTW).mp hv
    simp only [env_types, resolve_all_empty hO, resolve_empty hO, erase_all_erase_all] at hq hadm
    have hopen : ∀ {vs}, openAns O (.have_types P (.Env [] E2) vs As) = true →
        openAns O (.have_types P (.Env [] E1) vs As) = true := fun h =>
      hAs.elim (fun h' => by rw [hs h']; exact h)
        fun h' => open_envs hO hTW hGT As h' (.symm hEM) h
    refine (has_type_fn hO hTW).mpr ⟨qs, b, cenv, rfl, ?_, ?_, ?_, hcg, ?_⟩
    · simpa only [env_types, resolve_all_empty hO] using hq
    · refine hTW.detC (.function_has_type P (.Env [] E2) (.ClosureV qs b cenv) As U) true
        (hTW.step fun qa hqa => ?_)
      simp only [Oracle.rhsWith, decide_eq_true_eq]
      intro vs n r
      simp only [env_types, env_vars, resolve_all_empty hO, resolve_empty hO]
      by_cases ha : apply_with O qa P true n (.ClosureV qs b cenv) vs = .Ok r
      · simp only [ha, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          Bool.or_eq_true, Bool.not_eq_true']
        constructor
        · cases hvs : qa (.have_types P (.Env [] E2) vs (erase_all As))
          · exact .inl rfl
          · exact .inr (hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _)
              (fn_result hTW hqa hf ha (openAns_of hqa hvs))))
        · cases hvs : qa (.have_types P (.Env [] E2) vs As)
          · exact .inl rfl
          · refine .inr (hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _) ?_))
            have ho := openAns_of hqa hvs
            obtain ⟨m, r', ha', hrM, hrS, hr⟩ := results_csame hO hTW hM (fun h => hS (hb h)) hf ht
              (tcvl_of_open hO hTW hAt ho) (open_erases hO hTW As hA ho) hqa ha
            exact has_type_csame U hU id hs hE hEM hrM hrS
              (fn_result hTW (openAns_consistent hTW) hfu ha' (hopen ho)) hr
      · simp [ha]
    · refine hTW.detC (.function_terminates P (.Env [] E2) (.ClosureV qs b cenv) As) true
        (hTW.step fun qa hqa => ?_)
      have key := fun vs hP (hvs : qa (.have_types P (.Env [] E2) vs As) = true) =>
        fn_terminates_open hTW hqa hP ht (open_erases hO hTW As hA (E' := E2) (openAns_of hqa hvs))
      obtain ⟨_, _, _, _, _, ft⟩ := P
      cases ft with
      | PartialFunctions => simp only [Oracle.rhsWith]
      | TotalFunctions =>
        simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
        intro vs
        cases hvs : qa (.have_types _ (.Env [] E2) vs As)
        · exact .inl rfl
        · obtain ⟨n, r, h⟩ := key vs rfl hvs
          exact .inr ⟨n, r, h⟩
    · simp only [env_types, resolve_empty hO]
      rw [admitted_erase (show erase (.FunctionType As U) =
        erase (.FunctionType (erase_all As) (erase U)) by
          simp only [erase, erase_all_erase_all, erase_erase])]
      exact hadm
  | .PiType ps U, both, same, Γ, hT, hb, E1, E2, u, v, hs, hE, hEM, hM, hS, hu, hv => by
    simp only [CtOk] at hT
    obtain ⟨hAs, hA, hAt, hU⟩ := hT
    simp only [erase] at hM hS hv
    obtain ⟨_, _, _, _, -, hfu, -⟩ := (has_type_pi hO hTW).mp hu
    obtain ⟨qs, b, cenv, rfl, hq, hf, ht, hcg, hadm⟩ := (has_type_fn hO hTW).mp hv
    simp only [env_types, resolve_all_empty hO, resolve_empty hO, erase_all_erase_params] at hq hadm
    have he : erase_params ps = erase_all (param_types ps) := Inox.QEquiv.erase_params_eq_all ps
    have hopen : ∀ {vs}, openAns O (.params_have_types P (.Env [] E2) vs ps) = true →
        openAns O (.params_have_types P (.Env [] E1) vs ps) = true := fun h =>
      hAs.elim (fun h' => by rw [hs h']; exact h)
        fun h' => open_envP hO hTW hGT ps h' (.symm hEM) h
    refine (has_type_pi hO hTW).mpr ⟨qs, b, cenv, rfl, ?_, ?_, ?_, hcg, ?_⟩
    · simpa only [env_types, resolve_params_empty hO] using hq
    · refine hTW.detC (.pi_has_type P (.Env [] E2) (.ClosureV qs b cenv) ps U) true
        (hTW.step fun qa hqa => ?_)
      simp only [Oracle.rhsWith, decide_eq_true_eq]
      intro vs n r bs
      simp only [env_types, env_vars, resolve_params_empty hO, resolve_empty hO]
      by_cases hbs : bind_all (param_ids ps) vs = .Ok bs
      swap; · simp [hbs]
      by_cases ha : apply_with O qa P true n (.ClosureV qs b cenv) vs = .Ok r
      · simp only [hbs, ha, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        constructor
        · cases hvs : qa (.have_types P (.Env [] E2) vs (erase_params ps))
          · exact .inl rfl
          · exact .inr (hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _)
              (fn_result hTW hqa hf ha (openAns_of hqa hvs))))
        · cases hvs : qa (.params_have_types P (.Env [] E2) vs ps)
          · exact .inl rfl
          · refine .inr (hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _) ?_))
            have ho := openAns_of hqa hvs
            have hoe := open_eraseP hO hTW ps hA (E' := E2) ho
            rw [he] at hM hS hf ht hoe hAt
            have hvt := tcvl_of_open hO hTW (Ts := erase_all (param_types ps))
              (by rw [erase_all_erase_all]; exact hAt) hoe
            rw [erase_all_erase_all] at hvt
            obtain ⟨m, r', ha', hrM, hrS, hr⟩ := results_csame hO hTW hM (fun h => hS (hb h)) hf ht
              hvt hoe hqa ha
            exact has_type_csame U hU id (fun h => by rw [hs h]) (cenv_bind hE hvt hbs)
              (cenv_bind hEM (tcvl_oracle hvt) hbs) hrM hrS
              (pi_result hTW (openAns_consistent hTW) hfu hbs ha' (hopen ho))
              ((hTW.respecting _ _ (sq_erased (erase_erase U) (append_env bs E2) E2 r)).trans hr)
      · simp [ha]
    · refine hTW.detC (.pi_terminates P (.Env [] E2) (.ClosureV qs b cenv) ps) true
        (hTW.step fun qa hqa => ?_)
      have key := fun vs hP (hvs : qa (.params_have_types P (.Env [] E2) vs ps) = true) =>
        fn_terminates_open hTW hqa hP ht (open_eraseP hO hTW ps hA (E' := E2) (openAns_of hqa hvs))
      obtain ⟨_, _, _, _, _, ft⟩ := P
      cases ft with
      | PartialFunctions => simp only [Oracle.rhsWith]
      | TotalFunctions =>
        simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
        intro vs
        cases hvs : qa (.params_have_types _ (.Env [] E2) vs ps)
        · exact .inl rfl
        · obtain ⟨n, r, h⟩ := key vs rfl hvs
          exact .inr ⟨n, r, h⟩
    · simp only [env_types, resolve_empty hO]
      rw [admitted_erase (show erase (.PiType ps U) =
        erase (.FunctionType (erase_params ps) (erase U)) by
          simp only [erase, erase_all_erase_params, erase_erase])]
      exact hadm
  | .IntegerType, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .BooleanType, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .UnitType, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .CharType, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .RealType, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .StringType, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .BVType _ _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .FPType _ _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .RoundingModeType, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .TypeParameter _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .SetType _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .BagType _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .MapType _ _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .ADTType _ _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv
  | .PropType, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, hv => by
    simp only [CtOk] at hT
    rwa [hT] at hv
/-- `has_type_csame` position by position. -/
theorem have_types_csame : ∀ (Ts : List Ty) {both same : Bool} {Γ : List (Id × Ty)},
    CtOks P GT both same Γ Ts → (totalFns P = true → both = true) → ∀ {E1 E2 : List Binding}
    {us vs : List Value}, (same = true → E1 = E2) → CEnv O P Γ E1 E2 → CEnv (openO O) P Γ E1 E2 →
    RelTs (SameO (openO O) P) (erase_all Ts) us vs →
    (both = true → RelTs (SameO O P) (erase_all Ts) us vs) →
    List.Forall₂ (fun v T => O.has_type P (.Env [] E1) v T = true) us Ts →
    List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs (erase_all Ts) →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs Ts
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv => by
    simp only [erase_all] at hv; cases hv; exact .nil
  | T :: Ts, both, same, Γ, hT, hb, E1, E2, _, _, hs, hE, hEM, hM, hS, hu, hv => by
    simp only [CtOks] at hT
    simp only [erase_all] at hM hS hv
    cases hu with | cons hu hus => cases hv with | cons hv hvs =>
    exact .cons (has_type_csame T hT.1 hb hs hE hEM hM.1 (fun h => (hS h).1) hu hv)
      (have_types_csame Ts hT.2 hb hs hE hEM hM.2 (fun h => (hS h).2) hus hvs)
/-- `has_type_csame` of the components of dependent tuples. -/
theorem sigma_csame : ∀ (ps : List Param) (U : Ty) {both same : Bool} {Γ : List (Id × Ty)},
    CtOkP P GT both same Γ ps → (totalFns P = true → both = true) →
    (∀ {E1 E2 : List Binding} {u v : Value}, ((same && ps.isEmpty) = true → E1 = E2) →
      CEnv O P (sctx Γ ps) E1 E2 → CEnv (openO O) P (sctx Γ ps) E1 E2 →
      SameO (openO O) P (erase U) u v → (both = true → SameO O P (erase U) u v) →
      O.has_type P (.Env [] E1) u U = true → O.has_type P (.Env [] E2) v (erase U) = true →
        O.has_type P (.Env [] E2) v U = true) →
    ∀ {E1 E2 : List Binding} {us vs : List Value}, (same = true → E1 = E2) →
    CEnv O P Γ E1 E2 → CEnv (openO O) P Γ E1 E2 →
    RelTs (SameO (openO O) P) (append_types (erase_params ps) [erase U]) us vs →
    (both = true → RelTs (SameO O P) (append_types (erase_params ps) [erase U]) us vs) →
    SigmaTyped O P (.Env [] E1) us ps U →
    List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs
      (append_types (erase_params ps) [erase U]) →
      SigmaTyped O P (.Env [] E2) vs ps U
  | [], U, both, same, Γ, hT, hb, hU, E1, E2, us, vs, hs, hE, hEM, hM, hS, hu, hv => by
    simp only [erase_params, append_types] at hM hS hv
    cases hv with | cons hv hvs =>
    cases hvs
    match us, hu, hM, hS with
    | [u], hu, hM, hS =>
      simp only [SigmaTyped] at hu ⊢
      exact hU (fun h => hs (by simpa using h)) hE hEM hM.1 (fun h => (hS h).1) hu hv
  | .Param x T :: ps, U, both, same, Γ, hT, hb, hU, E1, E2, us, vs, hs, hE, hEM, hM, hS, hu, hv => by
    simp only [CtOkP] at hT
    simp only [erase_params, append_types] at hM hS hv
    cases hv with | cons hv hvs =>
    match us, hu, hM, hS with
    | u :: us, hu, hM, hS =>
      simp only [SigmaTyped, env_bind] at hu ⊢
      have hc := hT.2.1.elim (fun h => (hS h).1) fun h => sameO_fo_oracle h hM.1
      refine ⟨has_type_csame T hT.1 hb hs hE hEM hM.1 (fun h => (hS h).1) hu.1 hv,
        sigma_csame ps U hT.2.2 hb (fun h => hU (fun h' => by simp at h')) (fun h => by cases h)
          (cenv_cons hE x hc) (cenv_cons hEM x hM.1) hM.2 (fun h => (hS h).2) hu.2 ?_⟩
      exact types_erased_env hTW (by rw [erase_all_append, erase_all_erase_params]; simp only [erase_all, erase_erase]) hvs
end

end Main

end Inox.Joined
