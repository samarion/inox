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

Where functions are total, the oracle's answers alone relate the results: a function value of a type
terminates with them at the arguments of the type, and so does one of its class
(`terminates_csame`). This holds also where the program compares functions, whose classes are
those of the oracle's answers. The second value needn't terminate at the other arguments of the
erased types, which a function parameter whose own parameters have contracts takes too. The result
of a function at such a parameter isn't known to be of the erased type then, and is only related to
one of the type (`er` of `CtOk`).

Where functions are partial and the program compares functions, a contract of a result isn't covered:
two function values that assume a proposition that isn't determined have no results with the
oracle's answers, and so are of one class, whatever the types of their results.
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

/-- `tcvl_of_open` for the arguments of a dependent function. -/
theorem tcvl_of_openP : ∀ {ps : List Param} {E : List Binding} {vs : List Value},
    tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) (erase_params ps) = true →
      openAns O (.params_have_types P (.Env [] E) vs ps) = true → TCVL O P (erase_params ps) vs
  | [], E, vs, _, h => by
    have h := open_params hTW h
    cases vs <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    simp only [erase_params]; exact .nil
  | .Param x T :: ps, E, vs, hT, h => by
    simp only [erase_params, tcvTys, Bool.and_eq_true] at hT
    have h := open_params hTW h
    cases vs with
    | nil => simp only [Oracle.rhsWith] at h; cases h
    | cons v vs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at h
      simp only [erase_params]
      exact .cons (tcv_of_open hO hTW hT.1 h.1) (tcvl_of_openP hT.2 h.2)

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
/-- A type of values of which type-checked closures alone say that they are of it (`typed_of_raw`):
one of `argTyOk0`, or of tuples of such types. -/
def rawTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .TupleType Ts => rawTys cs ss Ts
  | T => argTyOk0 cs ss T
/-- `rawTy` of each type. -/
def rawTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => rawTy cs ss T && rawTys cs ss Ts
end

mutual
/-- `rawTy`, or the type of functions whose results are of such types: where functions are total, a
function value of the type is known by one of its class that is of it (`raw_csame`). -/
def rawFn (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType As U => tcvTys ss (tcvSorts cs ss) As && rawFn cs ss U
  | .TupleType Ts => rawFns cs ss Ts
  | T => argTyOk0 cs ss T
/-- `rawFn` of each type. -/
def rawFns (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => rawFn cs ss T && rawFns cs ss Ts
end

/-- What the results at arguments of the erased parameter types `As` are of, for a function value
that isn't known to be of the erased type: the erased type `U` of its results is one that they are
known to be of, unless the parameters have no refinements. -/
def RawRes (P : Program) (As : List Ty) (U : Ty) : Prop :=
  erase_all As = As ∧ rawFn (pCs P) (pSs P) (erase U) = true ∨
    rawTy (pCs P) (pSs P) (erase U) = true

mutual
/-- The types whose contracts say the same of all values of one class at the erased type
(`has_type_csame`): their predicates type check in `Γ`, and the parameters of their function types
are of types whose values their typings tell.

- With `both`, the values are related with the oracle's answers, and with `opn` with those of
  `openAns`. A refinement of a result of a partial function, which `both` doesn't speak of, is one
  of a first-order type. A result of a partial function is related with `openAns` only.
- With `er`, the value is known to be of the erased type. A result of a function isn't where the
  function is given arguments that needn't be of the erased parameter types: where functions are
  total, and the parameters are functions whose own parameters have contracts (`domOks`).
- With `same`, the values are typed in one environment: the components of a dependent tuple are
  typed in two. -/
def CtOk (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) (er opn both same : Bool)
    (Γ : List (Id × Ty)) : Ty → Prop
  | .RefinementType x B p => CtOk P GT er opn both same Γ B ∧
    tcE (pCs P) (pSs P) GT [] ((x, B) :: Γ) p = some .BooleanType ∧
    (both = true ∨ foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase B) = true)
  | .TupleType Ts => CtOks P GT er opn both same Γ Ts
  | .FunctionType As U => tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) (erase_all As) = true ∧
    (er = true ∧ domOks (totalFns P) As ∧ erase U = U ∨
      (same = true ∨ opn = true ∧ EnvOks P GT Γ As) ∧ (totalFns P = true ∨ opn = true) ∧
      (er = true ∨ RawRes P As U) ∧
      ∃ er', (er' = true → er = true ∧ domOks (totalFns P) As) ∧
        (er' = false → totalFns P = true) ∧ CtOk P GT er' opn (totalFns P) same Γ U)
  | .PiType ps U => tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) (erase_params ps) = true ∧
    (er = true ∧ domOkP (totalFns P) ps ∧ erase U = U ∨
      (same = true ∨ opn = true ∧ EnvOkP P GT Γ ps) ∧ (totalFns P = true ∨ opn = true) ∧
      (er = true ∨ RawRes P (param_types ps) U) ∧
      ∃ er', (er' = true → er = true ∧ domOkP (totalFns P) ps) ∧
        (er' = false → totalFns P = true) ∧
        CtOk P GT er' opn (totalFns P) same ((param_ids ps).zip (param_types ps) ++ Γ) U)
  | .SigmaType ps U => CtOkP P GT er opn both same Γ ps ∧
    CtOk P GT er opn both (same && ps.isEmpty) (sctx Γ ps) U
  | T => erase T = T ∧ (er = true ∨ argTyOk0 (pCs P) (pSs P) T = true)
/-- `CtOk` of each type. -/
def CtOks (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) (er opn both same : Bool)
    (Γ : List (Id × Ty)) : List Ty → Prop
  | [] => True
  | T :: Ts => CtOk P GT er opn both same Γ T ∧ CtOks P GT er opn both same Γ Ts
/-- `CtOk` of the components of a dependent tuple but the last. -/
def CtOkP (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) (er opn both same : Bool)
    (Γ : List (Id × Ty)) : List Param → Prop
  | [] => True
  | .Param x T :: ps => CtOk P GT er opn both same Γ T ∧
    (both = true ∨ foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase T) = true) ∧
    CtOkP P GT er opn both false ((x, T) :: Γ) ps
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

/-- The values of type-checked closures of a function type are closures. -/
theorem closure_of_tcv {As : List Ty} {U : Ty} {v : Value} (h : TCV O P (.FunctionType As U) v) :
    ∃ ps b e, v = .ClosureV ps b e := by
  cases h with
  | base h => simp [baseV] at h
  | clo => exact ⟨_, _, _, rfl⟩

section Main
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- A result with answers that agree with determination is one with those of `openAns`. -/
theorem apply_openO {qa : Question → Bool} (hqa : O.ConsistentC qa) {n : Int} {f : Value}
    {vs : List Value} {r : Value} (h : apply_with O qa P true n f vs = .Ok r) :
    apply (openO O) P true n f vs = .Ok r := by
  rw [openO, ← Inox.QEquiv.apply_with_eq]
  exact apply_with_ok_mono (fun _ => openAns_of hqa) h

omit hO in
/-- A result with the oracle's answers is one with all answers that agree with determination. -/
theorem apply_answers {qa : Question → Bool} (hqa : O.ConsistentC qa) {n : Int} {f : Value}
    {vs : List Value} {r : Value} (h : apply_with O O.answer P true n f vs = .Ok r) :
    apply_with O qa P true n f vs = .Ok r := by
  let qa1 : Question → Bool := fun q => qa q || O.answer q
  have hag : AgreeGuard qa1 qa := by
    constructor <;> intro Q env p <;> simp only [qa1] <;>
      rw [Bool.or_eq_left_iff_imp] <;> intro hq <;>
      exact hqa.2 _ _ (hTW.true_detC _ (by simp [Question.IsExt]) hq)
  rw [← apply_with_congr' (fun _ => hag)]
  exact apply_with_ok_mono (fun q hq => by simp [qa1, hq]) h

/-- Function values `u` and `v` of one class: where `v` has a result with answers that agree with
determination, at arguments of type-checked closures, `u` has one of its class. Where functions
are total, and `u` terminates on the arguments, that is with the oracle's answers. -/
theorem results_csame {opn : Bool} {As : List Ty} {U : Ty} {u v : Value}
    (hM : opn = true → SameO (openO O) P (.FunctionType As U) u v)
    (hS : totalFns P = true → SameO O P (.FunctionType As U) u v)
    (hw : totalFns P = true ∨ opn = true) {vs : List Value} (hvs : TCVL O P As vs)
    (ht : totalFns P = true → ∃ n r, apply_with O O.answer P true n u vs = .Ok r)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {n : Int} {r : Value}
    (ha : apply_with O qa P true n v vs = .Ok r) :
    ∃ qa' m r', O.ConsistentC qa' ∧ apply_with O qa' P true m u vs = .Ok r' ∧
      (opn = true → SameO (openO O) P U r' r) ∧ (totalFns P = true → SameO O P U r' r) := by
  have hR := runs_withAnswers (P := P) hO (openAns_consistent hTW)
  have haM := apply_openO hO hTW hqa ha
  cases hP : totalFns P with
  | true =>
    obtain ⟨n0, r0, h0⟩ := ht hP
    have h0M := apply_openO hO hTW hTW.consistentC h0
    obtain ⟨m1, r1, h1, hr1⟩ := sameO_apply (runs_of_sound hO hTW) (hS hP) (relTs_tcvl hvs)
      (by rwa [apply_with_answer'] at h0)
    have h1M := apply_openO hO hTW hTW.consistentC (by rw [apply_with_answer']; exact h1)
    obtain rfl := hR.uniq h1M haM
    refine ⟨_, n0, r0, hTW.consistentC, h0, fun h => ?_, fun _ => hr1⟩
    obtain ⟨m2, r2, h2, hr2⟩ := sameO_apply hR (hM h) (relTs_tcvl hvs) h0M
    obtain rfl := hR.uniq h2 haM
    exact hr2
  | false =>
    have h := hw.resolve_left (by simp [hP])
    obtain ⟨m, r', ha', hr⟩ := sameO_apply hR (.symm (hM h)) (relTs_tcvl hvs) haM
    exact ⟨_, m, r', openAns_consistent hTW, by rw [Inox.QEquiv.apply_with_eq]; exact ha',
      fun _ => .symm hr, fun h => by cases h⟩

/-- A function value of the class of one that terminates with the oracle's answers does so with
all answers that agree with determination. -/
theorem terminates_csame {As : List Ty} {U : Ty} {u v : Value}
    (hS : SameO O P (.FunctionType As U) u v) {vs : List Value} (hvs : TCVL O P As vs)
    (ht : ∃ n r, apply_with O O.answer P true n u vs = .Ok r) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) : ∃ n r, apply_with O qa P true n v vs = .Ok r := by
  obtain ⟨n0, r0, h0⟩ := ht
  obtain ⟨m1, r1, h1, -⟩ := sameO_apply (runs_of_sound hO hTW) hS (relTs_tcvl hvs)
    (by rwa [apply_with_answer'] at h0)
  exact ⟨m1, r1, apply_answers hTW hqa (by rw [apply_with_answer']; exact h1)⟩

/-- A closure of a function type is one whose results are of the types that its arguments ask for,
and that terminates where functions are total. -/
theorem fn_intro {As : List Ty} {U : Ty} {v : Value} {E : List Binding}
    (hv : TCV O P (.FunctionType (erase_all As) (erase U)) v)
    (h1 : ∀ qa, O.ConsistentC qa → ∀ vs n r,
      openAns O (.have_types P (.Env [] E) vs (erase_all As)) = true →
        apply_with O qa P true n v vs = .Ok r → O.has_type P (.Env [] E) r (erase U) = true)
    (h2 : ∀ qa, O.ConsistentC qa → ∀ vs n r, openAns O (.have_types P (.Env [] E) vs As) = true →
      apply_with O qa P true n v vs = .Ok r → O.has_type P (.Env [] E) r U = true)
    (h3 : totalFns P = true → ∀ qa, O.ConsistentC qa → ∀ vs,
      openAns O (.have_types P (.Env [] E) vs As) = true →
        ∃ n r, apply_with O qa P true n v vs = .Ok r) :
    O.has_type P (.Env [] E) v (.FunctionType As U) = true := by
  obtain ⟨qs, b, cenv, rfl⟩ := closure_of_tcv hv
  refine (has_type_fn hO hTW).mpr ⟨qs, b, cenv, rfl, ?_, ?_, ?_, ?_⟩
  · simpa only [env_types, resolve_all_empty hO] using tcv_params hO.toSoundRest hv
  · refine hTW.detC (.function_has_type P (.Env [] E) (.ClosureV qs b cenv) As U) true
      (hTW.step fun qa hqa => ?_)
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs n r
    simp only [env_types, env_vars, resolve_all_empty hO, resolve_empty hO]
    by_cases ha : apply_with O qa P true n (.ClosureV qs b cenv) vs = .Ok r
    · simp only [ha, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · cases hvs : qa (.have_types P (.Env [] E) vs (erase_all As))
        · exact .inl rfl
        · exact .inr (hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _)
            (h1 qa hqa vs n r (openAns_of hqa hvs) ha)))
      · cases hvs : qa (.have_types P (.Env [] E) vs As)
        · exact .inl rfl
        · exact .inr (hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _)
            (h2 qa hqa vs n r (openAns_of hqa hvs) ha)))
    · simp [ha]
  · refine hTW.detC (.function_terminates P (.Env [] E) (.ClosureV qs b cenv) As) true
      (hTW.step fun qa hqa => ?_)
    have key := fun hP vs (hvs : qa (.have_types P (.Env [] E) vs As) = true) =>
      h3 hP qa hqa vs (openAns_of hqa hvs)
    obtain ⟨_, _, _, _, _, ft⟩ := P
    cases ft with
    | PartialFunctions => simp only [Oracle.rhsWith]
    | TotalFunctions =>
      simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      intro vs
      cases hvs : qa (.have_types _ (.Env [] E) vs As)
      · exact .inl rfl
      · exact .inr (key rfl vs hvs)
  · simp only [env_types, resolve_empty hO]
    rw [hTW.admitted]
    exact admissible_of_tcv hO.toSoundRest (by simpa only [erase] using hv)

/-- `fn_intro` for a dependent function type. -/
theorem pi_intro {ps : List Param} {U : Ty} {v : Value} {E : List Binding}
    (hv : TCV O P (.FunctionType (erase_params ps) (erase U)) v)
    (h1 : ∀ qa, O.ConsistentC qa → ∀ vs n r bs, bind_all (param_ids ps) vs = .Ok bs →
      openAns O (.have_types P (.Env [] E) vs (erase_params ps)) = true →
        apply_with O qa P true n v vs = .Ok r → O.has_type P (.Env [] E) r (erase U) = true)
    (h2 : ∀ qa, O.ConsistentC qa → ∀ vs n r bs, bind_all (param_ids ps) vs = .Ok bs →
      openAns O (.params_have_types P (.Env [] E) vs ps) = true →
        apply_with O qa P true n v vs = .Ok r →
          O.has_type P (.Env [] (append_env bs E)) r U = true)
    (h3 : totalFns P = true → ∀ qa, O.ConsistentC qa → ∀ vs,
      openAns O (.params_have_types P (.Env [] E) vs ps) = true →
        ∃ n r, apply_with O qa P true n v vs = .Ok r) :
    O.has_type P (.Env [] E) v (.PiType ps U) = true := by
  obtain ⟨qs, b, cenv, rfl⟩ := closure_of_tcv hv
  refine (has_type_pi hO hTW).mpr ⟨qs, b, cenv, rfl, ?_, ?_, ?_, ?_⟩
  · simpa only [env_types, resolve_params_empty hO] using tcv_params hO.toSoundRest hv
  · refine hTW.detC (.pi_has_type P (.Env [] E) (.ClosureV qs b cenv) ps U) true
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
      · cases hvs : qa (.have_types P (.Env [] E) vs (erase_params ps))
        · exact .inl rfl
        · exact .inr (hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _)
            (h1 qa hqa vs n r bs hbs (openAns_of hqa hvs) ha)))
      · cases hvs : qa (.params_have_types P (.Env [] E) vs ps)
        · exact .inl rfl
        · exact .inr (hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _)
            (h2 qa hqa vs n r bs hbs (openAns_of hqa hvs) ha)))
    · simp [ha]
  · refine hTW.detC (.pi_terminates P (.Env [] E) (.ClosureV qs b cenv) ps) true
      (hTW.step fun qa hqa => ?_)
    have key := fun hP vs (hvs : qa (.params_have_types P (.Env [] E) vs ps) = true) =>
      h3 hP qa hqa vs (openAns_of hqa hvs)
    obtain ⟨_, _, _, _, _, ft⟩ := P
    cases ft with
    | PartialFunctions => simp only [Oracle.rhsWith]
    | TotalFunctions =>
      simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      intro vs
      cases hvs : qa (.params_have_types _ (.Env [] E) vs ps)
      · exact .inl rfl
      · exact .inr (key rfl vs hvs)
  · simp only [env_types, resolve_empty hO]
    rw [hTW.admitted]
    exact admissible_of_tcv hO.toSoundRest (by simpa only [erase] using hv)

/-- Values of type-checked closures are of the types of `argTyOk0`, in every environment. -/
theorem typed_of_leaf {T : Ty} (hT : argTyOk0 (pCs P) (pSs P) T = true) (hE : erase T = T)
    (E : List Binding) {v : Value} (h : TCV O P T v) :
    O.has_type P (.Env [] E) v T = true := by
  have hv := ofTy_of_tcv (T := T) (hE.symm ▸ h)
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  exact hTW.detC (.has_type _ (.Env [] E) v T) _ (hTW.detC_of_det (det_has_type_arg0 hO hv hT))

mutual
/-- Values of type-checked closures are of the types of `rawTy`, in every environment. -/
theorem typed_of_raw : ∀ (T : Ty), rawTy (pCs P) (pSs P) T = true → erase T = T →
    ∀ (E : List Binding) {v : Value}, TCV O P T v → O.has_type P (.Env [] E) v T = true
  | .TupleType Ts, hT, hE, E, v, h => by
    simp only [rawTy] at hT
    simp only [erase, Ty.TupleType.injEq] at hE
    obtain ⟨xs, rfl, hs⟩ := tcv_tuple h
    exact (has_type_tuple hO hTW).mpr ⟨xs, rfl, types_of_raw Ts hT hE E hs⟩
  | .IntegerType, hT, hE, E, v, h | .BooleanType, hT, hE, E, v, h | .UnitType, hT, hE, E, v, h
  | .CharType, hT, hE, E, v, h | .RealType, hT, hE, E, v, h | .StringType, hT, hE, E, v, h
  | .BVType _ _, hT, hE, E, v, h | .FPType _ _, hT, hE, E, v, h
  | .RoundingModeType, hT, hE, E, v, h | .TypeParameter _, hT, hE, E, v, h
  | .SetType _, hT, hE, E, v, h | .BagType _, hT, hE, E, v, h | .MapType _ _, hT, hE, E, v, h
  | .ADTType _ _, hT, hE, E, v, h | .PropType, hT, hE, E, v, h
  | .FunctionType _ _, hT, hE, E, v, h | .PiType _ _, hT, hE, E, v, h
  | .SigmaType _ _, hT, hE, E, v, h | .RefinementType _ _ _, hT, hE, E, v, h =>
    typed_of_leaf hO hTW (by simpa only [rawTy] using hT) hE E h
/-- `typed_of_raw` position by position. -/
theorem types_of_raw : ∀ (Ts : List Ty), rawTys (pCs P) (pSs P) Ts = true → erase_all Ts = Ts →
    ∀ (E : List Binding) {vs : List Value}, TCVL O P Ts vs →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) vs Ts
  | [], _, _, _, _, h => by cases h; exact .nil
  | T :: Ts, hT, hE, E, _, h => by
    simp only [rawTys, Bool.and_eq_true] at hT
    simp only [erase_all, List.cons.injEq] at hE
    cases h with | cons h hs => exact .cons (typed_of_raw T hT.1 hE.1 E h) (types_of_raw Ts hT.2 hE.2 E hs)
end

mutual
/-- Where functions are total, function values of one class are of the same types of `rawFn`. -/
theorem raw_csame (hP : totalFns P = true) : ∀ (T : Ty), rawFn (pCs P) (pSs P) T = true →
    erase T = T → ∀ {E1 E2 : List Binding} {u v : Value}, SameO O P T u v → TCV O P T v →
      O.has_type P (.Env [] E1) u T = true → O.has_type P (.Env [] E2) v T = true
  | .FunctionType As U, hT, hE, E1, E2, u, v, hS, htv, hu => by
    simp only [rawFn, Bool.and_eq_true] at hT
    simp only [erase, Ty.FunctionType.injEq] at hE
    obtain ⟨_, _, _, _, -, hfu, htu, -⟩ := (has_type_fn hO hTW).mp hu
    have ht : ∀ {vs}, openAns O (.have_types P (.Env [] E2) vs As) = true →
        ∃ n r, apply_with O O.answer P true n u vs = .Ok r := fun ho =>
      fn_terminates_open hTW hTW.consistentC hP htu (opens_erased_env hO hTW hE.1 _ _ ho)
    have hvs : ∀ {vs}, openAns O (.have_types P (.Env [] E2) vs As) = true → TCVL O P As vs :=
      fun ho => by
        have := tcvl_of_open hO hTW (by rw [hE.1]; exact hT.1) ho
        rwa [hE.1] at this
    have h2 : ∀ qa, O.ConsistentC qa → ∀ vs n r,
        openAns O (.have_types P (.Env [] E2) vs As) = true →
          apply_with O qa P true n v vs = .Ok r → O.has_type P (.Env [] E2) r U = true :=
      fun qa hqa vs n r ho ha => by
        obtain ⟨qa', m, r', hqa', ha', -, hr⟩ := results_csame hO hTW (opn := false)
          (fun h => by cases h) (fun _ => hS) (.inl hP) (hvs ho) (fun _ => ht ho) hqa ha
        exact raw_csame hP U hT.2 hE.2 (hr hP) (apply_with_tcv hO qa htv (hvs ho) ha)
          (fn_result hTW hqa' hfu ha' (opens_erased_env hO hTW hE.1 _ _ ho))
    exact fn_intro hO hTW (by rw [hE.1, hE.2]; exact htv) (by rw [hE.1, hE.2]; exact h2) h2
      fun _ qa hqa vs ho => terminates_csame hO hTW hS (hvs ho) (ht ho) hqa
  | .TupleType Ts, hT, hE, E1, E2, u, v, hS, htv, hu => by
    simp only [rawFn] at hT
    simp only [erase, Ty.TupleType.injEq] at hE
    obtain ⟨ys, rfl, hv⟩ := tcv_tuple htv
    obtain ⟨xs, rfl, hu'⟩ := (has_type_tuple hO hTW).mp hu
    exact (has_type_tuple hO hTW).mpr ⟨ys, rfl, raws_csame hP Ts hT hE (relTs_of_tuple hS) hv hu'⟩
  | .IntegerType, hT, hE, _, E, _, v, _, h, _ | .BooleanType, hT, hE, _, E, _, v, _, h, _
  | .UnitType, hT, hE, _, E, _, v, _, h, _ | .CharType, hT, hE, _, E, _, v, _, h, _
  | .RealType, hT, hE, _, E, _, v, _, h, _ | .StringType, hT, hE, _, E, _, v, _, h, _
  | .BVType _ _, hT, hE, _, E, _, v, _, h, _ | .FPType _ _, hT, hE, _, E, _, v, _, h, _
  | .RoundingModeType, hT, hE, _, E, _, v, _, h, _
  | .TypeParameter _, hT, hE, _, E, _, v, _, h, _ | .SetType _, hT, hE, _, E, _, v, _, h, _
  | .BagType _, hT, hE, _, E, _, v, _, h, _ | .MapType _ _, hT, hE, _, E, _, v, _, h, _
  | .ADTType _ _, hT, hE, _, E, _, v, _, h, _ | .PropType, hT, hE, _, E, _, v, _, h, _
  | .PiType _ _, hT, hE, _, E, _, v, _, h, _ | .SigmaType _ _, hT, hE, _, E, _, v, _, h, _
  | .RefinementType _ _ _, hT, hE, _, E, _, v, _, h, _ =>
    typed_of_leaf hO hTW (by simpa only [rawFn] using hT) hE E h
/-- `raw_csame` position by position. -/
theorem raws_csame (hP : totalFns P = true) : ∀ (Ts : List Ty),
    rawFns (pCs P) (pSs P) Ts = true → erase_all Ts = Ts → ∀ {E1 E2 : List Binding}
    {us vs : List Value}, RelTs (SameO O P) Ts us vs → TCVL O P Ts vs →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E1) v T = true) us Ts →
        List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs Ts
  | [], _, _, _, _, _, _, _, h, _ => by cases h; exact .nil
  | T :: Ts, hT, hE, _, _, _, _, hS, h, hu => by
    simp only [rawFns, Bool.and_eq_true] at hT
    simp only [erase_all, List.cons.injEq] at hE
    cases h with | cons h hs => cases hu with | cons hu hus =>
    exact .cons (raw_csame hP T hT.1 hE.1 hS.1 h hu) (raws_csame hP Ts hT.2 hE.2 hS.2 hs hus)
end

variable {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
include hGT

mutual
/-- **Values of one class at the erased type are of the same types.** A value `v` of type-checked
closures is of `T` where a value `u` of its class is, for the types of `CtOk`. The environments of
the two may differ in the values of one class, with which the components of dependent tuples are
typed. -/
theorem has_type_csame : ∀ (T : Ty) {er opn both same : Bool} {Γ : List (Id × Ty)},
    CtOk P GT er opn both same Γ T → (totalFns P = true → both = true) →
    both = true ∨ opn = true → (er = false → totalFns P = true) → ∀ {E1 E2 : List Binding}
    {u v : Value}, (same = true → E1 = E2) → CEnv O P Γ E1 E2 →
    (opn = true → CEnv (openO O) P Γ E1 E2) → (opn = true → SameO (openO O) P (erase T) u v) →
    (both = true → SameO O P (erase T) u v) → TCV O P (erase T) v →
    O.has_type P (.Env [] E1) u T = true →
    (er = true → O.has_type P (.Env [] E2) v (erase T) = true) →
      O.has_type P (.Env [] E2) v T = true
  | .RefinementType x B p, er, opn, both, same, Γ, hT, hb, hbo, het, E1, E2, u, v, hs, hE, hEM,
      hM, hS, htv, hu, hv => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv htv
    rw [has_type_ref hO hTW] at hu ⊢
    refine ⟨has_type_csame B hT.1 hb hbo het hs hE hEM hM hS htv hu.1 hv, ?_⟩
    have hc : SameO O P (erase B) u v := hbo.elim hS fun ho =>
      hT.2.2.elim hS fun h => sameO_fo_oracle h (hM ho)
    have hE' := cenv_cons hE x hc
    have hself := cenv_self hE'
    simp only [env_bind] at hu ⊢
    exact (holds_iff_evals hO hTW hGT hT.2.1 hself.2).2
      ((evals_cenv (runs_of_sound hO hTW) hGT hT.2.1 hE').1
        ((holds_iff_evals hO hTW hGT hT.2.1 hself.1).1 hu.2))
  | .TupleType Ts, er, opn, both, same, Γ, hT, hb, hbo, het, E1, E2, u, v, hs, hE, hEM, hM, hS,
      htv, hu, hv => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv htv
    obtain ⟨xs, rfl, hu'⟩ := (has_type_tuple hO hTW).mp hu
    obtain ⟨ys, rfl, htv'⟩ := tcv_tuple htv
    exact (has_type_tuple hO hTW).mpr ⟨ys, rfl, have_types_csame Ts hT hb hbo het hs hE hEM
      (fun h => relTs_of_tuple (hM h)) (fun h => relTs_of_tuple (hS h)) htv' hu' fun h => by
        obtain ⟨_, e, hv'⟩ := (has_type_tuple hO hTW).mp (hv h); cases e; exact hv'⟩
  | .SigmaType ps U, er, opn, both, same, Γ, hT, hb, hbo, het, E1, E2, u, v, hs, hE, hEM, hM, hS,
      htv, hu, hv => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv htv
    obtain ⟨xs, rfl, hu'⟩ := (has_type_sigma hO hTW).mp hu
    obtain ⟨ys, rfl, htv'⟩ := tcv_tuple htv
    exact (has_type_sigma hO hTW).mpr ⟨ys, rfl, sigma_csame ps U hT.1 hb hbo het
      (fun hs => has_type_csame U hT.2 hb hbo het hs) hs hE hEM
      (fun h => relTs_of_tuple (hM h)) (fun h => relTs_of_tuple (hS h)) htv' hu' fun h => by
        obtain ⟨_, e, hv'⟩ := (has_type_tuple hO hTW).mp (hv h); cases e; exact hv'⟩
  | .FunctionType As U, er, opn, both, same, Γ, hT, hb, hbo, het, E1, E2, u, v, hs, hE, hEM, hM,
      hS, htv, hu, hv => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv htv
    obtain ⟨hAt, hT⟩ := hT
    obtain ⟨_, _, _, _, -, hfu, htu, -⟩ := (has_type_fn hO hTW).mp hu
    -- the results of `v` at arguments of the erased types, where it is of the erased type
    have hv1 : er = true → O.function_has_type P (.Env [] E2) v (erase_all As) (erase U) = true ∧
        O.function_terminates P (.Env [] E2) v (erase_all As) = true := fun h => by
      obtain ⟨_, _, _, _, -, hf, ht, -⟩ := (has_type_fn hO hTW).mp (hv h)
      exact ⟨hf, ht⟩
    rcases hT with ⟨her, hA, hU⟩ | ⟨hAs, hw, hR, er', her', het', hU⟩
    · obtain ⟨hf, ht⟩ := hv1 her
      exact fn_intro hO hTW htv
        (fun qa hqa vs n r ho ha => fn_result hTW hqa hf ha ho)
        (fun qa hqa vs n r ho ha => by
          have := fn_result hTW hqa hf ha (open_erases hO hTW As hA ho)
          rwa [hU] at this)
        fun hP qa hqa vs ho => fn_terminates_open hTW hqa hP ht (open_erases hO hTW As hA ho)
    have hopen : ∀ {vs}, openAns O (.have_types P (.Env [] E2) vs As) = true →
        openAns O (.have_types P (.Env [] E1) vs As) = true := fun h =>
      hAs.elim (fun h' => by rw [hs h']; exact h)
        fun h' => open_envs hO hTW hGT As h'.2 (.symm (hEM h'.1)) h
    have htu' : ∀ {vs}, openAns O (.have_types P (.Env [] E2) vs As) = true → totalFns P = true →
        ∃ n r, apply_with O O.answer P true n u vs = .Ok r := fun ho hP =>
      fn_terminates_open hTW hTW.consistentC hP htu (hopen ho)
    refine fn_intro hO hTW htv (fun qa hqa vs n r ho ha => ?_) (fun qa hqa vs n r ho ha => ?_)
      fun hP qa hqa vs ho => terminates_csame hO hTW (hS (hb hP)) (tcvl_of_open hO hTW hAt ho)
        (htu' ho hP) hqa
    · cases er with
      | true => exact fn_result hTW hqa (hv1 rfl).1 ha ho
      | false =>
        have hP := het rfl
        have hvt : TCVL O P (erase_all As) vs := by
          have := tcvl_of_open hO hTW (by rw [erase_all_erase_all]; exact hAt) ho
          rwa [erase_all_erase_all] at this
        have hrt := apply_with_tcv hO qa htv hvt ha
        rcases hR with h | ⟨he, hR⟩ | hR
        · cases h
        · have ho' := ho
          rw [he] at ho'
          obtain ⟨qa', m, r', hqa', ha', -, hr⟩ := results_csame hO hTW hM (fun h => hS (hb h)) hw
            hvt (htu' ho') hqa ha
          exact raw_csame hO hTW hP _ hR (erase_erase U) (hr hP) hrt
            (fn_result_erased hTW hqa' hO hfu ha' (by rw [he]; exact hopen ho'))
        · exact typed_of_raw hO hTW _ hR (erase_erase U) E2 hrt
    · have hvt := tcvl_of_open hO hTW hAt ho
      obtain ⟨qa', m, r', hqa', ha', hrM, hrS⟩ := results_csame hO hTW hM (fun h => hS (hb h)) hw
        hvt (htu' ho) hqa ha
      exact has_type_csame U hU id hw het' hs hE hEM hrM hrS (apply_with_tcv hO qa htv hvt ha)
        (fn_result hTW hqa' hfu ha' (hopen ho)) fun h =>
          fn_result hTW hqa (hv1 (her' h).1).1 ha (open_erases hO hTW As (her' h).2 ho)
  | .PiType ps U, er, opn, both, same, Γ, hT, hb, hbo, het, E1, E2, u, v, hs, hE, hEM, hM, hS,
      htv, hu, hv => by
    simp only [CtOk] at hT
    simp only [erase] at hM hS hv htv
    obtain ⟨hAt, hT⟩ := hT
    obtain ⟨_, _, _, _, -, hfu, htu, -⟩ := (has_type_pi hO hTW).mp hu
    have he : erase_params ps = erase_all (param_types ps) := Inox.QEquiv.erase_params_eq_all ps
    have hv1 : er = true → O.function_has_type P (.Env [] E2) v (erase_params ps) (erase U) = true ∧
        O.function_terminates P (.Env [] E2) v (erase_params ps) = true := fun h => by
      obtain ⟨_, _, _, _, -, hf, ht, -⟩ := (has_type_fn hO hTW).mp (hv h)
      exact ⟨hf, ht⟩
    have env : ∀ {E1 E2 : List Binding} {r : Value}, O.has_type P (.Env [] E1) r (erase U) = true →
        O.has_type P (.Env [] E2) r (erase U) = true := fun {E1 E2 r} h =>
      (hTW.respecting _ _ (sq_erased (erase_erase U) E1 E2 r)).symm.trans h
    rcases hT with ⟨her, hA, hU⟩ | ⟨hAs, hw, hR, er', her', het', hU⟩
    · obtain ⟨hf, ht⟩ := hv1 her
      exact pi_intro hO hTW htv
        (fun qa hqa vs n r bs hbs ho ha => fn_result hTW hqa hf ha ho)
        (fun qa hqa vs n r bs hbs ho ha => by
          have := env (E2 := append_env bs E2)
            (fn_result hTW hqa hf ha (open_eraseP hO hTW ps hA ho))
          rwa [hU] at this)
        fun hP qa hqa vs ho => fn_terminates_open hTW hqa hP ht (open_eraseP hO hTW ps hA ho)
    have hopen : ∀ {vs}, openAns O (.params_have_types P (.Env [] E2) vs ps) = true →
        openAns O (.params_have_types P (.Env [] E1) vs ps) = true := fun h =>
      hAs.elim (fun h' => by rw [hs h']; exact h)
        fun h' => open_envP hO hTW hGT ps h'.2 (.symm (hEM h'.1)) h
    have htu' : ∀ {vs}, openAns O (.params_have_types P (.Env [] E2) vs ps) = true →
        totalFns P = true → ∃ n r, apply_with O O.answer P true n u vs = .Ok r := fun ho hP =>
      pi_terminates_open hTW hTW.consistentC hP htu (hopen ho)
    have hvP : ∀ {vs}, openAns O (.params_have_types P (.Env [] E2) vs ps) = true →
        TCVL O P (erase_params ps) vs := fun ho => tcvl_of_openP hO hTW hAt ho
    refine pi_intro hO hTW htv (fun qa hqa vs n r bs hbs ho ha => ?_)
      (fun qa hqa vs n r bs hbs ho ha => ?_)
      fun hP qa hqa vs ho => terminates_csame hO hTW (hS (hb hP)) (hvP ho) (htu' ho hP) hqa
    · cases er with
      | true => exact fn_result hTW hqa (hv1 rfl).1 ha ho
      | false =>
        have hP := het rfl
        have hvt : TCVL O P (erase_params ps) vs := by
          have := tcvl_of_open hO hTW (by rw [erase_all_erase_params]; exact hAt) ho
          rwa [erase_all_erase_params] at this
        have hrt := apply_with_tcv hO qa htv hvt ha
        rcases hR with h | ⟨he', hR⟩ | hR
        · cases h
        · have ho' := open_params_erased hO hTW he' E2 E2 (by rw [← he', ← he]; exact ho)
          obtain ⟨qa', m, r', hqa', ha', -, hr⟩ := results_csame hO hTW hM (fun h => hS (hb h)) hw
            hvt (htu' ho') hqa ha
          refine raw_csame hO hTW hP _ hR (erase_erase U) (hr hP) hrt
            (pi_result_erased hTW hqa' hO hfu hbs ha' (E := E1) ?_)
          rw [he]
          exact opens_erased_env hO hTW (erase_all_erase_all _) E2 E1 (by rw [← he]; exact ho)
        · exact typed_of_raw hO hTW _ hR (erase_erase U) E2 hrt
    · have hvt := hvP ho
      have hvt' := hvt
      rw [he] at hvt'
      obtain ⟨qa', m, r', hqa', ha', hrM, hrS⟩ := results_csame hO hTW hM (fun h => hS (hb h)) hw
        hvt (htu' ho) hqa ha
      exact has_type_csame U hU id hw het' (fun h => by rw [hs h]) (cenv_bind hE hvt' hbs)
        (fun h => cenv_bind (hEM h) (tcvl_oracle hvt') hbs) hrM hrS
        (apply_with_tcv hO qa htv hvt ha) (pi_result hTW hqa' hfu hbs ha' (hopen ho)) fun h =>
          env (fn_result hTW hqa (hv1 (her' h).1).1 ha (open_eraseP hO hTW ps (her' h).2 ho))
  | .IntegerType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .BooleanType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .UnitType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .CharType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .RealType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .StringType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .BVType _ _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .FPType _ _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .RoundingModeType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .TypeParameter _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .SetType _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .BagType _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .MapType _ _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .ADTType _ _, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv
  | .PropType, _, _, _, _, _, hT, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, hv => by
    simp only [CtOk] at hT
    rw [hT.1] at htv hv
    exact hT.2.elim hv fun h => typed_of_leaf hO hTW h hT.1 _ htv
/-- `has_type_csame` position by position. -/
theorem have_types_csame : ∀ (Ts : List Ty) {er opn both same : Bool} {Γ : List (Id × Ty)},
    CtOks P GT er opn both same Γ Ts → (totalFns P = true → both = true) →
    both = true ∨ opn = true → (er = false → totalFns P = true) → ∀ {E1 E2 : List Binding}
    {us vs : List Value}, (same = true → E1 = E2) → CEnv O P Γ E1 E2 →
    (opn = true → CEnv (openO O) P Γ E1 E2) →
    (opn = true → RelTs (SameO (openO O) P) (erase_all Ts) us vs) →
    (both = true → RelTs (SameO O P) (erase_all Ts) us vs) → TCVL O P (erase_all Ts) vs →
    List.Forall₂ (fun v T => O.has_type P (.Env [] E1) v T = true) us Ts →
    (er = true →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs (erase_all Ts)) →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs Ts
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htv, _, _ => by
    simp only [erase_all] at htv; cases htv; exact .nil
  | T :: Ts, er, opn, both, same, Γ, hT, hb, hbo, het, E1, E2, _, _, hs, hE, hEM, hM, hS, htv,
      hu, hv => by
    simp only [CtOks] at hT
    simp only [erase_all] at hM hS hv htv
    cases hu with | cons hu hus => cases htv with | cons htv htvs =>
    exact .cons (has_type_csame T hT.1 hb hbo het hs hE hEM (fun h => (hM h).1)
        (fun h => (hS h).1) htv hu fun h => by cases hv h; assumption)
      (have_types_csame Ts hT.2 hb hbo het hs hE hEM (fun h => (hM h).2) (fun h => (hS h).2) htvs
        hus fun h => by cases hv h; assumption)
/-- `has_type_csame` of the components of dependent tuples. -/
theorem sigma_csame : ∀ (ps : List Param) (U : Ty) {er opn both same : Bool}
    {Γ : List (Id × Ty)}, CtOkP P GT er opn both same Γ ps → (totalFns P = true → both = true) →
    both = true ∨ opn = true → (er = false → totalFns P = true) →
    (∀ {E1 E2 : List Binding} {u v : Value}, ((same && ps.isEmpty) = true → E1 = E2) →
      CEnv O P (sctx Γ ps) E1 E2 → (opn = true → CEnv (openO O) P (sctx Γ ps) E1 E2) →
      (opn = true → SameO (openO O) P (erase U) u v) → (both = true → SameO O P (erase U) u v) →
      TCV O P (erase U) v → O.has_type P (.Env [] E1) u U = true →
      (er = true → O.has_type P (.Env [] E2) v (erase U) = true) →
        O.has_type P (.Env [] E2) v U = true) →
    ∀ {E1 E2 : List Binding} {us vs : List Value}, (same = true → E1 = E2) →
    CEnv O P Γ E1 E2 → (opn = true → CEnv (openO O) P Γ E1 E2) →
    (opn = true → RelTs (SameO (openO O) P) (append_types (erase_params ps) [erase U]) us vs) →
    (both = true → RelTs (SameO O P) (append_types (erase_params ps) [erase U]) us vs) →
    TCVL O P (append_types (erase_params ps) [erase U]) vs →
    SigmaTyped O P (.Env [] E1) us ps U →
    (er = true → List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs
      (append_types (erase_params ps) [erase U])) →
      SigmaTyped O P (.Env [] E2) vs ps U
  | [], U, er, opn, both, same, Γ, hT, hb, hbo, het, hU, E1, E2, us, vs, hs, hE, hEM, hM, hS, htv,
      hu, hv => by
    simp only [erase_params, append_types] at hM hS hv htv
    cases htv with | cons htv htvs =>
    cases htvs
    match us, hu, hM, hS with
    | [u], hu, hM, hS =>
      simp only [SigmaTyped] at hu ⊢
      exact hU (fun h => hs (by simpa using h)) hE hEM (fun h => (hM h).1) (fun h => (hS h).1) htv
        hu fun h => by cases hv h; assumption
  | .Param x T :: ps, U, er, opn, both, same, Γ, hT, hb, hbo, het, hU, E1, E2, us, vs, hs, hE,
      hEM, hM, hS, htv, hu, hv => by
    simp only [CtOkP] at hT
    simp only [erase_params, append_types] at hM hS hv htv
    cases htv with | cons htv htvs =>
    match us, hu, hM, hS with
    | u :: us, hu, hM, hS =>
      simp only [SigmaTyped, env_bind] at hu ⊢
      have hc := hbo.elim (fun h => (hS h).1) fun ho =>
        hT.2.1.elim (fun h => (hS h).1) fun h => sameO_fo_oracle h (hM ho).1
      refine ⟨has_type_csame T hT.1 hb hbo het hs hE hEM (fun h => (hM h).1) (fun h => (hS h).1)
          htv hu.1 fun h => by cases hv h; assumption,
        sigma_csame ps U hT.2.2 hb hbo het (fun h => hU (fun h' => by simp at h'))
          (fun h => by cases h) (cenv_cons hE x hc) (fun h => cenv_cons (hEM h) x (hM h).1)
          (fun h => (hM h).2) (fun h => (hS h).2) htvs hu.2 fun h => ?_⟩
      refine types_erased_env hTW (E1 := E2) (by rw [erase_all_append, erase_all_erase_params]; simp only [erase_all, erase_erase]) ?_
      cases hv h; assumption
end

end Main

end Inox.Joined
