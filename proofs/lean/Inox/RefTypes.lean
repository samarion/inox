/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FnVars
import Inox.PiTyping

/-!
# The encodings of the values of types with refinements that hold functions

A type may refine the results and the arguments of its functions, at any depth: `Int → {r : Int | 0 ≤ r}`,
or `{x : Int | 0 ≤ x} → {f : Bag Int → Int | f(∅) = 0}`. The values of such a type have encodings as those
of the type without its refinements do (`posTy_enc`), and the predicates hold of the encodings where they hold
of the values. A function whose parameters have refinements may have no value outside of these, so it isn't
always of the type without them. What its encoding takes of it is that the program admits it, that it is
congruent, and that its results are of their type, which hold there too (`FnEnc`).

The result of a dependent type of functions `(x₁ : T₁, …, xₙ : Tₙ) → U` may mention the parameters, so
that the predicates of `U` hold in environments that bind them (`PiEnc`): the types of `RefTy` are those of
the variables `Γ` in scope, whose values relate, up to equivalence in the encoding (`VarsRel`).

`refTy_enc` gives, for the types of `RefTy`, that what relates to a value of the type and type checks is of
the encoded type (`RefEnc.pair`), and that each value of the type relates to such a value (`RefEnc.fwd`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- Variables that have equivalent values in two lists of bindings, or none in both. -/
def EnvEV (vars vars' : List Binding) : Prop := ∀ x, equiv_lookup x vars x vars' = true

theorem envEV_refl (vars : List Binding) : EnvEV vars vars := fun x =>
  Inox.Equivalent.lookup_refl vars x fun v _ => Inox.Equivalent.eqv_refl v

theorem envEV_cons {vars vars' : List Binding} (h : EnvEV vars vars') (x : Id) {v w : Value}
    (hv : equiv_value v w = true) : EnvEV (.Binding x v :: vars) (.Binding x w :: vars') := by
  intro z
  rw [Inox.Equivalent.lookup_eq]
  have := h z
  rw [Inox.Equivalent.lookup_eq] at this
  by_cases e : z = x
  · subst e
    simpa [lookup_var, Inox.Equivalent.lk] using hv
  · simpa [lookup_var, e] using this

/-- A proposition holds alike in environments of equivalent values. -/
theorem holds_envEV (hT : O.Answered) {tys : List TypeBinding} {vars vars' : List Binding}
    (h : EnvEV vars vars') (Q : Program) (p : Expr) :
    O.holds Q (.Env tys vars) p = O.holds Q (.Env tys vars') p := by
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self tys)
    Inox.Equivalent.Diag.nil p
  exact hT.respecting _ _ (.inr (.step (.holds ⟨tys, tys, vars, vars', [], rfl, rfl, ps, hps,
    Inox.Equivalent.Rel.same hd h⟩)))

/-- The variables `Γ` have values of their kinds in `vars` that relate to values in bindings equivalent to
`vars'`. -/
def VarsRel (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : List (Id × Kind))
    (vars vars' : List Binding) : Prop :=
  ∃ vars'', EnvEV vars'' vars' ∧ ∀ y ky, Γ.lookup y = some ky → ∃ w w', lookup_var vars y = .Ok w ∧
    lookup_var vars'' y = .Ok w' ∧ Rel O P N R E T0 S ky w w'

theorem varsRel_nil (vars vars' : List Binding) : VarsRel O P N R E T0 S [] vars vars' :=
  ⟨vars', envEV_refl _, fun _ _ h => by simp at h⟩

/-- Binding parameters to the components of tuples that relate, up to equivalence, extends `VarsRel` with the
parameters, of the kinds of the components. -/
theorem varsRel_bind {Γ : List (Id × Kind)} {vars vars' : List Binding} (hΓ : VarsRel O P N R E T0 S Γ vars vars') :
    ∀ {ids : List Id} {ks : List Kind} {vs ws vs' : List Value} {bs' : List Binding},
      Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws) → equiv_values ws vs' = true →
      bind_all ids vs' = .Ok bs' → ∃ bs, bind_all ids vs = .Ok bs ∧
        VarsRel O P N R E T0 S (ids.zip ks ++ Γ) (append_env bs vars) (append_env bs' vars')
  | [], ks, vs, ws, vs', bs', hr, hq, hb => by
    cases vs' with
    | cons _ _ => simp [bind_all] at hb
    | nil =>
      simp only [bind_all, Result.Ok.injEq] at hb
      subst hb
      cases ws with
      | cons _ _ => simp at hq
      | nil =>
        cases hr
        exact ⟨[], rfl, by simpa [append_env] using hΓ⟩
  | x :: xs, ks, vs, ws, vs', bs', hr, hq, hb => by
    cases vs' with
    | nil => simp [bind_all] at hb
    | cons v' rest' =>
      simp only [bind_all] at hb
      split at hb
      · next brest' hb' =>
        simp only [Result.Ok.injEq] at hb
        subst hb
        cases ws with
        | nil => simp at hq
        | cons w wrest =>
          simp only [equiv_values, Bool.and_eq_true] at hq
          cases hr with
          | @tupleCons k ks v _ vrest _ h1 h2 =>
            obtain ⟨brest, hbs, V, hE, hL⟩ := varsRel_bind hΓ h2 hq.2 hb'
            refine ⟨.Binding x v :: brest, by simp [bind_all, hbs], .Binding x w :: V,
              envEV_cons hE x hq.1, fun y ky hy => ?_⟩
            simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons] at hy
            by_cases e : y = x
            · subst e
              simp only [beq_self_eq_true, Option.some.injEq] at hy
              subst hy
              exact ⟨v, w, by simp [append_env, lookup_var], by simp [lookup_var], h1⟩
            · have e' : (y == x) = false := by simpa using e
              simp only [e'] at hy
              obtain ⟨a, a', h3, h4, h5⟩ := hL y ky hy
              exact ⟨a, a', by simpa [append_env, lookup_var, e] using h3, by simpa [lookup_var, e] using h4, h5⟩
      · simp at hb
      · simp at hb

/-- The parameters of a dependent type of functions are bound to arguments of their number. -/
theorem bind_all_params : ∀ (ps : List Param) (vs : List Value), vs.length = (erase_params ps).length →
    ∃ bs, bind_all (param_ids ps) vs = .Ok bs
  | [], [], _ => ⟨[], rfl⟩
  | [], _ :: _, h | .Param _ _ :: _, [], h => by simp [erase_params] at h
  | .Param x _ :: ps, v :: vs, h => by
    obtain ⟨bs, hb⟩ := bind_all_params ps vs (by simpa [erase_params] using h)
    exact ⟨.Binding x v :: bs, by simp [param_ids, bind_all, hb]⟩

/-- `terminates_at` for dependent types of functions. -/
theorem pi_terminates_at (hO : O.Sound) (hT : O.Answered)
    (hft : Inox.AsmConverse.ftOf Ps = .TotalFunctions) {vars : List Binding} {f : Value} {ps : List Param}
    {vs : List Value} (h : O.pi_terminates Ps (.Env [] vars) f ps = true)
    (tv : O.params_have_types Ps (.Env [] vars) vs ps = true) :
    ∃ n x, apply_with O O.answer Ps true n f vs = .Ok x := by
  have c := (hT.det hO (q := .pi_terminates Ps (.Env [] vars) f ps) h).rhs hT.consistentC
  obtain ⟨_, _, _, _, _, ft⟩ := Ps
  simp only [Inox.AsmConverse.ftOf] at hft
  subst hft
  simp only [Oracle.rhsWith, decide_eq_true_eq] at c
  have c := c vs
  have av : O.answer (.params_have_types _ (.Env [] vars) vs ps) = true := tv
  rw [av] at c
  simpa using c

/-- The type `T` of the input, what the encoder makes of it, and the kind of its values, where the variables
`Γ` are in scope: a type of `pos`, or one that refines such types by predicates of `pred`, which may mention
the variables of `Γ`, also in the results of functions, and in their arguments as `fn` says, and dependent types
of functions as `pi` says, whose results may mention their parameters. -/
inductive RefTy (N : Names) (pos : Ty → Kind → Prop)
    (pred : List (Id × Kind) → Kind → Id → Expr → Expr → Prop)
    (fn : List Ty → List Ty → Ty → List Kind → Kind → Prop)
    (pi : List Param → List Param → Ty → List Kind → Kind → Prop) :
    List (Id × Kind) → Ty → Ty → Kind → Prop
  | base {Γ : List (Id × Kind)} {t : Ty} {k : Kind} (h : pos t k) : RefTy N pos pred fn pi Γ t (encTy N t) k
  | refine {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} {x : Id} {p p' : Expr}
      (h : RefTy N pos pred fn pi Γ t t' k) (hp : pred Γ k x p p') :
      RefTy N pos pred fn pi Γ (.RefinementType x t p) (.RefinementType x t' p') k
  | fn {Γ : List (Id × Kind)} {ts ts' : List Ty} {u u' : Ty} {ks : List Kind} {k : Kind}
      (hf : fn ts ts' u ks k) (h : RefTy N pos pred fn pi Γ u u' k) :
      RefTy N pos pred fn pi Γ (.FunctionType ts u) (.FunctionType ts' u') (.fn ks k)
  | pi {Γ : List (Id × Kind)} {ps ps' : List Param} {u u' : Ty} {ks : List Kind} {k : Kind}
      (hf : pi ps ps' u ks k) (h : RefTy N pos pred fn pi ((param_ids ps).zip ks ++ Γ) u u' k) :
      RefTy N pos pred fn pi Γ (.PiType ps u) (.PiType ps' u') (.fn ks k)
  | tupleCons {Γ : List (Id × Kind)} {t t' : Ty} {ts ts' : List Ty} {k : Kind} {ks : List Kind}
      (h : RefTy N pos pred fn pi Γ t t' k)
      (hr : RefTy N pos pred fn pi Γ (.TupleType ts) (.TupleType ts') (.tuple ks)) :
      RefTy N pos pred fn pi Γ (.TupleType (t :: ts)) (.TupleType (t' :: ts')) (.tuple (k :: ks))

/-- What the encodings of the functions of the type `ts → u` take, of its parameters `ts'` in the encoding: the
arguments of the types without refinements correspond, and are the same where their encodings are; the results do
in one direction; the encoded program admits the encodings of the functions of the type, and each admitted function has one;
and typed arguments of the encoding relate to typed ones. Where bodies may have assumptions, functions have to be
total and their parameters without refinements. -/
structure FnEnc (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (ts ts' : List Ty) (u : Ty) (ks : List Kind)
    (k : Kind) : Prop where
  args0 : EncAlike O Ps P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks)
  sameA : SameTy O Ps P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks)
  res0 : EncPos O Ps P N R E T0 S (erase u) k
  sameR : SameTy O Ps P N R E T0 S (erase u) k
  adm : ∀ vars f f', O.has_type Ps (.Env [] vars) f (.FunctionType ts u) = true → RelE O P N R E T0 S (.fn ks k) f f' →
    admissible O P (O.lambdas P) (encTy N (erase (.FunctionType ts u))) f' = true →
      admitted O P (encTy N (erase (.FunctionType ts u))) f' = true
  fwd : ∀ f, admitted O Ps (erase (.FunctionType ts u)) f = true → ∃ w f', equiv_value f w = true ∧
    Rel O P N R E T0 S (.fn ks k) w f' ∧
      admissible O P (O.lambdas P) (encTy N (erase (.FunctionType ts u))) f' = true
  erased : erase_all ts' = encTys N (erase_all ts)
  argsWf : ∀ vars vs', O.WFC (.have_types P (.Env [] vars) vs' ts')
  argsBack : ∀ vars vars' vs', O.have_types P (.Env [] vars') vs' ts' = true →
    ∃ vs, O.have_types Ps (.Env [] vars) vs ts = true ∧
      RelA O P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks) (.TupleV vs) (.TupleV vs')
  asm : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions ∧ erase_all ts = ts

/-- What the encodings of the functions of the dependent type `ps → u` take, of its parameters `ps'` in the
encoding: as `FnEnc` does for the types of the parameters without their refinements, and arguments of the
parameters `ps'` relate to arguments of `ps`. -/
structure PiEnc (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (ps ps' : List Param) (u : Ty) (ks : List Kind)
    (k : Kind) : Prop where
  args0 : EncAlike O Ps P N R E T0 S (.TupleType (erase_params ps)) (.tuple ks)
  sameA : SameTy O Ps P N R E T0 S (.TupleType (erase_params ps)) (.tuple ks)
  res0 : EncPos O Ps P N R E T0 S (erase u) k
  sameR : SameTy O Ps P N R E T0 S (erase u) k
  adm : ∀ f f', RelE O P N R E T0 S (.fn ks k) f f' →
    admissible O P (O.lambdas P) (encTy N (erase (.PiType ps u))) f' = true →
      admitted O P (encTy N (erase (.PiType ps u))) f' = true
  fwd : ∀ f, admitted O Ps (erase (.PiType ps u)) f = true → ∃ w f', equiv_value f w = true ∧
    Rel O P N R E T0 S (.fn ks k) w f' ∧
      admissible O P (O.lambdas P) (encTy N (erase (.PiType ps u))) f' = true
  erased : erase_params ps' = encTys N (erase_params ps)
  ids : param_ids ps' = param_ids ps
  argsWf : ∀ vars vs', O.WFC (.params_have_types P (.Env [] vars) vs' ps')
  argsBack : ∀ vars vars' vs', O.params_have_types P (.Env [] vars') vs' ps' = true →
    ∃ vs, O.params_have_types Ps (.Env [] vars) vs ps = true ∧
      RelA O P N R E T0 S (.TupleType (erase_params ps)) (.tuple ks) (.TupleV vs) (.TupleV vs')
  asm : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions ∧ ∀ vars vs,
    O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType (erase_params ps)) = true →
      O.params_have_types Ps (.Env [] vars) vs ps = true

/-- The values of the type `T` of the input and those of the type `T'` of the encoded program, where the
variables `Γ` have values that relate: what relates to a value of `T` and type checks is of `T'`, and each value
of `T` is equivalent to one that relates to a value of `T'`. -/
structure RefEnc (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : List (Id × Kind)) (T T' : Ty) (k : Kind) :
    Prop where
  erased : erase T' = encTy N (erase T)
  pair : ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' → RelA O P N R E T0 S (erase T) k v v' →
    O.has_type Ps (.Env [] vars) v T = true → O.has_type P (.Env [] vars') v' T' = true
  fwd : ∀ vars v, O.has_type Ps (.Env [] vars) v T = true → ∃ w v', equiv_value v w = true ∧
    Rel O P N R E T0 S k w v' ∧ ∀ vars', VarsRel O P N R E T0 S Γ vars vars' →
      O.has_type P (.Env [] vars') v' T' = true

/-- The typing at a type without refinements is determined alike in any environment of no types. -/
theorem detC_vars (hO : O.Sound) (hT : O.Answered) {t : Ty} (he : erase t = t) {Q : Program}
    {vars vars' : List Binding} {v : Value} {γ : Bool} (d : O.DetC QEquiv.SQ (.has_type Q (.Env [] vars) v t) γ) :
    O.DetC QEquiv.SQ (.has_type Q (.Env [] vars') v t) γ := by
  obtain ⟨γ', d'⟩ := wfc_vars hO hT he Q vars vars' v ⟨γ, d⟩
  have e1 : O.has_type Q (.Env [] vars) v t = γ := hT.detC _ _ d
  have e2 : O.has_type Q (.Env [] vars') v t = γ' := hT.detC _ _ d'
  rw [has_type_vars hO hT he Q vars vars' v, e2] at e1
  exact e1 ▸ d'

/-- The typing of values of parameters whose types have no refinements is determined as that of the values
at the types of the parameters is, in any environments of no types. -/
theorem pht_of_have (hO : O.Sound) (hT : O.Answered) {Q : Program} :
    ∀ (ps : List Param) (vars vars0 : List Binding) (vs : List Value) (β : Bool),
      erase_params ps = param_types ps →
      O.DetC QEquiv.SQ (.have_types Q (.Env [] vars0) vs (param_types ps)) β →
        O.DetC QEquiv.SQ (.params_have_types Q (.Env [] vars) vs ps) β
  | [], vars, vars0, [], β, _, h => by
    have := h.rhs hT.consistentC
    simp only [Oracle.rhsWith, param_types] at this
    subst this
    exact hT.step fun qa _ => by simp [Oracle.rhsWith]
  | [], vars, vars0, v :: vs, β, _, h => by
    have := h.rhs hT.consistentC
    simp only [Oracle.rhsWith, param_types] at this
    subst this
    exact hT.step fun qa _ => by simp [Oracle.rhsWith]
  | .Param x t :: ps, vars, vars0, [], β, _, h => by
    have := h.rhs hT.consistentC
    simp only [Oracle.rhsWith, param_types] at this
    subst this
    exact hT.step fun qa _ => by simp [Oracle.rhsWith]
  | .Param x t :: ps, vars, vars0, v :: vs, β, he, h => by
    simp only [erase_params, param_types, List.cons.injEq] at he
    cases β with
    | true =>
      have hd := h.rhs hT.doubtful_consistentC
      simp only [Oracle.rhsWith, param_types, Oracle.doubtful, Bool.and_eq_true, decide_eq_true_eq] at hd
      have d1 := detC_vars hO hT he.1 (vars' := vars) hd.1
      have d2 := pht_of_have hO hT ps (.Binding x v :: vars) vars0 vs true he.2 hd.2
      exact hT.step fun qa hqa => by simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ d1, hqa.2 _ _ d2, Bool.and_self]
    | false =>
      by_cases d1 : O.DetC QEquiv.SQ (.has_type Q (.Env [] vars0) v t) false
      · have d := detC_vars hO hT he.1 (vars' := vars) d1
        exact hT.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ d, Bool.false_and]
      · have hd := h.rhs hT.consistentC_notFalse
        simp only [Oracle.rhsWith, param_types, d1, not_false_eq_true, decide_true, Bool.true_and,
          decide_eq_false_iff_not, not_not] at hd
        exact hT.params_cons_false_tail (pht_of_have hO hT ps (.Binding x v :: vars) vars0 vs false he.2 hd)

/-- The converse of `pht_of_have` for the typing that holds. -/
theorem have_of_pht (hO : O.Sound) (hT : O.Answered) {Q : Program} :
    ∀ (ps : List Param) (vars vars0 : List Binding) (vs : List Value),
      erase_params ps = param_types ps →
      O.DetC QEquiv.SQ (.params_have_types Q (.Env [] vars) vs ps) true →
        O.DetC QEquiv.SQ (.have_types Q (.Env [] vars0) vs (param_types ps)) true
  | [], vars, vars0, [], _, _ => hT.step fun qa _ => by simp [Oracle.rhsWith, param_types]
  | [], vars, vars0, v :: vs, _, h => by
    have := h.rhs hT.consistentC
    simp [Oracle.rhsWith] at this
  | .Param x t :: ps, vars, vars0, [], _, h => by
    have := h.rhs hT.consistentC
    simp [Oracle.rhsWith] at this
  | .Param x t :: ps, vars, vars0, v :: vs, he, h => by
    simp only [erase_params, param_types, List.cons.injEq] at he
    have hd := h.rhs hT.doubtful_consistentC
    simp only [Oracle.rhsWith, env_bind, Oracle.doubtful, Bool.and_eq_true, decide_eq_true_eq] at hd
    have d1 := detC_vars hO hT he.1 (vars' := vars0) hd.1
    have d2 := have_of_pht hO hT ps (.Binding x v :: vars) vars0 vs he.2 (by classical exact of_decide_eq_true hd.2)
    exact hT.step fun qa hqa => by simp only [Oracle.rhsWith, param_types, hqa.2 _ _ d1, hqa.2 _ _ d2, Bool.and_self]

/-- The functions of a dependent type whose parameters have no refinements have encodings as those of the
type of functions of the types of the parameters do, where the encoded program admits the encodings. -/
theorem piEnc_of_fnEnc (hO : O.Sound) (hT : O.Answered) {ps ps' : List Param} {u : Ty} {ks : List Kind}
    {k : Kind} (h : FnEnc O Ps P N R E T0 S (param_types ps) (param_types ps') u ks k)
    (hadm : ∀ f f', RelE O P N R E T0 S (.fn ks k) f f' →
      admissible O P (O.lambdas P) (encTy N (erase (.PiType ps u))) f' = true →
        admitted O P (encTy N (erase (.PiType ps u))) f' = true)
    (he : erase_params ps = param_types ps) (he' : erase_params ps' = param_types ps')
    (hids : param_ids ps' = param_ids ps) : PiEnc O Ps P N R E T0 S ps ps' u ks k := by
  have ets : erase_all (param_types ps) = erase_params ps := by rw [← he, erase_all_erase_params]
  have ets' : erase_all (param_types ps') = erase_params ps' := by rw [← he', erase_all_erase_params]
  have eT : erase (.PiType ps u) = erase (.FunctionType (param_types ps) u) := by simp only [erase, ets]
  have hA := h.args0
  have hS := h.sameA
  rw [ets] at hA hS
  refine ⟨hA, hS, h.res0, h.sameR, hadm, by rw [eT]; exact h.fwd,
    by rw [← ets, ← ets']; exact h.erased, hids, fun vars vs' => ?_, fun vars vars' vs' hv => ?_,
    h.asm.imp id fun ⟨hft, _⟩ => ⟨hft, fun vars vs tv => ?_⟩⟩
  · obtain ⟨β, d⟩ := h.argsWf vars vs'
    exact ⟨β, pht_of_have hO hT ps' vars vars vs' β he' d⟩
  · have hv' : O.have_types P (.Env [] vars') vs' (param_types ps') = true :=
      hT.detC _ _ (have_of_pht hO hT ps' vars' vars' vs' he' (hT.det hO (q := .params_have_types ..) hv))
    obtain ⟨vs, hvs, hr⟩ := h.argsBack vars vars' vs' hv'
    refine ⟨vs, hT.detC _ _ (pht_of_have hO hT ps vars vars vs true he (hT.det hO (q := .have_types ..) hvs)), ?_⟩
    rwa [ets] at hr
  · rw [he] at tv
    exact hT.detC _ _ (pht_of_have hO hT ps vars [] vs true he
      (hT.det hO (q := .have_types ..) ((tupleV_iff hO hT).1 tv)))

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hs : FnTyping.SameFns Ps P)
  (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f')
include hB hR hK hSo hF htot hFt hs ha

/-- The functions of a type with refinements have encodings where its results do. -/
theorem fn_refEnc {Γ : List (Id × Kind)} {ts ts' : List Ty} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : FnEnc O Ps P N R E T0 S ts ts' u ks k) (hu : RefEnc O Ps P N R E T0 S Γ u u' k) :
    RefEnc O Ps P N R E T0 S Γ (.FunctionType ts u) (.FunctionType ts' u') (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have ee : erase (.FunctionType ts u) = .FunctionType (erase_all ts) (erase u) := by simp only [erase]
  have e0 : erase (.FunctionType ts' u') = encTy N (erase (.FunctionType ts u)) := by
    rw [ee, encTy]; simp only [erase, h.erased, hu.erased]
  have pair : ∀ vars vars' f f', VarsRel O P N R E T0 S Γ vars vars' →
      RelA O P N R E T0 S (erase (.FunctionType ts u)) (.fn ks k) f f' →
      O.has_type Ps (.Env [] vars) f (.FunctionType ts u) = true →
        O.has_type P (.Env [] vars') f' (.FunctionType ts' u') = true := by
    intro vars vars' f f' hΓ hr hf
    obtain ⟨hps, hfn, hterm, hcg, -⟩ := fn_parts hO hT hf
    rw [ee] at hr
    have args0 : FnTyping.BackAlike O Ps P
        (fun vs vs' => RelA O P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (.Env [] vars) (.Env [] vars') (erase_all ts) (encTys N (erase_all ts)) := by
      have h := h.args0 vars vars'
      rw [encTy] at h
      refine ⟨fun vs' => hT.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (h.wf (.TupleV vs')),
        fun vs' hv => ?_⟩
      obtain ⟨v, hv, hr⟩ := h.back _ ((tupleV_iff hO hT).2 hv)
      obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr.1.choose_spec.1 rfl
      exact ⟨vs, (tupleV_iff hO hT).1 hv, hr⟩
    have hF' : FnTyping.FnTys O Ps P
        (fun vs vs' => RelA O P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (RelA O P N R E T0 S (erase u) k) (.Env [] vars) (.Env [] vars') ts ts' u u' := by
      refine ⟨?_, ?_, ⟨h.argsWf vars', fun vs' hv => h.argsBack vars vars' vs' hv⟩, ⟨fun v v' => hu.pair vars vars' v v' hΓ⟩⟩
      · simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO, h.erased]
        exact args0
      · simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, hu.erased]
        exact ⟨h.res0.pair vars vars'⟩
    -- the function of the input at arguments without their refinements
    have hets : erase_all (erase_all ts) = erase_all ts := erase_all_erase_all ts
    have res : ∀ vs n x, O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType (erase_all ts)) = true →
        apply_with O O.answer Ps true n f vs = .Ok x → O.has_type Ps (.Env [] []) x (erase u) = true := by
      intro vs n x tv e
      rw [has_type_vars hO hT (by simp only [erase, hets]) Ps [] vars] at tv
      have := (Inox.Joined.fht_with hO hT hfn hT.consistentC e).1 (by
        simpa only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO] using (tupleV_iff hO hT).1 tv)
      rw [has_type_vars hO hT (erase_erase u) Ps [] vars]
      simpa only [env_types, env_vars, Inox.Bridge.resolve_empty hO] using this
    have cg := congr_fwd_of hB hSo hF htot hR (eqs_of_notBoth (h.asm.imp id And.left)) hFt hets h.args0 h.sameA h.sameR hr.1 hps hcg res
      (h.asm.imp id fun ⟨hft, he⟩ vs tv => terminates_at hO hT hft hterm (by
        rw [has_type_vars hO hT (by simp only [erase, he]) Ps vars [], ← he]; exact tv))
    refine hT.detC _ _ (FnTyping.fn_typed hO hT hs hF' (apply_alike_ad hR hK ha hr) ?_ cg ?_ hf)
    · obtain ⟨g', hg, hE⟩ := hr.1
      refine paramsAre_ev hO hE ?_
      obtain ⟨ps, b, tys, vs, ps', b', tys', vs', rfl, rfl, het, -⟩ := rel_fn_inv hO hg
      simp only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, hets] at hps ⊢
      rw [het, hps, h.erased]
    · simp only [env_types, Inox.Bridge.resolve_empty hO]
      rw [admitted_erase (u := encTy N (erase (.FunctionType ts u))) (by rw [← e0, erase_erase])]
      exact h.adm vars f f' hf hr.1 (by rw [ee]; exact hr.2)
  refine ⟨e0, pair, fun vars f hf => ?_⟩
  obtain ⟨-, -, -, -, had⟩ := fn_parts hO hT hf
  obtain ⟨w, f', q, hr, hc⟩ := h.fwd f (by rwa [admitted_erase (u := .FunctionType ts u) (erase_erase _)])
  exact ⟨w, f', q, hr, fun vars' hΓ => pair vars vars' w f' hΓ ⟨hr.toE, hc⟩
    (by rw [← has_type_ev hT q]; exact hf)⟩

/-- The functions of a dependent type with refinements have encodings where its results do, in the
environments that bind the parameters to arguments that relate. -/
theorem pi_refEnc {Γ : List (Id × Kind)} {ps ps' : List Param} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : PiEnc O Ps P N R E T0 S ps ps' u ks k)
    (hu : RefEnc O Ps P N R E T0 S ((param_ids ps).zip ks ++ Γ) u u' k) :
    RefEnc O Ps P N R E T0 S Γ (.PiType ps u) (.PiType ps' u') (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have ee : erase (.PiType ps u) = .FunctionType (erase_params ps) (erase u) := by simp only [erase]
  have hets : erase_all (erase_params ps) = erase_params ps := erase_all_erase_params ps
  have e0 : erase (.PiType ps' u') = encTy N (erase (.PiType ps u)) := by
    rw [ee, encTy]; simp only [erase, h.erased, hu.erased]
  have pair : ∀ vars vars' f f', VarsRel O P N R E T0 S Γ vars vars' →
      RelA O P N R E T0 S (erase (.PiType ps u)) (.fn ks k) f f' →
      O.has_type Ps (.Env [] vars) f (.PiType ps u) = true →
        O.has_type P (.Env [] vars') f' (.PiType ps' u') = true := by
    intro vars vars' f f' hΓ hr hf
    obtain ⟨hps, hfn, hterm, hcg, -⟩ := FnTyping.pi_parts hO hT hf
    rw [ee] at hr
    have args0 : FnTyping.BackAlike O Ps P
        (fun vs vs' => RelA O P N R E T0 S (.TupleType (erase_params ps)) (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (.Env [] vars) (.Env [] vars') (erase_params ps) (encTys N (erase_params ps)) := by
      have h := h.args0 vars vars'
      rw [encTy] at h
      refine ⟨fun vs' => hT.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (h.wf (.TupleV vs')),
        fun vs' hv => ?_⟩
      obtain ⟨v, hv, hr⟩ := h.back _ ((tupleV_iff hO hT).2 hv)
      obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr.1.choose_spec.1 rfl
      exact ⟨vs, (tupleV_iff hO hT).1 hv, hr⟩
    have hF' : FnTyping.PiTys O Ps P
        (fun vs vs' => RelA O P N R E T0 S (.TupleType (erase_params ps)) (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (RelA O P N R E T0 S (erase u) k) (.Env [] vars) (.Env [] vars') ps ps' u u' := by
      refine ⟨?_, ?_, h.argsWf vars', fun vs' hv => h.argsBack vars vars' vs' hv, ?_⟩
      · simp only [env_types, env_vars, Inox.Bridge.resolve_params_empty hO, h.erased]
        exact args0
      · simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, hu.erased]
        exact ⟨h.res0.pair vars vars'⟩
      · intro vs vs' r r' bs' hra hrr hb
        rw [h.ids] at hb
        obtain ⟨ws, hw, hq⟩ := relE_tuple hra.1
        obtain ⟨bs, hbs, hV⟩ := varsRel_bind hΓ hw hq hb
        exact ⟨bs, hbs, fun ht => hu.pair _ _ r r' hV hrr ht⟩
    -- the function of the input at arguments without their refinements
    have res : ∀ vs n x, O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType (erase_params ps)) = true →
        apply_with O O.answer Ps true n f vs = .Ok x → O.has_type Ps (.Env [] []) x (erase u) = true := by
      intro vs n x tv e
      obtain ⟨bs, hbs⟩ := bind_all_params ps vs
        (Inox.Typing.have_types_length hO vs _ ((tupleV_iff hO hT).1 tv))
      rw [has_type_vars hO hT (by simp only [erase, hets]) Ps [] vars] at tv
      have := (Inox.Joined.pht_with hO hT hfn hT.consistentC hbs e).1 (by
        simpa only [env_types, env_vars, Inox.Bridge.resolve_params_empty hO] using (tupleV_iff hO hT).1 tv)
      rw [has_type_vars hO hT (erase_erase u) Ps [] vars]
      simpa only [env_types, env_vars, Inox.Bridge.resolve_empty hO] using this
    have cg := congr_fwd_of hB hSo hF htot hR (eqs_of_notBoth (h.asm.imp id And.left)) hFt hets h.args0 h.sameA h.sameR hr.1 hps hcg res
      (h.asm.imp id fun ⟨hft, himp⟩ vs tv => pi_terminates_at hO hT hft hterm (himp vars vs tv))
    refine hT.detC _ _ (FnTyping.pi_fn_typed hO hT hs hF' (apply_alike_ad hR hK ha hr) ?_ cg ?_ hf)
    · obtain ⟨g', hg, hE⟩ := hr.1
      refine paramsAre_ev hO hE ?_
      obtain ⟨ps0, b, tys, vs, ps1, b', tys', vs', rfl, rfl, het, -⟩ := rel_fn_inv hO hg
      simp only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO,
        Inox.Bridge.resolve_params_empty hO, erase_all_erase_params] at hps ⊢
      rw [het, hps, h.erased]
    · simp only [env_types, Inox.Bridge.resolve_empty hO]
      rw [admitted_erase (u := encTy N (erase (.PiType ps u))) (by rw [← e0, erase_erase])]
      exact h.adm f f' hr.1 (by rw [ee]; exact hr.2)
  refine ⟨e0, pair, fun vars f hf => ?_⟩
  obtain ⟨-, -, -, -, had⟩ := FnTyping.pi_parts hO hT hf
  obtain ⟨w, f', q, hr, hc⟩ := h.fwd f (by rwa [admitted_erase (u := .PiType ps u) (erase_erase _)])
  exact ⟨w, f', q, hr, fun vars' hΓ => pair vars vars' w f' hΓ ⟨hr.toE, hc⟩
    (by rw [← has_type_ev hT q]; exact hf)⟩

/-- **The values of the types of `RefTy` have encodings**, of what the encoder makes of the type, where the
variables in scope have values that relate. -/
theorem refTy_enc {pos : Ty → Kind → Prop} {pred : List (Id × Kind) → Kind → Id → Expr → Expr → Prop}
    {fn : List Ty → List Ty → Ty → List Kind → Kind → Prop}
    {pi : List Param → List Param → Ty → List Kind → Kind → Prop}
    (hpos : ∀ t k, pos t k → erase t = t ∧ EncPos O Ps P N R E T0 S t k)
    (hpred : ∀ Γ k x p p', pred Γ k x p p' → ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' →
      Rel O P N R E T0 S k v v' → O.holds Ps (.Env [] (.Binding x v :: vars)) p = true →
        O.holds P (.Env [] (.Binding x v' :: vars')) p' = true)
    (hfn : ∀ ts ts' u ks k, fn ts ts' u ks k → FnEnc O Ps P N R E T0 S ts ts' u ks k)
    (hpi : ∀ ps ps' u ks k, pi ps ps' u ks k → PiEnc O Ps P N R E T0 S ps ps' u ks k)
    {Γ : List (Id × Kind)} {T T' : Ty} {k : Kind} (h : RefTy N pos pred fn pi Γ T T' k) :
    RefEnc O Ps P N R E T0 S Γ T T' k := by
  have hO := hB.sound
  have hT := hB.typing
  induction h with
  | @base Γ t k h =>
    obtain ⟨e, h⟩ := hpos t k h
    refine ⟨by rw [erase_enc], fun vars vars' v v' _ hr hv => h.pair vars vars' v v' (by rwa [e] at hr) hv,
      fun vars v hv => ?_⟩
    rw [has_type_vars hO hT e Ps vars []] at hv
    obtain ⟨w, v', q, t1, hr⟩ := h.below hT _ v (Nat.lt_succ_self _) hv
    exact ⟨w, v', q, hr, fun vars' _ => by
      rw [has_type_vars hO hT (by rw [erase_enc, e]) P vars' []]; exact t1⟩
  | @refine Γ t t' k x p p' _ hp ih =>
    refine ⟨by simpa only [erase] using ih.erased, fun vars vars' v v' hΓ hr hv => ?_, fun vars v hv => ?_⟩
    · obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 hv
      have t1 := ih.pair vars vars' v v' hΓ (by simpa only [erase] using hr) h1
      obtain ⟨⟨w', hw, hE⟩, -⟩ := hr
      rw [← has_type_ev hT hE] at t1 ⊢
      exact (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨t1, hpred _ _ _ _ _ hp vars vars' v w' hΓ hw h2⟩
    · obtain ⟨w, v', q, hr, t1⟩ := ih.fwd vars v ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1
      rw [has_type_ev hT q] at hv
      exact ⟨w, v', q, hr, fun vars' hΓ => (refine_iff hO hT _ _ _ _ _ _ _).2
        ⟨t1 vars' hΓ, hpred _ _ _ _ _ hp vars vars' w v' hΓ hr ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).2⟩⟩
  | fn hf _ ih => exact fn_refEnc hB hR hK hSo hF htot hFt hs ha (hfn _ _ _ _ _ hf) ih
  | pi hf _ ih => exact pi_refEnc hB hR hK hSo hF htot hFt hs ha (hpi _ _ _ _ _ hf) ih
  | @tupleCons Γ t t' ts ts' k ks _ _ ih ihr =>
    have er := ihr.erased
    simp only [erase, encTy, Ty.TupleType.injEq] at er
    refine ⟨by simp only [erase, erase_all, encTy, encTys, ih.erased, er], fun vars vars' v v' hΓ hr hv => ?_,
      fun vars v hv => ?_⟩
    · obtain ⟨a, as, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
      obtain ⟨⟨w1, hw, hE⟩, hc⟩ := hr
      rw [← has_type_ev hT hE]
      rw [← Inox.QEquiv.admissible_ev P _ _ hE] at hc
      cases hw with
      | tupleCons r1 r2 =>
        simp only [erase, erase_all, encTy, encTys] at hc
        have c := admissible_cons hc
        exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih.pair vars vars' _ _ hΓ ⟨r1.toE, c.1⟩ h1,
          ihr.pair vars vars' _ _ hΓ ⟨r2.toE, by simpa only [erase, encTy] using c.2⟩ h2⟩
    · obtain ⟨a, as, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
      obtain ⟨w1, v1, q1, r1, t1⟩ := ih.fwd vars a h1
      obtain ⟨W, w1', q2, r2, t2⟩ := ihr.fwd vars _ h2
      obtain ⟨ws, vs', rfl, rfl⟩ := rel_tuple_inv r2 rfl
      obtain ⟨_, e, q2⟩ := (Inox.Equivalent.eqv_iff _ _).1 q2
      cases e
      exact ⟨.TupleV (w1 :: ws), _, Inox.Equivalent.ev_tuple
        (show equiv_values (a :: as) (w1 :: ws) = true by simp [q1, q2]), .tupleCons r1 r2,
        fun vars' hΓ => (tuple_cons_iff hO hT).2 ⟨_, _, rfl, t1 vars' hΓ, t2 vars' hΓ⟩⟩

end

end Inox.Encoded
