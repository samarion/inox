/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamTy

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics

/-!
## Bodies of lambdas that can't get stuck

A body of integer and Boolean operations whose divisions are by nonzero literals, whose
comparisons compare integers and whose connectives connect Booleans (`ibSafe`) has a value, of
the type `ibSafe` gives it, in any environment that binds its variables to values of their types
(`eval_safe`): the closures of such lambdas terminate.
-/

mutual
/-- The type, integer or Boolean, of an expression of integer and Boolean operations that can't
get stuck where its variables have values of their types. -/
def ibSafe (Γ : List (Id × Ty)) : Expr → Option Ty
  | .IntegerLiteral _ => some .IntegerType
  | .BooleanLiteral _ => some .BooleanType
  | .Variable x => match ibVarTy Γ x with
    | some .IntegerType => some .IntegerType
    | some .BooleanType => some .BooleanType
    | _ => none
  | .Plus a b | .Minus a b | .Times a b => match ibSafe Γ a, ibSafe Γ b with
    | some .IntegerType, some .IntegerType => some .IntegerType
    | _, _ => none
  | .Division a (.IntegerLiteral k) | .Remainder a (.IntegerLiteral k)
  | .Modulo a (.IntegerLiteral k) =>
    if k = 0 then none else match ibSafe Γ a with
      | some .IntegerType => some .IntegerType
      | _ => none
  | .UMinus a => match ibSafe Γ a with
    | some .IntegerType => some .IntegerType
    | _ => none
  | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b =>
    match ibSafe Γ a, ibSafe Γ b with
    | some .IntegerType, some .IntegerType => some .BooleanType
    | _, _ => none
  | .Equals a b => match ibSafe Γ a, ibSafe Γ b with
    | some .IntegerType, some .IntegerType => some .BooleanType
    | some .BooleanType, some .BooleanType => some .BooleanType
    | _, _ => none
  | .Not a => match ibSafe Γ a with
    | some .BooleanType => some .BooleanType
    | _ => none
  | .Implies a b => match ibSafe Γ a, ibSafe Γ b with
    | some .BooleanType, some .BooleanType => some .BooleanType
    | _, _ => none
  | .And es | .Or es => if ibSafeBools Γ es then some .BooleanType else none
  | .IfExpr c t e => match ibSafe Γ c, ibSafe Γ t, ibSafe Γ e with
    | some .BooleanType, some .IntegerType, some .IntegerType => some .IntegerType
    | some .BooleanType, some .BooleanType, some .BooleanType => some .BooleanType
    | _, _, _ => none
  | .Let y v b => match ibSafe Γ v with
    | some T => ibSafe ((y, T) :: Γ) b
    | none => none
  | _ => none
/-- The expressions are all Booleans of `ibSafe`. -/
def ibSafeBools (Γ : List (Id × Ty)) : List Expr → Bool
  | [] => true
  | e :: es => (match ibSafe Γ e with | some .BooleanType => true | _ => false) &&
    ibSafeBools Γ es
end

/-- The variables of `Γ` of the integer or the Boolean type are bound to values of their types
in `vs`. -/
def IBEnvB (Γ : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x T, ibVarTy Γ x = some T → isIB T = true → ∃ w, lookup_var vs x = .Ok w ∧ IBV T w

theorem ibEnvB_cons {Γ : List (Id × Ty)} {vs : List Binding} (h : IBEnvB Γ vs) (y : Id)
    {T : Ty} {v : Value} (hv : isIB T = true → IBV T v) :
    IBEnvB ((y, T) :: Γ) (.Binding y v :: vs) := by
  intro x U hx hp
  simp only [ibVarTy] at hx
  split at hx
  · next hxy =>
    cases hx
    subst hxy
    exact ⟨v, by simp [lookup_var], hv hp⟩
  · next hxy =>
    obtain ⟨w, hw, hwv⟩ := h x U hx hp
    exact ⟨w, by simp [lookup_var, hxy, hw], hwv⟩

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool} {n : Int}

theorem ibv_bool {v : Value} (h : IBV .BooleanType v) : ∃ b, v = .BoolV b := by
  cases v <;> simp [IBV] at h ⊢

theorem eval_bool_of {env : Env} {e : Expr} {b : Bool}
    (h : eval_with O qa P g n env e = .Ok (.BoolV b)) :
    eval_bool_with O qa P g n env e = .Ok b := by
  rw [eval_bool_with, h]

theorem eval_and_safe {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ b, eval_with O qa P g n env e = .Ok (.BoolV b)) →
      ∃ b, eval_and_with O qa P g n env es = .Ok (.BoolV b)
  | [], _ => ⟨true, by rw [eval_and_with]⟩
  | e :: es, h => by
    obtain ⟨b, hb⟩ := h e List.mem_cons_self
    obtain ⟨c, hc⟩ := eval_and_safe (es := es) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    rw [eval_and_with, eval_bool_of hb]
    cases b
    · exact ⟨false, by simp⟩
    · exact ⟨c, by simpa using hc⟩

theorem eval_or_safe {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ b, eval_with O qa P g n env e = .Ok (.BoolV b)) →
      ∃ b, eval_or_with O qa P g n env es = .Ok (.BoolV b)
  | [], _ => ⟨false, by rw [eval_or_with]⟩
  | e :: es, h => by
    obtain ⟨b, hb⟩ := h e List.mem_cons_self
    obtain ⟨c, hc⟩ := eval_or_safe (es := es) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    rw [eval_or_with, eval_bool_of hb]
    cases b
    · exact ⟨c, by simpa using hc⟩
    · exact ⟨true, by simp⟩

theorem ibSafeBools_mem {Γ : List (Id × Ty)} : ∀ {es : List Expr}, ibSafeBools Γ es = true →
    ∀ e ∈ es, ibSafe Γ e = some .BooleanType
  | [], _, _, he => by simp at he
  | e :: es, h, e', he' => by
    simp only [ibSafeBools, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he' with rfl | he'
    · have h1 := h.1
      split at h1
      · assumption
      · cases h1
    · exact ibSafeBools_mem h.2 e' he'

set_option maxHeartbeats 2000000 in
/-- An expression of `ibSafe` has a value of its type, in environments that bind its variables
to values of their types. -/
theorem eval_safe_s (hO : O.Sound) : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ Γ T, ibSafe Γ e = some T →
    ∀ tys vs, IBEnvB Γ vs → ∃ v, eval_with O qa P g n (.Env tys vs) e = .Ok v ∧ IBV T v := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs Γ T hT tys vs hE
    have IH : ∀ e', sizeOf e' < sizeOf e → ∀ Γ' T', ibSafe Γ' e' = some T' → ∀ vs',
        IBEnvB Γ' vs' → ∃ v, eval_with O qa P g n (.Env tys vs') e' = .Ok v ∧ IBV T' v :=
      fun e' he' Γ' T' h' vs' hE' => ih e' (by omega) Γ' T' h' tys vs' hE'
    have hint : ∀ a, sizeOf a < sizeOf e → ibSafe Γ a = some .IntegerType →
        ∃ i, eval_with O qa P g n (.Env tys vs) a = .Ok (.IntV i) := by
      intro a ha h
      obtain ⟨v, hv, hib⟩ := IH a ha Γ _ h vs hE
      obtain ⟨i, rfl⟩ := ibv_int hib
      exact ⟨i, hv⟩
    have hbool : ∀ a, sizeOf a < sizeOf e → ibSafe Γ a = some .BooleanType →
        ∃ b, eval_with O qa P g n (.Env tys vs) a = .Ok (.BoolV b) := by
      intro a ha h
      obtain ⟨v, hv, hib⟩ := IH a ha Γ _ h vs hE
      obtain ⟨b, rfl⟩ := ibv_bool hib
      exact ⟨b, hv⟩
    cases e with
    | IntegerLiteral i => cases hT; exact ⟨_, by rw [eval_with] <;> rfl, by trivial⟩
    | BooleanLiteral b => cases hT; exact ⟨_, by rw [eval_with] <;> rfl, by trivial⟩
    | Variable x =>
      simp only [ibSafe] at hT
      split at hT <;> try (cases hT; done)
      all_goals
        rename_i hx
        cases hT
        obtain ⟨w, hw, hwv⟩ := hE x _ hx rfl
        exact ⟨w, by rw [eval_with]; exact hw, hwv⟩
    | Plus a b | Minus a b | Times a b =>
      simp only [ibSafe] at hT
      split at hT <;> try (cases hT; done)
      rename_i ha hb
      cases hT
      obtain ⟨i, hi⟩ := hint a (by simp <;> omega) ha
      obtain ⟨j, hj⟩ := hint b (by simp <;> omega) hb
      exact ⟨_, by rw [eval_with] <;> simp only [hi, hj, arith_plus, arith_minus, arith_times] <;> rfl,
        by trivial⟩
    | Division a b | Remainder a b | Modulo a b =>
      cases b <;> simp only [ibSafe] at hT <;> try (cases hT; done)
      rename_i k
      split at hT
      · cases hT
      · next hk =>
        split at hT <;> try (cases hT; done)
        rename_i ha
        cases hT
        obtain ⟨i, hi⟩ := hint a (by simp <;> omega) ha
        exact ⟨_, by
          rw [eval_with]
          simp only [hi, eval_with, arith_div, arith_rem, arith_mod, hk, dite_false] <;> rfl, by trivial⟩
    | UMinus a =>
      simp only [ibSafe] at hT
      split at hT <;> try (cases hT; done)
      rename_i ha
      cases hT
      obtain ⟨i, hi⟩ := hint a (by simp <;> omega) ha
      exact ⟨_, by rw [eval_with] <;> simp only [hi, arith_neg] <;> rfl, by trivial⟩
    | LessThan a b | LessEquals a b | GreaterThan a b | GreaterEquals a b =>
      simp only [ibSafe] at hT
      split at hT <;> try (cases hT; done)
      rename_i ha hb
      cases hT
      obtain ⟨i, hi⟩ := hint a (by simp <;> omega) ha
      obtain ⟨j, hj⟩ := hint b (by simp <;> omega) hb
      exact ⟨_, by rw [eval_with] <;> simp only [hi, hj, arith_lt, arith_le] <;> rfl,
        by trivial⟩
    | Equals a b =>
      simp only [ibSafe] at hT
      split at hT <;> try (cases hT; done)
      · rename_i ha hb
        cases hT
        obtain ⟨i, hi⟩ := hint a (by simp <;> omega) ha
        obtain ⟨j, hj⟩ := hint b (by simp <;> omega) hb
        exact ⟨_, by rw [eval_with] <;> simp only [hi, hj, hO.value_eq] <;> rfl, by trivial⟩
      · rename_i ha hb
        cases hT
        obtain ⟨i, hi⟩ := hbool a (by simp <;> omega) ha
        obtain ⟨j, hj⟩ := hbool b (by simp <;> omega) hb
        exact ⟨_, by rw [eval_with] <;> simp only [hi, hj, hO.value_eq] <;> rfl, by trivial⟩
    | Not a =>
      simp only [ibSafe] at hT
      split at hT <;> try (cases hT; done)
      rename_i ha
      cases hT
      obtain ⟨b, hb⟩ := hbool a (by simp <;> omega) ha
      exact ⟨_, by rw [eval_with, eval_bool_of hb] <;> rfl, by trivial⟩
    | Implies a b =>
      simp only [ibSafe] at hT
      split at hT <;> try (cases hT; done)
      rename_i ha hb
      cases hT
      obtain ⟨c, hc⟩ := hbool a (by simp <;> omega) ha
      obtain ⟨d, hd⟩ := hbool b (by simp <;> omega) hb
      cases c
      · exact ⟨_, by rw [eval_with, eval_bool_of hc]; simp <;> rfl, by trivial⟩
      · exact ⟨_, by rw [eval_with, eval_bool_of hc]; simp [eval_bool_of hd] <;> rfl, by trivial⟩
    | And es =>
      simp only [ibSafe] at hT
      split at hT <;> try (cases hT; done)
      rename_i hes
      cases hT
      obtain ⟨b, hb⟩ := eval_and_safe (O := O) (qa := qa) (P := P) (g := g) (n := n)
        (env := .Env tys vs) (es := es) fun e' he' =>
          hbool e' (by have := List.sizeOf_lt_of_mem he'; simp; omega)
            (ibSafeBools_mem hes e' he')
      exact ⟨_, by rw [eval_with]; exact hb <;> rfl, by trivial⟩
    | Or es =>
      simp only [ibSafe] at hT
      split at hT <;> try (cases hT; done)
      rename_i hes
      cases hT
      obtain ⟨b, hb⟩ := eval_or_safe (O := O) (qa := qa) (P := P) (g := g) (n := n)
        (env := .Env tys vs) (es := es) fun e' he' =>
          hbool e' (by have := List.sizeOf_lt_of_mem he'; simp; omega)
            (ibSafeBools_mem hes e' he')
      exact ⟨_, by rw [eval_with]; exact hb <;> rfl, by trivial⟩
    | IfExpr c t f =>
      simp only [ibSafe] at hT
      split at hT <;> try (cases hT; done)
      all_goals
        rename_i hc ht hf
        cases hT
        obtain ⟨b, hb⟩ := hbool c (by simp <;> omega) hc
        obtain ⟨vt, hvt, hit⟩ := IH t (by simp <;> omega) Γ _ ht vs hE
        obtain ⟨vf, hvf, hif⟩ := IH f (by simp <;> omega) Γ _ hf vs hE
        cases b
        · exact ⟨vf, by rw [eval_with, eval_bool_of hb]; simpa using hvf, hif⟩
        · exact ⟨vt, by rw [eval_with, eval_bool_of hb]; simpa using hvt, hit⟩
    | Let y val body =>
      simp only [ibSafe] at hT
      split at hT
      · rename_i T0 hval
        obtain ⟨w, hw, hwv⟩ := IH val (by simp <;> omega) Γ _ hval vs hE
        have hT0 : isIB T0 = true → IBV T0 w := fun _ => hwv
        obtain ⟨v, hv, hiv⟩ := IH body (by simp <;> omega) ((y, T0) :: Γ) T hT
          (.Binding y w :: vs) (ibEnvB_cons hE y hT0)
        exact ⟨v, by rw [eval_with, hw]; simpa [env_bind] using hv, hiv⟩
      · cases hT
    | _ => simp [ibSafe] at hT

/-- An expression of `ibSafe` has a value of its type, in environments that bind its variables
to values of their types. -/
theorem eval_safe (hO : O.Sound) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (hT : ibSafe Γ e = some T) {tys : List TypeBinding} {vs : List Binding} (hE : IBEnvB Γ vs) :
    ∃ v, eval_with O qa P g n (.Env tys vs) e = .Ok v ∧ IBV T v :=
  eval_safe_s hO _ e (Nat.lt_succ_self _) Γ T hT tys vs hE
end

end Inox.Joined

namespace Inox.Joined
set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]
open Inox.Semantics
open Inox.Simplified (OfTy)

/-- Arguments of the types `Ts` bound to the parameters `ids` give values of their types to the
variables of `ibCtx ids Ts ++ Γ`. -/
theorem ibEnvB_bind {cs : List Constructor} {ss : List ADTSort} {Γ : List (Id × Ty)}
    {vs : List Binding} (hE : IBEnvB Γ vs) :
    ∀ {ids : List Id} {xs : List Value} {Ts : List Ty} {bs : List Binding},
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → bind_all ids xs = .Ok bs →
        IBEnvB (ibCtx ids Ts ++ Γ) (append_env bs vs)
  | [], [], [], bs, _, hb => by
    rw [bind_all] at hb; cases hb; simpa [ibCtx, append_env] using hE
  | [], _ :: _, _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, [], _, _, _, hb => by simp [bind_all] at hb
  | x :: ids, v :: xs, T :: Ts, bs, .cons hv hr, hb => by
    rw [bind_all] at hb
    split at hb
    · rename_i bs' hbs
      cases hb
      simp only [ibCtx, List.cons_append, append_env]
      exact ibEnvB_cons (ibEnvB_bind hE hr hbs) x (ibv_of_ofTy hv)
    · cases hb
    · cases hb

/-- A closure whose body is of `ibSafe` in the context of its parameters, at the types `Ts`, and
of variables bound to values of their types, has a value on all arguments of the types `Ts`. -/
theorem apply_safe {O : Oracle} (hO : O.Sound) (qa : Question → Bool) (P : Program)
    {cs : List Constructor} {ss : List ADTSort}
    {ps : List Param} {b : Expr} {tys : List TypeBinding} {vars : List Binding} {Ts : List Ty}
    {Γ : List (Id × Ty)} {T : Ty} (hT : ibSafe (ibCtx (param_ids ps) Ts ++ Γ) b = some T)
    (hE : IBEnvB Γ vars) {xs : List Value} (hxs : List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts)
    (hlen : ps.length = Ts.length) :
    ∃ fuel r, apply_with O qa P true fuel (.ClosureV ps b (.Env tys vars)) xs = .Ok r := by
  obtain ⟨bs, hbs⟩ := Inox.Typing.bind_all_of_length (param_ids ps) xs (by
    rw [Inox.Typing.param_ids_length', hlen, hxs.length_eq])
  obtain ⟨r, hr, -⟩ := eval_safe (O := O) (qa := qa) (P := P) (g := true) (n := 0) hO hT
    (tys := tys) (ibEnvB_bind hE hxs hbs)
  refine ⟨1, r, ?_⟩
  have h1 : ¬ (1 : Int) ≤ 0 := by omega
  simp only [apply_with, h1, dite_false, hbs]
  exact hr

end Inox.Joined
