/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Foralls
import Inox.Joined.ClosedEnv
import Inox.Lowered.TypingOf
import Inox.Joined.LamTR

/-!
# The values of the selections of components of the variables of the input

An expression of the input that selects components of a variable of the input, of tuples and of
values of datatypes, of a closed type (`pathTy`), has a value of its type, at any fuel.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos

/-- The value of the first field `s` of the fields `fields` of the values `vs` of their types. -/
theorem select_field_typed {O : Oracle} {PW : Program} (hTW : O.TypingWF PW) {P : Program}
    {s : Id} {T : Ty} (hc : closedIn 100 [] T = true) :
    ∀ (fields : List Param) (vs : List Value) (E : List Binding),
      Inox.Lowered.ParamsTyped O P (.Env [] E) vs fields → fieldTy fields s = some T →
      ∃ w, select_field fields vs s = .Ok w ∧ O.has_type P (.Env [] []) w T = true
  | [], _, _, _, h => by simp [fieldTy] at h
  | .Param f t :: ps, [], _, h, _ => by simp [Inox.Lowered.ParamsTyped] at h
  | .Param f t :: ps, v :: vs, E, h, hf => by
    simp only [Inox.Lowered.ParamsTyped] at h
    unfold fieldTy at hf
    by_cases hfs : f = s
    · subst hfs
      simp only [if_true, Option.some.injEq] at hf
      subst hf
      exact ⟨v, by simp [select_field], has_type_closedC hTW hc h.1⟩
    · rw [if_neg hfs] at hf
      obtain ⟨w, hw, hwT⟩ := select_field_typed hTW hc ps vs _ h.2 hf
      exact ⟨w, by simp [select_field, hfs, hw], hwT⟩

/-- The component `i` of the values `vs` of the types `ts`. -/
theorem nth_typed {Q : Value → Ty → Prop} :
    ∀ (vs : List Value) (ts : List Ty), List.Forall₂ Q vs ts → ∀ (i : Int) (T : Ty), 1 ≤ i →
      ts[(i - 1).toNat]? = some T → ∃ w, nth vs i = .Ok w ∧ Q w T
  | [], [], _, i, T, _, h => by simp at h
  | v :: vs, t :: ts, .cons hv hvs, i, T, hi, h => by
    by_cases h1 : i = 1
    · subst h1
      simp only [sub_self, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨v, by simp [nth], hv⟩
    · have h2 : (i - 1).toNat = ((i - 1) - 1).toNat + 1 := by omega
      rw [h2, List.getElem?_cons_succ] at h
      obtain ⟨w, hw, hwT⟩ := nth_typed vs ts hvs (i - 1) T (by omega) h
      exact ⟨w, by rw [nth, dif_neg h1]; exact hw, hwT⟩

theorem closedTy_some {T T' : Ty} (h : pathClosedTy T = some T') : T = T' ∧ closedIn 100 [] T = true := by
  unfold pathClosedTy at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

/-- An expression of the input that selects components of a variable of the input, of a closed
type (`pathTy`), has a value of its type in the closed environment, at any fuel, where the variables
of the input of closed types have values of their types. -/
theorem pathTy_eval {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {bs : List Binding}
    (hV : ∀ x T0, R.vars.lookup x = some T0 → closedIn 100 [] (R.tyOf x T0) = true →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] []) v (R.tyOf x T0) = true) :
    ∀ n e T, pathTy R n e = some T → closedIn 100 [] T = true ∧
      ∃ v, (∀ A G fuel, fevalA A G O R.program fuel (.Env [] bs) e = .Ok v) ∧
        O.has_type R.program (.Env [] []) v T = true
  | 0, _, _, h => by simp [pathTy] at h
  | n + 1, e, T, h => by
    unfold pathTy at h
    split at h
    · next x =>
      cases hx : R.vars.lookup x with
      | none => simp [hx] at h
      | some T0 =>
        simp only [hx, Option.bind_some] at h
        obtain ⟨rfl, hc⟩ := closedTy_some h
        obtain ⟨v, hv, hvT⟩ := hV x T0 hx hc
        exact ⟨hc, v, fun A G fuel => by simpa [fevalA, env_vars] using hv, hvT⟩
    · next a i =>
      split at h
      · next ts hts =>
        split at h
        · next hi =>
          cases hT : ts[(i - 1).toNat]? with
          | none => simp only [hT, Option.bind_none] at h; cases h
          | some T1 =>
            simp only [hT, Option.bind_some] at h
            obtain ⟨rfl, hc⟩ := closedTy_some h
            obtain ⟨-, va, hva, hvaT⟩ := pathTy_eval hO hTW hV n a _ hts
            obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp hvaT
            obtain ⟨w, hw, hwT⟩ := nth_typed vs ts hvs i T1 hi hT
            exact ⟨hc, w, fun A G fuel => by simp [fevalA, hva A G fuel, hw], hwT⟩
        · cases h
      · cases h
    · next a s =>
      split at h
      · next d hd =>
        cases hT : pathSelTy R.ctors d s with
        | none => simp [hT] at h
        | some T1 =>
          simp only [hT, Option.bind_some] at h
          obtain ⟨rfl, hc⟩ := closedTy_some h
          obtain ⟨-, va, hva, hvaT⟩ := pathTy_eval hO hTW hV n a _ hd
          have hvaT' : O.has_type (.Program R.funs R.ctors R.sorts R.interps
              (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .PartialFunctions)
              (.Env [] []) va (.ADTType d []) = true := hvaT
          obtain ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hlc, -, -, hpt, -⟩ :=
            (Inox.Lowered.has_type_adt hO hTW).mp hvaT'
          rw [show env_types (Env.Env [] []) = [] from rfl, bind_types_nil] at hpt
          -- the field has the type of the field of every constructor of the sort
          have hmem := Inox.Joined.lookup_ctor_mem' hlc
          unfold pathSelTy at hT
          split at hT
          · next k hk =>
            split at hT
            · next T2 hT2 =>
              split at hT
              · next hall =>
                cases hT
                have hf := List.all_eq_true.mp hall _ hmem
                simp only [pathCtorSort, pathCtorFields, bne_self_eq_false, Bool.false_or,
                  Option.any_eq_true] at hf
                obtain ⟨T3, hT3, hTe⟩ := hf
                cases Inox.Lowered.tyEq_eq _ _ _ hTe
                obtain ⟨w, hw, hwT⟩ := select_field_typed hTW hc fields vs [] hpt hT3
                refine ⟨hc, w, fun A G fuel => ?_, hwT⟩
                simp only [fevalA, hva A G fuel]; simp [InputRead.program, hlc, hw]
              · cases hT
            · cases hT
          · cases hT
      · cases h
    · cases h

/-- What `piGuardCall1` accepts: a call of a typing symbol whose argument `piGuardArg` accepts. -/
theorem piGuardCall1_inv {hd : Id → Id → Bool} {hp : Id → Expr → Bool} {e : Expr}
    (he : piGuardCall1 hd hp e = true) :
    ∃ g tps s, e = .FunctionInvocation g tps [s] ∧ piGuardArg hd hp g s = true := by
  cases e with
  | FunctionInvocation g tps args =>
    rcases args with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [piGuardCall1] at he
    · exact ⟨g, tps, a, rfl, by simpa [piGuardCall1] using he⟩
    · simp [piGuardCall1] at he
  | _ => simp [piGuardCall1] at he

theorem piGuardArg_inv {hd : Id → Id → Bool} {hp : Id → Expr → Bool} {g : Id} {s : Expr}
    (h : piGuardArg hd hp g s = true) :
    (∃ y, s = .Variable y ∧ hd g y = true) ∨ hp g s = true := by
  unfold piGuardArg at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · cases s <;> simp only [Bool.false_eq_true] at h
    exact .inl ⟨_, rfl, h⟩
  · exact .inr h

theorem iteTrue_inv {e t : Expr} (h : iteTrue e = some t) :
    ∃ e2, e = .IfExpr (.BooleanLiteral true) t e2 := by
  unfold iteTrue at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-- A conditional on `true` evaluates as its branch. -/
theorem fevalA_ite_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    (t e2 : Expr) : fevalA A G O P n env (.IfExpr (.BooleanLiteral true) t e2) = fevalA A G O P n env t := by
  simp [fevalA, feval_boolA]

/-- A call of a function that the graph answers, at an argument of the value `u`, is the answer
at `u`. -/
theorem feval_graph_call_arg {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Id} {s : Expr}
    {g : List Value → Result Value} (hG : G f = some g) {n : Int} (hn : ¬n ≤ 0)
    {env : Env} {u : Value} (hs : fevalA A G O P n env s = .Ok u) (tps : List Ty) :
    fevalA A G O P n env (.FunctionInvocation f tps [s]) = g [u] := by
  simp only [fevalA, feval_listA, hs]
  unfold fcallA
  simp only [dif_neg hn, hG]

/-- The conjuncts of a condition. -/
def condsOf : Expr → List Expr
  | .And es => es
  | a => [a]

theorem self_mem_condsOf {a : Expr} (h : ∀ es, a = .And es → False) : a ∈ condsOf a := by
  cases a <;> simp_all [condsOf]

/-- The conjuncts that `hd` accepts of the conditions of the assumptions of `q` that `guardStrip`
removes, at most `n` deep. -/
def guardsOf (hd : Expr → Bool) : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => match e with
    | .Assume a b => (condsOf a).filter hd ++ guardsOf hd n b
    | _ => []

/-- Where each of finitely many expressions eventually holds, they all eventually do. -/
theorem ev_all {Q : Int → Expr → Prop} :
    ∀ l : List Expr, (∀ e ∈ l, ∃ N : Int, ∀ m, N ≤ m → Q m e) →
      ∃ N : Int, ∀ m, N ≤ m → ∀ e ∈ l, Q m e
  | [], _ => ⟨0, fun _ _ _ h => by cases h⟩
  | e :: l, h => by
    obtain ⟨N1, h1⟩ := h e (List.mem_cons_self ..)
    obtain ⟨N2, h2⟩ := ev_all l fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨max N1 N2, fun m hm e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h1 m (le_trans (le_max_left _ _) hm)
    · exact h2 m (le_trans (le_max_right _ _) hm) e' he'

end Inox.Joined
