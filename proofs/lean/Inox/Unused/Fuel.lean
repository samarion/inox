/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Eval

/-!
# Evaluation for every fuel

Unguarded evaluation reads no answer, so it only asks of the oracle that it gives equality as the
semantics defines it (`eval_unguarded_same`). Equality evaluates the equalities of sorts without
guards, so it is the same in both programs too (`value_eq_same'`). For guarded evaluation the
answers for assumptions have to be the same (`eval_with_same`).
-/

namespace Inox.Unused
open Inox.Semantics

variable {C : Reach} {O : Oracle} {P Q : Program} {qa qa' : Question → Bool} {g : Bool} {n : Int}

/-- Equality is the same if unguarded evaluation is for less fuel. -/
theorem value_eq_same_step (hO : O.SoundRest) (hA : C.Agree P Q)
    (hpred : 0 < n → EvalSame C O P Q O.answer O.answer false (n - 1)) :
    ∀ a b, RV C a → RV C b → VE O P Q n a b :=
  value_eq_same hO hA fun hf ht hv => by
    simpa using (call_same (C := C) (O := O) (P := P) (Q := Q) hA hpred hf ht hv).1

theorem eval_unguarded_same_k (hO : O.SoundRest) (hA : C.Agree P Q) : ∀ (k : Nat) (n : Int),
    n.toNat ≤ k → EvalSame C O P Q O.answer O.answer false n
  | 0, _, hk => eval_same_step hO hA (fun h => nomatch h)
      (value_eq_same_step hO hA fun h => absurd hk (by omega)) fun h => absurd hk (by omega)
  | k + 1, n, hk =>
    have hp : 0 < n → EvalSame C O P Q O.answer O.answer false (n - 1) := fun _ =>
      eval_unguarded_same_k hO hA k (n - 1) (by omega)
    eval_same_step hO hA (fun h => nomatch h) (value_eq_same_step hO hA hp) hp

/-- Values that only reach shared definitions compare alike. -/
theorem value_eq_same' (hO : O.SoundRest) (hA : C.Agree P Q) (n : Int) :
    ∀ a b, RV C a → RV C b → VE O P Q n a b :=
  value_eq_same_step hO hA fun _ => eval_unguarded_same_k hO hA _ _ (Nat.le_refl _)

theorem eval_with_same_k (hO : O.SoundRest) (hA : C.Agree P Q)
    (hg : g = true → SameAssumptions C P Q qa qa') : ∀ (k : Nat) (n : Int),
    n.toNat ≤ k → EvalSame C O P Q qa qa' g n
  | 0, _, hk => eval_same_step hO hA hg (value_eq_same' hO hA _) fun h => absurd hk (by omega)
  | k + 1, n, hk => eval_same_step hO hA hg (value_eq_same' hO hA _) fun _ =>
      eval_with_same_k hO hA hg k (n - 1) (by omega)

/-- **An expression has the same result in both programs**, if it only reaches definitions that
they share, and the answers for assumptions are the same. -/
theorem eval_with_same (hO : O.SoundRest) (hA : C.Agree P Q)
    (hg : g = true → SameAssumptions C P Q qa qa') (n : Int) : EvalSame C O P Q qa qa' g n :=
  eval_with_same_k hO hA hg _ n (Nat.le_refl _)

/-- Unguarded evaluation is the same in both programs, for every oracle that gives equality as the
semantics defines it. -/
theorem eval_unguarded_same (hO : O.SoundRest) (hA : C.Agree P Q) {e : Expr} {env : Env}
    (h : EnvR C e env) (n : Int) : Same (RV C) (eval O P false n env e) (eval O Q false n env e) := by
  simpa using eval_with_same (qa := O.answer) (qa' := O.answer) (g := false) hO hA
    (fun h => nomatch h) n e env h

/-- Function calls are the same in both programs. -/
theorem call_with_same (hO : O.SoundRest) (hA : C.Agree P Q)
    (hg : g = true → SameAssumptions C P Q qa qa') {f : Id} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} (hf : C.fn f)
    (ht : RDat C (TyOk C tenv) (C.fnDom f) tps) (hv : ∀ v ∈ vs, RV C v) :
    Same (RV C) (call_with O qa P g n f tps tenv vs) (call_with O qa' Q g n f tps tenv vs) :=
  call_same hA (fun _ => eval_with_same hO hA hg _) hf ht hv

/-- The application of a function value is the same in both programs. -/
theorem apply_with_same (hO : O.SoundRest) (hA : C.Agree P Q)
    (hg : g = true → SameAssumptions C P Q qa qa') {f : Value} {vs : List Value}
    (hf : RV C f) (hv : ∀ v ∈ vs, RV C v) :
    Same (RV C) (apply_with O qa P g n f vs) (apply_with O qa' Q g n f vs) :=
  apply_same (fun _ => eval_with_same hO hA hg _) hf hv

end Inox.Unused
