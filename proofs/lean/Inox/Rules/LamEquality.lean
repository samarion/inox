/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.PairTrans
import Inox.CapRank
import Inox.Rules.LamUnfold

/-!
# LambdaEquality, where lambdas are compared by their code

Where the program compares functions by their code (intensionally), the rule `LambdaEquality`
states, under its blocker, that two lambdas are equal exactly where the values that their closures
capture are, and that lambdas of different shapes differ. With the coding by classes of equivalent
closures (`Inox.Classes.Same`), equal codes are closures of one class, so the rule needs that two
closures of one class capture values of one class at the variables that their lambdas pair.

A class is a chain of equivalent closures, each step matching the two lambdas (`pair_expr`) and
giving the paired variables equivalent values. Matches compose and reverse
(`Inox/PairTrans.lean`), so the ends of the chain match too, with values of one class at the
variables that they pair (`cloM_of_same`). Where the two ends are closures of one lambda, the match
pairs each variable that the lambda captures with itself (`same_clo_captures`).
-/

namespace Inox.Rules

open Inox.Semantics
open Inox.Equivalent
open Inox.Classes
open Inox.CapRank
open Inox.PairTrans
open Inox.Bridge

/-- Results that are values of one class, or both stuck. -/
def LkS (r s : Result Value) : Prop :=
  match r, s with
  | .Ok v, .Ok w => Same v w
  | .Stuck, .Stuck => True
  | _, _ => False

theorem LkS.symm {r s : Result Value} (h : LkS r s) : LkS s r := by
  cases r <;> cases s <;> simp only [LkS] at h ⊢
  exact Gen.symm h

theorem LkS.trans {r s t : Result Value} (h1 : LkS r s) (h2 : LkS s t) : LkS r t := by
  cases r <;> cases s <;> cases t <;> simp only [LkS] at h1 h2 ⊢
  exact Gen.trans h1 h2

theorem lkS_of_lk {x y : Id} {r s : Result Value} (h : lk x y r s = true) : LkS r s := by
  cases r <;> cases s <;> simp only [lk, LkS] at h ⊢
  all_goals first | exact .step h | trivial | cases h

/-- `v` is a closure. -/
def IsClo (v : Value) : Prop := ∃ ps b env, v = .ClosureV ps b env

/-- Two closures, in environments of the same types, whose lambdas match, with values of one
class at the variables that the match pairs. -/
def CloM (v w : Value) : Prop :=
  ∃ ps b tys vars qs c vars2 pairs, v = .ClosureV ps b (.Env tys vars) ∧
    w = .ClosureV qs c (.Env tys vars2) ∧
    pair_expr [] (.Lambda ps b) (.Lambda qs c) = some pairs ∧
    ∀ x y, IdPair.IdPair x y ∈ pairs → LkS (lookup_var vars x) (lookup_var vars2 y)

theorem CloM.isClo_left {v w : Value} (h : CloM v w) : IsClo v := by
  obtain ⟨ps, b, tys, vars, -, -, -, -, rfl, -⟩ := h
  exact ⟨_, _, _, rfl⟩

theorem CloM.isClo_right {v w : Value} (h : CloM v w) : IsClo w := by
  obtain ⟨-, -, tys, -, qs, c, vars2, -, -, rfl, -⟩ := h
  exact ⟨_, _, _, rfl⟩

theorem cloM_of_inv {ps : List Param} {b : Expr} {tys : List TypeBinding} {vars : List Binding}
    {w : Value} (h : Inv (.ClosureV ps b (.Env tys vars)) w) :
    CloM (.ClosureV ps b (.Env tys vars)) w := by
  obtain ⟨qs, c, vars2, pairs, rfl, hj, hc⟩ := h
  refine ⟨ps, b, tys, vars, qs, c, vars2, pairs, rfl, rfl, by unfold pair_expr; exact hj, ?_⟩
  intro x y hm
  have h1 := (captures_iff _ _ _).1 hc x y hm
  rw [lookup_eq] at h1
  exact lkS_of_lk h1

/-- Equivalent values of which one is a closure are closures whose lambdas match. -/
theorem cloM_of_ev {v w : Value} (h : EV v w) (hc : IsClo v ∨ IsClo w) : CloM v w := by
  rcases hc with ⟨ps, b, env, rfl⟩ | ⟨qs, c, env, rfl⟩
  · obtain ⟨tys, vars⟩ := env
    exact cloM_of_inv ((eqv_iff _ _).1 h)
  · obtain ⟨tys, vars2⟩ := env
    obtain ⟨ps, b, vars, pairs, rfl, hj, hcap⟩ := ev_closure_r h
    exact cloM_of_inv ⟨qs, c, vars2, pairs, rfl, hj, hcap⟩

theorem CloM.symm {v w : Value} (h : CloM v w) : CloM w v := by
  obtain ⟨ps, b, tys, vars, qs, c, vars2, pairs, rfl, rfl, hm, hl⟩ := h
  obtain ⟨p', hp', hsw⟩ := sw_expr [] (.Lambda ps b) (.Lambda qs c) pairs hm
  exact ⟨qs, c, tys, vars2, ps, b, vars, p', rfl, rfl, hp',
    fun x y hxy => (hl y x (hsw x y hxy)).symm⟩

theorem CloM.trans {u v w : Value} (h1 : CloM u v) (h2 : CloM v w) : CloM u w := by
  obtain ⟨ps, b, tys, vars, qs, c, vars2, p1, rfl, rfl, hm1, hl1⟩ := h1
  obtain ⟨qs', c', tys', vars2', ws, d, vars3, p2, he, rfl, hm2, hl2⟩ := h2
  simp only [Value.ClosureV.injEq, Env.Env.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨p3, hp3, hcomp⟩ := tr_expr Comp.nil (.Lambda ps b) (.Lambda qs c) (.Lambda ws d) p1 p2 hm1 hm2
  refine ⟨ps, b, tys, vars, ws, d, vars3, p3, rfl, rfl, hp3, fun x z hxz => ?_⟩
  obtain ⟨y, hxy, hyz⟩ := hcomp x z hxz
  exact (hl1 x y hxy).trans (hl2 y z hyz)

/-- Values of one class of which one is a closure are closures whose lambdas match, with values
of one class at the variables that the match pairs. -/
theorem cloM_of_same {v w : Value} (h : Same v w) : IsClo v ∨ IsClo w → CloM v w := by
  induction h with
  | step h => exact cloM_of_ev h
  | symm _ ih => exact fun hc => (ih hc.symm).symm
  | trans _ _ ih1 ih2 =>
    rintro (hc | hc)
    · have h1 := ih1 (.inl hc)
      exact h1.trans (ih2 (.inl h1.isClo_right))
    · have h2 := ih2 (.inr hc)
      exact (ih1 (.inr h2.isClo_left)).trans h2

/-- **Closures of one lambda that are of one class capture values of one class.** Each variable
that the lambda captures has, in the two environments, values of one class, or none in both. -/
theorem same_clo_captures {ps : List Param} {b : Expr} {tys tys' : List TypeBinding}
    {vars1 vars2 : List Binding}
    (h : Same (.ClosureV ps b (.Env tys vars1)) (.ClosureV ps b (.Env tys' vars2)))
    {z : Id} (hz : z ∉ param_ids ps) (hocc : occursFree z b = true) :
    LkS (lookup_var vars1 z) (lookup_var vars2 z) := by
  obtain ⟨ps1, b1, tys1, v1, qs, c, v2, pairs, he1, he2, hm, hl⟩ :=
    cloM_of_same h (.inl ⟨_, _, _, rfl⟩)
  simp only [Value.ClosureV.injEq, Env.Env.injEq] at he1 he2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he1
  obtain ⟨rfl, rfl, -, rfl⟩ := he2
  -- the match of the lambda with itself pairs each variable with itself
  obtain ⟨p0, hp0, hd⟩ := refl_expr Diag.nil (.Lambda ps b)
  rw [hp0] at hm
  cases hm
  have hj : join_pairs (pair_params [] ps ps) (pair_expr (bind_pairs ps ps []) b b) = some p0 := by
    have h' := hp0
    unfold pair_expr at h'
    exact h'
  obtain ⟨xs, ys, -, hys, rfl⟩ := join_some hj
  have hlf : LFree (bind_pairs ps ps []) z := fun a _ hm e => hz (e ▸ (bind_pairs_mem hm).1)
  obtain ⟨z', ⟨hm', -⟩, -⟩ := reach_fwd_all _ z hlf _ b (Nat.lt_succ_self _) b ys hys hocc
  have hzz : z = z' := hd z z' (List.mem_append_right _ hm')
  subst hzz
  exact hl z z (List.mem_append_right _ hm')

end Inox.Rules
