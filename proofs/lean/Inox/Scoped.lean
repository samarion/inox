/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEval
public import Inox.Merged
import all Inox.Semantics

@[expose] public section

/-!
# Evaluation depends only on the free variables

An expression whose free variables are among `X` and that makes no closure (`inScope X`) has the
same result in environments of the same types whose variables of `X` have the same values
(`feval_scoped`). A closure of such a body then has the same results whatever its environment
holds besides these variables (`fapply_scoped`): the closures of one lambda at different places,
whose environments agree on the variables that the lambda captures, apply alike.
-/

namespace Inox.Scoped

open Inox.Semantics Inox.Merged

mutual
/-- The expression makes no closure, quantifies over nothing and names no type arguments, and
its free variables are among `X`. -/
def inScope (X : List Id) : Expr → Bool
  | .Assume x0 x1 => inScope X x0 && inScope X x1
  | .Variable x => X.contains x
  | .Let y x1 x2 => inScope X x1 && inScope (y :: X) x2
  | .Application x0 x1 => inScope X x0 && inScopeL X x1
  | .Lambda _ _ => false
  | .Forall _ _ => false
  | .UninterpretedCall _ x1 x2 => x1.isEmpty && inScopeL X x2
  | .Error => true
  | .FunctionInvocation _ x1 x2 => x1.isEmpty && inScopeL X x2
  | .IfExpr x0 x1 x2 => inScope X x0 && inScope X x1 && inScope X x2
  | .CharLiteral _ => true
  | .BVLiteral _ _ _ => true
  | .IntegerLiteral _ => true
  | .FractionLiteral _ _ => true
  | .FPLiteral _ _ _ => true
  | .BooleanLiteral _ => true
  | .StringLiteral _ => true
  | .UnitLiteral => true
  | .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway => true
  | .RoundTowardPositive => true
  | .RoundTowardNegative => true
  | .RoundTowardZero => true
  | .ADT _ x1 x2 => x1.isEmpty && inScopeL X x2
  | .IsConstructor x0 _ => inScope X x0
  | .ADTSelector x0 _ => inScope X x0
  | .Equals x0 x1 => inScope X x0 && inScope X x1
  | .And x0 => inScopeL X x0
  | .Or x0 => inScopeL X x0
  | .Implies x0 x1 => inScope X x0 && inScope X x1
  | .Not x0 => inScope X x0
  | .StringConcat x0 x1 => inScope X x0 && inScope X x1
  | .SubString x0 x1 x2 => inScope X x0 && inScope X x1 && inScope X x2
  | .StringLength x0 => inScope X x0
  | .Plus x0 x1 => inScope X x0 && inScope X x1
  | .Minus x0 x1 => inScope X x0 && inScope X x1
  | .UMinus x0 => inScope X x0
  | .Times x0 x1 => inScope X x0 && inScope X x1
  | .Division x0 x1 => inScope X x0 && inScope X x1
  | .Remainder x0 x1 => inScope X x0 && inScope X x1
  | .Modulo x0 x1 => inScope X x0 && inScope X x1
  | .LessThan x0 x1 => inScope X x0 && inScope X x1
  | .GreaterThan x0 x1 => inScope X x0 && inScope X x1
  | .LessEquals x0 x1 => inScope X x0 && inScope X x1
  | .GreaterEquals x0 x1 => inScope X x0 && inScope X x1
  | .BVNot x0 => inScope X x0
  | .BVAnd x0 x1 => inScope X x0 && inScope X x1
  | .BVOr x0 x1 => inScope X x0 && inScope X x1
  | .BVXor x0 x1 => inScope X x0 && inScope X x1
  | .BVShiftLeft x0 x1 => inScope X x0 && inScope X x1
  | .BVAShiftRight x0 x1 => inScope X x0 && inScope X x1
  | .BVLShiftRight x0 x1 => inScope X x0 && inScope X x1
  | .BVNarrowingCast x0 _ => inScope X x0
  | .BVWideningCast x0 _ => inScope X x0
  | .BVUnsignedToSigned x0 => inScope X x0
  | .BVSignedToUnsigned x0 => inScope X x0
  | .BVToInt x0 => inScope X x0
  | .IntToBV _ _ x2 => inScope X x2
  | .FPEquals x0 x1 => inScope X x0 && inScope X x1
  | .FPAdd x0 x1 x2 => inScope X x0 && inScope X x1 && inScope X x2
  | .FPSub x0 x1 x2 => inScope X x0 && inScope X x1 && inScope X x2
  | .FPUMinus x0 => inScope X x0
  | .FPFMA x0 x1 x2 x3 => inScope X x0 && inScope X x1 && inScope X x2 && inScope X x3
  | .FPMul x0 x1 x2 => inScope X x0 && inScope X x1 && inScope X x2
  | .FPDiv x0 x1 x2 => inScope X x0 && inScope X x1 && inScope X x2
  | .FPAbs x0 => inScope X x0
  | .FPMax x0 x1 => inScope X x0 && inScope X x1
  | .FPMin x0 x1 => inScope X x0 && inScope X x1
  | .FPRound x0 x1 => inScope X x0 && inScope X x1
  | .Sqrt x0 x1 => inScope X x0 && inScope X x1
  | .FPCast _ _ x2 x3 => inScope X x2 && inScope X x3
  | .FPFromBinary _ _ x2 => inScope X x2
  | .FPToBV _ _ x2 x3 => inScope X x2 && inScope X x3
  | .FPToReal x0 => inScope X x0
  | .FPLessThan x0 x1 => inScope X x0 && inScope X x1
  | .FPGreaterThan x0 x1 => inScope X x0 && inScope X x1
  | .FPLessEquals x0 x1 => inScope X x0 && inScope X x1
  | .FPGreaterEquals x0 x1 => inScope X x0 && inScope X x1
  | .FPIsZero x0 => inScope X x0
  | .FPIsInfinite x0 => inScope X x0
  | .FPIsNaN x0 => inScope X x0
  | .FPIsNegative x0 => inScope X x0
  | .FPIsPositive x0 => inScope X x0
  | .FPIsNormal x0 => inScope X x0
  | .FPIsSubnormal x0 => inScope X x0
  | .Tuple x0 => inScopeL X x0
  | .TupleSelect x0 _ => inScope X x0
  | .FiniteSet _ _ => false
  | .SetAdd _ _ => false
  | .ElementOfSet _ _ => false
  | .SubsetOf _ _ => false
  | .SetIntersection _ _ => false
  | .SetUnion _ _ => false
  | .SetDifference _ _ => false
  | .FiniteBag _ _ => false
  | .BagAdd _ _ => false
  | .MultiplicityInBag _ _ => false
  | .BagIntersection _ _ => false
  | .BagUnion _ _ => false
  | .BagDifference _ _ => false
  | .FiniteMap _ _ _ _ => false
  | .MapApply _ _ => false
  | .MapUpdated _ _ _ => false
  | .MapMerge _ _ _ => false
  | _ => false

/-- `inScope` of each expression. -/
def inScopeL (X : List Id) : List Expr → Bool
  | [] => true
  | e :: es => inScope X e && inScopeL X es
end

/-- The variables of `X` have the values in `vs'` that they have in `vs`. -/
def Agree (X : List Id) (vs vs' : List Binding) : Prop :=
  ∀ x ∈ X, Sim (lookup_var vs x) (lookup_var vs' x)

/-- The names that bindings bind. -/
def bkeys : List Binding → List Id
  | [] => []
  | .Binding x _ :: bs => x :: bkeys bs

theorem bind_all_keys : ∀ {ids : List Id} {xs : List Value} {bs : List Binding},
    bind_all ids xs = .Ok bs → bkeys bs = ids
  | [], [], bs, h => by simp [bind_all] at h; subst h; rfl
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | x :: ids, v :: xs, bs, h => by
    simp only [bind_all] at h
    split at h
    · next bs' hb =>
      cases h
      simp only [bkeys, bind_all_keys hb]
    · cases h
    · cases h

theorem lookup_append_eq {X : List Id} {vs vs' : List Binding}
    (hv : ∀ x ∈ X, lookup_var vs x = lookup_var vs' x) :
    ∀ bs : List Binding, ∀ x ∈ bkeys bs ++ X,
      lookup_var (append_env bs vs) x = lookup_var (append_env bs vs') x
  | [], x, hx => by simpa [append_env, bkeys] using hv x (by simpa [bkeys] using hx)
  | .Binding y w :: bs, x, hx => by
    simp only [append_env, lookup_var]
    split
    · rfl
    · next hxy =>
      refine lookup_append_eq hv bs x ?_
      simp only [bkeys, List.cons_append, List.mem_cons] at hx
      exact hx.resolve_left hxy

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int}

theorem resolve_all_nil (hO : O.Sound) (tenv : List TypeBinding) : O.resolve_all tenv [] = [] := by
  rw [hO.resolve_all]

macro "escoped_auto" : tactic => `(tactic| repeat' (first
  | exact Sim.refl _
  | (intro _ hc; cases hc; done)
  | exact hv _ (by simpa using hsc)
  | sim_step (ih _ (by omega) _ (by assumption) _ _ _ _ (by first | exact hv | exact agree_cons hv _ _))
  | sim_step (esim_bool (ih _ (by omega) _ (by assumption) _ _ _ _ hv))
  | sim_step (esim_int (ih _ (by omega) _ (by assumption) _ _ _ _ hv))
  | sim_step (esim_rm (ih _ (by omega) _ (by assumption) _ _ _ _ hv))
  | sim_step (esim_string (ih _ (by omega) _ (by assumption) _ _ _ _ hv))
  | sim_step (esim_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
      (inScopeL_mem (by assumption) ha) _ _ _ _ hv)
  | exact ih _ (by omega) _ (by assumption) _ _ _ _ (by first | exact hv | exact agree_cons hv _ _)
  | exact esim_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
      (inScopeL_mem (by assumption) ha) _ _ _ _ hv
  | exact esim_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
      (inScopeL_mem (by assumption) ha) _ _ _ _ hv
  | exact esim_construct hO _ _ _ _ _ _
  | (rw [call_nil, call_nil (tenv := tys')]; exact Sim.refl _)
  | split
  | contradiction
  | (exfalso; omega)))

/-- An expression of `inScope X` has the result in `vs'` that it has in `vs`, where the variables
of `X` have the same values. -/
theorem eval_scoped_s (hO : O.Sound) : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ X, inScope X e = true →
    ∀ tys tys' vs vs', Agree X vs vs' →
      Sim (eval_with O qa P true n (.Env tys vs) e) (eval_with O qa P true n (.Env tys' vs') e) := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs X hsc tys tys' vs vs' hv
    cases e <;> (simp at hs) <;>
      (simp only [inScope, Bool.and_eq_true, Bool.false_eq_true, List.isEmpty_iff] at hsc) <;>
      (try (casesm* _ ∧ _)) <;> (try subst_vars) <;> rw [eval_with, eval_with] <;>
      (try simp only [env_types, env_vars, env_bind, resolve_all_nil hO]) <;> escoped_auto

/-- An expression of `inScope X` has the same values in environments whose variables of `X` have
the same values, whatever their types. -/
theorem eval_with_scoped (hO : O.Sound) {X : List Id} {e : Expr} (h : inScope X e = true)
    {tys tys' : List TypeBinding} {vs vs' : List Binding}
    (hv : ∀ x ∈ X, lookup_var vs x = lookup_var vs' x) (v : Value) :
    eval_with O qa P true n (.Env tys vs) e = .Ok v ↔ eval_with O qa P true n (.Env tys' vs') e = .Ok v :=
  ⟨eval_scoped_s hO _ e (Nat.lt_succ_self _) X h tys tys' vs vs'
      (fun x hx => (hv x hx) ▸ Sim.refl _) v,
    eval_scoped_s hO _ e (Nat.lt_succ_self _) X h tys' tys vs' vs
      (fun x hx => (hv x hx) ▸ Sim.refl _) v⟩

/-- `eval_with_scoped`, with the oracle's answers. -/
theorem eval_scoped (hO : O.Sound) {X : List Id} {e : Expr} (h : inScope X e = true)
    {tys tys' : List TypeBinding} {vs vs' : List Binding}
    (hv : ∀ x ∈ X, lookup_var vs x = lookup_var vs' x) (v : Value) :
    eval O P true n (.Env tys vs) e = .Ok v ↔ eval O P true n (.Env tys' vs') e = .Ok v := by
  have := eval_with_scoped (qa := O.answer) (P := P) (n := n) hO h (tys := tys) (tys' := tys') hv v
  simpa only [eval_with_answer] using this

end

end Inox.Scoped
