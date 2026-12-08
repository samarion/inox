/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FEval
import Inox.Merged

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

theorem inScopeL_mem {X : List Id} : ∀ {es : List Expr} {a : Expr}, inScopeL X es = true → a ∈ es →
    inScope X a = true
  | e :: es, a, h, hm => by
    simp only [inScopeL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact inScopeL_mem h.2 hm

/-- The variables of `X` have the values in `vs'` that they have in `vs`. -/
def Agree (X : List Id) (vs vs' : List Binding) : Prop :=
  ∀ x ∈ X, Sim (lookup_var vs x) (lookup_var vs' x)

theorem agree_cons {X : List Id} {vs vs' : List Binding} (h : Agree X vs vs') (y : Id)
    (v : Value) : Agree (y :: X) (.Binding y v :: vs) (.Binding y v :: vs') := by
  intro x hx
  simp only [lookup_var]
  split
  · exact Sim.refl _
  · rcases List.mem_cons.mp hx with rfl | hx
    · contradiction
    · exact h x hx

section
variable {G : Id → Option (List Value → Result Value)} {O : Oracle} {P : Program} {n : Int}

theorem resolve_all_nil (hO : O.Sound) (tenv : List TypeBinding) : O.resolve_all tenv [] = [] := by
  rw [hO.resolve_all]

/-- A call without type arguments doesn't read the types of its environment. -/
theorem fcall_nil (f : Id) (tenv : List TypeBinding) (vs : List Value) :
    fcall G O P n f [] tenv vs = fcall G O P n f [] [] vs := by
  rw [fcall, fcall]
  have : ∀ ids : List Id, bind_types ids [] tenv = bind_types ids [] [] := fun ids => by
    cases ids <;> rfl
  simp only [this]

theorem fsim_bool {env env' : Env} {e : Expr}
    (h : Sim (feval G O P n env e) (feval G O P n env' e)) :
    Sim (feval_bool G O P n env e) (feval_bool G O P n env' e) := by
  rw [feval_bool, feval_bool]; sim_step h; exact Sim.refl _

theorem fsim_int {env env' : Env} {e : Expr}
    (h : Sim (feval G O P n env e) (feval G O P n env' e)) :
    Sim (feval_int G O P n env e) (feval_int G O P n env' e) := by
  rw [feval_int, feval_int]; sim_step h; exact Sim.refl _

theorem fsim_rm {env env' : Env} {e : Expr}
    (h : Sim (feval G O P n env e) (feval G O P n env' e)) :
    Sim (feval_rm G O P n env e) (feval_rm G O P n env' e) := by
  rw [feval_rm, feval_rm]; sim_step h; exact Sim.refl _

theorem fsim_string {env env' : Env} {e : Expr}
    (h : Sim (feval G O P n env e) (feval G O P n env' e)) :
    Sim (feval_string G O P n env e) (feval_string G O P n env' e) := by
  rw [feval_string, feval_string]; sim_step h; exact Sim.refl _

theorem fsim_list {env env' : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Sim (feval G O P n env a) (feval G O P n env' a)) →
      Sim (feval_list G O P n env es) (feval_list G O P n env' es)
  | [], _ => by rw [feval_list, feval_list]; exact Sim.refl _
  | e :: rest, h => by
    rw [feval_list, feval_list]
    sim_step (h e List.mem_cons_self)
    sim_step (fsim_list fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Sim.refl _

theorem fsim_and {env env' : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Sim (feval G O P n env a) (feval G O P n env' a)) →
      Sim (feval_and G O P n env es) (feval_and G O P n env' es)
  | [], _ => by rw [feval_and, feval_and]; exact Sim.refl _
  | e :: rest, h => by
    rw [feval_and, feval_and]
    sim_step (fsim_bool (h e List.mem_cons_self))
    split
    · exact fsim_and fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Sim.refl _

theorem fsim_or {env env' : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Sim (feval G O P n env a) (feval G O P n env' a)) →
      Sim (feval_or G O P n env es) (feval_or G O P n env' es)
  | [], _ => by rw [feval_or, feval_or]; exact Sim.refl _
  | e :: rest, h => by
    rw [feval_or, feval_or]
    sim_step (fsim_bool (h e List.mem_cons_self))
    split
    · exact Sim.refl _
    · exact fsim_or fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem fsim_construct (hO : O.Sound) (tys tys' : List TypeBinding) (vs vs' : List Binding)
    (c : Id) (xs : List Value) :
    Sim (fconstruct G O P n (.Env tys vs) c [] xs) (fconstruct G O P n (.Env tys' vs') c [] xs) := by
  rw [fconstruct, fconstruct]
  simp only [env_types, resolve_all_nil hO, fcall_nil]
  exact Sim.refl _

set_option hygiene false in
/-- One step of the proof of `feval_scoped`. -/
macro "scoped_auto" : tactic => `(tactic| repeat' (first
  | exact Sim.refl _
  | (intro _ hc; cases hc; done)
  | exact hv _ (by simpa using hsc)
  | sim_step (ih _ (by omega) _ (by assumption) _ _ _ _ (by first | exact hv | exact agree_cons hv _ _))
  | sim_step (fsim_bool (ih _ (by omega) _ (by assumption) _ _ _ _ hv))
  | sim_step (fsim_int (ih _ (by omega) _ (by assumption) _ _ _ _ hv))
  | sim_step (fsim_rm (ih _ (by omega) _ (by assumption) _ _ _ _ hv))
  | sim_step (fsim_string (ih _ (by omega) _ (by assumption) _ _ _ _ hv))
  | sim_step (fsim_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
      (inScopeL_mem (by assumption) ha) _ _ _ _ hv)
  | exact ih _ (by omega) _ (by assumption) _ _ _ _ (by first | exact hv | exact agree_cons hv _ _)
  | exact fsim_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
      (inScopeL_mem (by assumption) ha) _ _ _ _ hv
  | exact fsim_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
      (inScopeL_mem (by assumption) ha) _ _ _ _ hv
  | exact fsim_construct hO _ _ _ _ _ _
  | (rw [fcall_nil, fcall_nil (tenv := tys')]; exact Sim.refl _)
  | split
  | contradiction
  | (exfalso; omega)))

/-- An expression of `inScope X` has the result in `vs'` that it has in `vs`, where the variables
of `X` have the same values. -/
theorem feval_scoped_s (hO : O.Sound) : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ X, inScope X e = true →
    ∀ tys tys' vs vs', Agree X vs vs' →
      Sim (feval G O P n (.Env tys vs) e) (feval G O P n (.Env tys' vs') e) := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs X hsc tys tys' vs vs' hv
    cases e <;> (try simp at hs) <;>
      (try simp only [inScope, Bool.and_eq_true, Bool.false_eq_true, List.isEmpty_iff] at hsc) <;>
      (try (casesm* _ ∧ _)) <;> (try subst_vars) <;> rw [feval, feval] <;>
      (try simp only [env_types, env_vars, env_bind, resolve_all_nil hO]) <;> scoped_auto

/-- An expression of `inScope X` has the same values in environments whose variables of `X` have
the same values, whatever their types. -/
theorem feval_scoped (hO : O.Sound) {X : List Id} {e : Expr} (h : inScope X e = true)
    {tys tys' : List TypeBinding} {vs vs' : List Binding}
    (hv : ∀ x ∈ X, lookup_var vs x = lookup_var vs' x) (v : Value) :
    feval G O P n (.Env tys vs) e = .Ok v ↔ feval G O P n (.Env tys' vs') e = .Ok v :=
  ⟨feval_scoped_s hO _ e (Nat.lt_succ_self _) X h tys tys' vs vs'
      (fun x hx => (hv x hx) ▸ Sim.refl _) v,
    feval_scoped_s hO _ e (Nat.lt_succ_self _) X h tys' tys vs' vs
      (fun x hx => (hv x hx) ▸ Sim.refl _) v⟩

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

/-- A closure of a body of `inScope` of its parameters and `X` has the same results in
environments whose variables of `X` have the same values. -/
theorem fapply_scoped (hO : O.Sound) {ps : List Param} {X : List Id} {b : Expr}
    (h : inScope (param_ids ps ++ X) b = true) {tys tys' : List TypeBinding}
    {vs vs' : List Binding} (hv : ∀ x ∈ X, lookup_var vs x = lookup_var vs' x) (xs : List Value)
    (r : Value) :
    fapply G O P n (.ClosureV ps b (.Env tys vs)) xs = .Ok r ↔
      fapply G O P n (.ClosureV ps b (.Env tys' vs')) xs = .Ok r := by
  rw [fapply, fapply]
  split
  · exact Iff.rfl
  · split
    · next bs hb =>
      refine feval_scoped hO h (fun x hx => lookup_append_eq hv bs x ?_) r
      rw [bind_all_keys hb]; exact hx
    · exact Iff.rfl
    · exact Iff.rfl

end

end Inox.Scoped
