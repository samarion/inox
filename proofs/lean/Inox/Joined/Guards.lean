/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Witnesses

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

/-! ## Guards of the domains of quantifiers

Inox guards the body of the source of an axiom by the typing of its domain, as it guards the
instances of its quantification template, and the reading of the source reads the typing of a
refinement of the integers as its predicate. `refGuardOk` checks that such a guard is what the
refinements of the parameter are lowered to; `refChain_has` and `refGuard_eval` show that where
it holds, the parameter is of its type. -/

/-- The integer that `e` is where the variable `y` is `i`: a literal, or `y`. -/
def gTerm (y : Id) (i : Int) : Expr → Option Int
  | .Variable z => if z = y then some i else none
  | .IntegerLiteral n => some n
  | _ => none

/-- The Boolean that `e` is where the variable `y` is the integer `i`, where it is a literal or a
comparison of literals and `y`: what a refinement of the integers of a domain may be that
evaluates wherever its variable has a value. -/
def gPred (y : Id) (i : Int) : Expr → Option Bool
  | .BooleanLiteral b => some b
  | .LessThan a b => do pure (decide ((← gTerm y i a) < (← gTerm y i b)))
  | .GreaterThan a b => do pure (decide ((← gTerm y i b) < (← gTerm y i a)))
  | .LessEquals a b => do pure (decide ((← gTerm y i a) ≤ (← gTerm y i b)))
  | .GreaterEquals a b => do pure (decide ((← gTerm y i b) ≤ (← gTerm y i a)))
  | _ => none

theorem gTerm_isSome {y : Id} {i j : Int} (e : Expr) :
    (gTerm y i e).isSome = (gTerm y j e).isSome := by
  unfold gTerm
  split
  · next z => by_cases hz : z = y <;> simp [hz]
  · rfl
  · rfl

theorem gPred_some {y : Id} {i j : Int} (e : Expr) (h : (gPred y i e).isSome = true) :
    (gPred y j e).isSome = true := by
  unfold gPred at h ⊢
  split
  · rfl
  all_goals try (simp at h; done)
  all_goals
    rename_i a b
    have ha := gTerm_isSome (y := y) (i := i) (j := j) a
    have hb := gTerm_isSome (y := y) (i := i) (j := j) b
    cases h1 : gTerm y i a <;> cases h2 : gTerm y i b <;> simp [h1, h2] at h ha hb <;>
      cases h3 : gTerm y j a <;> cases h4 : gTerm y j b <;> simp_all

theorem gTerm_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {E : Env} {y : Id}
    {i : Int} (e : Expr) {u : Int} (h : gTerm y i e = some u) :
    feval G O P fuel (env_bind E y (.IntV i)) e = .Ok (.IntV u) := by
  unfold gTerm at h
  split at h
  · next z =>
    by_cases hz : z = y
    · subst hz
      simp only [if_true, Option.some.injEq] at h
      subst h
      cases E; simp [fevalA, env_bind, env_vars, lookup_var]
    · simp [hz] at h
  · cases h; simp only [fevalA]
  · cases h

theorem gPred_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {E : Env} {y : Id}
    {i : Int} (e : Expr) {c : Bool} (h : gPred y i e = some c) :
    feval G O P fuel (env_bind E y (.IntV i)) e = .Ok (.BoolV c) := by
  unfold gPred at h
  split at h
  · cases h; simp only [fevalA]
  all_goals try (cases h; done)
  all_goals
    rename_i a b
    cases ha : gTerm y i a <;> cases hb : gTerm y i b <;> simp [ha, hb] at h
    subst h
    simp only [fevalA, gTerm_eval a ha, gTerm_eval b hb, arith_lt, arith_le]
  all_goals (congr 2; simp only [← decide_not, Int.not_lt])

/-- The refinements of the integers that `T` is, innermost first, if it is one, with their
variables. -/
def refChain : Ty → Option (List (Id × Expr))
  | .IntegerType => some []
  | .RefinementType y U p => (refChain U).map (· ++ [(y, p)])
  | _ => none

/-- The refinements of `refChain`, of the parameter `x`, as `Inox` states them: their
conjunction. -/
def refGuard (x : Id) (ys : List (Id × Expr)) : Expr :=
  match ys.map fun (y, p) => Expr.Let y (.Variable x) p with
  | [g] => g
  | gs => .And gs

/-- An integer that the refinements of `refChain` hold of has their type. -/
theorem refChain_has {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env}
    {i : Int} :
    ∀ (T : Ty) {ys : List (Id × Expr)}, refChain T = some ys →
      (∀ y p, (y, p) ∈ ys → gPred y i p = some true) →
      O.has_type P env (.IntV i) T = true
  | .IntegerType, _, _, _ => by (rw [hO.has_type] <;> try (first | twf | rfl))
  | .RefinementType y U p, ys, h, hp => by
    simp only [refChain, Option.map_eq_some_iff] at h
    obtain ⟨zs, hz, rfl⟩ := h
    have hU := refChain_has hO hTW (env := env) U hz fun z q hq => hp z q (by simp [hq])
    (rw [hO.has_type] <;> try (first | twf | rfl))
    simp only [Bool.and_eq_true]
    refine ⟨hU, ?_⟩
    (rw [hO.holds] <;> try exact hO.wf_refinement_holds' (hTW _ _ _) hU)
    simp only [decide_eq_true_eq]
    refine ⟨0, .BoolV true, ?_⟩
    have := gPred_eval (G := noGraph) (O := O) (P := P) (fuel := 0) (E := env) p (hp y p (by simp))
    simp [Inox.FMono.feval_sound this, value_holds]
  | .BooleanType, _, h, _ | .UnitType, _, h, _ | .CharType, _, h, _ | .RealType, _, h, _
  | .StringType, _, h, _ | .BVType _ _, _, h, _ | .FPType _ _, _, h, _
  | .RoundingModeType, _, h, _ | .TypeParameter _, _, h, _ | .TupleType _, _, h, _
  | .SetType _, _, h, _ | .BagType _, _, h, _ | .MapType _ _, _, h, _
  | .FunctionType _ _, _, h, _ | .ADTType _ _, _, h, _ | .PropType, _, h, _
  | .PiType _ _, _, h, _ | .SigmaType _ _, _, h, _ => by simp [refChain] at h

theorem refGuards_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {E : Env} {x : Id}
    {i : Int} (hx : lookup_var (env_vars E) x = .Ok (.IntV i)) :
    ∀ (ys : List (Id × Expr)), (∀ y p, (y, p) ∈ ys → (gPred y 0 p).isSome = true) →
      ∃ c, feval_and G O P fuel E (ys.map fun (y, p) => Expr.Let y (.Variable x) p) =
        .Ok (.BoolV c) ∧ (c = true → ∀ y p, (y, p) ∈ ys → gPred y i p = some true)
  | [], _ => ⟨true, by rw [List.map_nil, feval_andA], fun _ _ _ h => by simp at h⟩
  | (y, p) :: ys, hs => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (gPred_some (j := i) p (hs y p (by simp)))
    have hl : feval G O P fuel E (.Let y (.Variable x) p) = .Ok (.BoolV d) := by
      simp [fevalA, hx, gPred_eval p hd]
    obtain ⟨c, hc, hci⟩ := refGuards_eval (G := G) (O := O) (P := P) (fuel := fuel) hx ys
      fun z q hq => hs z q (by simp [hq])
    cases d with
    | false =>
      refine ⟨false, ?_, fun h => by cases h⟩
      simp only [List.map_cons]
      rw [feval_andA]
      simp [feval_boolA, hl]
    | true =>
      refine ⟨c, ?_, fun h z q hq => ?_⟩
      · simp only [List.map_cons]
        rw [feval_andA]
        simp [feval_boolA, hl, hc]
      · simp only [List.mem_cons, Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩ | hq
        · exact hd
        · exact hci h z q hq

theorem refGuard_eval {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {E : Env} {x : Id}
    {i : Int} (hx : lookup_var (env_vars E) x = .Ok (.IntV i)) (ys : List (Id × Expr))
    (hs : ∀ y p, (y, p) ∈ ys → (gPred y 0 p).isSome = true) :
    ∃ c, feval G O P fuel E (refGuard x ys) = .Ok (.BoolV c) ∧
      (c = true → ∀ y p, (y, p) ∈ ys → gPred y i p = some true) := by
  obtain ⟨c, hc, hci⟩ := refGuards_eval (G := G) (O := O) (P := P) (fuel := fuel) hx ys hs
  unfold refGuard
  split
  · next g hg =>
    match ys, hg with
    | [(y, p)], hg =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hg
      subst hg
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (gPred_some (j := i) p (hs y p (by simp)))
      have hl : feval G O P fuel E (.Let y (.Variable x) p) = .Ok (.BoolV d) := by
        simp [fevalA, hx, gPred_eval p hd]
      refine ⟨d, hl, fun h z q hq => ?_⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      subst h; exact hd
  · exact ⟨c, by simp only [fevalA]; exact hc, hci⟩

/-- Whether the parameter `x` of the type `T` of a quantifier of the input is of refinements of
the integers of `gPred`, whose conjunction is lowered to `g'`, as Inox guards the body of the
source of the quantifier by the refinements of its domain. -/
def refGuardOk (S : LSig) (Γ : Id → Option (Expr × LK)) (x : Id) (T : Ty) (g' : Expr) : Bool :=
  match refChain T with
  | some ys => !ys.isEmpty && ys.all (fun (y, p) => (gPred y 0 p).isSome) &&
      lowersCheck S 1000 Γ (refGuard x ys) g' .any
  | none => false

end Inox.Joined
