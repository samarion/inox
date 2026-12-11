/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Up

/-!
# Pure predicates on integers

The predicates of refinements of the integers that are pure (`pureKind`), which have a value at
each integer in each evaluator, and what a guard of a quantifier over a chain of refinements may
lower them to (`predGuard`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
/-- The kind of the values of a predicate of `PureExpr` on the integer `y`: `some true` where they
are Booleans, `some false` where they are integers, and `none` where they may be neither. -/
def pureKind (y : Id) : Expr → Option Bool
  | .Variable z => if z == y then some false else none
  | .IntegerLiteral _ => some false
  | .BooleanLiteral _ => some true
  | .Plus a b | .Minus a b =>
    if pureKind y a == some false && pureKind y b == some false then some false else none
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    if pureKind y a == some false && pureKind y b == some false then some true else none
  | .Equals a b =>
    if pureKind y a == some false && pureKind y b == some false then some true else none
  | .Not a => if pureKind y a == some true then some true else none
  | _ => none

/-- What the predicate `p` of a refinement of the integers by its variable `y` is lowered to under
the path of the refinements it refines, if it is of a kind whose value is known: `p` itself, where
it is a Boolean of `pureKind`, and `(ite q b false)` where it assumes a Boolean `q` of `pureKind`
before a Boolean `b` of `pureKind`, `(assume q b)`, which then has the value of `b`. -/
def predGuard (y : Id) (p : Expr) : Option Expr :=
  if pureKind y p == some true then some p else match p with
    | .Assume q b => if pureKind y q == some true && pureKind y b == some true then
        some (.IfExpr q b (.BooleanLiteral false)) else none
    | _ => none

/-- The refinements of a chain of refinements of the integers, innermost first. -/
def refChain : Ty → Option (List (Id × Expr))
  | .IntegerType => some []
  | .RefinementType y t p => (refChain t).map (· ++ [(y, p)])
  | _ => none

/-- Whether `e` is the literal `true`. -/
def isTrueLit : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

theorem isTrueLit_eq {e : Expr} (h : isTrueLit e = true) : e = .BooleanLiteral true := by
  unfold isTrueLit at h; split at h <;> first | rfl | cases h

/-- The conjuncts of a conjunction. -/
def chainAnds : Expr → List Expr
  | .And gs => gs
  | _ => []

/-- What the predicates of the refinements `rs` are lowered to, given the guard `g` of the
quantifier: `g` itself for one refinement, and the conjuncts of `g` otherwise. -/
def chainGuards {α : Type} (rs : List α) (g : Expr) : List Expr :=
  if rs.length = 1 then [g] else chainAnds g

/-- A predicate of `pureKind` on an integer has a value of its kind. -/
theorem pureKind_eval {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {env : Env} {y : Id}
    {i : Int} (hy : lookup_var (env_vars env) y = .Ok (.IntV i)) :
    ∀ (e : Expr) (κ : Bool), pureKind y e = some κ → ∃ w, feval G O P fuel env e = .Ok w ∧
      (κ = true → ∃ c, w = .BoolV c) ∧ (κ = false → ∃ j, w = .IntV j)
  | e, κ, h => by
    cases e with
    | Variable z =>
      simp only [pureKind] at h
      split at h
      · next hz =>
        cases h
        simp only [beq_iff_eq] at hz
        subst hz
        exact ⟨_, by simp only [fevalA, hy], by simp, fun _ => ⟨i, rfl⟩⟩
      · cases h
    | IntegerLiteral n =>
      simp only [pureKind, Option.some.injEq] at h
      subst h
      exact ⟨_, by simp only [fevalA], by simp, fun _ => ⟨n, rfl⟩⟩
    | BooleanLiteral b =>
      simp only [pureKind, Option.some.injEq] at h
      subst h
      exact ⟨_, by simp only [fevalA], fun _ => ⟨b, rfl⟩, by simp⟩
    | Plus a b | Minus a b =>
      simp only [pureKind] at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨wa, ha, -, ha'⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy a false hc.1
        obtain ⟨wb, hb, -, hb'⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy b false hc.2
        obtain ⟨j1, rfl⟩ := ha' rfl
        obtain ⟨j2, rfl⟩ := hb' rfl
        exact ⟨_, by simp only [fevalA, ha, hb]; rfl, by simp, fun _ => ⟨_, rfl⟩⟩
      · cases h
    | LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
      simp only [pureKind] at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨wa, ha, -, ha'⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy a false hc.1
        obtain ⟨wb, hb, -, hb'⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy b false hc.2
        obtain ⟨j1, rfl⟩ := ha' rfl
        obtain ⟨j2, rfl⟩ := hb' rfl
        exact ⟨_, by simp only [fevalA, ha, hb]; rfl, fun _ => ⟨_, rfl⟩, by simp⟩
      · cases h
    | Equals a b =>
      simp only [pureKind] at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨wa, ha, -, ha'⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy a false hc.1
        obtain ⟨wb, hb, -, hb'⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy b false hc.2
        obtain ⟨j1, rfl⟩ := ha' rfl
        obtain ⟨j2, rfl⟩ := hb' rfl
        obtain ⟨c, hc⟩ : ∃ c, O.value_eq P fuel (.IntV j1) (.IntV j2) = .Ok c := by
          rw [hO.value_eq]; simp
        exact ⟨.BoolV c, by simp only [fevalA, ha, hb, hc], fun _ => ⟨_, rfl⟩, by simp⟩
      · cases h
    | Not a =>
      simp only [pureKind] at h
      split at h
      · next hc =>
        cases h
        simp only [beq_iff_eq] at hc
        obtain ⟨wa, ha, ha', -⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy a true hc
        obtain ⟨c, rfl⟩ := ha' rfl
        exact ⟨.BoolV (!c), by simp [fevalA, feval_boolA, ha], fun _ => ⟨_, rfl⟩, by simp⟩
      · cases h
    | _ => simp [pureKind] at h

/-- What `predGuard` lowers a predicate to has a Boolean value, which is true only where the
predicate is. -/
theorem predGuard_eval {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {env : Env} {y : Id} {i : Int} (hy : lookup_var (env_vars env) y = .Ok (.IntV i)) {p E : Expr}
    (h : predGuard y p = some E) :
    ∃ c, feval G O P fuel env E = .Ok (.BoolV c) ∧
      (c = true → feval G O P fuel env p = .Ok (.BoolV true)) := by
  unfold predGuard at h
  by_cases hk : pureKind y p = some true
  · simp only [hk, BEq.rfl, ite_true, Option.some.injEq] at h
    cases h
    obtain ⟨w, hw, hwb, -⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy p true hk
    obtain ⟨c, rfl⟩ := hwb rfl
    exact ⟨c, hw, fun hc => hc ▸ hw⟩
  · have hk' : (pureKind y p == some true) = false := by simpa using hk
    simp only [hk', Bool.false_eq_true, ite_false] at h
    cases p with
    | Assume q b =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      split at h
      · next hk2 =>
        cases h
        obtain ⟨wq, hq, hqb, -⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy q true hk2.1
        obtain ⟨wb, hb, hbb, -⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy b true hk2.2
        obtain ⟨cq, rfl⟩ := hqb rfl
        obtain ⟨cb, rfl⟩ := hbb rfl
        cases cq with
        | true =>
          refine ⟨cb, ?_, fun hc => ?_⟩
          · simp [fevalA, feval_boolA, hq, hb]
          · subst hc; simp [fevalA, feval_boolA, hq, hb]
        | false =>
          exact ⟨false, by simp [fevalA, feval_boolA, hq], by simp⟩
      · cases h
    | _ => cases h

/-- Where a predicate that `predGuard` lowers holds, what it lowers it to is true. -/
theorem predGuard_true {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {env : Env} {y : Id} {i : Int} (hy : lookup_var (env_vars env) y = .Ok (.IntV i)) {p E : Expr}
    (h : predGuard y p = some E) {w : Value} (hw : feval G O P fuel env p = .Ok w)
    (hv : value_holds O P w = true) :
    feval G O P fuel env E = .Ok (.BoolV true) := by
  unfold predGuard at h
  by_cases hk : pureKind y p = some true
  · simp only [hk, BEq.rfl, ite_true, Option.some.injEq] at h
    cases h
    obtain ⟨w', hw', hwb, -⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy p true hk
    obtain ⟨c, rfl⟩ := hwb rfl
    rw [hw] at hw'
    cases hw'
    simp only [value_holds] at hv
    subst hv
    exact hw
  · have hk' : (pureKind y p == some true) = false := by simpa using hk
    simp only [hk', Bool.false_eq_true, ite_false] at h
    cases p with
    | Assume q b =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      split at h
      · next hk2 =>
        cases h
        obtain ⟨wq, hq, hqb, -⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy q true hk2.1
        obtain ⟨wb, hb, hbb, -⟩ := pureKind_eval (G := G) (O := O) hO (P := P) (fuel := fuel) hy b true hk2.2
        obtain ⟨cq, rfl⟩ := hqb rfl
        obtain ⟨cb, rfl⟩ := hbb rfl
        cases cq with
        | false => simp [fevalA, feval_boolA, hq] at hw
        | true =>
          simp [fevalA, feval_boolA, hq, hb] at hw
          subst hw
          simp only [value_holds] at hv
          subst hv
          simp [fevalA, feval_boolA, hq, hb]
      · cases h
    | _ => cases h

end Inox.Joined
