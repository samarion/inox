/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InlineLets
public import Inox.Joined.StepCtx
public import Inox.PropLets
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Lets that are the body of a quantifier

The body of a quantifier may be a let around another quantifier, as in `∀w. let x = f(w) in ∀z. p`.
`openBodies` puts the values of such lets in the places of their variables and leaves the lets out, for
any values. A quantifier also counts the instances of its body that get stuck, where functions are
partial. The values may not get stuck there (`letsRun`), as the body without the lets doesn't.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Closures Inox.FMono

/-- The body of the lets of `e`. -/
def letsBody : Expr → Expr
  | .Let _ _ b => letsBody b
  | e => e

mutual
/-- The positions of the bodies of the quantifiers under the connectives and lets of `e` that are lets
of propositions, the outer ones first, each where those before it are left out. -/
def letBodies : Nat → Expr → List (List Nat)
  | 0, _ => []
  | n + 1, e => match e with
    | .PropNot a => (letBodies n a).map (1 :: ·)
    | .Forall _ b =>
      if propForm b then (letBodies n b).map (2 :: ·)
      else if propForm (letsBody b) then [2] :: (letBodies n (letsBody b)).map (2 :: ·)
      else []
    | .PropAnd es | .PropOr es => letBodiesL n 1 es
    | .PropImplies a b | .PropEquals a b | .PropAssume a b =>
      (letBodies n a).map (1 :: ·) ++ (letBodies n b).map (2 :: ·)
    | .PropIf c a b =>
      (letBodies n c).map (1 :: ·) ++ (letBodies n a).map (2 :: ·) ++ (letBodies n b).map (3 :: ·)
    | .Assume _ a | .Let _ _ a => (letBodies n a).map (2 :: ·)
    | .IfExpr _ a b => (letBodies n a).map (2 :: ·) ++ (letBodies n b).map (3 :: ·)
    | _ => []
/-- The positions of `letBodies` in the operands `es`, the first of which is the operand `i`. -/
def letBodiesL : Nat → Nat → List Expr → List (List Nat)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, i, e :: es => (letBodies n e).map (i :: ·) ++ letBodiesL n (i + 1) es
end

/-- Whether `e` is a proposition under lets whose values never get stuck, with values of the variables `B`
and of the types `Γ`. -/
def letsRun (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef) :
    List (Id × Ty) → List Id → Expr → Bool
  | Γ, B, .Let x v b =>
    unstuck cs ss gt fns Γ B v && letsRun cs ss gt fns (stepLetCtx cs ss gt Γ x v) (x :: B) b
  | _, _, e => propForm e

/-- The body `e` of a quantifier, with the values of the lets that a quantifier mentions in the places of
their variables, if it is then a proposition. -/
def openBody (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef) (tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) (B : List Id) (e : Expr) : Option Expr :=
  if propForm (letsBody e) && (tot || letsRun cs ss gt fns Γ B e) then
    (some (Inox.PropLets.inlineProps (fun _ => false) ((quantLets e).contains ·) 1000
      (inlineProp (bodyFacts cs ss) (parCtx (ctxTy fns cs ss)) (stepLetCtx cs ss gt) Γ Fs e))).filter
        propForm
  else none

/-- `e` where the bodies of its quantifiers are without the lets around propositions (`openBody`). -/
def openBodies (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef) (tot : Bool)
    (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) : Expr :=
  (letBodies 1000 e).foldl (fun e p =>
    (rewriteH (bodyFacts cs ss) (parCtx (ctxTy fns cs ss)) (stepLetCtx cs ss gt) (fun _ _ => none)
      (fun _ _ _ _ => none)
      (fun Γ Fs B p e => if p.isEmpty then openBody cs ss gt fns tot Γ Fs B e else none) Γ Fs p e).getD e) e

section
variable {O : Oracle} {P : Program}

/-- A proposition under lets has no other value than one that holds it. -/
theorem letsBody_value : ∀ (e : Expr) {n : Int} {env : Env} {v : Value}, propForm (letsBody e) = true →
    feval noGraph O P n env e = .Ok v → ∃ p E, v = .PropV p E
  | e, n, env, v, hp, h => by
    unfold letsBody at hp
    split at hp
    · next x w b =>
      rw [fevalA] at h
      split at h
      · exact letsBody_value b hp h
      all_goals cases h
    · cases e <;> simp [propForm] at hp <;> (rw [fevalA] at h; cases h; exact ⟨_, _, rfl⟩)

/-- The negation of a proposition under lets, as a term, has no value. -/
theorem letsBody_not {e : Expr} (hp : propForm (letsBody e) = true) {n : Int} {env : Env} {v : Value} :
    feval noGraph O P n env (.Not e) ≠ .Ok v := by
  intro h
  simp only [fevalA, feval_boolA] at h
  cases hv : feval noGraph O P n env e with
  | Ok w => obtain ⟨p, E, rfl⟩ := letsBody_value e hp hv; rw [hv] at h; cases h
  | Stuck => rw [hv] at h; cases h
  | OutOfFuel => rw [hv] at h; cases h

theorem not_propForm_stuck {e : Expr} (hp : propForm e = true) (n : Int) (env : Env) :
    feval noGraph O P n env (.Not e) = .Stuck := by
  cases e <;> simp [propForm] at hp <;> simp only [fevalA, feval_boolA]

theorem letsRun_never (hO : O.Sound) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    (hG : ∀ e, GTSub P (gt e)) : ∀ (e : Expr) {Γ : List (Id × Ty)} {B : List Id} {env : Env},
    letsRun (pCs P) (pSs P) gt (progFuns P) Γ B e = true → CtxH O P Γ env → BoundIn B env → ∀ n : Int,
      feval noGraph O P n env e ≠ .Stuck
  | e, Γ, B, env, h, hH, hB, n => by
    unfold letsRun at h
    split at h
    · next x v b =>
      rw [Bool.and_eq_true] at h
      have hv := unstuck_never hO hG h.1 hH hB n
      rw [fevalA]
      split
      · next w hw =>
        exact letsRun_never hO hG b h.2 (stepLetCtx_hold hO hG _ _ _ _ _ _ hH hw) (boundIn_bind hB x w) n
      · next hs => exact absurd hs hv
      · intro h; cases h
    · cases e <;> simp [propForm] at h <;> (rw [fevalA]; intro h; cases h)

/-- The body without the lets holds, fails and gets stuck where the one with them does. -/
theorem openBody_refines (hO : O.Sound) (hTW : O.TypingWF P)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e)) {tot : Bool}
    (ht : tot = true → partialFns P = false) {Γ : List (Id × Ty)} {Fs : List Fact} {B : List Id}
    {e e' : Expr} (h : openBody (pCs P) (pSs P) gt (progFuns P) tot Γ Fs B e = some e') :
    (RefinesH O P (CtxH O P Γ) Fs e e' ∧ StuckH O P (CtxH O P Γ) Fs B e e') ∧
      RefinesH O P (CtxH O P Γ) Fs (.Not e) (.Not e') ∧ StuckH O P (CtxH O P Γ) Fs B (.Not e) (.Not e') := by
  unfold openBody at h
  split at h
  swap
  · cases h
  next hc =>
  obtain ⟨hp, hr⟩ := (Bool.and_eq_true _ _).mp hc
  obtain ⟨h, hp'⟩ := Option.filter_eq_some_iff.1 h
  cases h
  refine ⟨⟨?_, fun hpt fuel env _ hH hB hs => ?_⟩, fun fuel env r _ _ h => ?_,
    fun _ fuel env _ _ _ _ => ⟨fuel, not_propForm_stuck hp' fuel env⟩⟩
  · exact refinesH_trans hO (inlineProp_refines (H := CtxH O P) hO (bodyFacts_hold (P := P) hO hTW.toAnswered)
      (parCtx_hold hO hTW.toAnswered) (stepLetCtx_hold hO hG) Γ Fs e) fun fuel env r _ _ h =>
        ⟨fuel, Inox.PropLets.inlineProps_sound hO Inox.FLocal.asmC_local _ 1000 _ env r h⟩
  · rcases Bool.or_eq_true _ _ ▸ hr with hr | hr
    · rw [ht hr] at hpt; cases hpt
    · exact absurd hs (letsRun_never hO hG e hr hH hB fuel)
  · rw [ftruthA_leaf _ _ _ _ _ _ rfl] at h
    cases hv : feval noGraph O P fuel env (.Not e) with
    | Ok v => exact absurd hv (letsBody_not hp)
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h

/-- The constraint without the lets in the bodies of quantifiers holds and fails where it does. -/
theorem openBodies_refines (hO : O.Sound) (hTW : O.TypingWF P)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e)) {tot : Bool}
    (ht : tot = true → partialFns P = false) (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) :
    RefinesH O P (CtxH O P Γ) Fs e (openBodies (pCs P) (pSs P) gt (progFuns P) tot Γ Fs e) := by
  unfold openBodies
  generalize letBodies 1000 e = ps
  induction ps generalizing e with
  | nil => exact refinesH_of refinesT_refl
  | cons p ps ih =>
    refine refinesH_trans hO ?_ (ih _)
    dsimp only
    cases h : rewriteH (bodyFacts (pCs P) (pSs P)) (parCtx (ctxTy (progFuns P) (pCs P) (pSs P)))
      (stepLetCtx (pCs P) (pSs P) gt) (fun _ _ => none) (fun _ _ _ _ => none)
      (fun Γ Fs B p e => if p.isEmpty then openBody (pCs P) (pSs P) gt (progFuns P) tot Γ Fs B e else none)
      Γ Fs p e with
    | none => exact refinesH_of refinesT_refl
    | some e' =>
      refine rewriteH_refines (H := CtxH O P) hO (bodyFacts_hold (P := P) hO hTW.toAnswered)
        (parCtx_hold hO hTW.toAnswered) (stepLetCtx_hold hO hG) (fun _ _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => ?_) _ _ _ _ _ h
      split at h
      · exact openBody_refines hO hTW hG ht h
      · cases h

end

end Inox.Joined
