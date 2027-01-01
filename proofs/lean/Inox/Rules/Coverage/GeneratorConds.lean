/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach
public import Inox.Sources.ReadBack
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
# The calls in the conditions of assumptions are reached

The term of the equation of a function has no assumptions (`plainOf`), so that `Reach` has no case for the
calls that the generator meets in the conditions of assumptions (`WithinA.cond`). The check finds these calls
on the expression of the body instead (`condReached`, `assumesCall`). This module links the two: where the
term that the generator walks is the marked translation of an expression (`trM`, as Inox prints it), a call
at a place that goes through the condition of an assumption (`WithinA L true`), under literals that give the
conditions of `L` their values (`red`), is one that `assumesCall` finds on the expression
(`goesW_of_withinA`).

- `plainOf_trM`: the plain form of the marked translation is the translation (`tr`), for an expression
  without `let`s.
- `goesW_of_withinA`: by induction on the typing of the expression, each place of its marked translation is one
  of the expression that `goesW` goes through, with the conditions of the path read through `tr`.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge Inox.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable [FunTyping] [FunCodes]

/-! ## Terms without places in the conditions of assumptions -/

theorem free_iff {q : SmtTerm → Prop} {t : SmtTerm} :
    Free q t ↔ ¬ q t ∧ (∀ a ∈ argsOf t, Free q a) ∧ (∀ b ∈ bodiesOf t, Free q b) :=
  ⟨fun h => ⟨h.not, h.args, h.bodies⟩, fun h => .mk h.1 h.2.1 h.2.2⟩

/-- A path into the condition of an assumption goes through an argument of a term that has no rule of its own,
no mark and is no assumption. -/
theorem WithinA.op_inv {L : List (SmtTerm × Bool)} {top : Bool} {t s : SmtTerm} (ho : ownRule t = false)
    (hm : markOf t = none) (h : WithinA L true top t s) : ∃ a ∈ argsOf t, WithinA L true true a s := by
  cases h with
  | mark hm' _ => rw [hm] at hm'; cases hm'
  | op ha h => exact ⟨_, entered_sub_argsOf ha, h⟩
  | cond hc _ => rw [Sites.markOf_of_assumeOf hc] at hm; cases hm
  | fn => simp [ownRule] at ho
  | arg => simp [ownRule] at ho
  | iteCond => simp [ownRule] at ho
  | iteThen => simp [ownRule] at ho
  | iteElse => simp [ownRule] at ho
  | andL => simp [ownRule] at ho
  | andR => simp [ownRule] at ho
  | orL => simp [ownRule] at ho
  | orR => simp [ownRule] at ho
  | impL => simp [ownRule] at ho
  | impR => simp [ownRule] at ho

/-- No path into the condition of an assumption starts at a term without arguments. -/
theorem WithinA.leaf {L : List (SmtTerm × Bool)} {top : Bool} {t s : SmtTerm} (ha : argsOf t = [])
    (h : WithinA L true top t s) : False := by
  cases h with
  | mark hm _ => have := markOf_mem_argsOf hm; rw [ha] at this; cases this
  | op he _ => have := entered_sub_argsOf he; rw [ha] at this; cases this
  | cond hc _ => have := markOf_mem_argsOf (Sites.markOf_of_assumeOf hc); rw [ha] at this; cases this
  | _ => simp [argsOf] at ha

/-- A path into the condition of an assumption in an application of a head without arguments goes into one of
the arguments. -/
theorem WithinA.spine_inv {L : List (SmtTerm × Bool)} {h s : SmtTerm} (hh : argsOf h = []) :
    ∀ (ts : List SmtTerm) {top : Bool}, WithinA L true top (Bridge.spine h ts) s → ∃ t ∈ ts, WithinA L true true t s := by
  intro ts
  induction ts using List.reverseRecOn with
  | nil => intro top hw; exact (WithinA.leaf hh hw).elim
  | append_singleton ts t ih =>
    intro top hw
    rw [spine_append] at hw
    cases hw with
    | fn hw => obtain ⟨u, hu, hw⟩ := ih hw; exact ⟨u, List.mem_append_left _ hu, hw⟩
    | arg hw => exact ⟨t, List.mem_append_right _ (List.mem_singleton_self _), hw⟩
    | mark hm _ => simp [markOf] at hm
    | op he _ => simp [entered, ownRule] at he
    | cond hc _ => simp [assumeOf] at hc

/-- A path into the condition of an assumption in a conjunction `andT ts` goes into one of its operands, past
those before it, which hold. -/
theorem WithinA.andT_inv {L : List (SmtTerm × Bool)} {s : SmtTerm} :
    ∀ (ts : List SmtTerm) {top : Bool}, WithinA L true top (andT ts) s →
      ∃ i, ∃ hi : i < ts.length, (∀ j (hj : j < i), (ts[j]'(by omega), true) ∈ L) ∧ WithinA L true true ts[i] s
  | [], _, hw => (WithinA.leaf (by simp [andT, argsOf]) hw).elim
  | t :: ts, _, hw => by
    simp only [andT] at hw
    cases hw with
    | andL hw => exact ⟨0, by simp, fun j hj => by omega, hw⟩
    | andR hx hw =>
      obtain ⟨i, hi, hj, hw⟩ := WithinA.andT_inv ts hw
      refine ⟨i + 1, by simp; omega, fun j hj' => ?_, by simpa using hw⟩
      rcases j with _ | j
      · simpa using hx
      · simpa using hj j (by omega)
    | mark hm _ => simp [markOf] at hm
    | op he _ => simp [entered, ownRule] at he
    | cond hc _ => simp [assumeOf] at hc

/-- `andT_inv` for a disjunction `orT ts`, past the operands before, which don't hold. -/
theorem WithinA.orT_inv {L : List (SmtTerm × Bool)} {s : SmtTerm} :
    ∀ (ts : List SmtTerm) {top : Bool}, WithinA L true top (orT ts) s →
      ∃ i, ∃ hi : i < ts.length, (∀ j (hj : j < i), (ts[j]'(by omega), false) ∈ L) ∧ WithinA L true true ts[i] s
  | [], _, hw => (WithinA.leaf (by simp [orT, argsOf]) hw).elim
  | t :: ts, _, hw => by
    simp only [orT] at hw
    cases hw with
    | orL hw => exact ⟨0, by simp, fun j hj => by omega, hw⟩
    | orR hx hw =>
      obtain ⟨i, hi, hj, hw⟩ := WithinA.orT_inv ts hw
      refine ⟨i + 1, by simp; omega, fun j hj' => ?_, by simpa using hw⟩
      rcases j with _ | j
      · simpa using hx
      · simpa using hj j (by omega)
    | mark hm _ => simp [markOf] at hm
    | op he _ => simp [entered, ownRule] at he
    | cond hc _ => simp [assumeOf] at hc


/-! ## The plain form of the marked translation -/

mutual
/-- `e` has no assumption and no `let`: its marked translation is its translation (`trM_eq_tr`). -/
def noMarkE : Expr → Bool
  | .Assume _ _ | .PropAssume _ _ | .Let _ _ _ => false
  | .IfExpr a b c | .PropIf a b c | .SubString a b c | .MapUpdated a b c =>
    noMarkE a && noMarkE b && noMarkE c
  | .And es | .Or es | .PropAnd es | .PropOr es | .Tuple es | .FiniteSet es _
  | .FunctionInvocation _ _ es | .ADT _ _ es => noMarksE es
  | .Application f es => noMarkE f && noMarksE es
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .IntToBV _ _ a | .StringLength a
  | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ | .PropNot a | .Forall _ a => noMarkE a
  | .Implies a b | .Equals a b | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b
  | .Modulo a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .StringConcat a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b
  | .SetIntersection a b | .SetDifference a b | .MapApply a b | .PropImplies a b | .PropEquals a b =>
    noMarkE a && noMarkE b
  | _ => true
/-- `noMarkE` of each expression. -/
def noMarksE : List Expr → Bool
  | [] => true
  | e :: es => noMarkE e && noMarksE es
end

mutual
/-- `e` has no `let`, and the bodies of its quantifiers have no assumption (`noMarkE`): the plain form of its
marked translation is its translation (`plainOf_trM`). -/
def plainE : Expr → Bool
  | .Let _ _ _ => false
  | .Assume a b => plainE a && plainE b
  | .PropAssume _ b => plainE b
  | .Forall _ a => noMarkE a && plainE a
  | .IfExpr a b c | .PropIf a b c | .SubString a b c | .MapUpdated a b c =>
    plainE a && plainE b && plainE c
  | .And es | .Or es | .PropAnd es | .PropOr es | .Tuple es | .FiniteSet es _
  | .FunctionInvocation _ _ es | .ADT _ _ es => plainsE es
  | .Application f es => plainE f && plainsE es
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .IntToBV _ _ a | .StringLength a
  | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ | .PropNot a => plainE a
  | .Implies a b | .Equals a b | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b
  | .Modulo a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .StringConcat a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b
  | .SetIntersection a b | .SetDifference a b | .MapApply a b | .PropImplies a b | .PropEquals a b =>
    plainE a && plainE b
  | _ => true
/-- `plainE` of each expression. -/
def plainsE : List Expr → Bool
  | [] => true
  | e :: es => plainE e && plainsE es
end

theorem noMarksE_iff : ∀ {es : List Expr}, noMarksE es = true ↔ ∀ e ∈ es, noMarkE e = true
  | [] => by simp [noMarksE]
  | e :: es => by simp [noMarksE, noMarksE_iff (es := es)]

theorem plainsE_iff : ∀ {es : List Expr}, plainsE es = true ↔ ∀ e ∈ es, plainE e = true
  | [] => by simp [plainsE]
  | e :: es => by simp [plainsE, plainsE_iff (es := es)]

variable {D : List Data} {S : List Sig}

theorem sizeOf_mem_lt {es : List Expr} {n : Nat} (h : sizeOf es < n) : ∀ a ∈ es, sizeOf a < n :=
  fun _ ha => Nat.lt_trans (List.sizeOf_lt_of_mem ha) h

set_option hygiene false in
/-- The discharger of `tm_tac` and `pl_tac`: the operands are smaller, and of the fragment. -/
macro "sz_disch" : tactic => `(tactic| first
  | rfl
  | assumption
  | (simp <;> omega)
  | (apply sizeOf_mem_lt; simp <;> omega)
  | fail "sz_disch")

set_option hygiene false in
/-- A case of `trM_eq_tr`: the translations of the operands are the same. -/
macro "tm_tac" : tactic => `(tactic| (
  simp only [noMarkE, Bool.and_eq_true, Bool.false_eq_true] at h
  all_goals (try casesm* _ ∧ _)
  all_goals simp only [trM, tr, trsM_eq, trs_eq]
  all_goals (try split_ifs)
  all_goals (try simp (disch := sz_disch) only [ih, ihl])
  all_goals (try rfl)))

/-- The marked translation of an expression without assumptions and `let`s is its translation. -/
theorem trM_eq_tr : ∀ (n : Nat) (e : Expr), sizeOf e < n → noMarkE e = true →
    ∀ Γ, trM D S Γ e = tr D S Γ e
  | 0, _, hs, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, e, hs, h, Γ => by
    have ih : ∀ a Γ, sizeOf a < sizeOf e → noMarkE a = true → trM D S Γ a = tr D S Γ a :=
      fun a Γ ha h' => trM_eq_tr n a (by omega) h' Γ
    have ihl : ∀ es Γ, (∀ a ∈ es, sizeOf a < sizeOf e) → noMarksE es = true →
        es.map (trM D S Γ) = es.map (tr D S Γ) := fun es Γ hs h' =>
      List.map_congr_left fun a ha => ih a Γ (hs a ha) (noMarksE_iff.1 h' a ha)
    cases e <;> tm_tac

theorem markOf_none_of_not_ite {t : SmtTerm} (h : ∀ c a b, t ≠ .ite c a b) : markOf t = none := by
  unfold markOf; split
  · exact absurd rfl (h _ _ _)
  · exact absurd rfl (h _ _ _)
  · rfl

theorem plainOf_lit (k : Int) : plainOf (lit k) = lit k := by
  unfold lit; split
  · rw [plainOf_none rfl]; rfl
  · rw [plainOf_none rfl]; simp only [argsOf, withArgsOf, List.map, List.getD_cons_zero]
    rw [plainOf_none rfl]; rfl

theorem markOf_ite_none {c a b : SmtTerm} (hc : ∀ x y, c ≠ .xor x y) : markOf (.ite c a b) = none := by
  cases c <;> simp [markOf]
  all_goals exact absurd rfl (hc _ _)

theorem spine_not_xor {h : SmtTerm} (hh : ∀ x y, h ≠ .xor x y) (ts : List SmtTerm) :
    ∀ x y, Bridge.spine h ts ≠ .xor x y := by
  rcases spine_cases h ts with e | ⟨f, a, e⟩ <;> rw [e]
  · exact hh
  · intro x y; simp

theorem andT_not_xor (ts : List SmtTerm) : ∀ x y, andT ts ≠ .xor x y := by
  cases ts <;> simp [andT]

theorem orT_not_xor (ts : List SmtTerm) : ∀ x y, orT ts ≠ .xor x y := by
  cases ts <;> simp [orT]

/-- No marked translation is an exclusive or: the condition of an `ite` that it makes is no mark. -/
theorem trM_not_xor (Γ : List (Id × Ty)) (e : Expr) : ∀ x y, trM D S Γ e ≠ .xor x y := by
  cases e <;> simp only [trM] <;> (try split_ifs) <;> (try split) <;> (try split)
  all_goals first
    | exact trM_not_xor _ _
    | (intro x y; simp [substSmt, markB]; done)
    | (simp [keepLet] at *; done)
    | exact spine_not_xor (by simp) _
    | exact andT_not_xor _
    | exact orT_not_xor _
    | (intro x y; simp; done)
termination_by sizeOf e

theorem plainOf_asm (c b b' : SmtTerm) : plainOf (.ite (.xor c (.Boolean false)) b b') = plainOf b :=
  plainOf_mark (by simp [markOf])

theorem plainOf_spine : ∀ (h : SmtTerm) (ts : List SmtTerm),
    plainOf (Bridge.spine h ts) = Bridge.spine (plainOf h) (ts.map plainOf)
  | h, [] => rfl
  | h, t :: ts => by simp only [Bridge.spine, List.map_cons, plainOf_spine (.Apply h t) ts, plainOf_apply]

theorem plainOf_andT : ∀ ts : List SmtTerm, plainOf (andT ts) = andT (ts.map plainOf)
  | [] => by rw [plainOf_none rfl]; rfl
  | t :: ts => by rw [andT, plainOf_none rfl]; simp [argsOf, withArgsOf, plainOf_andT ts, andT]

theorem plainOf_orT : ∀ ts : List SmtTerm, plainOf (orT ts) = orT (ts.map plainOf)
  | [] => by rw [plainOf_none rfl]; rfl
  | t :: ts => by rw [orT, plainOf_none rfl]; simp [argsOf, withArgsOf, plainOf_orT ts, orT]

theorem plainOf_exs_cons (k : native_String × SmtType) (ks : List (native_String × SmtType)) (t : SmtTerm) :
    plainOf (exs (k :: ks) t) = exs (k :: ks) t := by
  rw [exs, plainOf_none rfl]; rfl

set_option hygiene false in
/-- The discharger of `pl_tac`: the term has no mark. -/
macro "pl_disch" : tactic => `(tactic| first
  | assumption
  | (apply markOf_none_of_not_ite; simp; done)
  | (apply markOf_ite_none; apply trM_not_xor)
  | (apply sizeOf_mem_lt; simp <;> omega)
  | (simp <;> omega)
  | fail "pl_disch")

set_option hygiene false in
/-- A case of `plainOf_trM`: the plain forms of the translations of the operands are their translations. -/
macro "pl_tac" : tactic => `(tactic| (
  simp only [plainE, Bool.and_eq_true, Bool.false_eq_true] at h
  all_goals (try casesm* _ ∧ _)
  all_goals simp only [trM, tr, trsM_eq, trs_eq]
  all_goals (try split_ifs)
  all_goals (try simp (disch := pl_disch) only [plainOf_asm, plainOf_none, argsOf, withArgsOf, List.map,
    List.getD_cons_zero, List.getD_cons_succ, ih])
  all_goals (try rfl)
  all_goals (try split)
  all_goals (try split)
  all_goals (try (exfalso; simp_all; done))
  all_goals (try simp (disch := pl_disch) only [plainOf_asm, plainOf_spine, plainOf_andT, plainOf_orT,
    plainOf_none, plainOf_lit, argsOf, withArgsOf, List.map, List.getD_cons_zero, List.getD_cons_succ, ih,
    ihl, List.map_map])
  all_goals (try (simp_all; done))))

set_option maxHeartbeats 4000000 in
/-- The plain form of the marked translation of an expression without `let`s, whose quantifiers have no
assumptions in their bodies, is its translation. -/
theorem plainOf_trM : ∀ (n : Nat) (e : Expr), sizeOf e < n → plainE e = true →
    ∀ Γ, plainOf (trM D S Γ e) = tr D S Γ e
  | 0, _, hs, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, e, hs, h, Γ => by
    have ih : ∀ a Γ, sizeOf a < sizeOf e → plainE a = true → plainOf (trM D S Γ a) = tr D S Γ a :=
      fun a Γ ha h' => plainOf_trM n a (by omega) h' Γ
    have ihl : ∀ es Γ, (∀ a ∈ es, sizeOf a < sizeOf e) → plainsE es = true →
        es.map (plainOf ∘ trM D S Γ) = es.map (tr D S Γ) := fun es Γ hs h' =>
      List.map_congr_left fun a ha => ih a Γ (hs a ha) (plainsE_iff.1 h' a ha)
    cases e
    case Forall ps b =>
      simp only [plainE, Bool.and_eq_true] at h
      simp only [trM, tr]
      rw [plainOf_none rfl]
      simp only [argsOf, withArgsOf, List.map, List.getD_cons_zero]
      cases hk : ptys D (paramPairs ps) with
      | nil =>
        simp only [exs, boundSubst, List.map_nil, substSmt_nil]
        rw [plainOf_none rfl]
        simp only [argsOf, withArgsOf, List.map, List.getD_cons_zero, ih b _ (by simp) h.2]
      | cons k ks =>
        rw [plainOf_exs_cons, trM_eq_tr (sizeOf b + 1) b (by omega) h.1]
    case FiniteSet es A =>
      simp only [trM, tr, trsM_eq, trs_eq]
      rcases es with _ | ⟨a, _ | ⟨b, es⟩⟩
      · rw [plainOf_none rfl]; rfl
      · simp only [plainE, plainsE, Bool.and_true] at h
        simp only [List.map]
        rw [plainOf_none rfl]
        simp only [argsOf, withArgsOf, List.map, List.getD_cons_zero, ih a _ (by simp; omega) h]
      · simp only [List.map]; rw [plainOf_none rfl]; rfl
    all_goals pl_tac

end Inox.Rules.Coverage.Gen
