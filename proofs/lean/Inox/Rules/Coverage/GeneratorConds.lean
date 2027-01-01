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
set_option linter.unnecessarySeqFocus false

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

/-- A substitution of terms that are no exclusive or, in a term that is none, makes none. -/
theorem substSmt_ne_xor {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ p ∈ σ, ∀ x y, p.2.2 ≠ .xor x y) (t : SmtTerm) (ht : ∀ x y, t ≠ .xor x y) :
    ∀ x y, substSmt σ t ≠ .xor x y := by
  intro x y
  cases t <;> simp only [substSmt] <;> try (intro h; cases h)
  case UConst s T =>
    unfold substConst
    split
    · rename_i e he
      exact hσ e (List.mem_of_find?_eq_some he) x y
    · intro h; cases h
  case xor a b => exact absurd rfl (ht a b)

/-- No marked translation is an exclusive or: the condition of an `ite` that it makes is no mark. -/
theorem trM_not_xor (Γ : List (Id × Ty)) (e : Expr) : ∀ x y, trM D S Γ e ≠ .xor x y := by
  cases e <;> simp only [trM] <;> (try split_ifs) <;> (try split) <;> (try split)
  all_goals first
    | exact trM_not_xor _ _
    | (intro x y; simp [substSmt, markB]; done)
    | exact substSmt_ne_xor (by simp; exact trM_not_xor _ _) _ (trM_not_xor _ _)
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

/-! ## The places in the conditions of assumptions are those that `goesW` goes through -/

/-- `t` is an assumption or a call. -/
def asmOrCall (t : SmtTerm) : Bool :=
  (assumeOf t).isSome || match t with
    | .Apply f _ => isCall f
    | _ => false

/-- No subterm of `t` that a path of `WithinA` can go to is an assumption or a call (`asmOrCall`). -/
def freeB (t : SmtTerm) : Bool :=
  !asmOrCall t && (argsOf t).attach.all fun ⟨a, _⟩ => freeB a
termination_by sizeOf t
decreasing_by exact argsOf_lt ‹_›

theorem freeB_iff {t : SmtTerm} : freeB t = true ↔ asmOrCall t = false ∧ ∀ a ∈ argsOf t, freeB a = true := by
  rw [freeB]; simp

/-- No path into the condition of an assumption, nor to a call, starts at a term of `freeB`. -/
theorem WithinA.not_free {L : List (SmtTerm × Bool)} {k top : Bool} {t s : SmtTerm} (h : WithinA L k top t s)
    (hs : asmOrCall s = true) (hf : freeB t = true) : False := by
  induction h with
  | here => rw [freeB_iff] at hf; rw [hf.1] at hs; cases hs
  | fn _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (by simp [argsOf]))
  | arg _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (by simp [argsOf]))
  | mark hm _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (markOf_mem_argsOf hm))
  | iteCond _ _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (by simp [argsOf]))
  | iteThen _ _ _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (by simp [argsOf]))
  | iteElse _ _ _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (by simp [argsOf]))
  | andL _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (by simp [argsOf]))
  | andR _ _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (by simp [argsOf]))
  | orL _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (by simp [argsOf]))
  | orR _ _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (by simp [argsOf]))
  | impL _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (by simp [argsOf]))
  | impR _ _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (by simp [argsOf]))
  | op ha _ ih => exact ih hs ((freeB_iff.1 hf).2 _ (entered_sub_argsOf ha))
  | cond hc _ _ =>
    have := (freeB_iff.1 hf).1
    simp [asmOrCall, hc] at this

mutual
/-- The calls in the conditions of the assumptions of `e` are at places that `goesW` goes through: each
expression that `goesW` doesn't go into, and the condition of each `PropAssume`, which it doesn't look at, has
no assumption and no call in its marked translation (`freeB`). -/
def condsB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .Assume a b => condsB D S Γ a && condsB D S Γ b
  | .PropAssume a b => freeB (trM D S Γ a) && condsB D S Γ b
  | .IfExpr a b c | .SubString a b c | .MapUpdated a b c =>
    condsB D S Γ a && condsB D S Γ b && condsB D S Γ c
  | .And es | .Or es | .Tuple es | .FiniteSet es _ | .FunctionInvocation _ _ es | .ADT _ _ es =>
    condsBs D S Γ es
  | .Application f es => condsB D S Γ f && condsBs D S Γ es
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .IntToBV _ _ a | .StringLength a
  | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => condsB D S Γ a
  | .Implies a b | .Equals a b | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b
  | .Modulo a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .StringConcat a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b
  | .SetIntersection a b | .SetDifference a b | .MapApply a b => condsB D S Γ a && condsB D S Γ b
  | e => freeB (trM D S Γ e)
/-- `condsB` of each expression. -/
def condsBs (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → Bool
  | [] => true
  | e :: es => condsB D S Γ e && condsBs D S Γ es
end

theorem condsBs_iff {Γ : List (Id × Ty)} : ∀ {es : List Expr},
    condsBs D S Γ es = true ↔ ∀ e ∈ es, condsB D S Γ e = true
  | [] => by simp [condsBs]
  | e :: es => by simp [condsBs, condsBs_iff (es := es)]

theorem WithinA.ite_inv {L : List (SmtTerm × Bool)} {top : Bool} {x a b s : SmtTerm}
    (hm : markOf (.ite x a b) = none) (h : WithinA L true top (.ite x a b) s) :
    WithinA L true true x s ∨ ((x, true) ∈ L ∧ WithinA L true true a s) ∨
      ((x, false) ∈ L ∧ WithinA L true true b s) := by
  cases h with
  | mark hm' _ => rw [hm] at hm'; cases hm'
  | iteCond _ h => exact .inl h
  | iteThen _ hx h => exact .inr (.inl ⟨hx, h⟩)
  | iteElse _ hx h => exact .inr (.inr ⟨hx, h⟩)
  | op he _ => simp [entered, ownRule] at he
  | cond hc _ => rw [Sites.markOf_of_assumeOf hc] at hm; cases hm

theorem WithinA.asm_inv {L : List (SmtTerm × Bool)} {top : Bool} {c b b' s : SmtTerm}
    (h : WithinA L true top (.ite (.xor c (.Boolean false)) b b') s) :
    WithinA L true top b s ∨ ∃ k, WithinA L k true c s := by
  cases h with
  | mark hm h => simp [markOf] at hm; subst hm; exact .inl h
  | iteCond hm _ => simp [markOf] at hm
  | iteThen hm _ _ => simp [markOf] at hm
  | iteElse hm _ _ => simp [markOf] at hm
  | op he _ => simp [entered, ownRule] at he
  | cond hc h => simp [assumeOf] at hc; obtain ⟨rfl, rfl⟩ := hc; exact .inr ⟨_, h⟩

theorem WithinA.imp_inv {L : List (SmtTerm × Bool)} {top : Bool} {x y s : SmtTerm}
    (h : WithinA L true top (.imp x y) s) :
    WithinA L true true x s ∨ ((x, true) ∈ L ∧ WithinA L true true y s) := by
  cases h with
  | mark hm _ => simp [markOf] at hm
  | impL h => exact .inl h
  | impR hx h => exact .inr ⟨hx, h⟩
  | op he _ => simp [entered, ownRule] at he
  | cond hc _ => simp [assumeOf] at hc

theorem WithinA.apply_inv {L : List (SmtTerm × Bool)} {top : Bool} {f a s : SmtTerm}
    (h : WithinA L true top (.Apply f a) s) : WithinA L true false f s ∨ WithinA L true true a s := by
  cases h with
  | mark hm _ => simp [markOf] at hm
  | fn h => exact .inl h
  | arg h => exact .inr h
  | op he _ => simp [entered, ownRule] at he
  | cond hc _ => simp [assumeOf] at hc

section
variable {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)} {m : Expr → Bool}

theorem goesAnd_of : ∀ (es : List Expr) (i : Nat) (hi : i < es.length),
    (∀ j (hj : j < i), red K (w (tr D S Γ (es[j]'(by omega)))) = .Boolean true) →
    goesW D S Γ w K m es[i] = true → goesAnd D S Γ w K m es = true
  | [], _, hi, _, _ => absurd hi (by simp)
  | e :: es, 0, _, _, h => by simp only [goesAnd, Bool.or_eq_true]; exact .inl h
  | e :: es, i + 1, hi, hj, h => by
    simp only [goesAnd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine .inr ⟨hj 0 (by omega), goesAnd_of es i (by simp at hi; omega) (fun j hj' => ?_) h⟩
    simpa using hj (j + 1) (by omega)

theorem goesOr_of : ∀ (es : List Expr) (i : Nat) (hi : i < es.length),
    (∀ j (hj : j < i), red K (w (tr D S Γ (es[j]'(by omega)))) = .Boolean false) →
    goesW D S Γ w K m es[i] = true → goesOr D S Γ w K m es = true
  | [], _, hi, _, _ => absurd hi (by simp)
  | e :: es, 0, _, _, h => by simp only [goesOr, Bool.or_eq_true]; exact .inl h
  | e :: es, i + 1, hi, hj, h => by
    simp only [goesOr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine .inr ⟨hj 0 (by omega), goesOr_of es i (by simp at hi; omega) (fun j hj' => ?_) h⟩
    simpa using hj (j + 1) (by omega)

theorem goesAny_of : ∀ {es : List Expr} {e : Expr}, e ∈ es → goesW D S Γ w K m e = true →
    goesAny D S Γ w K m es = true
  | e' :: es, e, he, h => by
    simp only [goesAny, Bool.or_eq_true]
    rcases List.mem_cons.1 he with rfl | he
    · exact .inl h
    · exact .inr (goesAny_of he h)

end

set_option hygiene false in
/-- A case of `goesW_of_withinA` for an operation: the path goes into an operand, through the operations that
the translation puts around it. -/
syntax "op_walk" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| op_walk) => `(tactic| first
    | exact (WithinA.leaf rfl hw).elim
    | (have hg := ih _ (by simp <;> omega) (by assumption) (by assumption) _ hw
       simp [goesW, hg]; done)
    | (obtain ⟨x, hx, hw⟩ := WithinA.op_inv rfl rfl hw
       simp only [argsOf, List.mem_cons, List.mem_nil_iff, or_false] at hx
       rcases hx with rfl | rfl | rfl <;> op_walk)
    | fail "op_walk")

set_option maxHeartbeats 4000000 in
/-- **A call at a place of the marked translation of an expression that goes through the condition of an
assumption is one that `goesW` goes through**, where the literals `K` give the conditions of the path their
values (`red`, through `w`), and the matcher `m` takes each assumption whose condition (through `tr`) reaches
the call: that of `assumesCall`. The expression has no `let` (`plainE`), and its places that `goesW` doesn't go
into have no assumption and no call (`condsB`). -/
theorem goesW_of_withinA {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)}
    {m : Expr → Bool} {L : List (SmtTerm × Bool)} {c s : SmtTerm}
    (hL : ∀ x b, (x, b) ∈ L → red K (w (plainOf x)) = .Boolean b)
    (hm : ∀ p b, reachesW w K c true (tr D S Γ p) = true → m (.Assume p b) = true)
    (hs : ∃ f a, s = .Apply f a ∧ isCall f = true) (hc : c = w (plainOf s)) :
    ∀ (n : Nat) (e : Expr), sizeOf e < n → plainE e = true → condsB D S Γ e = true →
      ∀ top, WithinA L true top (trM D S Γ e) s → goesW D S Γ w K m e = true
  | 0, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, e, hsz, hp, hcd, top, hw => by
    have ih : ∀ a, sizeOf a < sizeOf e → plainE a = true → condsB D S Γ a = true → ∀ top,
        WithinA L true top (trM D S Γ a) s → goesW D S Γ w K m a = true :=
      fun a ha => goesW_of_withinA hL hm hs hc n a (by omega)
    have hsc : asmOrCall s = true := by
      obtain ⟨f, a, rfl, hf⟩ := hs; simp [asmOrCall, assumeOf, hf]
    have hred : ∀ a b, plainE a = true → (trM D S Γ a, b) ∈ L → red K (w (tr D S Γ a)) = .Boolean b :=
      fun a b ha hx => by rw [← plainOf_trM (sizeOf a + 1) a (by omega) ha Γ]; exact hL _ _ hx
    have hsz' : ∀ {es : List Expr} {a : Expr}, a ∈ es → sizeOf es < sizeOf e → sizeOf a < sizeOf e :=
      fun ha h => Nat.lt_trans (List.sizeOf_lt_of_mem ha) h
    cases e
    case Assume p b =>
      simp only [plainE, condsB, Bool.and_eq_true] at hp hcd
      simp only [trM] at hw
      simp only [goesW, Bool.or_eq_true]
      rcases WithinA.asm_inv hw with hw | ⟨k, hw⟩
      · exact .inr (ih b (by simp <;> omega) hp.2 hcd.2 _ hw)
      · cases k
        · refine .inl (.inl (hm p b ?_))
          obtain ⟨f, a, rfl, hf⟩ := hs
          subst hc
          have := reachesW_of_reach w K hL ((WithinA.within hw).reach hf)
          rwa [plainOf_trM (sizeOf p + 1) p (by omega) hp.1 Γ] at this
        · exact .inl (.inr (ih p (by simp <;> omega) hp.1 hcd.1 _ hw))
    case PropAssume p b =>
      simp only [plainE, condsB, Bool.and_eq_true] at hp hcd
      simp only [trM] at hw
      simp only [goesW, Bool.or_eq_true]
      rcases WithinA.asm_inv hw with hw | ⟨k, hw⟩
      · exact .inr (ih b (by simp <;> omega) hp hcd.2 _ hw)
      · exact (WithinA.not_free hw hsc hcd.1).elim
    case IfExpr x a b =>
      simp only [plainE, condsB, Bool.and_eq_true] at hp hcd
      simp only [trM] at hw
      simp only [goesW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases WithinA.ite_inv (markOf_ite_none (trM_not_xor _ _)) hw with hw | ⟨hx, hw⟩ | ⟨hx, hw⟩
      · exact .inl (.inl (.inl (ih x (by simp <;> omega) hp.1.1 hcd.1.1 _ hw)))
      · exact .inl (.inl (.inr ⟨hred x true hp.1.1 hx, ih a (by simp <;> omega) hp.1.2 hcd.1.2 _ hw⟩))
      · exact .inl (.inr ⟨hred x false hp.1.1 hx, ih b (by simp <;> omega) hp.2 hcd.2 _ hw⟩)
    case Implies a b =>
      simp only [plainE, condsB, Bool.and_eq_true] at hp hcd
      simp only [trM] at hw
      simp only [goesW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases WithinA.imp_inv hw with hw | ⟨hx, hw⟩
      · exact .inl (ih a (by simp <;> omega) hp.1 hcd.1 _ hw)
      · exact .inr ⟨hred a true hp.1 hx, ih b (by simp <;> omega) hp.2 hcd.2 _ hw⟩
    case And es =>
      simp only [plainE, condsB] at hp hcd
      simp only [trM, trsM_eq] at hw
      simp only [goesW]
      obtain ⟨i, hi, hj, hw⟩ := WithinA.andT_inv _ hw
      simp only [List.length_map] at hi
      have hmem : es[i] ∈ es := List.getElem_mem hi
      refine goesAnd_of es i hi (fun j hj' => ?_) ?_
      · have := hj j (by simpa using hj')
        simp only [List.getElem_map] at this
        exact hred _ true (plainsE_iff.1 hp _ (List.getElem_mem _)) this
      · simp only [List.getElem_map] at hw
        exact ih _ (hsz' hmem (by simp)) (plainsE_iff.1 hp _ hmem) (condsBs_iff.1 hcd _ hmem) _ hw
    case Or es =>
      simp only [plainE, condsB] at hp hcd
      simp only [trM, trsM_eq] at hw
      simp only [goesW]
      obtain ⟨i, hi, hj, hw⟩ := WithinA.orT_inv _ hw
      simp only [List.length_map] at hi
      have hmem : es[i] ∈ es := List.getElem_mem hi
      refine goesOr_of es i hi (fun j hj' => ?_) ?_
      · have := hj j (by simpa using hj')
        simp only [List.getElem_map] at this
        exact hred _ false (plainsE_iff.1 hp _ (List.getElem_mem _)) this
      · simp only [List.getElem_map] at hw
        exact ih _ (hsz' hmem (by simp)) (plainsE_iff.1 hp _ hmem) (condsBs_iff.1 hcd _ hmem) _ hw
    case Application f args =>
      simp only [plainE, condsB, Bool.and_eq_true] at hp hcd
      simp only [trM, trsM_eq] at hw
      simp only [goesW, Bool.or_eq_true]
      split at hw
      · split at hw
        · obtain ⟨t, ht, hw⟩ := WithinA.spine_inv rfl _ hw
          simp only [List.mem_cons, List.mem_map] at ht
          rcases ht with rfl | ⟨a, ha, rfl⟩
          · exact .inl (ih f (by simp <;> omega) hp.1 hcd.1 _ hw)
          · exact .inr (goesAny_of ha (ih a (hsz' ha (by simp <;> omega)) (plainsE_iff.1 hp.2 _ ha)
              (condsBs_iff.1 hcd.2 _ ha) _ hw))
        · exact (WithinA.leaf rfl hw).elim
      · exact (WithinA.leaf rfl hw).elim
    case FunctionInvocation f tps args =>
      simp only [plainE, condsB] at hp hcd
      simp only [trM, trsM_eq] at hw
      simp only [goesW]
      split at hw
      · obtain ⟨t, ht, hw⟩ := WithinA.spine_inv rfl _ hw
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
        exact goesAny_of ha (ih a (hsz' ha (by simp <;> omega)) (plainsE_iff.1 hp _ ha)
          (condsBs_iff.1 hcd _ ha) _ hw)
      · exact (WithinA.leaf rfl hw).elim
    case ADT c' tps args =>
      simp only [plainE, condsB] at hp hcd
      simp only [trM, trsM_eq] at hw
      simp only [goesW]
      split at hw
      · obtain ⟨t, ht, hw⟩ := WithinA.spine_inv rfl _ hw
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
        exact goesAny_of ha (ih a (hsz' ha (by simp <;> omega)) (plainsE_iff.1 hp _ ha)
          (condsBs_iff.1 hcd _ ha) _ hw)
      · exact (WithinA.leaf rfl hw).elim
    case Tuple args =>
      simp only [plainE, condsB] at hp hcd
      simp only [trM, trsM_eq] at hw
      simp only [goesW]
      split at hw
      · obtain ⟨t, ht, hw⟩ := WithinA.spine_inv rfl _ hw
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
        exact goesAny_of ha (ih a (hsz' ha (by simp <;> omega)) (plainsE_iff.1 hp _ ha)
          (condsBs_iff.1 hcd _ ha) _ hw)
      · exact (WithinA.leaf rfl hw).elim
    case FiniteSet es A =>
      simp only [plainE, condsB] at hp hcd
      simp only [trM] at hw
      simp only [goesW]
      split at hw
      · exact (WithinA.leaf rfl hw).elim
      · rename_i t ht
        rw [trsM_eq, List.map_eq_singleton_iff] at ht
        obtain ⟨a, rfl, rfl⟩ := ht
        obtain ⟨x, hx, hw⟩ := WithinA.op_inv rfl rfl hw
        simp only [argsOf, List.mem_cons, List.mem_nil_iff, or_false] at hx
        subst hx
        simp only [plainsE, condsBs, Bool.and_true] at hp hcd
        exact goesAny_of (List.mem_singleton_self a) (ih a (by simp <;> omega) hp hcd _ hw)
      · exact (WithinA.leaf rfl hw).elim
    case IsConstructor a c' =>
      simp only [plainE, condsB] at hp hcd
      simp only [trM] at hw
      simp only [goesW]
      split at hw
      · rcases WithinA.apply_inv hw with hw | hw
        · exact (WithinA.leaf rfl hw).elim
        · exact ih a (by simp <;> omega) hp hcd _ hw
      · exact (WithinA.leaf rfl hw).elim
    case ADTSelector a x =>
      simp only [plainE, condsB] at hp hcd
      simp only [trM] at hw
      simp only [goesW, Bool.or_eq_true]
      split at hw
      · rcases WithinA.apply_inv hw with hw | hw
        · exact (WithinA.leaf rfl hw).elim
        · exact .inr (ih a (by simp <;> omega) hp hcd _ hw)
      · exact (WithinA.leaf rfl hw).elim
    case TupleSelect a i =>
      simp only [plainE, condsB] at hp hcd
      simp only [trM] at hw
      simp only [goesW]
      split at hw
      · rcases WithinA.apply_inv hw with hw | hw
        · exact (WithinA.leaf rfl hw).elim
        · exact ih a (by simp <;> omega) hp hcd _ hw
      · exact (WithinA.leaf rfl hw).elim
    case BVUnsignedToSigned a =>
      simp only [plainE, condsB] at hp hcd
      simp only [trM] at hw
      simp only [goesW]
      exact ih a (by simp <;> omega) hp hcd _ hw
    case BVSignedToUnsigned a =>
      simp only [plainE, condsB] at hp hcd
      simp only [trM] at hw
      simp only [goesW]
      exact ih a (by simp <;> omega) hp hcd _ hw
    all_goals simp only [condsB] at hcd
    all_goals first
      | exact (WithinA.not_free hw hsc hcd).elim
      | (simp only [plainE, Bool.and_eq_true] at hp
         (try simp only [Bool.and_eq_true] at hcd)
         (try casesm* _ ∧ _)
         simp only [trM] at hw
         (try split_ifs at hw)
         all_goals op_walk)

/-- `goesW_of_withinA`, for the matcher of `assumesCall`: it finds the call. -/
theorem assumesCall_of_withinA {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)}
    {L : List (SmtTerm × Bool)} {c s : SmtTerm} {e : Expr} {top : Bool}
    (hL : ∀ x b, (x, b) ∈ L → red K (w (plainOf x)) = .Boolean b)
    (hs : ∃ f a, s = .Apply f a ∧ isCall f = true) (hc : c = w (plainOf s))
    (hp : plainE e = true) (hcd : condsB D S Γ e = true) (hw : WithinA L true top (trM D S Γ e) s) :
    assumesCall D S Γ w K c e = true := by
  unfold assumesCall
  show assumesCallN D S K c (999 + 1) Γ w (fun t => t) e = true
  rw [assumesCallN]
  exact goesW_of_withinA hL (fun p b h => h) hs hc _ e (Nat.lt_succ_self _) hp hcd top hw

/-- **A call in the condition of an assumption of the body of a function is one that `bodyCondCalls` finds**
from a call `c'` of the function, where the marked translation of the body read from the equation (`bodyOf`)
has a path to it, under literals `K` that give the conditions of the path their values with the arguments of
`c'` for the parameters. -/
theorem bodyCondCalls_of_withinA {s : CondSrc} {eqs : List Equation} {K : List (SmtTerm × Bool)}
    {c c' : SmtTerm} {e : Equation} (he : e ∈ eqs) (hh : smtHead (lhsOf e) = smtHead c')
    (hpar : paramsB e.params (smtArgs c') = true) {L : List (SmtTerm × Bool)} {top : Bool} {t : SmtTerm}
    (hL : ∀ x b, (x, b) ∈ L →
      red K (substSmt (bindParams e.params (smtArgs c')) (plainOf x)) = .Boolean b)
    (hs : ∃ f a, t = .Apply f a ∧ isCall f = true)
    (hc : c = substSmt (bindParams e.params (smtArgs c')) (plainOf t))
    (hp : plainE (bodyOf e) = true) (hcd : condsB s.D s.S (sigOf e).params (bodyOf e) = true)
    (hw : WithinA L true top (trM s.D s.S (sigOf e).params (bodyOf e)) t) :
    bodyCondCalls s eqs K c c' = true := by
  unfold bodyCondCalls
  rw [List.any_eq_true]
  exact ⟨e, he, by simp [hh, hpar, assumesCall_of_withinA hL hs hc hp hcd hw]⟩

/-- `condReached` of a call that `bodyCondCalls` finds from a call of `J` whose guard the literals make true. -/
theorem condReached_of_body {s : CondSrc} {eqs : List Equation} {J : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {c : SmtTerm} {j : SmtTerm × SmtTerm} (hj : j ∈ J)
    (hk : known K j.1 = some true) (h : bodyCondCalls s eqs K c j.2 = true) :
    condReached s eqs J K c = true := by
  unfold condReached
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact .inr ⟨j, hj, hk, h⟩

/-- **A call in the condition of an assumption of the query is one that `condReached` finds**, where the
marked translation of an expression of the query has a path to it, under literals that give the conditions of
the path their values. -/
theorem condReached_of_query {s : CondSrc} {eqs : List Equation} {J : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} {q : Expr} (hq : q ∈ s.qs) {L : List (SmtTerm × Bool)} {top : Bool}
    {t : SmtTerm} (hL : ∀ x b, (x, b) ∈ L → red K (plainOf x) = .Boolean b)
    (hs : ∃ f a, t = .Apply f a ∧ isCall f = true) (hp : plainE q = true)
    (hcd : condsB s.D s.S s.Γ q = true) (hw : WithinA L true top (trM s.D s.S s.Γ q) t) :
    condReached s eqs J K (plainOf t) = true := by
  unfold condReached
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inl ⟨q, hq, assumesCall_of_withinA (w := fun t => t) hL hs rfl hp hcd hw⟩

/-! ## The sites of the generator in the conditions of assumptions -/

/-- A site of `SiteA` is one of `Site`, or a call at a place that goes through the condition of an
assumption. -/
theorem Sites.SiteA.cases {o : Ops} {start e₀ : SmtTerm} {P : List Sites.PathRow} {g fi : SmtTerm}
    (h : Sites.SiteA o start e₀ P g fi) :
    Sites.Site o start e₀ P g fi ∨ ∃ L s, Sites.PathLits o start P g L ∧ WithinA L true true e₀ s ∧
      o.call s = true ∧ ∃ as, List.Forall₂ (Sites.Out o) (argsOf s) as ∧ fi = withArgsOf s as := by
  obtain ⟨L, s, k, hL, hw, hc, has⟩ := h
  cases k
  · exact .inl ⟨L, s, hL, hw.within, hc, has⟩
  · exact .inr ⟨L, s, hL, hw, hc, has⟩

/-- **A call that the generator meets in the condition of an assumption of the body of a function is one
that `condReached` finds**: where the term that the generator walks is the marked translation of the body
read from the equation (`bodyOf`), the call `c'` of `J` of the function has its guard true under the literals
`K`, which give the conditions of the path their values with the arguments of `c'` for the parameters. -/
theorem condReached_of_cond {o : Ops} (hO : Hyp o) {src : CondSrc} {eqs : List Equation}
    {J : List (SmtTerm × SmtTerm)} {K : List (SmtTerm × Bool)} {e : Equation} (he : e ∈ eqs)
    {j : SmtTerm × SmtTerm} (hj : j ∈ J) (hk : known K j.1 = some true) (hh : smtHead (lhsOf e) = smtHead j.2)
    (hpar : paramsB e.params (smtArgs j.2) = true) {e₀ : SmtTerm}
    (he₀ : e₀ = trM src.D src.S (sigOf e).params (bodyOf e)) (hp : plainE (bodyOf e) = true)
    (hcd : condsB src.D src.S (sigOf e).params (bodyOf e) = true) {L : List (SmtTerm × Bool)} {s : SmtTerm}
    (hL : ∀ x b, (x, b) ∈ L →
      red K (substSmt (bindParams e.params (smtArgs j.2)) (plainOf x)) = .Boolean b)
    (hw : WithinA L true true e₀ s) (hc : o.call s = true) :
    condReached src eqs J K (substSmt (bindParams e.params (smtArgs j.2)) (plainOf s)) = true := by
  subst he₀
  exact condReached_of_body hj hk
    (bodyCondCalls_of_withinA he hh hpar hL (hO.callApp s hc) rfl hp hcd hw)

end Inox.Rules.Coverage.Gen
