/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.Unints
public import Inox.BagInput.LamChecks
public import Inox.Joined.GtOf
public import Inox.Joined.Foralls
public import Inox.Joined.FreeVars
public import Inox.Joined.InstComplete
public import Inox.Joined.GuardedBodies
public import Inox.EncodesCheck
public import Inox.EncodesSubst
import all Inox.Semantics

@[expose] public section

/-!
# Interpretations that check the refinements of their results

Under total functions, the typing of an interpretation asks for results in the refinement of the type
of the result also at arguments that break the refinements of the types of the parameters
(`ResultsRefined`). An interpretation whose body checks the refinement of its result, and fails where it
doesn't hold (`guardWrap`), has these. The encoded input declares another refinement of the result: the
encoded interpretation checks that one (`setGuard`), where the encoder makes it of the one of the input
(`guardCheck`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- The body after `n` bindings of variables, whose guard is `p`. -/
def setGuardIn (p : Expr) : Nat → Expr → Expr
  | 0, .Let y v (.IfExpr _ t f) => .Let y v (.IfExpr p t f)
  | n + 1, .Let x v r => .Let x v (setGuardIn p n r)
  | _, e => e

/-- The body that checks the refinement `p` of its result where the body `e` checks another one, after
the bindings of the `n` variables of the refinement. -/
def setGuard (p : Expr) (n : Nat) : Expr → Expr
  | .Let y0 a r => .Let y0 a (setGuardIn p n r)
  | e => e

theorem setGuardIn_letVars (p : Expr) {e : Expr} : ∀ {xs zs : List Id}, xs.length = zs.length →
    setGuardIn p xs.length (letVars xs zs e) = letVars xs zs (setGuardIn p 0 e)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [letVars, List.length_cons, setGuardIn]
    rw [setGuardIn_letVars p h]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem setGuard_guardWrap (p' : Expr) {ps qs xs : List Id} {y y0 : Id} {b p : Expr}
    (hxs : xs.length = qs.length) :
    setGuard p' xs.length (guardWrap ps qs xs y y0 b p) = guardWrap ps qs xs y y0 b p' := by
  simp only [guardWrap, setGuard]
  rw [← List.length_reverse (as := xs), setGuardIn_letVars p' (by simp [hxs])]
  rfl

/-- The instances of the functions that `p` calls and of those that their bodies call. -/
def guardInsts (R : InputRead) (p : Expr) : List Inst :=
  (tcInstIter R.funs R.ctors R.sorts (R.funs.length * 4 + 8) [] (callInsts [] 10000 p)).map fun
    | (.DefinedFun g, tps, ts, u) => .Instance g tps ts u
    | (.UninterpretedFun f, tps, ts, u) => .Interp f tps ts u

/-- Whether `p` is a pure predicate of the program of `R` on the variable `y` of the type `U` and the
variables `xs` of the types `ts`, with instances of defined functions only. -/
def guardTyped (R : InputRead) (y : Id) (U : Ty) (xs : List Id) (ts : List Ty) (p : Expr) : Bool :=
  pure_expr R.sorts p && (guardInsts R p).all isInstance &&
    instances_ok R.program (guardInsts R p) (guardInsts R p) &&
    optTyIs (type_of R.program (guardInsts R p) [] (.Param y (erase U) :: zip_params xs ts) p) .BooleanType

/-- Whether the uninterpreted function `f`, of the type `T` in the input and `T'` in the encoded input
`Re`, has interpretations that check the refinements of their results: under total functions, both
types refine the results by predicates on the same variable `y`, on which and the parameters `xs`
alone they depend, the encoder makes the refinement `p'` of `T'` of the one `p` of `T`, without
quantifiers or lambdas, the bases of the results have no refinements or invariants, aren't bags, and
both predicates type check as pure predicates with instances of defined functions. -/
def guardCheck (C : Coverage) (R0 Re : InputRead) (f : Id) : Bool :=
  Re.total && match unintTyOf R0 f, unintTyOf Re f with
  | some T, some T' => match resTyOf T, resTyOf T', pkind C [] (erase T) with
    | .RefinementType y B p, .RefinementType y' B' p', some (.fn ks k) =>
      isArrow T && isArrow T' && y == y' && refParams T' == refParams T &&
        (refParams T).length == (paramTysOf T).length &&
        argTyOk R0.ctors R0.sorts B && argTyOk Re.ctors Re.sorts B' &&
        (match erase B with | .BagType _ => false | _ => true) &&
        (fvE p).all (fun z => z == y || (refParams T).contains z) &&
        (fvE p').all (fun z => z == y || (refParams T).contains z) &&
        !anyE isQ (fun _ => false) p && !anyE isLam (fun _ => false) p &&
        encodesCheck C.names C.sig C.elems (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) true
          ((y, k) :: (refParams T).zip ks) p p' .bool false &&
        (encTys C.names (erase_all (paramTysOf T))).all (declared_type Re.sorts) &&
        guardTyped R0 y (erase (resTyOf T)) (refParams T) (erase_all (paramTysOf T)) p &&
        guardTyped Re y (encTy C.names (erase (resTyOf T))) (refParams T)
          (erase_all (encTys C.names (erase_all (paramTysOf T)))) p'
    | _, _, _ => false
  | _, _ => false

/-- The encoded body `b'`, of the parameters `qs`, checks the refinement `p` of its result `y`, on the
variables `xs` that bind the parameters, after evaluating its body `b` on the parameters `ps` bound to
them, to `y0` (`guardWrap`). -/
def GuardShape (qs xs : List Id) (y : Id) (b' : Expr) (ps : List Id) (y0 : Id) (b p : Expr) : Prop :=
  b' = guardWrap ps qs xs y y0 b p ∧ qs.Nodup ∧ ps.length = qs.length ∧ xs.length = qs.length ∧
    (∀ x ∈ ps, x ∉ qs) ∧ (∀ x ∈ xs, x ∉ qs) ∧ y0 ∉ qs ∧ y0 ∉ xs

open Classical in
/-- The body of the encoded interpretation of `f`, of the parameters `qs`: where `guardCheck` holds and the
encoding `b'` of the body of the input checks a refinement of its result (`GuardShape`), `b'` with the
refinement of the result of the type of `f` in the encoded input as its guard. -/
noncomputable def guardedBody (C : Coverage) (R0 Re : InputRead) (f : Id) (qs : List Id) (b' : Expr) : Expr :=
  match unintTyOf Re f with
  | some T' => match resTyOf T' with
    | .RefinementType y _ p' =>
      if guardCheck C R0 Re f ∧ ∃ ps y0 b p, GuardShape qs (refParams T') y b' ps y0 b p then
        setGuard p' (refParams T').length b'
      else b'
    | _ => b'
  | none => b'

/-- The body of an encoded interpretation is the encoding of the body of the input, or the encoding of a
guarded body with the refinement of the encoded input as its guard. -/
theorem guardedBody_cases (C : Coverage) (R0 Re : InputRead) (f : Id) (qs : List Id) (b' : Expr) :
    guardedBody C R0 Re f qs b' = b' ∨ ∃ T' y B' p' ps y0 b p, guardCheck C R0 Re f = true ∧
      unintTyOf Re f = some T' ∧ resTyOf T' = .RefinementType y B' p' ∧
      GuardShape qs (refParams T') y b' ps y0 b p ∧
      guardedBody C R0 Re f qs b' = guardWrap ps qs (refParams T') y y0 b p' := by
  unfold guardedBody
  split
  · next T' hT' =>
    split
    · next y B' p' hr =>
      split
      · next h =>
        obtain ⟨hc, ps, y0, b, p, hs⟩ := h
        refine .inr ⟨T', y, B', p', ps, y0, b, p, hc, hT', hr, hs, ?_⟩
        rw [hs.1, setGuard_guardWrap _ hs.2.2.2.1]
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

theorem guardTyped_spec {R : InputRead} {y : Id} {U : Ty} {xs : List Id} {ts : List Ty} {p : Expr}
    (h : guardTyped R y U xs ts p = true) :
    pure_expr R.sorts p = true ∧ (guardInsts R p).all isInstance = true ∧
      instances_ok R.program (guardInsts R p) (guardInsts R p) = true ∧
      type_of R.program (guardInsts R p) [] (.Param y (erase U) :: zip_params xs ts) p = some .BooleanType := by
  simp only [guardTyped, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, optTyIs_eq h.2⟩

/-- What `guardCheck` says of an uninterpreted function. -/
theorem guardCheck_spec {C : Coverage} {R0 Re : InputRead} {f : Id} (h : guardCheck C R0 Re f = true) :
    Re.total = true ∧ ∃ T T' y B B' p p' ks k, unintTyOf R0 f = some T ∧ unintTyOf Re f = some T' ∧
      resTyOf T = .RefinementType y B p ∧ resTyOf T' = .RefinementType y B' p' ∧
      pkind C [] (erase T) = some (.fn ks k) ∧ isArrow T = true ∧ isArrow T' = true ∧
      refParams T' = refParams T ∧ (refParams T).length = (paramTysOf T).length ∧
      argTyOk R0.ctors R0.sorts B = true ∧ argTyOk Re.ctors Re.sorts B' = true ∧
      (∀ t, erase B ≠ .BagType t) ∧
      (∀ z ∈ fvE p, z = y ∨ z ∈ refParams T) ∧ (∀ z ∈ fvE p', z = y ∨ z ∈ refParams T) ∧
      anyE isQ (fun _ => false) p = false ∧ anyE isLam (fun _ => false) p = false ∧
      encodesCheck C.names C.sig C.elems (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) true
        ((y, k) :: (refParams T).zip ks) p p' .bool false = true ∧
      (∀ t ∈ encTys C.names (erase_all (paramTysOf T)), declared_type Re.sorts t = true) ∧
      guardTyped R0 y (erase (resTyOf T)) (refParams T) (erase_all (paramTysOf T)) p = true ∧
      guardTyped Re y (encTy C.names (erase (resTyOf T))) (refParams T)
        (erase_all (encTys C.names (erase_all (paramTysOf T)))) p' = true := by
  unfold guardCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨ht, h⟩ := h
  refine ⟨ht, ?_⟩
  split at h
  on_goal 2 => cases h
  next T T' hT hT' =>
  split at h
  on_goal 2 => cases h
  next y B p y' B' p' ks k hr hr' hk =>
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, and_assoc] at h
  obtain ⟨hA, hA', rfl, hxs, hl, hB, hB', hnb, hf, hf', hq, hla, he, hd, h0, h1⟩ := h
  refine ⟨T, T', y, B, B', p, p', ks, k, hT, hT', hr, hr', hk, hA, hA', hxs, hl, hB, hB', fun t e => ?_,
    fun z hz => ?_, fun z hz => ?_, hq, hla, he, hd, h0, h1⟩
  · rw [e] at hnb; cases hnb
  · rcases hf z hz with e | e
    · exact .inl e
    · exact .inr e
  · rcases hf' z hz with e | e
    · exact .inl e
    · exact .inr e

end Inox.BagInput
