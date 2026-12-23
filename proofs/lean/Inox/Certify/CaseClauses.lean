/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.DefClauses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# What clauses say of the terms of each branch

The solver states of a call whose function has several branches what holds of the value of each: that the
call of a function that builds a value of a quotient in each branch is equal to another value where the
representations of both are equivalent. The clauses that hold of the quotients are about the values that
the branches build. `caseClauses` gives those of the terms of the steps which are among the clauses in
each of the branches, where the calls stand for the bodies of their functions (`resolve`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- What an equation of `C` whose hypotheses are among `H` says that the term `t` is equal to, where `t` is
not a regular language: these are equal where they have the same words. -/
def defOf (C H : List SmtTerm) (t : SmtTerm) : Option SmtTerm :=
  if decide (__smtx_typeof t = .None) || decide (__smtx_typeof t = .RegLan) then none else C.findSome? fun x =>
    if (match conclOf x with | .eq a _ => decide (a = t) | _ => false) then match leafOf H x with
      | some (.eq a b) => if decide (a = t) then some b else none
      | _ => none
    else none

/-- The term `t` with the terms that the equations `C` say that its calls are equal to in their place, and
the branches that the conditions `H` choose, for `n` levels. -/
def resolve (C H : List SmtTerm) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, .ite c a b =>
    if heldBy H c then resolve C H n a else if heldBy H (.not c) then resolve C H n b else .ite c a b
  | n + 1, t => match defOf C H t with
    | some u => resolve C H n u
    | none => match t with
      | .eq a b => .eq (resolve C H n a) (resolve C H n b)
      | .Apply (.DtSel s d i j) x => .Apply (.DtSel s d i j) (resolve C H n x)
      | .Apply (.Apply (.UConst s T) y) x =>
        .Apply (.Apply (.UConst s T) (resolve C H n y)) (resolve C H n x)
      | .Apply (.UConst s T) x => .Apply (.UConst s T) (resolve C H n x)
      | t => t

/-- The condition of the first branch that `resolve` leaves in a term. -/
def condOf : SmtTerm → Option SmtTerm
  | .ite c _ _ => some c
  | .eq a b => condOf a <|> condOf b
  | .Apply f x => condOf f <|> condOf x
  | _ => none

/-- Whether the clause `g` is one of `Q`, or the conclusion of one under `H`, in each of the cases of its branches, for at most `n` conditions
one under the other, where the conditions `H` hold. -/
def casesB (Q C : List SmtTerm) (g : SmtTerm) : Nat → List SmtTerm → Bool
  | 0, _ => false
  | n + 1, H =>
    let g' := resolve C H 16 g
    Q.contains g' || (Q.any fun x => decide (conclOf x = g') && decide (leafOf H x = some g')) || match condOf g' with
      | some c => decide (__smtx_typeof c = .Bool) && casesB Q C g n (c :: H) && casesB Q C g n (.not c :: H)
      | none => false

/-- The equations of a term of `as` with one of `es` that a clause of `Q` may say in each case, where `form`
gives the terms as the first case has them: the two sides of the conclusion of one, or terms that have
branches. -/
def pairsOf (form : SmtTerm → SmtTerm) (Q as es : List SmtTerm) : List SmtTerm :=
  let ends := Q.filterMap fun x => match conclOf x with
    | .eq a b => some (a, b)
    | _ => none
  let read := fun (side : SmtTerm × SmtTerm → SmtTerm) (ts : List SmtTerm) => ts.filterMap fun t =>
    let u := form t
    let open_ := (condOf u).isSome
    if open_ || ends.any fun p => decide (side p = u) then some (t, u, open_) else none
  let es := read Prod.snd es
  (read Prod.fst as).flatMap fun (a, u, oa) => es.filterMap fun (e, v, oe) =>
    if oa || oe || ends.any fun p => decide (p.2 = v) && decide (p.1 = u) then some (.eq a e) else none

/-- The clauses of the terms `T` which the clauses `Q` of quotients say in each case (`casesB`), by the
equations `C`: the equalities of two terms with the equivalences of two others, and those of the classes of
terms with these. The terms are read in their normal forms by `norm`. -/
def caseClauses (norm : SmtTerm → SmtTerm) (T U Q C : List SmtTerm) : List SmtTerm :=
  let eqvs := (Q.filterMap fun
    | .eq (.eq _ _) (.Apply (.Apply f _) _) => some f
    | _ => none).eraseDups
  let clss := (Q.filterMap fun
    | .eq (.Apply h (.Apply h' _)) (.Apply h'' _) => if h = h' ∧ h' = h'' then some h else none
    | _ => none).eraseDups
  let lhs : SmtTerm → SmtTerm := fun
    | .imp _ (.eq a _) => a
    | .eq a _ => a
    | t => t
  let C := C.filter fun c => !eqvs.contains (smtHead (lhs c))
  let es := T.filter fun
    | .Apply (.Apply f _) _ => eqvs.contains f
    | _ => false
  let as := T.filter fun
    | .eq _ _ => true
    | _ => false
  let gs : List SmtTerm := pairsOf (fun t => resolve C U 15 (norm t)) Q as es ++ T.filterMap fun
    | .Apply h t => if clss.contains h then some (SmtTerm.eq (.Apply h t) t) else none
    | _ => none
  gs.filter fun g => !Q.contains g && casesB Q C (norm g) 6 U

/-! ## The clauses hold -/

theorem eq_of_eval_eq {u v : SmtValue} (h : __smtx_model_eval_eq u v = .Boolean true)
    (hu : __smtx_typeof_value u ≠ .RegLan) : u = v := by
  cases u <;> cases v <;> simp_all [__smtx_model_eval_eq, native_veq, __smtx_typeof_value]

theorem defOf_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {C H : List SmtTerm}
    (hC : ∀ u ∈ C, __smtx_model_eval M u = .Boolean true)
    (hH : ∀ u ∈ H, __smtx_model_eval M u = .Boolean true) {t u : SmtTerm} (h : defOf C H t = some u) :
    __smtx_model_eval M u = __smtx_model_eval M t := by
  unfold defOf at h
  split at h
  · cases h
  next ht =>
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at ht
  obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
  replace h := (Option.ite_none_right_eq_some.mp h).2
  split at h
  · next a b hl =>
    split at h
    · next hd =>
      cases h
      obtain rfl := of_decide_eq_true hd
      refine (eq_of_eval_eq (leafOf_true hH hl (hC x hx)) ?_).symm
      rw [(hty.1 M a hw ht.1).1]
      exact ht.2
    · cases h
  · cases h

/-- The term that `resolve` gives has the value of the term. -/
theorem eval_resolve (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {C H : List SmtTerm}
    (hC : ∀ u ∈ C, __smtx_model_eval M u = .Boolean true)
    (hH : ∀ u ∈ H, __smtx_model_eval M u = .Boolean true) (n : Nat) (t : SmtTerm) :
    __smtx_model_eval M (resolve C H n t) = __smtx_model_eval M t := by
  fun_induction resolve C H n t with
  | case1 => rfl
  | case2 n c a b h ih =>
    rw [ih]
    simp only [__smtx_model_eval, heldBy_true hH h, __smtx_model_eval_ite]
  | case3 n c a b _ h ih =>
    have h := heldBy_true hH h
    have hc : __smtx_model_eval M c = .Boolean false := by
      simp only [__smtx_model_eval] at h
      generalize __smtx_model_eval M c = v at h
      cases v <;> simp_all [__smtx_model_eval_not, native_not]
    rw [ih]
    simp only [__smtx_model_eval, hc, __smtx_model_eval_ite]
  | case4 => rfl
  | case5 n t _ u h ih => exact ih.trans (defOf_true hty hw hC hH h)
  | case6 n a b _ _ ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case7 n s d i j x _ _ ih => simp only [__smtx_model_eval, ih]
  | case8 n s T y x _ _ ih1 ih2 => simp only [__smtx_model_eval, ih1, ih2]
  | case9 n s T x _ _ ih => simp only [__smtx_model_eval, ih]
  | case10 => rfl

/-- A clause that `casesB` accepts holds. -/
theorem casesB_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {Q C : List SmtTerm}
    (hQ : ∀ u ∈ Q, __smtx_model_eval M u = .Boolean true)
    (hC : ∀ u ∈ C, __smtx_model_eval M u = .Boolean true) {g : SmtTerm} :
    ∀ (n : Nat) (H : List SmtTerm), (∀ u ∈ H, __smtx_model_eval M u = .Boolean true) →
      casesB Q C g n H = true → __smtx_model_eval M g = .Boolean true
  | 0, _, _, h => by cases h
  | n + 1, H, hH, h => by
    simp only [casesB, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, decide_eq_true_eq,
      Bool.and_eq_true] at h
    rcases h with (h | ⟨x, hx, -, h⟩) | h
    · rw [← eval_resolve hty hw hC hH 16 g]
      exact hQ _ h
    · rw [← eval_resolve hty hw hC hH 16 g]
      exact leafOf_true hH h (hQ x hx)
    split at h
    swap
    · cases h
    next c _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨b, hb⟩ := eval_bool hty hw h.1.1
    cases b
    · refine casesB_true hty hw hQ hC n _ (fun u hu => ?_) h.2
      rcases List.mem_cons.mp hu with rfl | hu
      · simp only [__smtx_model_eval, hb]; rfl
      · exact hH u hu
    · refine casesB_true hty hw hQ hC n _ (fun u hu => ?_) h.1.2
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hb
      · exact hH u hu

/-- **The clauses of `caseClauses` hold** where those of `Q`, the equations `C` and the terms `U` do. -/
theorem caseClauses_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {norm : SmtTerm → SmtTerm}
    (hn : ∀ t, __smtx_model_eval M (norm t) = __smtx_model_eval M t) {T U Q C : List SmtTerm}
    (hU : ∀ u ∈ U, __smtx_model_eval M u = .Boolean true)
    (hQ : ∀ u ∈ Q, __smtx_model_eval M u = .Boolean true)
    (hC : ∀ u ∈ C, __smtx_model_eval M u = .Boolean true) :
    ∀ c ∈ caseClauses norm T U Q C, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold caseClauses at hc
  dsimp only at hc
  have h := (List.mem_filter.mp hc).2
  simp only [Bool.and_eq_true] at h
  rw [← hn]
  exact casesB_true hty hw hQ (fun u hu => hC u (List.mem_of_mem_filter hu)) 6 U hU h.2

end Inox.Certify
