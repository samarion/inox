/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Accepts
import all Inox.Semantics

@[expose] public section

/-!
# Converse acceptance for `bind`, `expand`, and `Poly.polyCheck`

Complements `Steps/Accepts.lean` (`bind_accepts`, `expand_accepts` via `rootCheck`) with:

- Direct `stepCheck "bind"` characterization (`stepCheck_bind`, `stepCheck_bind_accepts`,
  `stepCheck_bind_iff`), transitivity and operand helpers for `Data.evaluatedS` (applications,
  tuples, ADTs, selections, constructor tests), and direct `stepCheck "bind"` theorems for each.
- Direct `stepCheck "expand"` characterization (`stepCheck_expand`, `stepCheck_expand_accepts`,
  `chainTo_iff`, `stepCheck_expand_iff`), `Chain.trans`, and 1-step / 2-step / 3-step helpers.
- `Poly.polyCheck` converse acceptance through `stepCheck "arith"` and `rootCheck "arith"`,
  including commutativity, associativity, distributivity, negation, subtraction, doubling, and
  additive/multiplicative identity laws for integer-shaped polynomial atoms.
-/

namespace Inox.Steps.AcceptsData

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Accepts

/-! ## `bind` (`Data.bindFree`) via `stepCheck` -/

theorem stepCheck_bind (Fs : List Fact) (t t' : Expr) :
    stepCheck "bind" Fs t t' = Data.bindFree Fs t t' := by
  simp [stepCheck, table, List.lookup]

theorem stepCheck_bind_accepts (Fs : List Fact) {t a : Expr} {x : Id}
    (hev : Data.evaluatedS a 1000 t = true) (hx : occurs_free x t = false) :
    stepCheck "bind" Fs t (.Let x a t) = true := by
  rw [stepCheck_bind]
  exact bindFree_accepts hev hx

theorem stepCheck_bind_iff (Fs : List Fact) (t t' : Expr) :
    stepCheck "bind" Fs t t' = true ↔
      ∃ x a, t' = .Let x a t ∧ Data.evaluatedS a 1000 t = true ∧ occurs_free x t = false := by
  rw [stepCheck_bind]
  constructor
  · intro h
    unfold Data.bindFree at h
    split at h
    · next x a b =>
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨⟨hb, hev⟩, hx⟩ := h
      exact ⟨x, a, by rw [exprEq_eq _ _ _ hb], hev, hx⟩
    · cases h
  · rintro ⟨x, a, rfl, hev, hx⟩
    exact bindFree_accepts hev hx

theorem evaluatedS_mono {a : Expr} : ∀ {n m : Nat} {e : Expr}, n ≤ m →
    Data.evaluatedS a n e = true → Data.evaluatedS a m e = true
  | 0, _, _, _, h => by simp [Data.evaluatedS] at h
  | n + 1, m + 1, e, hnm, h => by
    simp only [Data.evaluatedS, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨k, hk, hka⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, evaluatedS_mono (by omega) hka⟩

theorem evaluatedS_trans {a b : Expr} : ∀ {n m : Nat} {e : Expr},
    Data.evaluatedS b n e = true → Data.evaluatedS a m b = true →
    Data.evaluatedS a (n + m) e = true
  | 0, _, _, hb, _ => by simp [Data.evaluatedS] at hb
  | n + 1, m, e, hb, ha => by
    simp only [Data.evaluatedS, Bool.or_eq_true, List.any_eq_true] at hb
    rcases hb with hbe | ⟨k, hk, hkb⟩
    · rw [← exprEq_eq _ _ _ hbe]
      exact evaluatedS_mono (by omega) ha
    · have ih := evaluatedS_trans hkb ha
      rw [show n + 1 + m = (n + m) + 1 by omega]
      exact evaluatedS_kid hk ih

theorem evaluatedS_app_fn (f : Expr) (es : List Expr) :
    Data.evaluatedS f 1000 (.Application f es) = true :=
  evaluatedS_kid (n := 999) (k := f) (by simp [Data.strictArgs]) (evaluatedS_self f 998)

theorem evaluatedS_app_arg {a : Expr} (f : Expr) {es : List Expr} (ha : a ∈ es) :
    Data.evaluatedS a 1000 (.Application f es) = true :=
  evaluatedS_kid (n := 999) (k := a) (by simp [Data.strictArgs, ha]) (evaluatedS_self a 998)

theorem evaluatedS_tuple_elem {a : Expr} {es : List Expr} (ha : a ∈ es) :
    Data.evaluatedS a 1000 (.Tuple es) = true :=
  evaluatedS_kid (n := 999) (k := a) (by simp [Data.strictArgs, ha]) (evaluatedS_self a 998)

theorem evaluatedS_adt_elem {a : Expr} (c : Id) (tps : List Ty) {es : List Expr} (ha : a ∈ es) :
    Data.evaluatedS a 1000 (.ADT c tps es) = true :=
  evaluatedS_kid (n := 999) (k := a) (by simp [Data.strictArgs, strictKids, ha])
    (evaluatedS_self a 998)

theorem evaluatedS_tuple_select (a : Expr) (i : Int) :
    Data.evaluatedS a 1000 (.TupleSelect a i) = true :=
  evaluatedS_kid (n := 999) (k := a) (by simp [Data.strictArgs]) (evaluatedS_self a 998)

theorem evaluatedS_adt_select (a : Expr) (f : Id) :
    Data.evaluatedS a 1000 (.ADTSelector a f) = true :=
  evaluatedS_kid (n := 999) (k := a) (by simp [Data.strictArgs, strictKids])
    (evaluatedS_self a 998)

theorem bind_select_adt (Fs : List Fact) {a : Expr} {c sel x : Id} {tps : List Ty}
    {es : List Expr} (ha : a ∈ es)
    (hx : occurs_free x (.ADTSelector (.ADT c tps es) sel) = false) :
    stepCheck "bind" Fs (.ADTSelector (.ADT c tps es) sel)
      (.Let x a (.ADTSelector (.ADT c tps es) sel)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_select_adt ha) hx

theorem bind_select_tuple (Fs : List Fact) {a : Expr} {i : Int} {x : Id} {es : List Expr}
    (ha : a ∈ es) (hx : occurs_free x (.TupleSelect (.Tuple es) i) = false) :
    stepCheck "bind" Fs (.TupleSelect (.Tuple es) i)
      (.Let x a (.TupleSelect (.Tuple es) i)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_select_tuple ha) hx

theorem bind_tester (Fs : List Fact) (a : Expr) (c x : Id)
    (hx : occurs_free x (.IsConstructor a c) = false) :
    stepCheck "bind" Fs (.IsConstructor a c) (.Let x a (.IsConstructor a c)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_tester a c) hx

theorem bind_app_fn (Fs : List Fact) (f : Expr) (es : List Expr) (x : Id)
    (hx : occurs_free x (.Application f es) = false) :
    stepCheck "bind" Fs (.Application f es) (.Let x f (.Application f es)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_app_fn f es) hx

theorem bind_app_arg (Fs : List Fact) (f : Expr) {a : Expr} {es : List Expr} (x : Id)
    (ha : a ∈ es) (hx : occurs_free x (.Application f es) = false) :
    stepCheck "bind" Fs (.Application f es) (.Let x a (.Application f es)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_app_arg f ha) hx

theorem bind_tuple_elem (Fs : List Fact) {a : Expr} {es : List Expr} (x : Id)
    (ha : a ∈ es) (hx : occurs_free x (.Tuple es) = false) :
    stepCheck "bind" Fs (.Tuple es) (.Let x a (.Tuple es)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_tuple_elem ha) hx

theorem bind_adt_elem (Fs : List Fact) (c : Id) (tps : List Ty) {a : Expr} {es : List Expr}
    (x : Id) (ha : a ∈ es) (hx : occurs_free x (.ADT c tps es) = false) :
    stepCheck "bind" Fs (.ADT c tps es) (.Let x a (.ADT c tps es)) = true :=
  stepCheck_bind_accepts Fs (evaluatedS_adt_elem c tps ha) hx

/-! ## `expand` (`Data.expandChain`) via `stepCheck` -/

theorem stepCheck_expand (Fs : List Fact) (t t' : Expr) :
    stepCheck "expand" Fs t t' = Data.expandChain Fs t t' := by
  simp [stepCheck, table, List.lookup]

theorem chain_trans {Fs : List Fact} : ∀ {n m : Nat} {x y : Id} {v : Expr},
    Chain Fs n x (.Variable y) → Chain Fs m y v → Chain Fs (n + m) x v
  | _, m, _, _, _, .last hb, h2 => by
    rw [show 1 + m = m + 1 by omega]
    exact .var hb h2
  | _, m, _, _, _, .var hb h1, h2 => by
    rw [show _ + 1 + m = _ + m + 1 by omega]
    exact .var hb (chain_trans h1 h2)

theorem chainTo_iff {Fs : List Fact} : ∀ {n : Nat} {x : Id} {v : Expr},
    Data.chainTo Fs n x v = true ↔ ∃ m, m ≤ n ∧ Chain Fs m x v
  | 0, x, v => by
    constructor
    · intro h; simp [Data.chainTo] at h
    · rintro ⟨m, hm, hc⟩
      have : m = 0 := Nat.le_zero.mp hm
      subst this; cases hc
  | n + 1, x, v => by
    constructor
    · intro h
      simp only [Data.chainTo, List.any_eq_true] at h
      obtain ⟨f, hf, hm⟩ := h
      cases f with
      | binds y w =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hm
        obtain ⟨rfl, hm⟩ := hm
        rcases hm with he | hm
        · rw [← exprEq_eq _ _ _ he]
          exact ⟨1, by omega, .last hf⟩
        · split at hm
          · next z =>
            obtain ⟨m, hmn, hc⟩ := chainTo_iff.mp hm
            exact ⟨m + 1, by omega, .var hf hc⟩
          · cases hm
      | _ => simp at hm
    · rintro ⟨m, hm, hc⟩
      exact chainTo_mono hm hc.chainTo

theorem stepCheck_expand_accepts (Fs : List Fact) {n : Nat} {x : Id} {v : Expr}
    (hc : Chain Fs n x v) (hn : n ≤ 100) :
    stepCheck "expand" Fs (.Variable x) v = true := by
  rw [stepCheck_expand]
  exact chainTo_mono hn hc.chainTo

theorem stepCheck_expand_one (Fs : List Fact) {x : Id} {v : Expr} (hb : .binds x v ∈ Fs) :
    stepCheck "expand" Fs (.Variable x) v = true :=
  stepCheck_expand_accepts Fs (.last hb) (by omega)

theorem stepCheck_expand_two (Fs : List Fact) {x y : Id} {v : Expr}
    (h1 : .binds x (.Variable y) ∈ Fs) (h2 : .binds y v ∈ Fs) :
    stepCheck "expand" Fs (.Variable x) v = true :=
  stepCheck_expand_accepts Fs (.var h1 (.last h2)) (by omega)

theorem stepCheck_expand_three (Fs : List Fact) {x y z : Id} {v : Expr}
    (h1 : .binds x (.Variable y) ∈ Fs) (h2 : .binds y (.Variable z) ∈ Fs)
    (h3 : .binds z v ∈ Fs) :
    stepCheck "expand" Fs (.Variable x) v = true :=
  stepCheck_expand_accepts Fs (.var h1 (.var h2 (.last h3))) (by omega)

theorem stepCheck_expand_iff (Fs : List Fact) (t t' : Expr) :
    stepCheck "expand" Fs t t' = true ↔
      ∃ x m, t = .Variable x ∧ m ≤ 100 ∧ Chain Fs m x t' := by
  rw [stepCheck_expand]
  constructor
  · intro h
    unfold Data.expandChain at h
    split at h
    · next x =>
      obtain ⟨m, hm, hc⟩ := chainTo_iff.mp h
      exact ⟨x, m, rfl, hm, hc⟩
    · cases h
  · rintro ⟨x, m, rfl, hm, hc⟩
    exact chainTo_mono hm hc.chainTo

/-! ## `Poly.polyCheck` (`arith` table entry) via `stepCheck` and `rootCheck` -/

theorem stepCheck_arith_of_polyCheck {Fs : List Fact} {t t' : Expr}
    (h : Poly.polyCheck Fs t t' = true) : stepCheck "arith" Fs t t' = true :=
  stepCheck_of (c := ⟨Poly.polyCheck, fun _ _ h => Poly.polyCheck_refines h⟩)
    (by simp [table, List.lookup]) h

theorem rootCheck_arith_of_polyCheck {cs : List Constructor} {ss : List ADTSort}
    {Fs : List Fact} {t t' : Expr} (h : Poly.polyCheck Fs t t' = true) :
    rootCheck cs ss "arith" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_arith_of_polyCheck h)

/-- An expression treated as an atomic variable by `Poly.atoms` and `Poly.polyOf`. -/
def IsPolyAtom : Expr → Prop
  | .IntegerLiteral _ | .Plus _ _ | .Minus _ _ | .Times _ _ | .UMinus _ => False
  | _ => True

private theorem atoms_of_atom {a : Expr} (ha : IsPolyAtom a) : Poly.atoms a = [a] := by
  unfold Poly.atoms
  split <;> first | rfl | exact absurd trivial ha | simp [IsPolyAtom] at ha

private theorem polyOf_of_atom (as : List Expr) {a : Expr} (ha : IsPolyAtom a) :
    Poly.polyOf as a = [([as.findIdx fun x => exprEq 1000 x a], 1)] := by
  unfold Poly.polyOf
  split <;> first | rfl | exact absurd trivial ha | simp [IsPolyAtom] at ha

private theorem monos_of_atom {a : Expr} (ha : IsPolyAtom a) : Poly.monos a = 1 := by
  unfold Poly.monos
  split <;> first | rfl | exact absurd trivial ha | simp [IsPolyAtom] at ha

private theorem intPart_of_atom {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    Poly.intPart Fs a = Arith.intShaped Fs a := by
  unfold Poly.intPart
  split <;> first | rfl | exact absurd trivial ha | simp [IsPolyAtom] at ha

private theorem findIdx_eq (a : Expr) (as : List Expr) :
    (a :: as).findIdx (fun x => exprEq 1000 x a) = 0 := by
  rw [List.findIdx_cons]
  simp [exprEq_self]

private theorem findIdx_ne {a b : Expr} (as : List Expr) (h : a ≠ b) :
    (a :: as).findIdx (fun x => exprEq 1000 x b) =
      as.findIdx (fun x => exprEq 1000 x b) + 1 := by
  have hne : exprEq 1000 a b = false :=
    Bool.eq_false_iff.mpr fun he => h (exprEq_eq _ _ _ he)
  rw [List.findIdx_cons]
  simp [hne]

/-- Helper for `Poly.polyCheck` on concrete 1-, 2-, and 3-atom identities. -/
private theorem poly_step {Fs : List Fact} {t t' : Expr} (h : Poly.polyCheck Fs t t' = true) :
    stepCheck "arith" Fs t t' = true :=
  stepCheck_arith_of_polyCheck h

theorem poly_plus_comm {Fs : List Fact} {a b : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Plus a b) (.Plus b a) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, monos_of_atom ha, monos_of_atom hb,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b
  · subst hab; simp only [findIdx_eq]; decide
  · simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ (Ne.symm hab)]; decide

theorem poly_times_comm {Fs : List Fact} {a b : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times a b) (.Times b a) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, monos_of_atom ha, monos_of_atom hb,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b
  · subst hab; simp only [findIdx_eq]; decide
  · simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ (Ne.symm hab)]; decide

theorem poly_plus_assoc_l {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Plus (.Plus a b) c) (.Plus a (.Plus b c)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
  all_goals first
    | (subst_vars; simp only [findIdx_eq]; decide)
    | (simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ hac, findIdx_ne _ hbc,
         findIdx_ne _ (Ne.symm hab), findIdx_ne _ (Ne.symm hac), findIdx_ne _ (Ne.symm hbc)]; decide)
    | (simp only [hab, hac, hbc, findIdx_eq, findIdx_ne]; decide)
    | (subst_vars; simp only [findIdx_eq, findIdx_ne _ (by assumption)]; decide)

theorem poly_plus_assoc_r {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Plus a (.Plus b c)) (.Plus (.Plus a b) c) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
  all_goals first
    | (subst_vars; simp only [findIdx_eq]; decide)
    | (simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ hac, findIdx_ne _ hbc,
         findIdx_ne _ (Ne.symm hab), findIdx_ne _ (Ne.symm hac), findIdx_ne _ (Ne.symm hbc)]; decide)
    | (subst_vars; simp only [findIdx_eq, findIdx_ne _ (by assumption)]; decide)

theorem poly_times_assoc_l {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times (.Times a b) c) (.Times a (.Times b c)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
  all_goals first
    | (subst_vars; simp only [findIdx_eq]; decide)
    | (simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ hac, findIdx_ne _ hbc,
         findIdx_ne _ (Ne.symm hab), findIdx_ne _ (Ne.symm hac), findIdx_ne _ (Ne.symm hbc)]; decide)
    | (subst_vars; simp only [findIdx_eq, findIdx_ne _ (by assumption)]; decide)

theorem poly_times_assoc_r {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times a (.Times b c)) (.Times (.Times a b) c) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
  all_goals first
    | (subst_vars; simp only [findIdx_eq]; decide)
    | (simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ hac, findIdx_ne _ hbc,
         findIdx_ne _ (Ne.symm hab), findIdx_ne _ (Ne.symm hac), findIdx_ne _ (Ne.symm hbc)]; decide)
    | (subst_vars; simp only [findIdx_eq, findIdx_ne _ (by assumption)]; decide)

theorem poly_distrib_left {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times a (.Plus b c)) (.Plus (.Times a b) (.Times a c)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
  all_goals first
    | (subst_vars; simp only [findIdx_eq]; decide)
    | (simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ hac, findIdx_ne _ hbc,
         findIdx_ne _ (Ne.symm hab), findIdx_ne _ (Ne.symm hac), findIdx_ne _ (Ne.symm hbc)]; decide)
    | (subst_vars; simp only [findIdx_eq, findIdx_ne _ (by assumption)]; decide)

theorem poly_distrib_right {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times (.Plus a b) c) (.Plus (.Times a c) (.Times b c)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
  all_goals first
    | (subst_vars; simp only [findIdx_eq]; decide)
    | (simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ hac, findIdx_ne _ hbc,
         findIdx_ne _ (Ne.symm hab), findIdx_ne _ (Ne.symm hac), findIdx_ne _ (Ne.symm hbc)]; decide)
    | (subst_vars; simp only [findIdx_eq, findIdx_ne _ (by assumption)]; decide)

theorem poly_distrib_sub_left {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times a (.Minus b c)) (.Minus (.Times a b) (.Times a c)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
  all_goals first
    | (subst_vars; simp only [findIdx_eq]; decide)
    | (simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ hac, findIdx_ne _ hbc,
         findIdx_ne _ (Ne.symm hab), findIdx_ne _ (Ne.symm hac), findIdx_ne _ (Ne.symm hbc)]; decide)
    | (subst_vars; simp only [findIdx_eq, findIdx_ne _ (by assumption)]; decide)

theorem poly_distrib_sub_right {Fs : List Fact} {a b c : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hc : IsPolyAtom c)
    (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Times (.Minus a b) c) (.Minus (.Times a c) (.Times b c)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, atoms_of_atom hc,
    monos_of_atom ha, monos_of_atom hb, monos_of_atom hc,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb, polyOf_of_atom _ hc,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
  all_goals first
    | (subst_vars; simp only [findIdx_eq]; decide)
    | (simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ hac, findIdx_ne _ hbc,
         findIdx_ne _ (Ne.symm hab), findIdx_ne _ (Ne.symm hac), findIdx_ne _ (Ne.symm hbc)]; decide)
    | (subst_vars; simp only [findIdx_eq, findIdx_ne _ (by assumption)]; decide)

theorem poly_neg_plus {Fs : List Fact} {a b : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.UMinus (.Plus a b)) (.Plus (.UMinus a) (.UMinus b)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, monos_of_atom ha, monos_of_atom hb,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b
  · subst hab; simp only [findIdx_eq]; decide
  · simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ (Ne.symm hab)]; decide

theorem poly_neg_minus {Fs : List Fact} {a b : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.UMinus (.Minus a b)) (.Minus b a) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, monos_of_atom ha, monos_of_atom hb,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b
  · subst hab; simp only [findIdx_eq]; decide
  · simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ (Ne.symm hab)]; decide

theorem poly_sub_eq_plus_neg {Fs : List Fact} {a b : Expr}
    (ha : IsPolyAtom a) (hb : IsPolyAtom b) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Minus a b) (.Plus a (.UMinus b)) = true := by
  apply poly_step
  simp only [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, atoms_of_atom hb, monos_of_atom ha, monos_of_atom hb,
    intPart_of_atom ha, polyOf_of_atom _ ha, polyOf_of_atom _ hb,
    hi, exprEq_self, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and]
  by_cases hab : a = b
  · subst hab; simp only [findIdx_eq]; decide
  · simp only [findIdx_eq, findIdx_ne _ hab, findIdx_ne _ (Ne.symm hab)]; decide

theorem poly_double_add {Fs : List Fact} {a : Expr}
    (ha : IsPolyAtom a) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Plus a a) (.Times (.IntegerLiteral 2) a) = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, intPart_of_atom ha, polyOf_of_atom _ ha,
    hi, exprEq_self, findIdx_eq, Poly.mul, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_plus_zero_r {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    stepCheck "arith" Fs (.Plus a (.IntegerLiteral 0)) a = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, polyOf_of_atom _ ha,
    Arith.intShaped, exprEq_self, findIdx_eq, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_plus_zero_l {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    stepCheck "arith" Fs (.Plus (.IntegerLiteral 0) a) a = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, polyOf_of_atom _ ha,
    Arith.intShaped, exprEq_self, findIdx_eq, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_times_one_r {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    stepCheck "arith" Fs (.Times a (.IntegerLiteral 1)) a = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, polyOf_of_atom _ ha,
    Arith.intShaped, exprEq_self, findIdx_eq, Poly.mul, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_times_one_l {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    stepCheck "arith" Fs (.Times (.IntegerLiteral 1) a) a = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, polyOf_of_atom _ ha,
    Arith.intShaped, exprEq_self, findIdx_eq, Poly.mul, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_times_zero_r {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    stepCheck "arith" Fs (.Times a (.IntegerLiteral 0)) (.IntegerLiteral 0) = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, polyOf_of_atom _ ha,
    Arith.intShaped, findIdx_eq, Poly.mul, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_times_zero_l {Fs : List Fact} {a : Expr} (ha : IsPolyAtom a) :
    stepCheck "arith" Fs (.Times (.IntegerLiteral 0) a) (.IntegerLiteral 0) = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, polyOf_of_atom _ ha,
    Arith.intShaped, findIdx_eq, Poly.mul, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_minus_self {Fs : List Fact} {a : Expr}
    (ha : IsPolyAtom a) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.Minus a a) (.IntegerLiteral 0) = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, intPart_of_atom ha, polyOf_of_atom _ ha,
    hi, findIdx_eq, Poly.scale, Poly.isZero, Poly.addMono]

theorem poly_uminus_uminus {Fs : List Fact} {a : Expr}
    (ha : IsPolyAtom a) (hi : Arith.intShaped Fs a = true) :
    stepCheck "arith" Fs (.UMinus (.UMinus a)) a = true := by
  apply poly_step
  simp [Poly.polyCheck, Poly.atoms, Poly.monos, Poly.intPart, Poly.polyOf,
    atoms_of_atom ha, monos_of_atom ha, intPart_of_atom ha, polyOf_of_atom _ ha,
    hi, exprEq_self, findIdx_eq, Poly.scale, Poly.isZero, Poly.addMono]

end Inox.Steps.AcceptsData
