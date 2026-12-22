/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Codes
import Inox.Joined.LamRen
import Inox.Scoped
import Inox.FMono

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Scoped

/-!
## The codes of the closures of lambdas

A lambda whose body makes no closure, quantifies over nothing and names no type arguments, and
whose free variables are its parameters and the variables it captures (`capsOf`), has closures
that apply alike wherever these variables have the same values (`fapply_scoped`). Where the
program doesn't compare functions, the link gives each closure of such a lambda the code of its
closure in the environment of the captured values only (`lamCode`), so that one code, which the
query names by a constant, stands for the lambda wherever it is evaluated with these values. The codes still have the same values at the same arguments
(`codesBeh_lamCode`).
-/

/-- Function values that `nm` maps to values with the same parameters and the same values at all
arguments keep `CodesBeh` through `nm`. -/
theorem codesBeh_comp {O : Oracle} {P : Program} {cd : Value → Int} (hD : CodesBeh O P cd)
    (nm : Value → Value) (hp : ∀ u, ptypes O (nm u) = ptypes O u)
    (ha : ∀ u xs r, (∃ n, apply O P true n u xs = .Ok r) ↔ (∃ n, apply O P true n (nm u) xs = .Ok r)) :
    CodesBeh O P (fun v => cd (nm v)) := by
  intro u w h
  rcases hD h with he | ⟨As, hA, hu, hw, hb⟩ | hb
  · exact .inr (.inr fun xs r => (ha u xs r).trans (he ▸ (ha w xs r).symm))
  · refine .inr (.inl ⟨As, hA, (hp u) ▸ hu, (hp w) ▸ hw, fun xs hxs r => ?_⟩)
    exact (ha u xs r).trans ((hb xs hxs r).trans (ha w xs r).symm)
  · exact .inr (.inr fun xs r => (ha u xs r).trans ((hb xs r).trans (ha w xs r).symm))

/-- The bindings of the variables `X` that have values in `vs`, with these values. -/
def canon : List Id → List Binding → List Binding
  | [], _ => []
  | x :: X, vs => match lookup_var vs x with
    | .Ok v => .Binding x v :: canon X vs
    | _ => canon X vs

theorem lookup_ne_oof (vars : List Binding) (x : Id) : lookup_var vars x ≠ .OutOfFuel := by
  induction vars with
  | nil => simp [lookup_var]
  | cons b vars ih => cases b; simp only [lookup_var]; split <;> simp [ih]

theorem lookup_canon_ne : ∀ (X : List Id) (vs : List Binding) (x : Id), x ∉ X →
    lookup_var (canon X vs) x = .Stuck
  | [], _, x, _ => by simp [canon, lookup_var]
  | y :: X, vs, x, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [canon]
    split
    · simp only [lookup_var]
      rw [dite_eq_right_of_eq_false (eq_false hx.1)]
      exact lookup_canon_ne X vs x hx.2
    · exact lookup_canon_ne X vs x hx.2

/-- The variables of `X` have the same values in `canon X vs` as in `vs`. -/
theorem lookup_canon : ∀ (X : List Id) (vs : List Binding) (x : Id), x ∈ X →
    lookup_var (canon X vs) x = lookup_var vs x
  | [], _, x, hx => by cases hx
  | y :: X, vs, x, hx => by
    simp only [canon]
    by_cases hxy : x = y
    · subst hxy
      split
      · next v hv => simp only [lookup_var, dite_true]; exact hv.symm
      · next hv =>
        have hs : lookup_var vs x = .Stuck := by
          cases h : lookup_var vs x with
          | Ok v => exact absurd h (hv v)
          | Stuck => rfl
          | OutOfFuel => exact absurd h (lookup_ne_oof vs x)
        rw [hs]
        by_cases hm : x ∈ X
        · rw [lookup_canon X vs x hm, hs]
        · exact lookup_canon_ne X vs x hm
    · have hm : x ∈ X := (List.mem_cons.mp hx).resolve_left hxy
      split
      · simp only [lookup_var]
        rw [dite_eq_right_of_eq_false (eq_false hxy)]
        exact lookup_canon X vs x hm
      · exact lookup_canon X vs x hm

theorem canon_congr : ∀ (X : List Id) {vs vs' : List Binding},
    (∀ x ∈ X, lookup_var vs x = lookup_var vs' x) → canon X vs = canon X vs'
  | [], _, _, _ => rfl
  | y :: X, vs, vs', h => by
    simp only [canon]
    rw [h y (.head _), canon_congr X fun x hx => h x (.tail _ hx)]

/-- A closure of a lambda whose body is in scope of its parameters and of the variables that it
captures, outside programs that compare functions: the closure in the environment of the values
of these variables only, binding no types (the lambda names none). -/
noncomputable def lamNorm (P : Program) : Value → Value
  | .ClosureV ps b (.Env tys vs) => open Classical in
    if ¬IsExt P ∧ (param_types ps).all intOrBool = true ∧
        inScope (param_ids ps ++ capsOf ps b) b = true then
      .ClosureV ps b (.Env [] (canon (capsOf ps b) vs))
    else .ClosureV ps b (.Env tys vs)
  | v => v

/-- The codes of the link with the closures of each lambda that agree on what it captures coded
alike. -/
noncomputable def lamCode (O : Oracle) (P : Program) (v : Value) : Int :=
  linkCode O P (lamNorm P v)

theorem ptypes_lamNorm (hO : O.Sound) (P : Program) (u : Value) :
    ptypes O (lamNorm P u) = ptypes O u := by
  cases u <;> try rfl
  rename_i ps b env
  obtain ⟨tys, vs⟩ := env
  simp only [lamNorm]
  split
  · next h =>
    have hb := intOrBool_base (List.all_eq_true.mp h.2.1)
    simp only [ptypes, env_types, resolve_all_base hO _ hb]
  · rfl

theorem apply_lamNorm {O : Oracle} (hO : O.Sound) (P : Program) (u : Value) (xs : List Value)
    (r : Value) :
    (∃ n, apply O P true n u xs = .Ok r) ↔ (∃ n, apply O P true n (lamNorm P u) xs = .Ok r) := by
  cases u <;> try exact Iff.rfl
  rename_i ps b env
  obtain ⟨tys, vs⟩ := env
  simp only [lamNorm]
  split
  · next h =>
    have hv : ∀ x ∈ capsOf ps b, lookup_var vs x = lookup_var (canon (capsOf ps b) vs) x :=
      fun x hx => (lookup_canon _ vs x hx).symm
    refine ⟨fun ⟨n, hn⟩ => ⟨n, ?_⟩, fun ⟨n, hn⟩ => ⟨n, ?_⟩⟩
    · exact (apply_scoped hO h.2.2 hv xs r).mp hn
    · exact (apply_scoped hO h.2.2 hv xs r).mpr hn
  · exact Iff.rfl

theorem codesBeh_lamCode {O : Oracle} (hO : O.Sound) (P : Program) :
    CodesBeh O P (lamCode O P) :=
  codesBeh_comp (codesBeh_linkCode hO) (lamNorm P) (ptypes_lamNorm hO P) (apply_lamNorm hO P)

/-- The closures of a lambda whose captured variables have the same values have one code, whatever
types their environments bind, outside programs that compare functions. -/
theorem lamCode_clo {O : Oracle} {P : Program} {ps : List Param} {b : Expr} (hE : ¬IsExt P)
    (hp : (param_types ps).all intOrBool = true)
    (hs : inScope (param_ids ps ++ capsOf ps b) b = true) {tys tys' : List TypeBinding}
    {vs vs' : List Binding} (hv : ∀ x ∈ capsOf ps b, lookup_var vs x = lookup_var vs' x) :
    lamCode O P (.ClosureV ps b (.Env tys vs)) = lamCode O P (.ClosureV ps b (.Env tys' vs')) := by
  have hc : canon (capsOf ps b) vs = canon (capsOf ps b) vs' := canon_congr _ hv
  simp only [lamCode, lamNorm]
  rw [ite_eq_left (show ¬IsExt P ∧ _ from ⟨hE, hp, hs⟩), ite_eq_left (show ¬IsExt P ∧ _ from ⟨hE, hp, hs⟩),
    hc]


/-- An expression in scope of some variables is in scope of any that contain its free variables
(`fvsE`). -/
theorem inScope_narrow : ∀ (s : Nat) (e : Expr) (X Y : List Id), sizeOf e < s →
    inScope X e = true → (∀ z ∈ fvsE e, z ∈ Y) → inScope Y e = true
  | 0, _, _, _, hs, _, _ => absurd hs (Nat.not_lt_zero _)
  | s + 1, e, X, Y, hs, h, hY => by
    have ihL : ∀ (es : List Expr), sizeOf es < s → inScopeL X es = true →
        (∀ z ∈ fvsL es, z ∈ Y) → inScopeL Y es = true := by
      intro es hes hl hYl
      induction es with
      | nil => rfl
      | cons a es iha =>
        simp only [inScopeL, Bool.and_eq_true] at hl ⊢
        simp only [List.cons.sizeOf_spec] at hes
        simp only [fvsL, List.mem_append] at hYl
        exact ⟨inScope_narrow s a X Y (by omega) hl.1 (fun z hz => hYl z (.inl hz)),
          iha (by omega) hl.2 (fun z hz => hYl z (.inr hz))⟩
    cases e
    case Variable x => simpa [inScope] using hY x (by simp [fvsE])
    case Let y a b =>
      simp only [inScope, Bool.and_eq_true] at h ⊢
      simp only [fvsE, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hY
      simp only [Expr.Let.sizeOf_spec] at hs
      refine ⟨inScope_narrow s a X Y (by omega) h.1 (fun z hz => hY z (.inl hz)),
        inScope_narrow s b (y :: X) (y :: Y) (by omega) h.2 (fun z hz => ?_)⟩
      by_cases hzy : z = y
      · simp [hzy]
      · exact List.mem_cons_of_mem _ (hY z (.inr ⟨hz, by simpa using hzy⟩))
    all_goals (
      simp only [inScope, Bool.and_eq_true, Bool.false_eq_true, List.isEmpty_iff] at h ⊢ <;>
      (try casesm* _ ∧ _) <;> (try simp at hs) <;>
      (try simp only [fvsE, List.mem_append] at hY) <;> (try and_intros) <;>
      first
        | assumption
        | rfl
        | exact inScope_narrow s _ X Y (by omega) (by assumption) (fun z hz => hY z (by simp [hz]))
        | exact ihL _ (by omega) (by assumption) (fun z hz => hY z (by simp [hz])))

/-- The body of a lambda in scope of its parameters and some variables is in scope of its
parameters and the variables that it captures. -/
theorem inScope_capsOf {ps : List Param} {b : Expr} {X : List Id} (h : inScope X b = true) :
    inScope (param_ids ps ++ capsOf ps b) b = true :=
  inScope_narrow _ b X _ (Nat.lt_succ_self _) h fun z hz => by
    by_cases hp : z ∈ param_ids ps
    · exact List.mem_append_left _ hp
    · refine List.mem_append_right _ ?_
      simp only [capsOf, List.mem_eraseDups, List.mem_filter]
      exact ⟨hz, by simpa using hp⟩

end Inox.Joined
