/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Closures

/-!
# Evaluation up to closures

Where the program doesn't compare functions, values that are the same up to closures (`XR`)
are told apart by nothing that a term of `safeP` does with them: the equality compares them
alike, and the applications of related closures to the same arguments have related values.
Closures are related where they have related values at the same arguments and fuel (`clo`), or
where they are the same lambda in environments of related values (`lam`). The relation is the
least one closed under these, so that a lambda keeps it without an induction on the values of
the closures that it gives, which the semantics doesn't bound.

A term of `safeP` evaluates, where some variables have related values, to a value related to its
value where the variables have the other values, with the same fuel (`xr_eval`). It may call the
functions of `ok`, whose bodies are terms of `safeP`, with related values, and it applies
closures only to arguments whose values are the same: literals, variables of the same value, or
arithmetic on related values, which are the same where the arithmetic has a value.
-/

namespace Inox.ExtEval

open Inox.Semantics Inox.Closures

section
variable (ok : Id → Bool) (cs : List Constructor) (ss : List ADTSort)

/-- A term whose value is related to itself where the variables `X` have related values, `n`
deep: it applies closures only to arguments whose values are the same, constructs values of
constructors of sorts without invariants, quantifies over integers and Booleans, and calls the
functions of `ok` with any arguments, and the others with arguments whose values are the
same. -/
def safeP : List Id → Nat → Expr → Bool
  | _, 0, _ => false
  | X, n + 1, e =>
    match e with
    | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ => true
    | .Let x v b => safeP X n v && safeP (x :: X) n b
    | .Assume p a => safeP X n p && safeP X n a
    | .Not a | .UMinus a | .IsConstructor a _ | .ADTSelector a _ => safeP X n a
    | .Equals a b | .Implies a b | .Plus a b | .Minus a b | .Times a b | .LessThan a b
    | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b => safeP X n a && safeP X n b
    | .IfExpr c a b => safeP X n c && safeP X n a && safeP X n b
    | .And es | .Or es => es.all (safeP X n)
    | .FunctionInvocation f tps es =>
      tps.isEmpty && (es.all (atomFree X) || (ok f && es.all (safeP X n)))
    | .Application f es => safeP X n f && es.all fun a => atomFree X a || match a with
      | .Plus a b | .Minus a b | .Times a b => safeP X n a && safeP X n b
      | .UMinus a => safeP X n a
      | _ => false
    | .Lambda ps b => safeP (X.filter fun y => !(param_ids ps).contains y) n b
    | .Forall ps b => (ps.all fun p => match p with | .Param _ T => primParam T) &&
      safeP (X.filter fun y => !(param_ids ps).contains y) n b
    | .ADT c tps es => noInvCtor cs ss c && tps.all primParam && es.all (safeP X n)
    | _ => false

end

/-! ## Terms that are the same up to the names of free variables -/

/-- Lists whose terms are related with `R` position by position. -/
inductive Rel2 (R : Expr → Expr → Prop) : List Expr → List Expr → Prop where
  | nil : Rel2 R [] []
  | cons {e e' : Expr} {es es' : List Expr} (h : R e e') (hs : Rel2 R es es') :
      Rel2 R (e :: es) (e' :: es')

/-- Whether `T` and `T'` are the same type of the integers or the Booleans. -/
def primEq : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType => true
  | _, _ => false

/-- Whether `Ts` and `Ts'` are the same types of the integers or the Booleans. -/
def primsEq : List Ty → List Ty → Bool
  | [], [] => true
  | T :: Ts, T' :: Ts' => primEq T T' && primsEq Ts Ts'
  | _, _ => false

/-- Whether `ps` and `ps'` are parameters of the same types of the integers or the Booleans. -/
def psEq : List Param → List Param → Bool
  | [], [] => true
  | .Param _ T :: ps, .Param _ T' :: ps' => primEq T T' && psEq ps ps'
  | _, _ => false

/-- Whether `y` and `y'` are the same variable up to the renaming `Γ`, whose latest bound
variables come first: the first pair of `Γ` of either is that of both, or neither has one and
they are the same. -/
def relV : List (Id × Id) → Id → Id → Bool
  | [], y, y' => y == y'
  | (x, x') :: Γ, y, y' => if y == x then y' == x' else y' != x' && relV Γ y y'

/-- The pairs of each variable with itself. -/
def diag (xs : List Id) : List (Id × Id) := xs.zip xs

/-- Whether `e'` is `e` where the variables are renamed with `Γ`, and the bound ones with the
names that `e'` binds them to, through the operands of `safeP`, `n` deep. -/
def ren : List (Id × Id) → Nat → Expr → Expr → Bool
  | _, 0, _, _ => false
  | Γ, n + 1, e, e' =>
    let all (es es' : List Expr) : Bool :=
      es.length == es'.length && (es.zip es').all fun p => ren Γ n p.1 p.2
    match e, e' with
    | .Variable y, .Variable y' => relV Γ y y'
    | .IntegerLiteral i, .IntegerLiteral j => i == j
    | .BooleanLiteral a, .BooleanLiteral b => a == b
    | .Let x a b, .Let x' a' b' => ren Γ n a a' && ren ((x, x') :: Γ) n b b'
    | .Assume p a, .Assume p' a' => ren Γ n p p' && ren Γ n a a'
    | .Not a, .Not a' => ren Γ n a a'
    | .UMinus a, .UMinus a' => ren Γ n a a'
    | .IsConstructor a c, .IsConstructor a' c' => c == c' && ren Γ n a a'
    | .ADTSelector a f, .ADTSelector a' f' => f == f' && ren Γ n a a'
    | .Equals a b, .Equals a' b' => ren Γ n a a' && ren Γ n b b'
    | .Implies a b, .Implies a' b' => ren Γ n a a' && ren Γ n b b'
    | .Plus a b, .Plus a' b' => ren Γ n a a' && ren Γ n b b'
    | .Minus a b, .Minus a' b' => ren Γ n a a' && ren Γ n b b'
    | .Times a b, .Times a' b' => ren Γ n a a' && ren Γ n b b'
    | .LessThan a b, .LessThan a' b' => ren Γ n a a' && ren Γ n b b'
    | .GreaterThan a b, .GreaterThan a' b' => ren Γ n a a' && ren Γ n b b'
    | .LessEquals a b, .LessEquals a' b' => ren Γ n a a' && ren Γ n b b'
    | .GreaterEquals a b, .GreaterEquals a' b' => ren Γ n a a' && ren Γ n b b'
    | .IfExpr c a b, .IfExpr c' a' b' => ren Γ n c c' && ren Γ n a a' && ren Γ n b b'
    | .And es, .And es' => all es es'
    | .Or es, .Or es' => all es es'
    | .FunctionInvocation f tps es, .FunctionInvocation f' tps' es' =>
      f == f' && tps.isEmpty && tps'.isEmpty && all es es'
    | .Application f es, .Application f' es' => ren Γ n f f' && all es es'
    | .Lambda ps b, .Lambda ps' b' => (param_ids ps).length == (param_ids ps').length &&
      ren ((param_ids ps).zip (param_ids ps') ++ Γ) n b b'
    | .Forall ps b, .Forall ps' b' =>
      psEq ps ps' && ren ((param_ids ps).zip (param_ids ps') ++ Γ) n b b'
    | .ADT c tps es, .ADT c' tps' es' => c == c' && primsEq tps tps' && all es es'
    | _, _ => false

theorem primEq_eq : ∀ {T T' : Ty}, primEq T T' = true → T = T'
  | .IntegerType, .IntegerType, _ | .BooleanType, .BooleanType, _ => rfl
  | T, T', h => by cases T <;> cases T' <;> simp_all [primEq]

theorem primEq_self : ∀ {T : Ty}, primParam T = true → primEq T T = true
  | .IntegerType, _ | .BooleanType, _ => rfl
  | T, h => by cases T <;> simp_all [primParam, primEq]

theorem primsEq_eq : ∀ {Ts Ts' : List Ty}, primsEq Ts Ts' = true → Ts = Ts'
  | [], [], _ => rfl
  | T :: Ts, T' :: Ts', h => by
    simp only [primsEq, Bool.and_eq_true] at h
    rw [primEq_eq h.1, primsEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [primsEq] at h

theorem primsEq_self : ∀ {Ts : List Ty}, Ts.all primParam = true → primsEq Ts Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [primsEq, primEq_self h.1, primsEq_self h.2]

theorem psEq_len : ∀ {ps ps' : List Param}, psEq ps ps' = true →
    (param_ids ps).length = (param_ids ps').length
  | [], [], _ => rfl
  | .Param x T :: ps, .Param x' T' :: ps', h => by
    simp only [psEq, Bool.and_eq_true] at h
    simp [param_ids, psEq_len h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [psEq] at h

theorem psEq_self : ∀ {ps : List Param}, (ps.all fun p => match p with
    | .Param _ T => primParam T) = true → psEq ps ps = true
  | [], _ => rfl
  | .Param x T :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [psEq, primEq_self h.1, psEq_self h.2]

theorem psEq_prim : ∀ {ps ps' : List Param}, psEq ps ps' = true → (ps'.all fun p => match p with
    | .Param _ T => primParam T) = true
  | [], [], _ => rfl
  | .Param x T :: ps, .Param x' T' :: ps', h => by
    simp only [psEq, Bool.and_eq_true] at h
    have hT := primEq_eq h.1
    subst hT
    simp only [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, psEq_prim h.2⟩
    cases T <;> simp_all [primEq, primParam]
  | [], _ :: _, h | _ :: _, [], h => by simp [psEq] at h

theorem relV_nil {y y' : Id} (h : relV [] y y' = true) : y' = y := by
  simp only [relV, beq_iff_eq] at h; exact h.symm

theorem relV_cons {x x' y y' : Id} {Γ : List (Id × Id)}
    (h : relV ((x, x') :: Γ) y y' = true) :
    (y = x ∧ y' = x') ∨ (y ≠ x ∧ y' ≠ x' ∧ relV Γ y y' = true) := by
  simp only [relV] at h
  by_cases hy : y = x
  · subst hy; simp at h; exact .inl ⟨rfl, h⟩
  · simp only [beq_iff_eq, hy, ite_false, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact .inr ⟨hy, h.1, h.2⟩

theorem relV_self : ∀ {Γ : List (Id × Id)}, (∀ p ∈ Γ, p.1 = p.2) → ∀ y, relV Γ y y = true
  | [], _, y => by simp [relV]
  | (x, x') :: Γ, h, y => by
    have hx : x = x' := h (x, x') List.mem_cons_self
    subst hx
    have ih := relV_self (fun p hp => h p (List.mem_cons_of_mem _ hp)) y
    by_cases hy : y = x
    · subst hy; simp [relV]
    · simp [relV, hy, ih]

theorem diag_self {Γ : List (Id × Id)} (h : ∀ p ∈ Γ, p.1 = p.2) :
    ∀ (ids : List Id), ∀ p ∈ diag ids ++ Γ, p.1 = p.2
  | [], p, hp => h p (by simpa [diag] using hp)
  | x :: ids, p, hp => by
    simp only [diag, List.zip_cons_cons, List.cons_append, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact diag_self h ids p (by simpa [diag] using hp)

/-- Lists whose terms are related position by position. -/
theorem ren_all {Γ : List (Id × Id)} {n : Nat} : ∀ {es es' : List Expr},
    (es.length = es'.length ∧ ∀ a b, (a, b) ∈ es.zip es' → ren Γ n a b = true) →
      Rel2 (fun a a' => ren Γ n a a' = true) es es'
  | [], [], _ => .nil
  | a :: es, a' :: es', h => by
    simp only [List.length_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq,
      Nat.add_right_cancel_iff] at h
    exact .cons (h.2 a a' (.inl ⟨rfl, rfl⟩)) (ren_all ⟨h.1, fun x y hm => h.2 x y (.inr hm)⟩)
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem ren_var {Γ : List (Id × Id)} {m : Nat} {y : Id} {e' : Expr}
    (h : ren Γ (m + 1) (.Variable y) e' = true) :
    ∃ y', e' = .Variable y' ∧ relV Γ y y' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, rfl, h⟩

theorem ren_int {Γ : List (Id × Id)} {m : Nat} {i : Int} {e' : Expr}
    (h : ren Γ (m + 1) (.IntegerLiteral i) e' = true) :
    e' = .IntegerLiteral i := by
  cases e' <;> simp [ren] at h
  subst h; rfl

theorem ren_bool {Γ : List (Id × Id)} {m : Nat} {b : Bool} {e' : Expr}
    (h : ren Γ (m + 1) (.BooleanLiteral b) e' = true) :
    e' = .BooleanLiteral b := by
  cases e' <;> simp [ren] at h
  subst h; rfl

theorem ren_let {Γ : List (Id × Id)} {m : Nat} {x : Id} {a b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.Let x a b) e' = true) :
    ∃ x' a' b', e' = .Let x' a' b' ∧ ren Γ m a a' = true ∧
      ren ((x, x') :: Γ) m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, _, rfl, h⟩

theorem ren_not {Γ : List (Id × Id)} {m : Nat} {a : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.Not a) e' = true) :
    ∃ a', e' = .Not a' ∧ ren Γ m a a' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, rfl, h⟩

theorem ren_uminus {Γ : List (Id × Id)} {m : Nat} {a : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.UMinus a) e' = true) :
    ∃ a', e' = .UMinus a' ∧ ren Γ m a a' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, rfl, h⟩

theorem ren_isc {Γ : List (Id × Id)} {m : Nat} {a : Expr} {c : Id} {e' : Expr}
    (h : ren Γ (m + 1) (.IsConstructor a c) e' = true) :
    ∃ a', e' = .IsConstructor a' c ∧ ren Γ m a a' = true := by
  cases e' <;> simp [ren] at h
  obtain ⟨rfl, h⟩ := h; exact ⟨_, rfl, h⟩

theorem ren_sel {Γ : List (Id × Id)} {m : Nat} {a : Expr} {f : Id} {e' : Expr}
    (h : ren Γ (m + 1) (.ADTSelector a f) e' = true) :
    ∃ a', e' = .ADTSelector a' f ∧ ren Γ m a a' = true := by
  cases e' <;> simp [ren] at h
  obtain ⟨rfl, h⟩ := h; exact ⟨_, rfl, h⟩

theorem ren_assume {Γ : List (Id × Id)} {m : Nat} {a b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.Assume a b) e' = true) :
    ∃ a' b', e' = .Assume a' b' ∧ ren Γ m a a' = true ∧ ren Γ m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h⟩

theorem ren_equals {Γ : List (Id × Id)} {m : Nat} {a b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.Equals a b) e' = true) :
    ∃ a' b', e' = .Equals a' b' ∧ ren Γ m a a' = true ∧ ren Γ m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h⟩

theorem ren_implies {Γ : List (Id × Id)} {m : Nat} {a b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.Implies a b) e' = true) :
    ∃ a' b', e' = .Implies a' b' ∧ ren Γ m a a' = true ∧ ren Γ m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h⟩

theorem ren_plus {Γ : List (Id × Id)} {m : Nat} {a b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.Plus a b) e' = true) :
    ∃ a' b', e' = .Plus a' b' ∧ ren Γ m a a' = true ∧ ren Γ m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h⟩

theorem ren_minus {Γ : List (Id × Id)} {m : Nat} {a b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.Minus a b) e' = true) :
    ∃ a' b', e' = .Minus a' b' ∧ ren Γ m a a' = true ∧ ren Γ m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h⟩

theorem ren_times {Γ : List (Id × Id)} {m : Nat} {a b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.Times a b) e' = true) :
    ∃ a' b', e' = .Times a' b' ∧ ren Γ m a a' = true ∧ ren Γ m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h⟩

theorem ren_lessthan {Γ : List (Id × Id)} {m : Nat} {a b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.LessThan a b) e' = true) :
    ∃ a' b', e' = .LessThan a' b' ∧ ren Γ m a a' = true ∧ ren Γ m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h⟩

theorem ren_greaterthan {Γ : List (Id × Id)} {m : Nat} {a b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.GreaterThan a b) e' = true) :
    ∃ a' b', e' = .GreaterThan a' b' ∧ ren Γ m a a' = true ∧ ren Γ m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h⟩

theorem ren_lessequals {Γ : List (Id × Id)} {m : Nat} {a b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.LessEquals a b) e' = true) :
    ∃ a' b', e' = .LessEquals a' b' ∧ ren Γ m a a' = true ∧ ren Γ m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h⟩

theorem ren_greaterequals {Γ : List (Id × Id)} {m : Nat} {a b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.GreaterEquals a b) e' = true) :
    ∃ a' b', e' = .GreaterEquals a' b' ∧ ren Γ m a a' = true ∧ ren Γ m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h⟩

theorem ren_ite {Γ : List (Id × Id)} {m : Nat} {c a b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.IfExpr c a b) e' = true) :
    ∃ c' a' b', e' = .IfExpr c' a' b' ∧ ren Γ m c c' = true ∧ ren Γ m a a' = true ∧
      ren Γ m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, _, rfl, h.1.1, h.1.2, h.2⟩

theorem ren_and {Γ : List (Id × Id)} {m : Nat} {es : List Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.And es) e' = true) :
    ∃ es', e' = .And es' ∧
      (es.length = es'.length ∧ ∀ a b, (a, b) ∈ es.zip es' → ren Γ m a b = true) := by
  cases e' <;> simp [ren] at h
  exact ⟨_, rfl, h⟩

theorem ren_or {Γ : List (Id × Id)} {m : Nat} {es : List Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.Or es) e' = true) :
    ∃ es', e' = .Or es' ∧
      (es.length = es'.length ∧ ∀ a b, (a, b) ∈ es.zip es' → ren Γ m a b = true) := by
  cases e' <;> simp [ren] at h
  exact ⟨_, rfl, h⟩

theorem ren_call {Γ : List (Id × Id)} {m : Nat} {f : Id} {tps : List Ty} {es : List Expr}
    {e' : Expr}
    (h : ren Γ (m + 1) (.FunctionInvocation f tps es) e' = true) :
    ∃ tps' es', e' = .FunctionInvocation f tps' es' ∧ tps = [] ∧ tps' = [] ∧
      (es.length = es'.length ∧ ∀ a b, (a, b) ∈ es.zip es' → ren Γ m a b = true) := by
  cases e' <;> simp [ren] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h; exact ⟨_, _, rfl, rfl, rfl, h⟩

theorem ren_app {Γ : List (Id × Id)} {m : Nat} {f : Expr} {es : List Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.Application f es) e' = true) :
    ∃ f' es', e' = .Application f' es' ∧ ren Γ m f f' = true ∧
      (es.length = es'.length ∧ ∀ a b, (a, b) ∈ es.zip es' → ren Γ m a b = true) := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem ren_lam {Γ : List (Id × Id)} {m : Nat} {ps : List Param} {b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.Lambda ps b) e' = true) :
    ∃ ps' b', e' = .Lambda ps' b' ∧ (param_ids ps).length = (param_ids ps').length ∧
      ren ((param_ids ps).zip (param_ids ps') ++ Γ) m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem ren_forall {Γ : List (Id × Id)} {m : Nat} {ps : List Param} {b : Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.Forall ps b) e' = true) :
    ∃ ps' b', e' = .Forall ps' b' ∧ psEq ps ps' = true ∧
      ren ((param_ids ps).zip (param_ids ps') ++ Γ) m b b' = true := by
  cases e' <;> simp [ren] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem ren_adt {Γ : List (Id × Id)} {m : Nat} {c : Id} {tps : List Ty} {es : List Expr} {e' : Expr}
    (h : ren Γ (m + 1) (.ADT c tps es) e' = true) :
    ∃ tps' es', e' = .ADT c tps' es' ∧ primsEq tps tps' = true ∧
      (es.length = es'.length ∧ ∀ a b, (a, b) ∈ es.zip es' → ren Γ m a b = true) := by
  cases e' <;> simp [ren] at h
  obtain ⟨⟨rfl, h1⟩, h2⟩ := h; exact ⟨_, _, rfl, h1, h2⟩

section
variable (O : Oracle) (P : Program) (ok : Id → Bool) (cs : List Constructor) (ss : List ADTSort)

mutual
/-- Values that are the same up to closures that have related values at the same arguments and
fuel, or that are the same lambda of `safeP` in environments of related values. -/
inductive XR : Value → Value → Prop where
  | refl (v : Value) : XR v v
  | adt {c : Id} {tps : List Ty} {vs vs' : List Value} (h : XRs vs vs') :
      XR (.ADTV c tps vs) (.ADTV c tps vs')
  | set {B B' : Ty} {xs xs' : List Value} (h : XRs xs xs') : XR (.SetV B xs) (.SetV B' xs')
  | clo {ps ps' : List Param} {b b' : Expr} {e e' : Env}
      (hok : ∀ fuel vs, (∃ a, apply O P fuel (.ClosureV ps b e) vs = .Ok a) →
        ∃ a', apply O P fuel (.ClosureV ps' b' e') vs = .Ok a')
      (hr : ∀ fuel vs a a', apply O P fuel (.ClosureV ps b e) vs = .Ok a →
        apply O P fuel (.ClosureV ps' b' e') vs = .Ok a' → XR a a') :
      XR (.ClosureV ps b e) (.ClosureV ps' b' e')
  | lam {X : List Id} {Γ : List (Id × Id)} {n m : Nat} {ps ps' : List Param} {b b' : Expr}
      {tys tys' : List TypeBinding} {vars vars' : List Binding}
      (hb : safeP ok cs ss (X.filter fun y => !(param_ids ps).contains y) n b = true)
      (hp : (param_ids ps).length = (param_ids ps').length)
      (hr : ren ((param_ids ps).zip (param_ids ps') ++ Γ) m b b' = true)
      (hX : ∀ y y', relV Γ y y' = true → y ∈ X → ∀ v, lookup_var vars y = .Ok v →
        ∃ v', lookup_var vars' y' = .Ok v')
      (hXr : ∀ y y', relV Γ y y' = true → y ∈ X → ∀ v v', lookup_var vars y = .Ok v →
        lookup_var vars' y' = .Ok v' → XR v v')
      (hN : ∀ y y', relV Γ y y' = true → y ∉ X → ∀ v, lookup_var vars y = .Ok v →
        lookup_var vars' y' = .Ok v) :
      XR (.ClosureV ps b (.Env tys vars)) (.ClosureV ps' b' (.Env tys' vars'))
/-- Lists of related values, position by position. -/
inductive XRs : List Value → List Value → Prop where
  | nil : XRs [] []
  | cons {v v' : Value} {vs vs' : List Value} (h : XR v v') (hs : XRs vs vs') :
      XRs (v :: vs) (v' :: vs')
end

/-- The variables `X` have values in `E2` related to those in `E1`, and the others the same
values, where they have values in `E1`. The types of the environments don't matter to the
terms of `safeP`. -/
def EnvXR (X : List Id) (E1 E2 : Env) : Prop :=
  (∀ y, y ∈ X → ∀ v, lookup_var (env_vars E1) y = .Ok v →
      ∃ v', lookup_var (env_vars E2) y = .Ok v' ∧ XR O P ok cs ss v v') ∧
    (∀ y, y ∉ X → ∀ v, lookup_var (env_vars E1) y = .Ok v → lookup_var (env_vars E2) y = .Ok v)

/-- `EnvXR` up to the renaming `Γ`: the variables of `E2` that `Γ` relates to those of `E1` have
their values. -/
def EnvR (Γ : List (Id × Id)) (X : List Id) (E1 E2 : Env) : Prop :=
  (∀ y y', relV Γ y y' = true → y ∈ X → ∀ v, lookup_var (env_vars E1) y = .Ok v →
      ∃ v', lookup_var (env_vars E2) y' = .Ok v' ∧ XR O P ok cs ss v v') ∧
    (∀ y y', relV Γ y y' = true → y ∉ X → ∀ v, lookup_var (env_vars E1) y = .Ok v →
      lookup_var (env_vars E2) y' = .Ok v)

end

section
variable {O : Oracle} {P : Program} {ok : Id → Bool} {cs : List Constructor}
  {ss : List ADTSort}

/-- Values related up to closures with `Ext` are related with `XR`. -/
theorem ext_xr {a a' : Value} (h : Ext O P a a') : XR O P ok cs ss a a' :=
  Ext.rec (motive_1 := fun a a' _ => XR O P ok cs ss a a')
    (motive_2 := fun xs xs' _ => XRs O P ok cs ss xs xs')
    (fun v => .refl v) (fun _ ih => .adt ih) (fun _ ih => .set ih)
    (fun _ hok _ _ _ ih => .clo hok fun fuel vs a a' ha ha' => ih fuel vs a a' ha ha')
    .nil (fun _ _ ih ihs => .cons ih ihs) h

theorem xrs_refl : ∀ xs : List Value, XRs O P ok cs ss xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (xrs_refl xs)

/-- Closures are compared alike where the program doesn't compare functions. -/
theorem same_clo_no (hO : O.Sound) (hNo : funEq P = false) {ps ps' : List Param} {b b' : Expr}
    {e e' : Env} : Same O P (.ClosureV ps b e) (.ClosureV ps' b' e') := by
  obtain ⟨_, _, _, _, eq⟩ := P
  cases eq
  · intro x
    constructor
    · rw [hO.value_eq, hO.value_eq]; cases x <;> simp
    · rw [hO.value_eq, hO.value_eq]
  · simp [funEq] at hNo

/-- The equality compares related values alike, where the sorts have no equalities of their own
and the program doesn't compare functions. -/
theorem xr_same (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) (hNo : funEq P = false)
    {a a' : Value} (h : XR O P ok cs ss a a') : Same O P a a' :=
  XR.rec (motive_1 := fun a a' _ => Same O P a a') (motive_2 := fun xs xs' _ => Sames O P xs xs')
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ ih => same_adt hO hEq ih) (fun _ ih => same_set hO ih)
    (fun _ _ _ => same_clo_no hO hNo) (fun _ _ _ _ _ _ _ => same_clo_no hO hNo) .nil
    (fun _ _ ih ihs => .cons ih ihs) h

theorem xr_bool {b : Bool} {v : Value} (h : XR O P ok cs ss (.BoolV b) v) : v = .BoolV b := by
  cases h; rfl

/-- A value related to one that is neither a construction, a set nor a closure is that
value. -/
theorem xr_flat {a a' : Value} (h : XR O P ok cs ss a a')
    (ha : ∀ c tps vs, a ≠ .ADTV c tps vs) (hs : ∀ B xs, a ≠ .SetV B xs)
    (hc : ∀ ps b e, a ≠ .ClosureV ps b e) : a' = a := by
  cases h with
  | refl => rfl
  | adt _ => exact absurd rfl (ha _ _ _)
  | set _ => exact absurd rfl (hs _ _)
  | clo _ _ => exact absurd rfl (hc _ _ _)
  | lam _ _ _ _ _ _ => exact absurd rfl (hc _ _ _)

theorem select_xr {sel : Id} : ∀ {fs : List Param} {vs vs' : List Value} {w : Value},
    XRs O P ok cs ss vs vs' → select_field fs vs sel = .Ok w →
      ∃ w', select_field fs vs' sel = .Ok w' ∧ XR O P ok cs ss w w'
  | [], _, _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, [], _, _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, v :: vs, _, w, .cons he hs, h => by
    simp only [select_field] at h ⊢
    by_cases hf : f = sel
    · simp only [hf, dite_true] at h ⊢; cases h; exact ⟨_, rfl, he⟩
    · simp only [hf, dite_false] at h ⊢; exact select_xr hs h

theorem envXR_bind {X : List Id} {tys1 tys2 : List TypeBinding} {vars1 vars2 : List Binding}
    (h : EnvXR O P ok cs ss X (.Env tys1 vars1) (.Env tys2 vars2)) {ids : List Id}
    {vs : List Value} {bs : List Binding} (hb : bind_all ids vs = .Ok bs) :
    EnvXR O P ok cs ss (X.filter fun y => !ids.contains y)
      (.Env tys1 (append_env bs vars1)) (.Env tys2 (append_env bs vars2)) := by
  refine ⟨fun y hy v hv => ?_, fun y hy v hv => ?_⟩
  · simp only [List.mem_filter, Bool.not_eq_true', contains_false] at hy
    simp only [env_vars, lookup_append ids vs hb, hy.2, ite_false] at hv ⊢
    exact h.1 y hy.1 v hv
  · simp only [env_vars, lookup_append ids vs hb] at hv ⊢
    by_cases hi : y ∈ ids
    · simp only [hi, ite_true] at hv ⊢; exact hv
    · simp only [hi, ite_false] at hv ⊢
      have : y ∉ X := fun hx => hy (by simp [List.mem_filter, hx, hi])
      exact h.2 y this v hv

theorem envXR_let {X : List Id} {E1 E2 : Env} (h : EnvXR O P ok cs ss X E1 E2) {x : Id}
    {v v' : Value} (hv : XR O P ok cs ss v v') :
    EnvXR O P ok cs ss (x :: X) (env_bind E1 x v) (env_bind E2 x v') := by
  obtain ⟨tys1, vars1⟩ := E1
  obtain ⟨tys2, vars2⟩ := E2
  refine ⟨fun y hy u hu => ?_, fun y hy u hu => ?_⟩
  · simp only [env_bind, env_vars, lookup_var] at hu ⊢
    by_cases hyx : y = x
    · simp only [hyx, dite_true] at hu ⊢; cases hu; exact ⟨_, rfl, hv⟩
    · simp only [hyx, dite_false] at hu ⊢
      exact h.1 y (by simpa [hyx] using hy) u hu
  · simp only [List.mem_cons, not_or] at hy
    simp only [env_bind, env_vars, lookup_var, hy.1, dite_false] at hu ⊢
    exact h.2 y hy.2 u hu

theorem eq_args {fuel : Int} {E1 E2 : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∀ v, eval O P fuel E1 e = .Ok v → eval O P fuel E2 e = .Ok v) →
      ∀ vs, eval_list O P fuel E1 es = .Ok vs → eval_list O P fuel E2 es = .Ok vs
  | [], _, vs, h => by rw [eval_list] at h ⊢; exact h
  | e :: es, hg, vs, h => by
    rw [eval_list] at h ⊢
    cases h1 : eval O P fuel E1 e with
    | Ok u =>
      rw [h1] at h
      cases h2 : eval_list O P fuel E1 es with
      | Ok us =>
        rw [h2] at h
        rw [hg e List.mem_cons_self u h1,
          eq_args (fun a ha => hg a (List.mem_cons_of_mem _ ha)) us h2]
        exact h
      | _ => rw [h2] at h; cases h
    | _ => rw [h1] at h; cases h

theorem atom_evalX {X : List Id} {E1 E2 : Env} (h : EnvXR O P ok cs ss X E1 E2)
    {fuel : Int} : ∀ {e : Expr}, atomFree X e = true → ∀ v, eval O P fuel E1 e = .Ok v →
      eval O P fuel E2 e = .Ok v
  | .Variable y, ha, v, hv => by
    simp only [atomFree, Bool.not_eq_true', contains_false] at ha
    simp only [eval] at hv ⊢; exact h.2 y ha v hv
  | .IntegerLiteral _, _, v, hv => by simpa [eval] using hv
  | .BooleanLiteral _, _, v, hv => by simpa [eval] using hv

theorem atoms_evalX {X : List Id} {E1 E2 : Env} (h : EnvXR O P ok cs ss X E1 E2)
    {fuel : Int} {es : List Expr} (ha : es.all (atomFree X) = true) :
      ∀ vs, eval_list O P fuel E1 es = .Ok vs → eval_list O P fuel E2 es = .Ok vs :=
  eq_args fun e he => atom_evalX h (List.all_eq_true.mp ha e he)

/-- Whether values have the types of parameters of the integers or the Booleans doesn't depend
on the environment. -/
theorem pht_prim (hO : O.Sound) : ∀ {ps : List Param}, (ps.all fun p => match p with
    | .Param _ T => primParam T) = true → ∀ (vs : List Value) (E E' : Env),
      O.params_have_types P E vs ps = O.params_have_types P E' vs ps
  | [], _, vs, E, E' => by rw [hO.params_have_types, hO.params_have_types]
  | .Param x T :: ps, h, vs, E, E' => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [hO.params_have_types, hO.params_have_types]
    cases vs with
    | nil => rfl
    | cons v rest =>
      simp only
      rw [pht_prim hO h.2 rest (env_bind E x v) (env_bind E' x v)]
      cases T <;> simp [primParam] at h <;> simp [hO.has_type]

/-- `pht_prim` for parameters of the same types and other names. -/
theorem pht_ren (hO : O.Sound) : ∀ {ps ps' : List Param}, psEq ps ps' = true →
    ∀ (vs : List Value) (E E' : Env),
      O.params_have_types P E vs ps = O.params_have_types P E' vs ps'
  | [], [], _, vs, E, E' => by rw [hO.params_have_types, hO.params_have_types]
  | .Param x T :: ps, .Param x' T' :: ps', h, vs, E, E' => by
    simp only [psEq, Bool.and_eq_true] at h
    have hT := primEq_eq h.1
    subst hT
    rw [hO.params_have_types, hO.params_have_types]
    cases vs with
    | nil => rfl
    | cons v rest =>
      simp only
      rw [pht_ren hO h.2 rest (env_bind E x v) (env_bind E' x' v)]
      cases T <;> simp [primEq] at h <;> simp [hO.has_type]
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp [psEq] at h

/-- A construction, a set or a closure. -/
def Bad (v : Value) : Prop :=
  (∃ c tps vs, v = .ADTV c tps vs) ∨ (∃ B xs, v = .SetV B xs) ∨ ∃ ps b e, v = .ClosureV ps b e

theorem xr_bad {a a' : Value} (h : XR O P ok cs ss a a') : a' = a ∨ Bad a := by
  cases h with
  | refl => exact .inl rfl
  | adt _ => exact .inr (.inl ⟨_, _, _, rfl⟩)
  | set _ => exact .inr (.inr (.inl ⟨_, _, rfl⟩))
  | clo _ _ => exact .inr (.inr (.inr ⟨_, _, _, rfl⟩))
  | lam _ _ _ _ _ _ => exact .inr (.inr (.inr ⟨_, _, _, rfl⟩))

/-- An operation that has no value at constructions and closures has the same result at related
values, where it doesn't get stuck. -/
theorem op2_eq {β : Type} {f : Value → Value → Result β}
    (hf : ∀ a b, Bad a ∨ Bad b → f a b = .Stuck) {a a' b b' : Value}
    (ha : XR O P ok cs ss a a') (hb : XR O P ok cs ss b b') (hs : f a b ≠ .Stuck) :
    f a' b' = f a b := by
  rcases xr_bad ha with rfl | h1
  · rcases xr_bad hb with rfl | h2
    · rfl
    · exact absurd (hf _ _ (.inr h2)) hs
  · exact absurd (hf _ _ (.inl h1)) hs

theorem op1_eq {β : Type} {f : Value → Result β} (hf : ∀ a, Bad a → f a = .Stuck) {a a' : Value}
    (ha : XR O P ok cs ss a a') (hs : f a ≠ .Stuck) : f a' = f a := by
  rcases xr_bad ha with rfl | h1
  · rfl
  · exact absurd (hf _ h1) hs

end

section
variable {O : Oracle} {P : Program}

theorem plus_bad : ∀ a b, Bad a ∨ Bad b → arith_plus a b = .Stuck := by
  rintro a b ((⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) |
    (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩)) <;>
    first | rfl | (cases a <;> rfl)

theorem minus_bad : ∀ a b, Bad a ∨ Bad b → arith_minus a b = .Stuck := by
  rintro a b ((⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) |
    (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩)) <;>
    first | rfl | (cases a <;> rfl)

theorem times_bad : ∀ a b, Bad a ∨ Bad b → arith_times a b = .Stuck := by
  rintro a b ((⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) |
    (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩)) <;>
    first | rfl | (cases a <;> rfl)

theorem lt_bad : ∀ a b, Bad a ∨ Bad b → arith_lt a b = .Stuck := by
  rintro a b ((⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) |
    (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩)) <;>
    first | rfl | (cases a <;> rfl)

theorem le_bad : ∀ a b, Bad a ∨ Bad b → arith_le a b = .Stuck := by
  intro a b h
  simp only [arith_le, lt_bad b a h.symm]

theorem neg_bad : ∀ a, Bad a → arith_neg a = .Stuck := by
  rintro a (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩) <;> rfl

end

section
variable {O : Oracle} {P : Program} {ok : Id → Bool} {cs : List Constructor}
  {ss : List ADTSort}


variable (O P ok cs ss) in
/-- `e` evaluates with the fuel `fuel` in `E2` to a value related to its value in `E1`. -/
def Good (fuel : Int) (E1 E2 : Env) (e e' : Expr) : Prop :=
  ∀ v, eval O P fuel E1 e = .Ok v → ∃ v', eval O P fuel E2 e' = .Ok v' ∧ XR O P ok cs ss v v'

theorem eq_plus {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    ∀ v, eval O P fuel E1 (.Plus a b) = .Ok v →
      eval O P fuel E2 (.Plus a' b') = .Ok v := by
  intro v hv
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok x =>
    rw [h1] at hv
    cases h2 : eval O P fuel E1 b with
    | Ok y =>
      rw [h2] at hv
      obtain ⟨x', h1', hx⟩ := ha x h1
      obtain ⟨y', h2', hy⟩ := hb y h2
      rw [h1', h2']
      simp only at hv ⊢
      have hs : arith_plus x y ≠ .Stuck := fun h => by rw [h] at hv; cases hv
      rw [op2_eq plus_bad hx hy hs]
      exact hv
    | _ => rw [h2] at hv; cases hv
  | _ => rw [h1] at hv; cases hv

theorem eq_minus {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    ∀ v, eval O P fuel E1 (.Minus a b) = .Ok v →
      eval O P fuel E2 (.Minus a' b') = .Ok v := by
  intro v hv
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok x =>
    rw [h1] at hv
    cases h2 : eval O P fuel E1 b with
    | Ok y =>
      rw [h2] at hv
      obtain ⟨x', h1', hx⟩ := ha x h1
      obtain ⟨y', h2', hy⟩ := hb y h2
      rw [h1', h2']
      simp only at hv ⊢
      have hs : arith_minus x y ≠ .Stuck := fun h => by rw [h] at hv; cases hv
      rw [op2_eq minus_bad hx hy hs]
      exact hv
    | _ => rw [h2] at hv; cases hv
  | _ => rw [h1] at hv; cases hv

theorem eq_times {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    ∀ v, eval O P fuel E1 (.Times a b) = .Ok v →
      eval O P fuel E2 (.Times a' b') = .Ok v := by
  intro v hv
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok x =>
    rw [h1] at hv
    cases h2 : eval O P fuel E1 b with
    | Ok y =>
      rw [h2] at hv
      obtain ⟨x', h1', hx⟩ := ha x h1
      obtain ⟨y', h2', hy⟩ := hb y h2
      rw [h1', h2']
      simp only at hv ⊢
      have hs : arith_times x y ≠ .Stuck := fun h => by rw [h] at hv; cases hv
      rw [op2_eq times_bad hx hy hs]
      exact hv
    | _ => rw [h2] at hv; cases hv
  | _ => rw [h1] at hv; cases hv

theorem eq_lessthan {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    ∀ v, eval O P fuel E1 (.LessThan a b) = .Ok v →
      eval O P fuel E2 (.LessThan a' b') = .Ok v := by
  intro v hv
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok x =>
    rw [h1] at hv
    cases h2 : eval O P fuel E1 b with
    | Ok y =>
      rw [h2] at hv
      obtain ⟨x', h1', hx⟩ := ha x h1
      obtain ⟨y', h2', hy⟩ := hb y h2
      rw [h1', h2']
      simp only at hv ⊢
      have hs : arith_lt x y ≠ .Stuck := fun h => by rw [h] at hv; cases hv
      rw [op2_eq lt_bad hx hy hs]
      exact hv
    | _ => rw [h2] at hv; cases hv
  | _ => rw [h1] at hv; cases hv

theorem eq_greaterthan {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    ∀ v, eval O P fuel E1 (.GreaterThan a b) = .Ok v →
      eval O P fuel E2 (.GreaterThan a' b') = .Ok v := by
  intro v hv
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok x =>
    rw [h1] at hv
    cases h2 : eval O P fuel E1 b with
    | Ok y =>
      rw [h2] at hv
      obtain ⟨x', h1', hx⟩ := ha x h1
      obtain ⟨y', h2', hy⟩ := hb y h2
      rw [h1', h2']
      simp only at hv ⊢
      have hs : arith_lt y x ≠ .Stuck := fun h => by rw [h] at hv; cases hv
      rw [op2_eq lt_bad hy hx hs]
      exact hv
    | _ => rw [h2] at hv; cases hv
  | _ => rw [h1] at hv; cases hv

theorem eq_lessequals {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    ∀ v, eval O P fuel E1 (.LessEquals a b) = .Ok v →
      eval O P fuel E2 (.LessEquals a' b') = .Ok v := by
  intro v hv
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok x =>
    rw [h1] at hv
    cases h2 : eval O P fuel E1 b with
    | Ok y =>
      rw [h2] at hv
      obtain ⟨x', h1', hx⟩ := ha x h1
      obtain ⟨y', h2', hy⟩ := hb y h2
      rw [h1', h2']
      simp only at hv ⊢
      have hs : arith_le x y ≠ .Stuck := fun h => by rw [h] at hv; cases hv
      rw [op2_eq le_bad hx hy hs]
      exact hv
    | _ => rw [h2] at hv; cases hv
  | _ => rw [h1] at hv; cases hv

theorem eq_greaterequals {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    ∀ v, eval O P fuel E1 (.GreaterEquals a b) = .Ok v →
      eval O P fuel E2 (.GreaterEquals a' b') = .Ok v := by
  intro v hv
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok x =>
    rw [h1] at hv
    cases h2 : eval O P fuel E1 b with
    | Ok y =>
      rw [h2] at hv
      obtain ⟨x', h1', hx⟩ := ha x h1
      obtain ⟨y', h2', hy⟩ := hb y h2
      rw [h1', h2']
      simp only at hv ⊢
      have hs : arith_le y x ≠ .Stuck := fun h => by rw [h] at hv; cases hv
      rw [op2_eq le_bad hy hx hs]
      exact hv
    | _ => rw [h2] at hv; cases hv
  | _ => rw [h1] at hv; cases hv

theorem eq_uminus {fuel : Int} {E1 E2 : Env} {a a' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') :
    ∀ v, eval O P fuel E1 (.UMinus a) = .Ok v →
      eval O P fuel E2 (.UMinus a') = .Ok v := by
  intro v hv
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok x =>
    rw [h1] at hv
    obtain ⟨x', h1', hx⟩ := ha x h1
    rw [h1']
    simp only at hv ⊢
    have hs : arith_neg x ≠ .Stuck := fun h => by rw [h] at hv; cases hv
    rw [op1_eq neg_bad hx hs]
    exact hv
  | _ => rw [h1] at hv; cases hv

/-- The Boolean value of a term, where its value in `E2` is related to that in `E1`. -/
theorem good_bool {fuel : Int} {E1 E2 : Env} {a a' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a')
    {b : Bool} (h : eval_bool O P fuel E1 a = .Ok b) : eval_bool O P fuel E2 a' = .Ok b := by
  simp only [eval_bool] at h ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok x =>
    rw [h1] at h
    obtain ⟨x', h1', hx⟩ := ha x h1
    rw [h1']
    cases x with
    | BoolV c => rw [xr_bool hx]; exact h
    | _ => cases h
  | _ => rw [h1] at h; cases h

/-- A term whose value in `E2` is that in `E1`. -/
theorem good_of_eq {fuel : Int} {E1 E2 : Env} {e e' : Expr}
    (h : ∀ v, eval O P fuel E1 e = .Ok v → eval O P fuel E2 e' = .Ok v) :
    Good O P ok cs ss fuel E1 E2 e e' := fun v hv => ⟨v, h v hv, .refl v⟩

theorem good_plus {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    Good O P ok cs ss fuel E1 E2 (.Plus a b) (.Plus a' b') :=
  good_of_eq (eq_plus ha hb)

theorem good_minus {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    Good O P ok cs ss fuel E1 E2 (.Minus a b) (.Minus a' b') :=
  good_of_eq (eq_minus ha hb)

theorem good_times {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    Good O P ok cs ss fuel E1 E2 (.Times a b) (.Times a' b') :=
  good_of_eq (eq_times ha hb)

theorem good_lessthan {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    Good O P ok cs ss fuel E1 E2 (.LessThan a b) (.LessThan a' b') :=
  good_of_eq (eq_lessthan ha hb)

theorem good_greaterthan {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    Good O P ok cs ss fuel E1 E2 (.GreaterThan a b) (.GreaterThan a' b') :=
  good_of_eq (eq_greaterthan ha hb)

theorem good_lessequals {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    Good O P ok cs ss fuel E1 E2 (.LessEquals a b) (.LessEquals a' b') :=
  good_of_eq (eq_lessequals ha hb)

theorem good_greaterequals {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    Good O P ok cs ss fuel E1 E2 (.GreaterEquals a b) (.GreaterEquals a' b') :=
  good_of_eq (eq_greaterequals ha hb)

theorem good_uminus {fuel : Int} {E1 E2 : Env} {a a' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') :
    Good O P ok cs ss fuel E1 E2 (.UMinus a) (.UMinus a') :=
  good_of_eq (eq_uminus ha)

theorem good_not {fuel : Int} {E1 E2 : Env} {a a' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') :
    Good O P ok cs ss fuel E1 E2 (.Not a) (.Not a') := good_of_eq fun v hv => by
  simp only [eval] at hv ⊢
  cases h1 : eval_bool O P fuel E1 a with
  | Ok b => rw [h1] at hv; rw [good_bool ha h1]; exact hv
  | _ => rw [h1] at hv; cases hv

theorem good_implies {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    Good O P ok cs ss fuel E1 E2 (.Implies a b) (.Implies a' b') := good_of_eq fun v hv => by
  simp only [eval] at hv ⊢
  cases h1 : eval_bool O P fuel E1 a with
  | Ok x =>
    rw [h1] at hv
    rw [good_bool ha h1]
    by_cases hx : x = true
    · simp only [hx, dite_true] at hv ⊢
      cases h2 : eval_bool O P fuel E1 b with
      | Ok y => rw [h2] at hv; rw [good_bool hb h2]; exact hv
      | _ => rw [h2] at hv; cases hv
    · simp only [hx] at hv ⊢; exact hv
  | _ => rw [h1] at hv; cases hv

theorem good_assume {fuel : Int} {E1 E2 : Env} {p p' a a' : Expr}
    (hp : Good O P ok cs ss fuel E1 E2 p p') (ha : Good O P ok cs ss fuel E1 E2 a a') :
    Good O P ok cs ss fuel E1 E2 (.Assume p a) (.Assume p' a') := fun v hv => by
  simp only [eval] at hv ⊢
  cases h1 : eval_bool O P fuel E1 p with
  | Ok x =>
    rw [h1] at hv
    rw [good_bool hp h1]
    by_cases hx : x = true
    · simp only [hx, dite_true] at hv ⊢; exact ha v hv
    · simp only [hx] at hv; cases hv
  | _ => rw [h1] at hv; cases hv

theorem good_ite {fuel : Int} {E1 E2 : Env} {c c' a a' b b' : Expr}
    (hc : Good O P ok cs ss fuel E1 E2 c c') (ha : Good O P ok cs ss fuel E1 E2 a a')
    (hb : Good O P ok cs ss fuel E1 E2 b b') :
    Good O P ok cs ss fuel E1 E2 (.IfExpr c a b) (.IfExpr c' a' b') :=
  fun v hv => by
  simp only [eval] at hv ⊢
  cases h1 : eval_bool O P fuel E1 c with
  | Ok x =>
    rw [h1] at hv
    rw [good_bool hc h1]
    by_cases hx : x = true
    · simp only [hx, dite_true] at hv ⊢; exact ha v hv
    · simp only [hx] at hv ⊢; exact hb v hv
  | _ => rw [h1] at hv; cases hv

theorem good_equals (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) (hNo : funEq P = false)
    {fuel : Int} {E1 E2 : Env} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a') (hb : Good O P ok cs ss fuel E1 E2 b b') :
    Good O P ok cs ss fuel E1 E2 (.Equals a b) (.Equals a' b') := good_of_eq fun v hv => by
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok x =>
    rw [h1] at hv
    cases h2 : eval O P fuel E1 b with
    | Ok y =>
      rw [h2] at hv
      obtain ⟨x', h1', hx⟩ := ha x h1
      obtain ⟨y', h2', hy⟩ := hb y h2
      rw [h1', h2']
      simp only at hv ⊢
      rw [← ((xr_same hO hEq hNo hy) x').1, ← ((xr_same hO hEq hNo hx) y).2]
      exact hv
    | _ => rw [h2] at hv; cases hv
  | _ => rw [h1] at hv; cases hv

theorem good_let {fuel : Int} {E1 E2 : Env} {x x' : Id} {a a' b b' : Expr}
    (ha : Good O P ok cs ss fuel E1 E2 a a')
    (hb : ∀ u u', XR O P ok cs ss u u' →
      Good O P ok cs ss fuel (env_bind E1 x u) (env_bind E2 x' u') b b') :
    Good O P ok cs ss fuel E1 E2 (.Let x a b) (.Let x' a' b') := fun v hv => by
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok u =>
    rw [h1] at hv
    obtain ⟨u', h1', hu⟩ := ha u h1
    rw [h1']
    exact hb u u' hu v hv
  | _ => rw [h1] at hv; cases hv

theorem good_isCtor {fuel : Int} {E1 E2 : Env} {a a' : Expr} {c : Id}
    (ha : Good O P ok cs ss fuel E1 E2 a a') :
    Good O P ok cs ss fuel E1 E2 (.IsConstructor a c) (.IsConstructor a' c) :=
  good_of_eq fun v hv => by
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok x =>
    rw [h1] at hv
    obtain ⟨x', h1', hx⟩ := ha x h1
    rw [h1']
    cases hx with
    | refl => exact hv
    | adt _ => exact hv
    | set _ => cases hv
    | clo _ _ => cases hv
    | lam _ _ _ _ _ _ => cases hv
  | _ => rw [h1] at hv; cases hv

theorem good_sel {fuel : Int} {E1 E2 : Env} {a a' : Expr} {f : Id}
    (ha : Good O P ok cs ss fuel E1 E2 a a') :
    Good O P ok cs ss fuel E1 E2 (.ADTSelector a f) (.ADTSelector a' f) := fun v hv => by
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel E1 a with
  | Ok x =>
    rw [h1] at hv
    obtain ⟨x', h1', hx⟩ := ha x h1
    rw [h1']
    cases hx with
    | refl => exact ⟨v, hv, .refl v⟩
    | adt hs =>
      obtain ⟨_, cs0, _, _, _⟩ := P
      simp only at hv ⊢
      cases hk : lookup_ctor cs0 _ with
      | Ok k =>
        rw [hk] at hv
        obtain ⟨_, _, fields⟩ := k
        exact select_xr hs hv
      | _ => rw [hk] at hv; cases hv
    | set _ => cases hv
    | clo _ _ => cases hv
    | lam _ _ _ _ _ _ => cases hv
  | _ => rw [h1] at hv; cases hv

theorem good_list {fuel : Int} {E1 E2 : Env} : ∀ {es es' : List Expr},
    Rel2 (Good O P ok cs ss fuel E1 E2) es es' → ∀ vs,
      eval_list O P fuel E1 es = .Ok vs →
        ∃ vs', eval_list O P fuel E2 es' = .Ok vs' ∧ XRs O P ok cs ss vs vs'
  | [], [], _, vs, h => by rw [eval_list] at h ⊢; cases h; exact ⟨[], rfl, .nil⟩
  | e :: es, e' :: es', .cons hg hgs, vs, h => by
    rw [eval_list] at h ⊢
    cases h1 : eval O P fuel E1 e with
    | Ok u =>
      rw [h1] at h
      cases h2 : eval_list O P fuel E1 es with
      | Ok us =>
        rw [h2] at h
        cases h
        obtain ⟨u', h1', hu⟩ := hg u h1
        obtain ⟨us', h2', hus⟩ := good_list hgs us h2
        rw [h1', h2']
        exact ⟨_, rfl, .cons hu hus⟩
      | _ => rw [h2] at h; cases h
    | _ => rw [h1] at h; cases h

theorem and_eq {fuel : Int} {E1 E2 : Env} : ∀ {es es' : List Expr},
    Rel2 (Good O P ok cs ss fuel E1 E2) es es' → ∀ v,
      eval_and O P fuel E1 es = .Ok v → eval_and O P fuel E2 es' = .Ok v
  | [], [], _, v, hv => by rw [eval_and] at hv ⊢; exact hv
  | e :: es, e' :: es', .cons hg hgs, v, hv => by
    rw [eval_and] at hv ⊢
    cases h1 : eval_bool O P fuel E1 e with
    | Ok x =>
      rw [h1] at hv
      rw [good_bool hg h1]
      by_cases hx : x = true
      · simp only [hx, dite_true] at hv ⊢
        exact and_eq hgs v hv
      · simp only [hx] at hv ⊢; exact hv
    | _ => rw [h1] at hv; cases hv

theorem or_eq {fuel : Int} {E1 E2 : Env} : ∀ {es es' : List Expr},
    Rel2 (Good O P ok cs ss fuel E1 E2) es es' → ∀ v,
      eval_or O P fuel E1 es = .Ok v → eval_or O P fuel E2 es' = .Ok v
  | [], [], _, v, hv => by rw [eval_or] at hv ⊢; exact hv
  | e :: es, e' :: es', .cons hg hgs, v, hv => by
    rw [eval_or] at hv ⊢
    cases h1 : eval_bool O P fuel E1 e with
    | Ok x =>
      rw [h1] at hv
      rw [good_bool hg h1]
      by_cases hx : x = true
      · simp only [hx, dite_true] at hv ⊢; exact hv
      · simp only [hx] at hv ⊢
        exact or_eq hgs v hv
    | _ => rw [h1] at hv; cases hv

theorem good_and {fuel : Int} {E1 E2 : Env} {es es' : List Expr}
    (hg : Rel2 (Good O P ok cs ss fuel E1 E2) es es') :
    Good O P ok cs ss fuel E1 E2 (.And es) (.And es') :=
  good_of_eq fun v hv => by simp only [eval] at hv ⊢; exact and_eq hg v hv

theorem good_or {fuel : Int} {E1 E2 : Env} {es es' : List Expr}
    (hg : Rel2 (Good O P ok cs ss fuel E1 E2) es es') :
    Good O P ok cs ss fuel E1 E2 (.Or es) (.Or es') :=
  good_of_eq fun v hv => by simp only [eval] at hv ⊢; exact or_eq hg v hv

/-- A list related to itself, where each of its terms is. -/
theorem forall₂_self {R : Expr → Expr → Prop} : ∀ {es : List Expr}, (∀ e ∈ es, R e e) →
    Rel2 R es es
  | [], _ => .nil
  | e :: _, h => .cons (h e List.mem_cons_self)
    (forall₂_self fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem bind_xr {T : List TypeBinding} : ∀ {ids : List Id} {vs vs' : List Value}
    {bs : List Binding}, XRs O P ok cs ss vs vs' → bind_all ids vs = .Ok bs →
      ∃ bs', bind_all ids vs' = .Ok bs' ∧ EnvXR O P ok cs ss ids (.Env T bs) (.Env T bs')
  | [], [], [], bs, .nil, h => by
    simp only [bind_all] at h ⊢; cases h
    exact ⟨[], rfl, fun y hy => by simp at hy, fun _ _ _ h => h⟩
  | [], _ :: _, _, _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, _, _, h => by simp [bind_all] at h
  | x :: xs, v :: vs, v' :: vs', bs, .cons hv hvs, h => by
    simp only [bind_all] at h ⊢
    cases h1 : bind_all xs vs with
    | Ok rest =>
      rw [h1] at h
      cases h
      obtain ⟨rest', h1', hE⟩ := bind_xr hvs h1
      rw [h1']
      exact ⟨_, rfl, envXR_let hE hv⟩
    | _ => rw [h1] at h; cases h

theorem good_adt (hO : O.Sound) {fns : List FunDef} {is : List Interpretation}
    {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm) {fuel : Int} {E1 E2 : Env}
    {c : Id} {tps : List Ty} {es es' : List Expr}
    (hnc : noInvCtor cs ss c = true) (htp : tps.all primParam = true)
    (hg : Rel2 (Good O P ok cs ss fuel E1 E2) es es') :
    Good O P ok cs ss fuel E1 E2 (.ADT c tps es) (.ADT c tps es') := fun v hv => by
  simp only [eval] at hv ⊢
  cases h1 : eval_list O P fuel E1 es with
  | Ok vs =>
    rw [h1] at hv
    obtain ⟨vs', h1', hvs⟩ := good_list hg vs h1
    rw [h1']
    simp only at hv ⊢
    rw [construct_noinv' hO hP hnc] at hv ⊢
    cases hv
    rw [resolve_prims hO htp, resolve_prims hO htp]
    exact ⟨_, rfl, .adt hvs⟩
  | _ => rw [h1] at hv; cases hv

/-- Binding values to as many other variables succeeds as well. -/
theorem bind_len : ∀ {ids ids' : List Id} {vs : List Value} {bs : List Binding},
    ids.length = ids'.length → bind_all ids vs = .Ok bs → ∃ bs', bind_all ids' vs = .Ok bs'
  | [], [], [], _, _, _ => ⟨[], by simp [bind_all]⟩
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | [], [], _ :: _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, _ :: _, [], _, _, hb => by simp [bind_all] at hb
  | x :: ids, x' :: ids', v :: vs, bs, h, hb => by
    simp only [bind_all] at hb ⊢
    cases hr : bind_all ids vs with
    | Ok rest =>
      obtain ⟨rest', hr'⟩ := bind_len (by simpa using h) hr
      rw [hr']
      exact ⟨_, rfl⟩
    | _ => rw [hr] at hb; cases hb

/-- The statement of `xr_eval` at the fuel `fuel`. -/
def XStmt (O : Oracle) (P : Program) (ok : Id → Bool) (cs : List Constructor)
    (ss : List ADTSort) (fuel : Int) : Prop :=
  ∀ n X e E1 E2, safeP ok cs ss X n e = true → EnvXR O P ok cs ss X E1 E2 →
    Good O P ok cs ss fuel E1 E2 e e

/-- The statement of `xr_evalR` at the fuel `fuel`: a term and its renaming with `Γ`. -/
def XStmtR (O : Oracle) (P : Program) (ok : Id → Bool) (cs : List Constructor)
    (ss : List ADTSort) (fuel : Int) : Prop :=
  ∀ n m X Γ e e' E1 E2, safeP ok cs ss X n e = true → ren Γ m e e' = true →
    EnvR O P ok cs ss Γ X E1 E2 → Good O P ok cs ss fuel E1 E2 e e'

/-- A call without type arguments doesn't depend on the types of the environment of the
caller. -/
theorem call_tenv {fuel : Int} {f : Id} {tenv tenv' : List TypeBinding} {vs : List Value} :
    call O P fuel f [] tenv vs = call O P fuel f [] tenv' vs := by
  unfold call
  split
  · rfl
  · obtain ⟨fns, _, _, _, _⟩ := P
    simp only
    cases lookup_fun fns f with
    | Ok fd =>
      obtain ⟨_, tparams, _, _⟩ := fd
      cases tparams <;> simp [bind_types]
    | _ => rfl


theorem envR_nil {X : List Id} {E1 E2 : Env} (h : EnvXR O P ok cs ss X E1 E2) :
    EnvR O P ok cs ss [] X E1 E2 :=
  ⟨fun y y' hy hX v hv => by rw [relV_nil hy]; exact h.1 y hX v hv,
   fun y y' hy hX v hv => by rw [relV_nil hy]; exact h.2 y hX v hv⟩

theorem envR_let {Γ : List (Id × Id)} {X : List Id} {E1 E2 : Env}
    (h : EnvR O P ok cs ss Γ X E1 E2) {x x' : Id} {v v' : Value} (hv : XR O P ok cs ss v v') :
    EnvR O P ok cs ss ((x, x') :: Γ) (x :: X) (env_bind E1 x v) (env_bind E2 x' v') := by
  obtain ⟨tys1, vars1⟩ := E1
  obtain ⟨tys2, vars2⟩ := E2
  refine ⟨fun y y' hy hX u hu => ?_, fun y y' hy hX u hu => ?_⟩
  · rcases relV_cons hy with ⟨rfl, rfl⟩ | ⟨hyx, hyx', hy⟩
    · simp only [env_bind, env_vars, lookup_var, dite_true] at hu ⊢
      cases hu; exact ⟨_, rfl, hv⟩
    · simp only [env_bind, env_vars, lookup_var, hyx, hyx', dite_false] at hu ⊢
      exact h.1 y y' hy (by simpa [hyx] using hX) u hu
  · rcases relV_cons hy with ⟨rfl, rfl⟩ | ⟨hyx, hyx', hy⟩
    · exact absurd List.mem_cons_self hX
    · simp only [List.mem_cons, not_or] at hX
      simp only [env_bind, env_vars, lookup_var, hyx, hyx', dite_false] at hu ⊢
      exact h.2 y y' hy hX.2 u hu

/-- `envR_let` where both sides bind the same value, which the variable keeps. -/
theorem envR_same {Γ : List (Id × Id)} {X : List Id} {E1 E2 : Env}
    (h : EnvR O P ok cs ss Γ X E1 E2) {x x' : Id} {v : Value} :
    EnvR O P ok cs ss ((x, x') :: Γ) (X.filter fun y => y != x) (env_bind E1 x v)
      (env_bind E2 x' v) := by
  obtain ⟨tys1, vars1⟩ := E1
  obtain ⟨tys2, vars2⟩ := E2
  refine ⟨fun y y' hy hX u hu => ?_, fun y y' hy hX u hu => ?_⟩
  · simp only [List.mem_filter, bne_iff_ne, ne_eq] at hX
    rcases relV_cons hy with ⟨rfl, rfl⟩ | ⟨hyx, hyx', hy⟩
    · exact absurd rfl hX.2
    · simp only [env_bind, env_vars, lookup_var, hyx, hyx', dite_false] at hu ⊢
      exact h.1 y y' hy hX.1 u hu
  · rcases relV_cons hy with ⟨rfl, rfl⟩ | ⟨hyx, hyx', hy⟩
    · simp only [env_bind, env_vars, lookup_var, dite_true] at hu ⊢; exact hu
    · have : y ∉ X := fun hx => hX (by simp [List.mem_filter, hx, hyx])
      simp only [env_bind, env_vars, lookup_var, hyx, hyx', dite_false] at hu ⊢
      exact h.2 y y' hy this u hu

theorem envR_bind {Γ : List (Id × Id)} {X : List Id} {tys1 tys2 : List TypeBinding}
    {vars1 vars2 : List Binding}
    (h : EnvR O P ok cs ss Γ X (.Env tys1 vars1) (.Env tys2 vars2)) :
    ∀ {ids ids' : List Id} {vs : List Value} {bs bs' : List Binding},
    bind_all ids vs = .Ok bs → bind_all ids' vs = .Ok bs' →
    EnvR O P ok cs ss (ids.zip ids' ++ Γ) (X.filter fun y => !ids.contains y)
      (.Env tys1 (append_env bs vars1)) (.Env tys2 (append_env bs' vars2))
  | [], [], [], bs, bs', hb, hb' => by
    simp only [bind_all] at hb hb'; cases hb; cases hb'
    simp only [List.zip_nil_left, List.nil_append, append_env, List.contains_nil,
      Bool.not_false]
    rw [List.filter_eq_self.2 (fun _ _ => rfl)]
    exact h
  | [], _ :: _, _, _, _, hb, hb' | _ :: _, [], _, _, _, hb, hb' => by
    cases ‹List Value› <;> simp [bind_all] at hb hb'
  | x :: ids, x' :: ids', v :: vs, bs, bs', hb, hb' => by
    simp only [bind_all] at hb hb'
    cases hr : bind_all ids vs with
    | Ok rest =>
      rw [hr] at hb
      cases hr' : bind_all ids' vs with
      | Ok rest' =>
        rw [hr'] at hb'
        cases hb; cases hb'
        have ih := envR_bind h hr hr'
        have := envR_same (x := x) (x' := x') (v := v) ih
        simp only [List.filter_filter] at this
        have hf : (X.filter fun y => !(x :: ids).contains y) =
            X.filter fun y => (y != x) && !ids.contains y := by
          apply List.filter_congr
          intro y _
          by_cases hy : y = x
          · subst hy; simp
          · simp [hy]
        rw [hf]
        exact this
      | _ => rw [hr'] at hb'; cases hb'
    | _ => rw [hr] at hb; cases hb
  | _ :: _, _ :: _, [], _, _, hb, _ => by simp [bind_all] at hb

theorem envR_lam {Γ : List (Id × Id)} {X : List Id} {tys tys' : List TypeBinding}
    {vars vars' : List Binding}
    (h : EnvR O P ok cs ss Γ X (.Env tys vars) (.Env tys' vars')) :
    (∀ y y', relV Γ y y' = true → y ∈ X → ∀ v, lookup_var vars y = .Ok v →
      ∃ v', lookup_var vars' y' = .Ok v') ∧
      (∀ y y', relV Γ y y' = true → y ∈ X → ∀ v v', lookup_var vars y = .Ok v →
        lookup_var vars' y' = .Ok v' → XR O P ok cs ss v v') :=
  ⟨fun y y' hy hX v hv => by
    obtain ⟨v', h1, _⟩ := h.1 y y' hy hX v hv
    exact ⟨v', h1⟩,
   fun y y' hy hX v v' hv hv' => by
    obtain ⟨v'', h1, hx⟩ := h.1 y y' hy hX v hv
    simp only [env_vars] at h1
    rw [hv'] at h1; cases h1; exact hx⟩

theorem eq_args2 {fuel : Int} {E1 E2 : Env} : ∀ {es es' : List Expr},
    Rel2 (fun a a' => ∀ w, eval O P fuel E1 a = .Ok w → eval O P fuel E2 a' = .Ok w) es es' →
      ∀ vs, eval_list O P fuel E1 es = .Ok vs → eval_list O P fuel E2 es' = .Ok vs
  | [], [], .nil, vs, h => by rw [eval_list] at h ⊢; exact h
  | e :: es, e' :: es', .cons hg hgs, vs, h => by
    rw [eval_list] at h ⊢
    cases h1 : eval O P fuel E1 e with
    | Ok u =>
      rw [h1] at h
      cases h2 : eval_list O P fuel E1 es with
      | Ok us =>
        rw [h2] at h
        rw [hg u h1, eq_args2 hgs us h2]
        exact h
      | _ => rw [h2] at h; cases h
    | _ => rw [h1] at h; cases h

theorem atom_evalR {Γ : List (Id × Id)} {X : List Id} {E1 E2 : Env}
    (h : EnvR O P ok cs ss Γ X E1 E2) {fuel : Int} {m : Nat} {e e' : Expr}
    (ha : atomFree X e = true) (hr : ren Γ m e e' = true) :
    ∀ v, eval O P fuel E1 e = .Ok v → eval O P fuel E2 e' = .Ok v := by
  intro v hv
  cases m with
  | zero => simp [ren] at hr
  | succ m =>
  unfold atomFree at ha
  split at ha
  · next y =>
    obtain ⟨y', rfl, hy⟩ := ren_var hr
    simp only [Bool.not_eq_true', contains_false] at ha
    simp only [eval] at hv ⊢; exact h.2 y y' hy ha v hv
  · rw [ren_int hr]; simpa [eval] using hv
  · rw [ren_bool hr]; simpa [eval] using hv
  · cases ha

theorem atoms_evalR {Γ : List (Id × Id)} {X : List Id} {E1 E2 : Env}
    (h : EnvR O P ok cs ss Γ X E1 E2) {fuel : Int} {m : Nat} : ∀ {es es' : List Expr},
    es.all (atomFree X) = true → Rel2 (fun a a' => ren Γ m a a' = true) es es' →
      ∀ vs, eval_list O P fuel E1 es = .Ok vs → eval_list O P fuel E2 es' = .Ok vs := by
  intro es es' ha hr
  apply eq_args2
  induction hr with
  | nil => exact .nil
  | cons h1 _ ihs =>
    simp only [List.all_cons, Bool.and_eq_true] at ha
    exact .cons (atom_evalR h ha.1 h1) (ihs ha.2)

/-- The arguments of applications of `safeP` and of their renamings have the same values. -/
theorem eq_argR {fuel : Int} {X : List Id} {Γ : List (Id × Id)} {n k : Nat} {E1 E2 : Env}
    (hE : EnvR O P ok cs ss Γ X E1 E2)
    (ih : ∀ m e e', safeP ok cs ss X n e = true → ren Γ m e e' = true →
      Good O P ok cs ss fuel E1 E2 e e') {a a' : Expr}
    (h : (atomFree X a || match a with
      | .Plus a b | .Minus a b | .Times a b => safeP ok cs ss X n a && safeP ok cs ss X n b
      | .UMinus a => safeP ok cs ss X n a
      | _ => false) = true) (hr : ren Γ k a a' = true) :
    ∀ v, eval O P fuel E1 a = .Ok v → eval O P fuel E2 a' = .Ok v := by
  intro v hv
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact atom_evalR hE h hr v hv
  · cases k with
    | zero => simp [ren] at hr
    | succ m =>
    split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨a', b', rfl, ha, hb⟩ := ren_plus hr
      exact eq_plus (ih _ _ _ h.1 ha) (ih _ _ _ h.2 hb) v hv
    · simp only [Bool.and_eq_true] at h
      obtain ⟨a', b', rfl, ha, hb⟩ := ren_minus hr
      exact eq_minus (ih _ _ _ h.1 ha) (ih _ _ _ h.2 hb) v hv
    · simp only [Bool.and_eq_true] at h
      obtain ⟨a', b', rfl, ha, hb⟩ := ren_times hr
      exact eq_times (ih _ _ _ h.1 ha) (ih _ _ _ h.2 hb) v hv
    · obtain ⟨a', rfl, ha⟩ := ren_uminus hr
      exact eq_uminus (ih _ _ _ h ha) v hv
    · cases h

theorem mem_zip_self : ∀ {es : List Expr} {a b : Expr}, (a, b) ∈ es.zip es → a = b ∧ a ∈ es
  | [], _, _, h => by simp at h
  | c :: es, a, b, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨rfl, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := mem_zip_self h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

/-- A term of `safeP` and its renaming: `ren` with the variables bound to themselves. -/
theorem ren_self : ∀ (n : Nat) (X : List Id) (Γ : List (Id × Id)) (e : Expr),
    safeP ok cs ss X n e = true → (∀ p ∈ Γ, p.1 = p.2) → ∀ m, 2 * n ≤ m → ren Γ m e e = true
  | 0, _, _, _, h, _, _, _ => by simp [safeP] at h
  | n + 1, X, Γ, e, h, hΓ, m, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have ih : ∀ (X : List Id) (Γ : List (Id × Id)) (e : Expr), safeP ok cs ss X n e = true →
        (∀ p ∈ Γ, p.1 = p.2) → ren Γ (k + 1) e e = true :=
      fun X Γ e h hΓ => ren_self n X Γ e h hΓ (k + 1) (by omega)
    have ih' : ∀ (X : List Id) (e : Expr), safeP ok cs ss X n e = true → ren Γ k e e = true :=
      fun X e h => ren_self n X Γ e h hΓ k (by omega)
    have hzip : ∀ (Q : Expr → Bool) (es : List Expr), es.all Q = true →
        (∀ a, Q a = true → ren Γ (k + 1) a a = true) →
        (es.length = es.length ∧ ∀ a b, (a, b) ∈ es.zip es → ren Γ (k + 1) a b = true) := by
      intro Q es hs hq
      refine ⟨rfl, fun a b hab => ?_⟩
      obtain ⟨rfl, hb⟩ := mem_zip_self hab
      exact hq a (List.all_eq_true.mp hs a hb)
    have hat : ∀ (X : List Id) (a : Expr), atomFree X a = true → ren Γ (k + 1) a a = true := by
      intro X a ha
      unfold atomFree at ha
      split at ha
      · simp [ren, relV_self hΓ]
      · simp [ren]
      · simp [ren]
      · cases ha
    unfold safeP at h
    split at h
    · next y => simp [ren, relV_self hΓ]
    · simp [ren]
    · simp [ren]
    · next x a b =>
      simp only [Bool.and_eq_true] at h
      rw [ren]; simp only [Bool.and_eq_true]
      exact ⟨ih X Γ a h.1 hΓ, ih _ _ b h.2 (fun p hp => by
        simp only [List.mem_cons] at hp; rcases hp with rfl | hp; rfl; exact hΓ p hp)⟩
    · simp only [Bool.and_eq_true] at h
      rw [ren]; simp only [ih X Γ _ h.1 hΓ, ih X Γ _ h.2 hΓ, Bool.and_self]
    · rw [ren]; simp only [ih X Γ _ h hΓ]
    · rw [ren]; simp only [ih X Γ _ h hΓ]
    · rw [ren]; simp only [ih X Γ _ h hΓ, beq_self_eq_true, Bool.and_self]
    · rw [ren]; simp only [ih X Γ _ h hΓ, beq_self_eq_true, Bool.and_self]
    all_goals first
      | (simp only [Bool.and_eq_true] at h
         rw [ren]; simp only [ih X Γ _ h.1 hΓ, ih X Γ _ h.2 hΓ, Bool.and_self]; done)
      | skip
    · simp only [Bool.and_eq_true] at h
      rw [ren]; simp only [ih X Γ _ h.1.1 hΓ, ih X Γ _ h.1.2 hΓ, ih X Γ _ h.2 hΓ, Bool.and_self]
    · next es =>
      rw [ren]
      simpa using hzip _ es h fun a ha => ih X Γ a ha hΓ
    · next es =>
      rw [ren]
      simpa using hzip _ es h fun a ha => ih X Γ a ha hΓ
    · next f tps es =>
      simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true] at h
      obtain ⟨rfl, h⟩ := h
      rw [ren]; simp only [beq_self_eq_true, List.isEmpty_nil, Bool.true_and]
      rcases h with h | h
      · simpa using hzip _ es h fun a ha => hat X a ha
      · simpa using hzip _ es h.2 fun a ha => ih X Γ a ha hΓ
    · next f es =>
      simp only [Bool.and_eq_true] at h
      rw [ren]; simp only [ih X Γ _ h.1 hΓ, Bool.true_and]
      simpa using hzip _ es h.2 fun a ha => by
        rcases Bool.or_eq_true _ _ ▸ ha with ha | ha
        · exact hat X a ha
        · split at ha
          · simp only [Bool.and_eq_true] at ha
            rw [ren]; simp only [ih' X _ ha.1, ih' X _ ha.2, Bool.and_self]
          · simp only [Bool.and_eq_true] at ha
            rw [ren]; simp only [ih' X _ ha.1, ih' X _ ha.2, Bool.and_self]
          · simp only [Bool.and_eq_true] at ha
            rw [ren]; simp only [ih' X _ ha.1, ih' X _ ha.2, Bool.and_self]
          · rw [ren]; simp only [ih' X _ ha]
          · cases ha
    · next ps b =>
      rw [ren]; simp only [beq_self_eq_true, Bool.true_and]
      exact ih _ _ b h (diag_self hΓ _)
    · next ps b =>
      simp only [Bool.and_eq_true] at h
      rw [ren]; simp only [psEq_self h.1, Bool.true_and]
      exact ih _ _ b h.2 (diag_self hΓ _)
    · next c tps es =>
      simp only [Bool.and_eq_true] at h
      rw [ren]; simp only [beq_self_eq_true, primsEq_self h.1.2, Bool.true_and]
      simpa using hzip _ es h.2 fun a ha => ih X Γ a ha hΓ
    · cases h

theorem call_xr {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality}
    (hP : P = .Program fns cs ss is eqm)
    (hok : ∀ f, ok f = true → ∀ f' tparams params body,
      lookup_fun fns f = .Ok (.FunDef f' tparams params body) →
        ∃ n, safeP ok cs ss params n body = true)
    {fuel : Int} (H : 0 < fuel → XStmtR O P ok cs ss (fuel - 1)) {f : Id} (hf : ok f = true)
    {tps : List Ty} {tenv : List TypeBinding} {vs vs' : List Value}
    (hvs : XRs O P ok cs ss vs vs') {v : Value} (hv : call O P fuel f tps tenv vs = .Ok v) :
    ∃ v', call O P fuel f tps tenv vs' = .Ok v' ∧ XR O P ok cs ss v v' := by
  subst hP
  unfold call at hv ⊢
  split at hv
  · cases hv
  · next hfu =>
    rw [dite_eq_right hfu]
    simp only at hv ⊢
    cases hl : lookup_fun fns f with
    | Ok fd =>
      rw [hl] at hv
      obtain ⟨f', tparams, params, body⟩ := fd
      simp only at hv ⊢
      cases hb : bind_all params vs with
      | Ok bs =>
        rw [hb] at hv
        simp only at hv ⊢
        obtain ⟨bs', hb', hE⟩ := bind_xr (T := bind_types tparams tps tenv) hvs hb
        rw [hb']
        obtain ⟨n, hn⟩ := hok f hf f' tparams params body hl
        exact H (by omega) n (2 * n) params [] body body _ _ hn
          (ren_self n params [] body hn (by simp) _ (Nat.le_refl _)) (envR_nil hE) v hv
      | _ => rw [hb] at hv; cases hv
    | _ => rw [hl] at hv; cases hv

/-- The applications of related closures to the same values have related values, where
`xr_evalR` holds with less fuel. -/
theorem apply_xr {fuel : Int} (H : 0 < fuel → XStmtR O P ok cs ss (fuel - 1)) {F F' : Value}
    (hF : XR O P ok cs ss F F') {vs : List Value} {v : Value}
    (hv : apply O P fuel F vs = .Ok v) :
    ∃ v', apply O P fuel F' vs = .Ok v' ∧ XR O P ok cs ss v v' := by
  cases hF with
  | refl => exact ⟨v, hv, .refl v⟩
  | adt _ => unfold apply at hv; cases hv
  | set _ => unfold apply at hv; cases hv
  | clo hok hr =>
    obtain ⟨v', hv'⟩ := hok fuel vs ⟨v, hv⟩
    exact ⟨v', hv', hr fuel vs v v' hv hv'⟩
  | @lam X Γ n m ps ps' b b' tys tys' vars vars' hb hp hr hX hXr hN =>
    unfold apply at hv ⊢
    split at hv
    · cases hv
    · next hfu =>
      rw [dite_eq_right hfu]
      cases hbs : bind_all (param_ids ps) vs with
      | Ok bs =>
        rw [hbs] at hv
        obtain ⟨bs', hbs'⟩ := bind_len hp hbs
        rw [hbs']
        simp only at hv ⊢
        have hE : EnvR O P ok cs ss Γ X (.Env tys vars) (.Env tys' vars') :=
          ⟨fun y y' hy hy' u hu => by
            obtain ⟨u', hu'⟩ := hX y y' hy hy' u hu
            exact ⟨u', hu', hXr y y' hy hy' u u' hu hu'⟩, hN⟩
        exact H (by omega) _ _ _ _ _ _ _ _ hb hr (envR_bind hE hbs hbs') v hv
      | _ => rw [hbs] at hv; cases hv

open Classical in
/-- A quantifier whose instances in `E2` have the values of those in `E1`, where its parameters
have the same types. -/
theorem good_forall (hO : O.Sound) {fuel : Int} {E1 E2 : Env} {ps ps' : List Param}
    {b b' : Expr}
    (hty : ∀ vs, O.params_have_types P E2 vs ps' = O.params_have_types P E1 vs ps)
    (key : ∀ vs x, instance_ O P fuel E1 ps vs b = .Ok (.BoolV x) →
      instance_ O P fuel E2 ps' vs b' = .Ok (.BoolV x)) :
    Good O P ok cs ss fuel E1 E2 (.Forall ps b) (.Forall ps' b') := good_of_eq fun w hw => by
  simp only [eval] at hw ⊢
  rw [hO.forall_result] at hw ⊢
  split at hw
  · next hf =>
    obtain ⟨vs, hvs⟩ := of_decide_eq_true hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
    rw [dite_eq_left (decide_eq_true ⟨vs, by simp [hty vs, hvs.1, key vs false hvs.2]⟩)]
    exact hw
  · split at hw
    · cases hw
    · split at hw
      · next ht =>
        have ht' := of_decide_eq_true ht
        have hall : ∀ vs, O.params_have_types P E1 vs ps = true →
            instance_ O P fuel E2 ps' vs b' = .Ok (.BoolV true) := by
          intro vs hty
          have := ht' vs
          simp only [hty, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
          exact key vs true this
        rw [dite_eq_right (by
          simp only [decide_eq_true_eq, not_exists, Bool.and_eq_true, not_and]
          intro vs hty' hi
          rw [hty vs] at hty'
          rw [hall vs hty'] at hi; cases hi)]
        rw [dite_eq_right (by
          simp only [decide_eq_true_eq, not_exists, Bool.and_eq_true, not_and]
          intro vs hty' hi
          rw [hty vs] at hty'
          rw [hall vs hty'] at hi; cases hi)]
        rw [dite_eq_left (decide_eq_true (fun vs => by
          rw [hty vs]
          cases hty : O.params_have_types P E1 vs ps
          · simp
          · simp [hall vs hty]))]
        exact hw
      · cases hw


section
variable (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) (hNo : funEq P = false)
  {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality}
  (hP : P = .Program fns cs ss is eqm)
  (hok : ∀ f, ok f = true → ∀ f' tparams params body,
    lookup_fun fns f = .Ok (.FunDef f' tparams params body) →
      ∃ n, safeP ok cs ss params n body = true)
include hO hEq hNo hP hok

/-- `xr_evalR` at the fuel `fuel`, where it holds with less fuel, by induction on the depth of
the term. -/
theorem xr_step {fuel : Int} (H : 0 < fuel → XStmtR O P ok cs ss (fuel - 1)) :
    ∀ n m X Γ e e' E1 E2, safeP ok cs ss X n e = true → ren Γ m e e' = true →
      EnvR O P ok cs ss Γ X E1 E2 → Good O P ok cs ss fuel E1 E2 e e'
  | 0, _, _, _, _, _, _, _, h, _, _ => by simp [safeP] at h
  | _, 0, _, _, _, _, _, _, _, hr, _ => by simp [ren] at hr
  | n + 1, m + 1, X, Γ, e, e', E1, E2, h, hr, hE => by
    have ihk : ∀ k X Γ e e' E1 E2, safeP ok cs ss X n e = true → ren Γ k e e' = true →
        EnvR O P ok cs ss Γ X E1 E2 → Good O P ok cs ss fuel E1 E2 e e' :=
      fun k => xr_step H n k
    have ih := ihk m
    have ihl : ∀ es es' : List Expr, es.all (safeP ok cs ss X n) = true →
        (es.length = es'.length ∧ ∀ a b, (a, b) ∈ es.zip es' → ren Γ m a b = true) →
        Rel2 (Good O P ok cs ss fuel E1 E2) es es' := by
      intro es es' hs hr
      have h2 := ren_all hr
      clear hr
      induction h2 with
      | nil => exact .nil
      | cons h1 _ ihs =>
        simp only [List.all_cons, Bool.and_eq_true] at hs
        exact .cons (ih X Γ _ _ E1 E2 hs.1 h1 hE) (ihs hs.2)
    unfold safeP at h
    split at h
    · next y =>
      obtain ⟨y', rfl, hy⟩ := ren_var hr
      intro v hv
      simp only [eval] at hv ⊢
      by_cases hX : y ∈ X
      · exact hE.1 y y' hy hX v hv
      · exact ⟨v, hE.2 y y' hy hX v hv, .refl v⟩
    · rw [ren_int hr]; exact good_of_eq fun v hv => by simpa [eval] using hv
    · rw [ren_bool hr]; exact good_of_eq fun v hv => by simpa [eval] using hv
    · next x a b =>
      obtain ⟨x', a', b', rfl, ha, hb⟩ := ren_let hr
      simp only [Bool.and_eq_true] at h
      exact good_let (ih X Γ a a' E1 E2 h.1 ha hE) fun u u' hu =>
        ih _ _ b b' _ _ h.2 hb (envR_let hE hu)
    · obtain ⟨a', b', rfl, ha, hb⟩ := ren_assume hr
      simp only [Bool.and_eq_true] at h
      exact good_assume (ih _ _ _ _ _ _ h.1 ha hE) (ih _ _ _ _ _ _ h.2 hb hE)
    · obtain ⟨a', rfl, ha⟩ := ren_not hr
      exact good_not (ih _ _ _ _ _ _ h ha hE)
    · obtain ⟨a', rfl, ha⟩ := ren_uminus hr
      exact good_uminus (ih _ _ _ _ _ _ h ha hE)
    · obtain ⟨a', rfl, ha⟩ := ren_isc hr
      exact good_isCtor (ih _ _ _ _ _ _ h ha hE)
    · obtain ⟨a', rfl, ha⟩ := ren_sel hr
      exact good_sel (ih _ _ _ _ _ _ h ha hE)
    · obtain ⟨a', b', rfl, ha, hb⟩ := ren_equals hr
      simp only [Bool.and_eq_true] at h
      exact good_equals hO hEq hNo (ih _ _ _ _ _ _ h.1 ha hE) (ih _ _ _ _ _ _ h.2 hb hE)
    · obtain ⟨a', b', rfl, ha, hb⟩ := ren_implies hr
      simp only [Bool.and_eq_true] at h
      exact good_implies (ih _ _ _ _ _ _ h.1 ha hE) (ih _ _ _ _ _ _ h.2 hb hE)
    · obtain ⟨a', b', rfl, ha, hb⟩ := ren_plus hr
      simp only [Bool.and_eq_true] at h
      exact good_plus (ih _ _ _ _ _ _ h.1 ha hE) (ih _ _ _ _ _ _ h.2 hb hE)
    · obtain ⟨a', b', rfl, ha, hb⟩ := ren_minus hr
      simp only [Bool.and_eq_true] at h
      exact good_minus (ih _ _ _ _ _ _ h.1 ha hE) (ih _ _ _ _ _ _ h.2 hb hE)
    · obtain ⟨a', b', rfl, ha, hb⟩ := ren_times hr
      simp only [Bool.and_eq_true] at h
      exact good_times (ih _ _ _ _ _ _ h.1 ha hE) (ih _ _ _ _ _ _ h.2 hb hE)
    · obtain ⟨a', b', rfl, ha, hb⟩ := ren_lessthan hr
      simp only [Bool.and_eq_true] at h
      exact good_lessthan (ih _ _ _ _ _ _ h.1 ha hE) (ih _ _ _ _ _ _ h.2 hb hE)
    · obtain ⟨a', b', rfl, ha, hb⟩ := ren_greaterthan hr
      simp only [Bool.and_eq_true] at h
      exact good_greaterthan (ih _ _ _ _ _ _ h.1 ha hE) (ih _ _ _ _ _ _ h.2 hb hE)
    · obtain ⟨a', b', rfl, ha, hb⟩ := ren_lessequals hr
      simp only [Bool.and_eq_true] at h
      exact good_lessequals (ih _ _ _ _ _ _ h.1 ha hE) (ih _ _ _ _ _ _ h.2 hb hE)
    · obtain ⟨a', b', rfl, ha, hb⟩ := ren_greaterequals hr
      simp only [Bool.and_eq_true] at h
      exact good_greaterequals (ih _ _ _ _ _ _ h.1 ha hE) (ih _ _ _ _ _ _ h.2 hb hE)
    · obtain ⟨c', a', b', rfl, hc, ha, hb⟩ := ren_ite hr
      simp only [Bool.and_eq_true] at h
      exact good_ite (ih _ _ _ _ _ _ h.1.1 hc hE) (ih _ _ _ _ _ _ h.1.2 ha hE)
        (ih _ _ _ _ _ _ h.2 hb hE)
    · next es =>
      obtain ⟨es', rfl, hs⟩ := ren_and hr
      exact good_and (ihl es es' h hs)
    · next es =>
      obtain ⟨es', rfl, hs⟩ := ren_or hr
      exact good_or (ihl es es' h hs)
    · next f tps es =>
      obtain ⟨tps', es', rfl, rfl, rfl, hs⟩ := ren_call hr
      intro v hv
      simp only [eval] at hv ⊢
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨_, h⟩ := h
      cases h1 : eval_list O P fuel E1 es with
      | Ok vs =>
        rw [h1] at hv
        simp only at hv
        rcases Bool.or_eq_true _ _ ▸ h with h | h
        · rw [atoms_evalR hE h (ren_all hs) vs h1]
          simp only
          rw [call_tenv (tenv' := env_types E1)]
          exact ⟨v, hv, .refl v⟩
        · simp only [Bool.and_eq_true] at h
          obtain ⟨vs', h1', hvs⟩ := good_list (ihl es es' h.2 hs) vs h1
          rw [h1']
          simp only
          rw [call_tenv (tenv' := env_types E1)]
          exact call_xr hP hok H h.1 hvs hv
      | _ => rw [h1] at hv; cases hv
    · next f es =>
      obtain ⟨f', es', rfl, hf, hs⟩ := ren_app hr
      simp only [Bool.and_eq_true] at h
      intro v hv
      simp only [eval] at hv ⊢
      cases h1 : eval O P fuel E1 f with
      | Ok F =>
        rw [h1] at hv
        obtain ⟨F', h1', hF⟩ := ih _ _ _ _ _ _ h.1 hf hE F h1
        rw [h1']
        cases h2 : eval_list O P fuel E1 es with
        | Ok vs =>
          rw [h2] at hv
          have hq : Rel2 (fun a a' => ∀ w, eval O P fuel E1 a = .Ok w →
              eval O P fuel E2 a' = .Ok w) es es' := by
            have h3 := ren_all hs
            have h4 := h.2
            clear hs h2 hv hr h
            induction h3 with
            | nil => exact .nil
            | cons h5 _ ihs =>
              simp only [List.all_cons, Bool.and_eq_true] at h4
              exact .cons (eq_argR hE (fun k e e' he hr => ihk k X Γ e e' E1 E2 he hr hE)
                h4.1 h5) (ihs h4.2)
          rw [eq_args2 hq vs h2]
          exact apply_xr H hF hv
        | _ => rw [h2] at hv; cases hv
      | _ => rw [h1] at hv; cases hv
    · next ps b =>
      obtain ⟨ps', b', rfl, hp, hb⟩ := ren_lam hr
      intro v hv
      simp only [eval] at hv ⊢
      cases hv
      obtain ⟨tys, vars⟩ := E1
      obtain ⟨tys', vars'⟩ := E2
      exact ⟨_, rfl, .lam (n := n) (m := m) h hp hb (envR_lam hE).1 (envR_lam hE).2 hE.2⟩
    · next ps b =>
      obtain ⟨ps', b', rfl, hp, hb⟩ := ren_forall hr
      simp only [Bool.and_eq_true] at h
      apply good_forall hO (fun vs => pht_ren hO hp vs _ _ |>.symm)
      intro vs x hx
      obtain ⟨tys, vars⟩ := E1
      obtain ⟨tys', vars'⟩ := E2
      simp only [instance_] at hx ⊢
      cases hbs : bind_all (param_ids ps) vs with
      | Ok bs =>
        rw [hbs] at hx
        obtain ⟨bs', hbs'⟩ := bind_len (psEq_len hp) hbs
        rw [hbs']
        simp only at hx ⊢
        obtain ⟨v', h', hv'⟩ := ih _ _ _ _ _ _ h.2 hb (envR_bind hE hbs hbs') _ hx
        rw [xr_bool hv'] at h'
        exact h'
      | _ => rw [hbs] at hx; cases hx
    · next c tps es =>
      obtain ⟨tps', es', rfl, htp, hs⟩ := ren_adt hr
      have := primsEq_eq htp
      subst this
      simp only [Bool.and_eq_true] at h
      exact good_adt hO hP h.1.1 h.1.2 (ihl es es' h.2 hs)
    · cases h

/-- A term of `safeP` and its renaming evaluate, where the variables `X` have related values and
the others the same, to related values, with the same fuel. -/
theorem xr_evalR : ∀ fuel : Int, XStmtR O P ok cs ss fuel
  | fuel => xr_step hO hEq hNo hP hok (fun _ => xr_evalR (fuel - 1))
termination_by fuel => fuel.toNat
decreasing_by omega

/-- A term of `safeP` evaluates, where the variables `X` have related values, to related values,
with the same fuel. -/
theorem xr_eval (fuel : Int) : XStmt O P ok cs ss fuel :=
  fun n X e E1 E2 h hE => xr_evalR hO hEq hNo hP hok fuel n (2 * n) X [] e e E1 E2 h
    (ren_self n X [] e h (by simp) _ (Nat.le_refl _)) (envR_nil hE)

end

end

end Inox.ExtEval
