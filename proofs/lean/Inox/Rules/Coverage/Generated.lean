/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Instance
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

/-!
# The clauses that the template generator makes of the connectives, by their meanings

`Role` (`Instance.lean`) names the clauses of an instance by role, with the meanings of their
symbols in place, and premises (`Lits`) on what the literals of the guards make known. This
module states the clauses that the generator (`TemplateGenerator.mkExprClauses`) makes of the
connectives of an expression, `and`, `or` and `if-expr`, and of its local definitions (`let`, the
paths), as they read once the meanings of the `where` of the template are in place, and proves that
each has its role, from the literals of its guard alone.

The generator gives an expression `e` the symbol `e` with meaning `e`, and each path the blocker
`b` with meaning the conjunction of the path before it with the condition. With the meanings in
place:

* `if-expr`, `(ite c a b)` under the path `p`: `then` is `(=> (and p c) (= (ite c a b) a))` and
  `else` is `(=> (and p c') (= (ite c a b) b))`, where `c'` is the negation of `c` as the
  lowering states it (`(not c)` or the opposite comparison); `then-path` and `else-path` define the
  blockers, `(= g g)`.
* `and`, `(and x1 (and x2 … xn))` under `p`: the path of `xk` is `bk = (and b(k-1) xk)`;
  `last` is `(=> b(n-1) (= e xn))`, `short-circuit` is `(=> b(k-1) (=> (not bk) (not e)))`, and
  `path` defines `bk`. `or` is the same with the negations of the operands in the paths, and
  `(=> b(k-1) (=> (not bk) e))`.
* `let definition`, `(=> p (= v e))` with the meaning `e` of `v`: `(=> p (= e e))`.

What the theorems need of the literals is named, as in `Instance.lean`:

* `Consistent K`: no term has two values among the literals. A guard whose literals give a
  term both values holds in no model, so that its clauses hold; the checker reads the first.
* `GapUnknown K ts`: the literals give no value to the compound terms `ts` that the reduction goes
  through.
* `red K x = x`, of an operand whose negation a short circuit makes known: the reduction leaves it
  as it is, so that the literal of its negation is that of the operand.
* The Boolean typing of the clauses and of the reductions of the operands.
-/

@[expose] public section

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

set_option linter.internalConstructors false

/-! ## What the literals of a guard make known -/

/-- No term has two values among the literals `K`. -/
def Consistent (K : List (SmtTerm × Bool)) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, p.1 = q.1 → p.2 = q.2

theorem known_of_consistent {K : List (SmtTerm × Bool)} {t : SmtTerm} {b : Bool}
    (hK : Consistent K) (h : (t, b) ∈ K) : Inox.known K t = some b := by
  induction K with
  | nil => cases h
  | cons p ps ih =>
    unfold Inox.known
    by_cases heq : p.1 = t
    · rw [ite_eq_left heq, hK p List.mem_cons_self (t, b) h heq]
    · rw [ite_eq_right heq]
      rcases List.mem_cons.mp h with rfl | h'
      · exact absurd rfl heq
      · exact ih (fun p hp q hq => hK p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)) h'

/-- A term that consistent literals give a value reduces to it. -/
theorem red_of_mem {K : List (SmtTerm × Bool)} {t : SmtTerm} {b : Bool}
    (hK : Consistent K) (h : (t, b) ∈ K) : red K t = .Boolean b :=
  red_of_known (known_of_consistent hK h)

theorem mem_under_of_lits {K : List (SmtTerm × Bool)} {l : SmtTerm} {p : SmtTerm × Bool}
    (h : p ∈ lits l true) : p ∈ under K l := by
  simp only [under, withUnits, List.mem_append]
  exact Or.inr (Or.inl (Or.inr h))

theorem mem_under_of_red_lits {K : List (SmtTerm × Bool)} {l : SmtTerm} {p : SmtTerm × Bool}
    (h : p ∈ lits (red K l) true) : p ∈ under K l := by
  simp only [under, withUnits, List.mem_append]
  exact Or.inr (Or.inl (Or.inl h))

theorem mem_under_of_mem {K : List (SmtTerm × Bool)} {l : SmtTerm} {p : SmtTerm × Bool}
    (h : p ∈ K) : p ∈ under K l := by
  simp only [under, withUnits, List.mem_append]
  exact Or.inr (Or.inr h)

theorem mem_lits_self (t : SmtTerm) (b : Bool) : (t, b) ∈ lits t b := by
  unfold lits; exact List.mem_cons_self

theorem mem_lits_and_left {x y : SmtTerm} {p : SmtTerm × Bool} (h : p ∈ lits x true) :
    p ∈ lits (.and x y) true := by
  unfold lits
  exact List.mem_cons_of_mem _ (List.mem_append_left _ h)

theorem mem_lits_and_right {x y : SmtTerm} {p : SmtTerm × Bool} (h : p ∈ lits y true) :
    p ∈ lits (.and x y) true := by
  unfold lits
  exact List.mem_cons_of_mem _ (List.mem_append_right _ h)

theorem mem_lits_not {x : SmtTerm} {b : Bool} {p : SmtTerm × Bool} (h : p ∈ lits x (!b)) :
    p ∈ lits (.not x) b := by
  unfold lits
  exact List.mem_cons_of_mem _ h

/-- The literals that a guard makes known: those of its operands, through its conjunctions,
under the literals before it. A path `(and (and p x1) x2)` makes its conditions known. -/
inductive Makes : SmtTerm → SmtTerm × Bool → Prop
  | self {g : SmtTerm} : Makes g (g, true)
  | andL {x y : SmtTerm} {p : SmtTerm × Bool} : Makes x p → Makes (.and x y) p
  | andR {x y : SmtTerm} {p : SmtTerm × Bool} : Makes y p → Makes (.and x y) p
  /-- the negation of a comparison as the lowering states it: `(> x y)` for `(not (<= x y))` -/
  | gt {x y : SmtTerm} : Makes (.gt x y) (.leq x y, false)
  | geq {x y : SmtTerm} : Makes (.geq x y) (.lt x y, false)
  | lt {x y : SmtTerm} : Makes (.lt x y) (.geq x y, false)
  | leq {x y : SmtTerm} : Makes (.leq x y) (.gt x y, false)
  /-- a negation makes its operand false -/
  | not {x : SmtTerm} : Makes (.not x) (x, false)

theorem Makes.mem : ∀ {g : SmtTerm} {p : SmtTerm × Bool}, Makes g p → p ∈ lits g true
  | _, _, .self => mem_lits_self _ _
  | _, _, .andL h => mem_lits_and_left h.mem
  | _, _, .andR h => mem_lits_and_right h.mem
  | _, _, .gt => by unfold lits; simp
  | _, _, .geq => by unfold lits; simp
  | _, _, .lt => by unfold lits; simp
  | _, _, .leq => by unfold lits; simp
  | _, _, .not => by
      unfold lits
      refine List.mem_cons_of_mem _ ?_
      exact mem_lits_self _ _

/-- What a guard makes known reduces to its value under the literals of the guard, where they
are consistent. -/
theorem red_under_of_makes {K : List (SmtTerm × Bool)} {g t : SmtTerm} {b : Bool}
    (hK : Consistent (under K g)) (h : Makes g (t, b)) : red (under K g) t = .Boolean b :=
  red_of_mem hK (mem_under_of_lits h.mem)

/-! ## Reductions of the connectives -/

theorem orR_false_left {y : SmtTerm} (hy : __smtx_typeof y = .Bool) :
    orR (.Boolean false) y = y := by
  unfold orR
  by_cases h : y = .Boolean true
  · subst h; simp [__smtx_typeof]
  · simp [h, hy]

theorem orR_true_left {y : SmtTerm} (hy : __smtx_typeof y = .Bool) :
    orR (.Boolean true) y = .Boolean true := by
  unfold orR; simp [hy]

theorem andR_false_left {y : SmtTerm} (hy : __smtx_typeof y = .Bool) :
    andR (.Boolean false) y = .Boolean false := by
  unfold andR; simp [hy]

theorem red_or_false_left {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hu : Inox.known K (.or x y) = none) (hx : red K x = .Boolean false)
    (hy : __smtx_typeof (red K y) = .Bool) : red K (.or x y) = red K y := by
  simp only [red, lookupOr, hu, hx, orR_false_left hy]

theorem red_or_true_left {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hu : Inox.known K (.or x y) = none) (hx : red K x = .Boolean true)
    (hy : __smtx_typeof (red K y) = .Bool) : red K (.or x y) = .Boolean true := by
  simp only [red, lookupOr, hu, hx, orR_true_left hy]

theorem red_and_false_left {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hu : Inox.known K (.and x y) = none) (hx : red K x = .Boolean false)
    (hy : __smtx_typeof (red K y) = .Bool) : red K (.and x y) = .Boolean false := by
  simp only [red, lookupOr, hu, hx, andR_false_left hy]

theorem red_not_of_false {K : List (SmtTerm × Bool)} {x : SmtTerm}
    (hu : Inox.known K (.not x) = none) (hx : red K x = .Boolean false) :
    red K (.not x) = .Boolean true := by
  simp only [red, lookupOr, hu, hx]; rfl

/-- A chain of conjunctions `(and x1 (and x2 … y))` reduces as `y` where the operands before it
reduce to true. -/
inductive AndTo (K : List (SmtTerm × Bool)) : SmtTerm → SmtTerm → Prop
  | refl {y : SmtTerm} : AndTo K y y
  | step {x e y : SmtTerm} : Inox.known K (.and x e) = none → red K x = .Boolean true →
      __smtx_typeof (red K e) = .Bool → AndTo K e y → AndTo K (.and x e) y

theorem AndTo.red {K : List (SmtTerm × Bool)} : ∀ {e y : SmtTerm}, AndTo K e y → red K e = red K y
  | _, _, .refl => rfl
  | _, _, .step hu hx he h => by rw [red_and_true_left hu hx he, h.red]

/-- A chain of disjunctions `(or x1 (or x2 … y))` reduces as `y` where the operands before it
reduce to false. -/
inductive OrTo (K : List (SmtTerm × Bool)) : SmtTerm → SmtTerm → Prop
  | refl {y : SmtTerm} : OrTo K y y
  | step {x e y : SmtTerm} : Inox.known K (.or x e) = none → red K x = .Boolean false →
      __smtx_typeof (red K e) = .Bool → OrTo K e y → OrTo K (.or x e) y

theorem OrTo.red {K : List (SmtTerm × Bool)} : ∀ {e y : SmtTerm}, OrTo K e y → red K e = red K y
  | _, _, .refl => rfl
  | _, _, .step hu hx he h => by rw [red_or_false_left hu hx he, h.red]

/-- A conjunction reduces to false where an operand reduces to false and those before it to
true. -/
theorem red_andTo_false {K : List (SmtTerm × Bool)} {e x y : SmtTerm} (h : AndTo K e (.and x y))
    (hu : Inox.known K (.and x y) = none) (hx : red K x = .Boolean false)
    (hy : __smtx_typeof (red K y) = .Bool) : red K e = .Boolean false := by
  rw [h.red, red_and_false_left hu hx hy]

/-- A disjunction reduces to true where an operand reduces to true and those before it to
false. -/
theorem red_orTo_true {K : List (SmtTerm × Bool)} {e x y : SmtTerm} (h : OrTo K e (.or x y))
    (hu : Inox.known K (.or x y) = none) (hx : red K x = .Boolean true)
    (hy : __smtx_typeof (red K y) = .Bool) : red K e = .Boolean true := by
  rw [h.red, red_or_true_left hu hx hy]

/-! ## The roles of the clauses of the connectives -/

section Roles

variable {K : List (SmtTerm × Bool)}

/-- **`if-expr then`**: `(=> g (= (ite c a b) a))`, where the guard makes the condition true. -/
theorem role_then {g c a b : SmtTerm} (hleaf : orLeaves g = [g]) (hc : Makes g (c, true))
    (hg : __smtx_typeof g = .Bool) (he : __smtx_typeof (.eq (.ite c a b) a) = .Bool)
    (hK : Consistent (under K g)) (hu : GapUnknown (under K g) [.eq (.ite c a b) a, .ite c a b]) :
    Role K (.imp g (.eq (.ite c a b) a)) := by
  refine .definitionRed hg he fun l hl _ => ?_
  rw [hleaf, List.mem_singleton] at hl
  subst hl
  exact ⟨fun t ht => hu t (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ht))),
    red_ite_true (hu _ (by simp)) (red_under_of_makes hK hc)⟩

/-- **`if-expr else`**: `(=> g (= (ite c a b) b))`, where the guard makes the condition false. -/
theorem role_else {g c a b : SmtTerm} (hleaf : orLeaves g = [g]) (hc : Makes g (c, false))
    (hg : __smtx_typeof g = .Bool) (he : __smtx_typeof (.eq (.ite c a b) b) = .Bool)
    (hK : Consistent (under K g)) (hu : GapUnknown (under K g) [.eq (.ite c a b) b, .ite c a b]) :
    Role K (.imp g (.eq (.ite c a b) b)) := by
  refine .definitionRed hg he fun l hl _ => ?_
  rw [hleaf, List.mem_singleton] at hl
  subst hl
  exact ⟨fun t ht => hu t (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ht))),
    red_ite_false (hu _ (by simp)) (red_under_of_makes hK hc)⟩

/-- **`and last`**, **`or last`**: `(=> g (= e y))`, where `e` reduces as its last operand `y`
under the literals of the guard. -/
theorem role_last {g e y : SmtTerm} (hleaf : orLeaves g = [g])
    (hg : __smtx_typeof g = .Bool) (he : __smtx_typeof (.eq e y) = .Bool)
    (hu : GapUnknown (under K g) [.eq e y])
    (hto : AndTo (under K g) e y ∨ OrTo (under K g) e y) :
    Role K (.imp g (.eq e y)) := by
  refine .definitionRed hg he fun l hl _ => ?_
  rw [hleaf, List.mem_singleton] at hl
  subst hl
  exact ⟨hu, hto.elim AndTo.red OrTo.red⟩

/-- **The definitions**: `then-path`, `else-path`, `and path`, `or path`, `let definition`,
`(= g g)` and `(=> p (= e e))`. -/
theorem role_path (g : SmtTerm) : Role K (.eq g g) := .definition

theorem role_let {p e : SmtTerm} (hp : __smtx_typeof p = .Bool)
    (he : __smtx_typeof (.eq e e) = .Bool) : Role K (.imp p (.eq e e)) :=
  .definitionGuarded hp he

end Roles

/-! ## Short circuits

The `short-circuit` clause of the operand `xk` of a conjunction is `(=> g (=> (not n) (not e)))`,
where `g` is the path before `xk` and `n = (and g xk)` the path after it, or `g` where the
generator drops an operand `true`. Under `g`, the negation of `n` makes `xk` false. Of a
disjunction it is `(=> g (=> (not n) e))`, where `n = (and g xk')` and `xk'` is the negation of `xk`
as the lowering states it, which `(not n)` makes false, so that `xk` is true. -/

/-- The negation of a term that reduces to a term that is no literal is the negation of that
term. -/
theorem red_not_of_red {K : List (SmtTerm × Bool)} {t x : SmtTerm}
    (hu : Inox.known K (.not t) = none) (ht : red K t = x) (hx : ∀ b, x ≠ .Boolean b) :
    red K (.not t) = .not x := by
  simp only [red, lookupOr, hu]
  rw [ht]
  cases x <;> first | exact absurd rfl (hx _) | rfl

/-- `x'` states the negation of `x`: `x` is `(not x')`, or `x'` being false makes `x` true, as
`(> a b)` does `(<= a b)`. -/
def Negates (x' x : SmtTerm) : Prop :=
  x = .not x' ∨ (x, true) ∈ lits x' false

/-- Under the guard `g`, where it is true, the negation of the path `(and g x)` makes the literals
of `x` being false known. -/
theorem lits_false_under_short {K : List (SmtTerm × Bool)} {g x : SmtTerm}
    (hK : Consistent (under K g)) (hu : GapUnknown (under K g) [.and g x, .not (.and g x)])
    (hx : red (under K g) x = x) (hxb : ∀ b, x ≠ .Boolean b) (hxt : __smtx_typeof x = .Bool)
    {p : SmtTerm × Bool} (hp : p ∈ lits x false) :
    p ∈ under (under K g) (.not (.and g x)) := by
  have hg : red (under K g) g = .Boolean true := red_of_mem hK (mem_under_of_lits (mem_lits_self _ _))
  have han : red (under K g) (.and g x) = x := by
    rw [red_and_true_left (hu _ (by simp)) hg (by rw [hx]; exact hxt), hx]
  have hn : red (under K g) (.not (.and g x)) = .not x := red_not_of_red (hu _ (by simp)) han hxb
  refine mem_under_of_red_lits ?_
  rw [hn]
  exact mem_lits_not hp

/-- The negation of a guard is false under it. -/
theorem red_not_guard {K : List (SmtTerm × Bool)} {g : SmtTerm} (hK : Consistent (under K g))
    (hu : Inox.known (under K g) (.not g) = none) : red (under K g) (.not g) = .Boolean false :=
  red_not_of_true hu (red_of_mem hK (mem_under_of_lits (mem_lits_self _ _)))

section ShortRoles

variable {K : List (SmtTerm × Bool)}

/-- **`and short-circuit`**: `(=> g (=> (not n) (not e)))`, where `n` is `g` itself or the path
`(and g x)` of the operand `x`, and `e` reduces, under the literals that make `x` false, as a
conjunction `(and x z)` of `x` with what follows it. -/
theorem role_and_short {g n x e z : SmtTerm} (hleaf : orLeaves g = [g])
    (hg : __smtx_typeof g = .Bool) (hi : __smtx_typeof (.imp (.not n) (.not e)) = .Bool)
    (hnt : __smtx_typeof (.not n) = .Bool) (het : __smtx_typeof (.not e) = .Bool)
    (hK : Consistent (under K g))
    (hn : (n = g ∧ Inox.known (under K g) (.not g) = none) ∨
      (n = .and g x ∧ GapUnknown (under K g) [.and g x, .not (.and g x)] ∧
      red (under K g) x = x ∧ (∀ b, x ≠ .Boolean b) ∧ __smtx_typeof x = .Bool ∧
      Consistent (under (under K g) (.not n)) ∧
      GapUnknown (under (under K g) (.not n)) [.not e, .and x z] ∧
      AndTo (under (under K g) (.not n)) e (.and x z) ∧
      __smtx_typeof (red (under (under K g) (.not n)) z) = .Bool)) :
    Role K (.imp g (.imp (.not n) (.not e))) := by
  refine .shortCircuit hg hi hnt het fun l hl _ => ?_
  rw [hleaf, List.mem_singleton] at hl
  rw [hl]
  intro l' hl' hf
  have hl'e : l' = .not n := by simpa [orLeaves] using hl'
  rw [hl'e] at hf ⊢
  rcases hn with ⟨hng, hu0⟩ | ⟨hna, hu, hx, hxb, hxt, hK', hu', hto, hz⟩
  · rw [hng] at hf
    exact absurd (red_not_guard hK hu0) hf
  · rw [hna] at hK' hu' hto hz ⊢
    have hxf : red (under (under K g) (.not (.and g x))) x = .Boolean false :=
      red_of_mem hK' (lits_false_under_short hK hu hx hxb hxt (mem_lits_self _ _))
    exact red_not_of_false (hu' _ (by simp)) (red_andTo_false hto (hu' _ (by simp)) hxf hz)

/-- **`or short-circuit`**: `(=> g (=> (not n) e))`, where `n` is `g` itself or the path
`(and g x')` of the negation `x'` of the operand `x`, and `e` reduces, under the literals that
make `x` true, as a disjunction `(or x z)` of `x` with what follows it. -/
theorem role_or_short {g n x' x e z : SmtTerm} (hleaf : orLeaves g = [g])
    (hg : __smtx_typeof g = .Bool) (hi : __smtx_typeof (.imp (.not n) e) = .Bool)
    (hnt : __smtx_typeof (.not n) = .Bool) (het : __smtx_typeof e = .Bool)
    (hei : ∀ a q, e ≠ .imp a q) (hK : Consistent (under K g))
    (hn : (n = g ∧ Inox.known (under K g) (.not g) = none) ∨
      (n = .and g x' ∧ Negates x' x ∧
      GapUnknown (under K g) [.and g x', .not (.and g x')] ∧
      red (under K g) x' = x' ∧ (∀ b, x' ≠ .Boolean b) ∧ __smtx_typeof x' = .Bool ∧
      Consistent (under (under K g) (.not n)) ∧
      GapUnknown (under (under K g) (.not n)) [x, .or x z] ∧
      OrTo (under (under K g) (.not n)) e (.or x z) ∧
      __smtx_typeof (red (under (under K g) (.not n)) z) = .Bool)) :
    Role K (.imp g (.imp (.not n) e)) := by
  refine .nested hg hi fun l hl _ => ?_
  rw [hleaf, List.mem_singleton] at hl
  rw [hl]
  refine .holds hnt het hei fun l' hl' hf => ?_
  have hl'e : l' = .not n := by simpa [orLeaves] using hl'
  rw [hl'e] at hf ⊢
  rcases hn with ⟨hng, hu0⟩ | ⟨hna, hneg, hu, hx, hxb, hxt, hK', hu', hto, hz⟩
  · rw [hng] at hf
    exact absurd (red_not_guard hK hu0) hf
  · rw [hna] at hK' hu' hto hz ⊢
    have hxt' : red (under (under K g) (.not (.and g x'))) x = .Boolean true := by
      rcases hneg with rfl | hm
      · exact red_not_of_false (hu' _ (by simp))
          (red_of_mem hK' (lits_false_under_short hK hu hx hxb hxt (mem_lits_self _ _)))
      · exact red_of_mem hK' (lits_false_under_short hK hu hx hxb hxt hm)
    exact red_orTo_true hto (hu' _ (by simp)) hxt' hz

end ShortRoles

/-! ## The clauses of the connectives, and their coverage -/

/-- The clauses that the generator makes of the connectives and the local definitions of an
expression, with the meanings of their symbols in place, under the literals `K`, with what their
roles need of the literals of their guards. -/
inductive GenClause (K : List (SmtTerm × Bool)) : SmtTerm → Prop
  /-- `then-path`, `else-path`, `and path`, `or path`: the definition of a blocker -/
  | path {g : SmtTerm} : GenClause K (.eq g g)
  /-- `let definition`, `merge-calls definition`, `adt definition`: a guarded definition -/
  | define {p e : SmtTerm} : __smtx_typeof p = .Bool → __smtx_typeof (.eq e e) = .Bool →
      GenClause K (.imp p (.eq e e))
  /-- `if-expr then` -/
  | ifThen {g c a b : SmtTerm} : orLeaves g = [g] → Makes g (c, true) →
      __smtx_typeof g = .Bool → __smtx_typeof (.eq (.ite c a b) a) = .Bool →
      Consistent (under K g) → GapUnknown (under K g) [.eq (.ite c a b) a, .ite c a b] →
      GenClause K (.imp g (.eq (.ite c a b) a))
  /-- `if-expr else` -/
  | ifElse {g c a b : SmtTerm} : orLeaves g = [g] → Makes g (c, false) →
      __smtx_typeof g = .Bool → __smtx_typeof (.eq (.ite c a b) b) = .Bool →
      Consistent (under K g) → GapUnknown (under K g) [.eq (.ite c a b) b, .ite c a b] →
      GenClause K (.imp g (.eq (.ite c a b) b))
  /-- `and last`, `or last` -/
  | last {g e y : SmtTerm} : orLeaves g = [g] → __smtx_typeof g = .Bool →
      __smtx_typeof (.eq e y) = .Bool → GapUnknown (under K g) [.eq e y] →
      (AndTo (under K g) e y ∨ OrTo (under K g) e y) → GenClause K (.imp g (.eq e y))
  /-- `and short-circuit` -/
  | andShort {g n x e z : SmtTerm} : orLeaves g = [g] →
      __smtx_typeof g = .Bool → __smtx_typeof (.imp (.not n) (.not e)) = .Bool →
      __smtx_typeof (.not n) = .Bool → __smtx_typeof (.not e) = .Bool →
      Consistent (under K g) →
      ((n = g ∧ Inox.known (under K g) (.not g) = none) ∨
        (n = .and g x ∧ GapUnknown (under K g) [.and g x, .not (.and g x)] ∧
        red (under K g) x = x ∧ (∀ b, x ≠ .Boolean b) ∧ __smtx_typeof x = .Bool ∧
        Consistent (under (under K g) (.not n)) ∧
        GapUnknown (under (under K g) (.not n)) [.not e, .and x z] ∧
        AndTo (under (under K g) (.not n)) e (.and x z) ∧
        __smtx_typeof (red (under (under K g) (.not n)) z) = .Bool)) →
      GenClause K (.imp g (.imp (.not n) (.not e)))
  /-- `or short-circuit` -/
  | orShort {g n x' x e z : SmtTerm} : orLeaves g = [g] →
      __smtx_typeof g = .Bool → __smtx_typeof (.imp (.not n) e) = .Bool →
      __smtx_typeof (.not n) = .Bool → __smtx_typeof e = .Bool →
      (∀ a q, e ≠ .imp a q) → Consistent (under K g) →
      ((n = g ∧ Inox.known (under K g) (.not g) = none) ∨
        (n = .and g x' ∧ Negates x' x ∧
        GapUnknown (under K g) [.and g x', .not (.and g x')] ∧
        red (under K g) x' = x' ∧ (∀ b, x' ≠ .Boolean b) ∧ __smtx_typeof x' = .Bool ∧
        Consistent (under (under K g) (.not n)) ∧
        GapUnknown (under (under K g) (.not n)) [x, .or x z] ∧
        OrTo (under (under K g) (.not n)) e (.or x z) ∧
        __smtx_typeof (red (under (under K g) (.not n)) z) = .Bool)) →
      GenClause K (.imp g (.imp (.not n) e))

/-- **Every clause of the connectives has its role.** -/
theorem GenClause.role {K : List (SmtTerm × Bool)} {φ : SmtTerm} : GenClause K φ → Role K φ
  | .path => role_path _
  | .define hp he => role_let hp he
  | .ifThen hl hc hg he hK hu => role_then hl hc hg he hK hu
  | .ifElse hl hc hg he hK hu => role_else hl hc hg he hK hu
  | .last hl hg he hu hto => role_last hl hg he hu hto
  | .andShort hl hg hi hn he hK h => role_and_short hl hg hi hn he hK h
  | .orShort hl hg hi hn he hei hK h => role_or_short hl hg hi hn he hei hK h

/-- **Every clause of the connectives of an instance is covered**: the clause `c` of the instance
with the definitions `defs`, with no binder before and after the meanings are in place, that is a
clause of the connectives once they are, under the base literals. -/
theorem coveredITX_genClause {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    (hg : GenClause r.baseLits (subst2 (instSubst r defs) (__eo_to_smt c))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_role hi hc hb hg.role

end Inox.Rules.Coverage
