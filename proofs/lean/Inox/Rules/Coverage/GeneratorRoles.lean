/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorRows
public import Inox.Rules.Coverage.Generated

@[expose] public section

/-!
# The rows that the generator emits are clauses of the templates

Each printed guarded row `(g, φ, tag)` of a run of the generator is the clause `(=> g φ)`. Read with the meanings
of its symbols in place, by a view `v` that expands the clauses of the run (`Expands`: it commutes with the
connectives and gives a symbol the view of its meaning), a row of a shape (`Shape`, `GeneratorRows.lean`) is a
clause of the templates by role (`GenClause`), where the literals of its guard make known what the role reads
(`RowFacts`): the condition of a conditional, the operands of a chain, and that the compound terms through which
the conclusion reduces are given no value. A path `(= b (and g cond))` is the definition `(= x x)`.
-/

namespace Inox.Rules.Coverage.Gen

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

namespace Rows

/-- **A view that expands the clauses `c`**: it commutes with the connectives, the comparisons and the Boolean
literals, and gives a symbol the view of its meaning. At an instance it is the substitution of the arguments
after the printed definitions, expanded in full. -/
structure Expands (c : Clauses) (v : SmtTerm → SmtTerm) : Prop where
  means : ∀ m ∈ c.meanings, v m.1 = v m.2
  ite : ∀ a b d, v (.ite a b d) = .ite (v a) (v b) (v d)
  and : ∀ a b, v (.and a b) = .and (v a) (v b)
  or : ∀ a b, v (.or a b) = .or (v a) (v b)
  not : ∀ a, v (.not a) = .not (v a)
  imp : ∀ a b, v (.imp a b) = .imp (v a) (v b)
  eq : ∀ a b, v (.eq a b) = .eq (v a) (v b)
  lt : ∀ a b, v (.lt a b) = .lt (v a) (v b)
  leq : ∀ a b, v (.leq a b) = .leq (v a) (v b)
  gt : ∀ a b, v (.gt a b) = .gt (v a) (v b)
  geq : ∀ a b, v (.geq a b) = .geq (v a) (v b)
  bool : ∀ b, v (.Boolean b) = .Boolean b

theorem Means.view {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v) {a b : SmtTerm} (h : Means c a b) :
    v a = v b := by
  rcases h with h | rfl
  · exact hv.means _ h
  · rfl

/-- The clause of a guarded row. -/
def clause (x : Row) : SmtTerm := .imp x.1 x.2.1

/-- The clause of a path: `(= b (and g cond))`. -/
def pathClause (x : SmtTerm × SmtTerm × SmtTerm × Tag) : SmtTerm := .eq x.1 (andC [x.2.1, x.2.2.1])

/-- **A path is a definition**: its view is `(= x x)`. -/
theorem genClause_path {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v) (K : List (SmtTerm × Bool))
    {x : SmtTerm × SmtTerm × SmtTerm × Tag} (hx : PathOk c x) : GenClause K (v (pathClause x)) := by
  rw [pathClause, hv.eq, Means.view hv hx]
  exact .path

/-- **What the role of a row reads of the literals of its guard**, by its shape in the clauses `c`, of the view
`v` of its terms: its guard and its conclusion are Boolean and, under each operand of the guard that the
literals `K` don't refute,
- of a conditional, its condition reduces to true (`then`) or false (`else`), and the literals give neither the
  conditional nor the equation a value;
- of the last operand of a chain, the chain reduces as it, and the literals give the equation no value;
- of a short circuit, under the negation of the next path where it isn't refuted, the chain reduces to false
  (true), with the Boolean typings of the operands. -/
inductive RowFacts (K : List (SmtTerm × Bool)) (v : SmtTerm → SmtTerm) (c : Clauses) : Row → Prop
  | other {x : Row} : handled x.2.2 = false → RowFacts K v c x
  | ifThen {b p c' t' el' r : SmtTerm} : Means c b (andC [p, c']) → Means c r (.ite c' t' el') →
      __smtx_typeof (v b) = .Bool → __smtx_typeof (.eq (.ite (v c') (v t') (v el')) (v t')) = .Bool →
      Guarded K (v b) (fun K' => red K' (v c') = .Boolean true ∧
        GapUnknown K' [.eq (.ite (v c') (v t') (v el')) (v t'), .ite (v c') (v t') (v el')]) →
      RowFacts K v c (b, .eq r t', thenTag)
  | ifElse {b p c' t' el' r : SmtTerm} : Means c b (andC [p, notC c']) → Means c r (.ite c' t' el') →
      __smtx_typeof (v b) = .Bool → __smtx_typeof (.eq (.ite (v c') (v t') (v el')) (v el')) = .Bool →
      Guarded K (v b) (fun K' => red K' (v c') = .Boolean false ∧
        GapUnknown K' [.eq (.ite (v c') (v t') (v el')) (v el'), .ite (v c') (v t') (v el')]) →
      RowFacts K v c (b, .eq r el', elseTag)
  | andLast {g r y p₀ m₀ : SmtTerm} : Means c r m₀ → Prefix andOf id c p₀ m₀ g y →
      __smtx_typeof (v g) = .Bool → __smtx_typeof (.eq (v m₀) (v y)) = .Bool →
      Guarded K (v g) (fun K' => GapUnknown K' [.eq (v m₀) (v y)] ∧ red K' (v m₀) = red K' (v y)) →
      RowFacts K v c (g, .eq r y, andLastTag)
  | orLast {g r y p₀ m₀ : SmtTerm} : Means c r m₀ → Prefix orOf notC c p₀ m₀ g y →
      __smtx_typeof (v g) = .Bool → __smtx_typeof (.eq (v m₀) (v y)) = .Bool →
      Guarded K (v g) (fun K' => GapUnknown K' [.eq (v m₀) (v y)] ∧ red K' (v m₀) = red K' (v y)) →
      RowFacts K v c (g, .eq r y, orLastTag)
  | andShort {p b r x rest p₀ m₀ : SmtTerm} : Means c r m₀ → Prefix andOf id c p₀ m₀ p (andOf [x, rest]) →
      Means c b (andC [p, x]) →
      __smtx_typeof (v p) = .Bool → __smtx_typeof (.imp (.not (v b)) (.not (v m₀))) = .Bool →
      __smtx_typeof (.not (v b)) = .Bool → __smtx_typeof (.not (v m₀)) = .Bool →
      Guarded K (v p) (fun K' => Guarded K' (.not (v b)) fun K'' => red K'' (.not (v m₀)) = .Boolean true) →
      RowFacts K v c (p, .imp (.not b) (.not r), andShortTag)
  | orShort {p b r x rest p₀ m₀ : SmtTerm} : Means c r m₀ → Prefix orOf notC c p₀ m₀ p (orOf [x, rest]) →
      Means c b (andC [p, notC x]) →
      __smtx_typeof (v p) = .Bool → __smtx_typeof (.imp (.not (v b)) (v m₀)) = .Bool →
      __smtx_typeof (.not (v b)) = .Bool → __smtx_typeof (v m₀) = .Bool → (∀ a q, v m₀ ≠ .imp a q) →
      Guarded K (v p) (fun K' => Guarded K' (.not (v b)) fun K'' => red K'' (v m₀) = .Boolean true) →
      RowFacts K v c (p, .imp (.not b) r, orShortTag)
  | defn {g s m : SmtTerm} : Means c s m → __smtx_typeof (v g) = .Bool → __smtx_typeof (.eq (v m) (v m)) = .Bool →
      RowFacts K v c (g, .eq s m, letTag)

/-- **A row with what its role reads is a clause of the templates**, in the view of the clauses. -/
theorem genClause_row {K : List (SmtTerm × Bool)} {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v)
    {x : Row} (hx : RowFacts K v c x) (hh : handled x.2.2 = true) : GenClause K (v (clause x)) := by
  cases hx with
  | other ht => rw [ht] at hh; cases hh
  | ifThen _ hr hg he h =>
    rw [clause, hv.imp, hv.eq, Means.view hv hr, hv.ite]
    exact .reduces hg he (h.mono fun K' ⟨hc, hu⟩ =>
      ⟨fun t ht => hu t (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ht))),
        red_ite_true (hu _ (by simp)) hc⟩)
  | ifElse _ hr hg he h =>
    rw [clause, hv.imp, hv.eq, Means.view hv hr, hv.ite]
    exact .reduces hg he (h.mono fun K' ⟨hc, hu⟩ =>
      ⟨fun t ht => hu t (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ht))),
        red_ite_false (hu _ (by simp)) hc⟩)
  | andLast hr _ hg he h =>
    rw [clause, hv.imp, hv.eq, Means.view hv hr]
    exact .reduces hg he h
  | orLast hr _ hg he h =>
    rw [clause, hv.imp, hv.eq, Means.view hv hr]
    exact .reduces hg he h
  | andShort hr _ _ hg he hn hm h =>
    rw [clause, hv.imp, hv.imp, hv.not, hv.not, Means.view hv hr]
    exact .nested hg he fun l hl hne =>
      .holds hn hm (fun _ _ e => by cases e) ((h l hl).resolve_left hne)
  | orShort hr _ _ hg he hn hm hmi h =>
    rw [clause, hv.imp, hv.imp, hv.not, Means.view hv hr]
    exact .nested hg he fun l hl hne => .holds hn hm hmi ((h l hl).resolve_left hne)
  | defn hm hg he =>
    rw [clause, hv.imp, hv.eq, Means.view hv hm]
    exact .define hg he

/-! ## What the guards make known

A guard that is a conjunction is its only operand, and where its literals are consistent, what it makes known
(`Makes`) has its value under them. The path of an operand of a chain makes what the path before it makes, and
the operand (`StepA`) or its negation (`StepO`): so the guard of the last operand makes every operand before it
true (false), and the chain reduces as its last operand. -/

/-- Under a guard that is no disjunction and whose literals are consistent where `K` doesn't refute it, what it
makes known has its value. -/
theorem guarded_makes {K : List (SmtTerm × Bool)} {g : SmtTerm} (hg : ∀ x y, g ≠ .or x y)
    (hK : red K g ≠ .Boolean false → Consistent (under K g)) :
    Guarded K g (fun K' => ∀ q, Makes g q → Inox.known K' q.1 = some q.2) := by
  intro l hl
  have hle : l = g := by
    have : orLeaves g = [g] := by cases g <;> first | rfl | exact absurd rfl (hg _ _)
    simpa [this] using hl
  subst hle
  by_cases hf : red K l = .Boolean false
  · exact .inl hf
  · exact .inr fun q hq => known_under_of_makes (hK hf) hq

/-- Both hold under the operands of the guard. -/
theorem Guarded.and {K : List (SmtTerm × Bool)} {g : SmtTerm} {P Q : List (SmtTerm × Bool) → Prop}
    (hP : Guarded K g P) (hQ : Guarded K g Q) : Guarded K g (fun K' => P K' ∧ Q K') := fun l hl =>
  (hP l hl).elim .inl fun hp => (hQ l hl).elim .inl fun hq => .inr ⟨hp, hq⟩

/-- The path `b` of the operand `x` of a conjunction after the path `p`, in the view: it makes what `p` makes,
and `x`. -/
def StepA (v : SmtTerm → SmtTerm) (b p x : SmtTerm) : Prop :=
  (∀ q, Makes (v p) q → Makes (v b) q) ∧ Makes (v b) (v x, true)

/-- The path `b` of the operand `x` of a disjunction after the path `p`, in the view: it makes what `p` makes,
and `x` false, or `x` is a negation whose operand it makes true. -/
def StepO (v : SmtTerm → SmtTerm) (b p x : SmtTerm) : Prop :=
  (∀ q, Makes (v p) q → Makes (v b) q) ∧ (Makes (v b) (v x, false) ∨ ∃ u, v x = .not u ∧ Makes (v b) (u, true))

/-- The path of a conjunction `(and p (and x true))` or `(and p x)`. -/
theorem stepA_of {v : SmtTerm → SmtTerm} {b p x : SmtTerm}
    (h : v b = .and (v p) (.and (v x) (.Boolean true)) ∨ v b = .and (v p) (v x)) : StepA v b p x := by
  unfold StepA
  rcases h with h | h <;> rw [h]
  · exact ⟨fun _ hq => .andL hq, .andR (.andL .self)⟩
  · exact ⟨fun _ hq => .andL hq, .andR .self⟩

/-- What the literals read of a node `(and x (and rest true))` of a conjunction: neither it nor `(and rest true)`
has a value, and both reduce to Booleans. -/
def NodeA (K : List (SmtTerm × Bool)) (v : SmtTerm → SmtTerm) (x rest : SmtTerm) : Prop :=
  Inox.known K (.and (v x) (.and (v rest) (.Boolean true))) = none ∧
    Inox.known K (.and (v rest) (.Boolean true)) = none ∧ __smtx_typeof (red K (.and (v rest) (.Boolean true))) = .Bool ∧
    __smtx_typeof (red K (v rest)) = .Bool ∧ Inox.known K (.Boolean true) ≠ some false

/-- What the literals read of a node `(or x (or rest false))` of a disjunction, with the negation that `x` may
be. -/
def NodeO (K : List (SmtTerm × Bool)) (v : SmtTerm → SmtTerm) (x rest : SmtTerm) : Prop :=
  Inox.known K (.or (v x) (.or (v rest) (.Boolean false))) = none ∧
    Inox.known K (.or (v rest) (.Boolean false)) = none ∧ __smtx_typeof (red K (.or (v rest) (.Boolean false))) = .Bool ∧
    __smtx_typeof (red K (v rest)) = .Bool ∧ Inox.known K (.Boolean false) ≠ some true ∧
    ∀ u, v x = .not u → Inox.known K (.not u) = none

theorem red_false {K : List (SmtTerm × Bool)} (h : Inox.known K (.Boolean false) ≠ some true) :
    red K (.Boolean false) = .Boolean false := by
  cases hk : Inox.known K (.Boolean false) with
  | none => simp only [red, lookupOr, hk, cmpR]
  | some b =>
    cases b with
    | true => exact absurd hk h
    | false => exact red_of_known hk

theorem view_andOf2 {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v) (x rest : SmtTerm) :
    v (andOf [x, rest]) = .and (v x) (.and (v rest) (.Boolean true)) := by
  show v (.and x (.and rest (.Boolean true))) = _
  rw [hv.and, hv.and, hv.bool]

theorem view_orOf2 {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v) (x rest : SmtTerm) :
    v (orOf [x, rest]) = .or (v x) (.or (v rest) (.Boolean false)) := by
  show v (.or x (.or rest (.Boolean false))) = _
  rw [hv.or, hv.or, hv.bool]

/-- **A conjunction reduces as the rest of its chain** under literals that give what the path makes its value,
where the paths of the operands before make them (`StepA`) and the literals give its nodes no value. -/
theorem red_chainA {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v) {K' : List (SmtTerm × Bool)}
    {p₀ m₀ g y : SmtTerm} (hpre : Prefix andOf id c p₀ m₀ g y) :
    (∀ q, Makes (v g) q → Inox.known K' q.1 = some q.2) →
    (∀ p x rest b, Prefix andOf id c p₀ m₀ p (andOf [x, rest]) → Means c b (andC [p, x]) →
      Prefix andOf id c b rest g y → StepA v b p x ∧ NodeA K' v x rest) →
    red K' (v m₀) = red K' (v y) := by
  induction hpre with
  | start => intro _ _; rfl
  | @step p x rest b hp hb ih =>
    intro hk H
    obtain ⟨⟨hmono, hmx⟩, hu1, hu2, ht1, ht2, htr⟩ := H p x rest b hp hb .start
    have hx : red K' (v x) = .Boolean true := red_of_known (hk _ hmx)
    rw [ih (fun q hq => hk q (hmono q hq)) (fun p' x' rest' b' h1 h2 h3 => H p' x' rest' b' h1 h2 (.step h3 hb)),
      view_andOf2 hv, red_and_true_left hu1 hx ht1, red_and_true_right hu2 (red_true htr) ht2]

/-- **A disjunction reduces as the rest of its chain**, as a conjunction does (`red_chainA`), with the operands
before false. -/
theorem red_chainO {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v) {K' : List (SmtTerm × Bool)}
    {p₀ m₀ g y : SmtTerm} (hpre : Prefix orOf notC c p₀ m₀ g y) :
    (∀ q, Makes (v g) q → Inox.known K' q.1 = some q.2) →
    (∀ p x rest b, Prefix orOf notC c p₀ m₀ p (orOf [x, rest]) → Means c b (andC [p, notC x]) →
      Prefix orOf notC c b rest g y → StepO v b p x ∧ NodeO K' v x rest) →
    red K' (v m₀) = red K' (v y) := by
  induction hpre with
  | start => intro _ _; rfl
  | @step p x rest b hp hb ih =>
    intro hk H
    obtain ⟨⟨hmono, hmx⟩, hu1, hu2, ht1, ht2, hfl, hnu⟩ := H p x rest b hp hb .start
    have hx : red K' (v x) = .Boolean false := by
      rcases hmx with hmx | ⟨u, hu, hmu⟩
      · exact red_of_known (hk _ hmx)
      · rw [hu]; exact red_not_of_true (hnu u hu) (red_of_known (hk _ hmu))
    rw [ih (fun q hq => hk q (hmono q hq)) (fun p' x' rest' b' h1 h2 h3 => H p' x' rest' b' h1 h2 (.step h3 hb)),
      view_orOf2 hv, red_or_false_left hu1 hx ht1, red_or_false_right hu2 (red_false hfl) ht2]

/-- **A short circuit of a conjunction**: where the literals make the operand `x` false, with the operands
before it true, the chain reduces to false and its negation to true. -/
theorem red_shortA {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v) {K' : List (SmtTerm × Bool)}
    {p₀ m₀ p x rest : SmtTerm} (hpre : Prefix andOf id c p₀ m₀ p (andOf [x, rest]))
    (hk : ∀ q, Makes (v p) q → Inox.known K' q.1 = some q.2)
    (H : ∀ p' x' rest' b', Prefix andOf id c p₀ m₀ p' (andOf [x', rest']) → Means c b' (andC [p', x']) →
      Prefix andOf id c b' rest' p (andOf [x, rest]) → StepA v b' p' x' ∧ NodeA K' v x' rest')
    (hx : Inox.known K' (v x) = some false) (hu : Inox.known K' (.and (v x) (.and (v rest) (.Boolean true))) = none)
    (ht : __smtx_typeof (red K' (.and (v rest) (.Boolean true))) = .Bool) (hn : Inox.known K' (.not (v m₀)) = none) :
    red K' (.not (v m₀)) = .Boolean true := by
  refine red_not_of_false hn ?_
  rw [red_chainA hv hpre hk H, view_andOf2 hv]
  exact red_and_false_left hu (red_of_known hx) ht

/-- **A short circuit of a disjunction**: where the literals make the operand `x` true, with the operands before
it false, the chain reduces to true. -/
theorem red_shortO {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v) {K' : List (SmtTerm × Bool)}
    {p₀ m₀ p x rest : SmtTerm} (hpre : Prefix orOf notC c p₀ m₀ p (orOf [x, rest]))
    (hk : ∀ q, Makes (v p) q → Inox.known K' q.1 = some q.2)
    (H : ∀ p' x' rest' b', Prefix orOf notC c p₀ m₀ p' (orOf [x', rest']) → Means c b' (andC [p', notC x']) →
      Prefix orOf notC c b' rest' p (orOf [x, rest]) → StepO v b' p' x' ∧ NodeO K' v x' rest')
    (hx : Inox.known K' (v x) = some true) (hu : Inox.known K' (.or (v x) (.or (v rest) (.Boolean false))) = none)
    (ht : __smtx_typeof (red K' (.or (v rest) (.Boolean false))) = .Bool) :
    red K' (v m₀) = .Boolean true := by
  rw [red_chainO hv hpre hk H, view_orOf2 hv]
  exact red_or_true_left hu (red_of_known hx) ht

/-- Under the negation of a path whose reduction leaves the negation of `t`, the literals make `t` false, where
they are consistent. -/
theorem known_false_under_not {K' : List (SmtTerm × Bool)} {n t : SmtTerm}
    (hK : Consistent (under K' (.not n))) (hr : red K' (.not n) = .not t) :
    Inox.known (under K' (.not n)) t = some false :=
  known_of_consistent hK (mem_under_of_red_lits (by rw [hr]; exact mem_lits_not (mem_lits_self _ _)))

/-- Under the negation of a path whose reduction leaves the double negation of `t`, the literals make `t` true,
where they are consistent. -/
theorem known_true_under_not {K' : List (SmtTerm × Bool)} {n t : SmtTerm}
    (hK : Consistent (under K' (.not n))) (hr : red K' (.not n) = .not (.not t)) :
    Inox.known (under K' (.not n)) t = some true :=
  known_of_consistent hK (mem_under_of_red_lits (by
    rw [hr]; exact mem_lits_not (mem_lits_not (mem_lits_self _ _))))

theorem mem_of_known : ∀ {K : List (SmtTerm × Bool)} {t : SmtTerm} {b : Bool}, Inox.known K t = some b → (t, b) ∈ K
  | [], _, _, h => by cases h
  | q :: qs, t, b, h => by
    unfold Inox.known at h
    split at h
    · next heq => cases h; exact List.mem_cons.mpr (.inl (by rw [← heq]))
    · exact List.mem_cons_of_mem _ (mem_of_known h)

/-- What `K'` gives a value keeps it under the literals of an operand, where they are consistent. -/
theorem known_under_of_known {K' : List (SmtTerm × Bool)} {l t : SmtTerm} {b : Bool}
    (hK : Consistent (under K' l)) (h : Inox.known K' t = some b) : Inox.known (under K' l) t = some b :=
  known_of_consistent hK (mem_under_of_mem (mem_of_known h))

/-- The reduction of a path `(and p (and x true))` or `(and p x)` where `p` reduces to true: `x`, as the reduction
leaves it, and of its negation, the negation of `x`. -/
theorem red_not_path {K' : List (SmtTerm × Bool)} {b p x : SmtTerm}
    (hb : b = .and p (.and x (.Boolean true)) ∨ b = .and p x) (hp : red K' p = .Boolean true)
    (hx : red K' x = x) (hxb : ∀ c, x ≠ .Boolean c) (hxt : __smtx_typeof x = .Bool)
    (hu : GapUnknown K' [b, .not b, .and x (.Boolean true)]) (htr : Inox.known K' (.Boolean true) ≠ some false) :
    red K' (.not b) = .not x := by
  have hrb : red K' b = x := by
    rcases hb with rfl | rfl
    · rw [red_and_true_left (hu _ (by simp)) hp (by
          rw [red_and_true_right (hu _ (by simp)) (red_true htr) (by rw [hx]; exact hxt), hx]; exact hxt),
        red_and_true_right (hu _ (by simp)) (red_true htr) (by rw [hx]; exact hxt), hx]
    · rw [red_and_true_left (hu _ (by simp)) hp (by rw [hx]; exact hxt), hx]
  exact red_not_of_red (hu _ (by simp)) hrb hxb

/-! ## The conditions of the conditionals

The path of a branch is `(and p c')` (`(and p (notC c'))`), which `andC` keeps as `(and p (and c' true))` where `p`
and the condition are no conjunctions and no Booleans and differ (`andC_pair`). Its view makes the condition true
(false, through the negation or the opposite comparison that `notC` gives). -/

theorem flat_single {a : SmtTerm} (ha : ∀ x y, a ≠ .and x y) :
    (match a with | .and _ _ => andParts a | e => [e]) = [a] := by
  cases a <;> first | rfl | exact absurd rfl (ha _ _)

/-- `andC` of two terms that are no conjunctions and no Booleans, and differ. -/
theorem andC_pair {a b : SmtTerm} (ha : ∀ x y, a ≠ .and x y) (hb : ∀ x y, b ≠ .and x y) (hab : a ≠ b)
    (haB : ∀ c, a ≠ .Boolean c) (hbB : ∀ c, b ≠ .Boolean c) : andC [a, b] = .and a (.and b (.Boolean true)) := by
  have t1 : (a != .Boolean true) = true := by simpa using haB true
  have t2 : (b != .Boolean true) = true := by simpa using hbB true
  have f1 : (a == .Boolean false) = false := by simpa using haB false
  have f2 : (b == .Boolean false) = false := by simpa using hbB false
  have hs : simpler (.Boolean true) (.Boolean false) [a, b] = [a, b] := by
    unfold simpler
    simp only [List.filter, t1, t2]
    simp only [List.findIdx?_cons, f1, f2, List.findIdx?_nil]
    simp [List.eraseDups_cons, Ne.symm hab]
  unfold andC
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.singleton_append, hs]
  rfl

/-- A condition that no literal refutes, under a guard that makes it, reduces to its value. -/
theorem guarded_red_of_makes {K : List (SmtTerm × Bool)} {g t : SmtTerm} {bv : Bool} (hg : ∀ x y, g ≠ .or x y)
    (hK : red K g ≠ .Boolean false → Consistent (under K g)) (hm : Makes g (t, bv)) :
    Guarded K g (fun K' => red K' t = .Boolean bv) :=
  (guarded_makes hg hK).mono fun _ h => red_of_known (h _ hm)

/-- The view of a path `(and p (and x true))`, a conjunction. -/
theorem view_pair {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v) {b p x : SmtTerm}
    (hb : Means c b (.and p (.and x (.Boolean true)))) : v b = .and (v p) (.and (v x) (.Boolean true)) := by
  rw [Means.view hv hb, hv.and, hv.and, hv.bool]

/-- **The then path makes its condition true**, of a condition that is no conjunction and no Boolean, on a path
that is none either and differs. -/
theorem makes_then {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v) {b p c' : SmtTerm}
    (hb : Means c b (andC [p, c'])) (hp : ∀ x y, p ≠ .and x y) (hc : ∀ x y, c' ≠ .and x y) (hpc : p ≠ c')
    (hpB : ∀ d, p ≠ .Boolean d) (hcB : ∀ d, c' ≠ .Boolean d) :
    Makes (v b) (v c', true) ∧ ∀ x y, v b ≠ .or x y := by
  rw [andC_pair hp hc hpc hpB hcB] at hb
  rw [view_pair hv hb]
  exact ⟨.andR (.andL .self), fun _ _ h => by cases h⟩

/-- The negation that `notC` gives of a condition that is no connective, no comparison and no Boolean. -/
def Plain (t : SmtTerm) : Prop :=
  (∀ x, t ≠ .not x) ∧ (∀ x y, t ≠ .imp x y) ∧ (∀ x y, t ≠ .or x y) ∧ (∀ x y, t ≠ .and x y) ∧
    (∀ x y, t ≠ .lt x y) ∧ (∀ x y, t ≠ .leq x y) ∧ (∀ x y, t ≠ .gt x y) ∧ (∀ x y, t ≠ .geq x y) ∧
    (∀ x y z, t ≠ .ite x y z) ∧ ∀ d, t ≠ .Boolean d

theorem notC_plain {t : SmtTerm} (h : Plain t) : notC t = .not t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  unfold notC negate
  cases t
  all_goals first
    | rfl
    | exact absurd rfl (h1 _)
    | exact absurd rfl (h2 _ _)
    | exact absurd rfl (h3 _ _)
    | exact absurd rfl (h4 _ _)
    | exact absurd rfl (h5 _ _)
    | exact absurd rfl (h6 _ _)
    | exact absurd rfl (h7 _ _)
    | exact absurd rfl (h8 _ _)
    | exact absurd rfl (h9 _ _ _)
    | exact absurd rfl (h10 _)

/-- **The else path makes its condition false**: of a plain condition through its negation, and of a comparison
through the opposite comparison, on a path that is no conjunction and no Boolean and differs from it. -/
theorem makes_else {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v) {b p c' : SmtTerm}
    (hb : Means c b (andC [p, notC c'])) (hp : ∀ x y, p ≠ .and x y) (hpB : ∀ d, p ≠ .Boolean d)
    (hpc : p ≠ notC c')
    (hc : Plain c' ∨ (∃ x y, c' = .lt x y) ∨ (∃ x y, c' = .leq x y) ∨ (∃ x y, c' = .gt x y) ∨
      ∃ x y, c' = .geq x y) :
    Makes (v b) (v c', false) ∧ ∀ x y, v b ≠ .or x y := by
  have key : ∀ n : SmtTerm, notC c' = n → (∀ x y, n ≠ .and x y) → (∀ d, n ≠ .Boolean d) → Makes (v n) (v c', false) →
      Makes (v b) (v c', false) ∧ ∀ x y, v b ≠ .or x y := by
    intro n hn hna hnB hm
    rw [hn] at hb hpc
    rw [andC_pair hp hna hpc hpB hnB] at hb
    rw [view_pair hv hb]
    exact ⟨.andR (.andL hm), fun _ _ h => by cases h⟩
  rcases hc with hc | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
  · exact key _ (notC_plain hc) (fun _ _ h => by cases h) (fun _ h => by cases h) (by rw [hv.not]; exact .not)
  · exact key (.geq x y) rfl (fun _ _ h => by cases h) (fun _ h => by cases h) (by rw [hv.geq, hv.lt]; exact .geq)
  · exact key (.gt x y) rfl (fun _ _ h => by cases h) (fun _ h => by cases h) (by rw [hv.gt, hv.leq]; exact .gt)
  · exact key (.leq x y) rfl (fun _ _ h => by cases h) (fun _ h => by cases h) (by rw [hv.leq, hv.gt]; exact .leq)
  · exact key (.lt x y) rfl (fun _ _ h => by cases h) (fun _ h => by cases h) (by rw [hv.lt, hv.geq]; exact .lt)

/-! ## The facts of the rows from the literals of their guards

The reductions that the roles read follow from what the guards make known, where their literals are consistent,
with the compound terms through which they go given no value and their Boolean typings. -/

/-- **`if-expr then`** of a path that makes its condition true (`makes_then`). -/
theorem rowFacts_ifThen {K : List (SmtTerm × Bool)} {c : Clauses} {v : SmtTerm → SmtTerm}
    {b p c' t' el' r : SmtTerm} (hb : Means c b (andC [p, c'])) (hr : Means c r (.ite c' t' el'))
    (hm : Makes (v b) (v c', true)) (hor : ∀ x y, v b ≠ .or x y)
    (hK : red K (v b) ≠ .Boolean false → Consistent (under K (v b)))
    (hg : __smtx_typeof (v b) = .Bool) (he : __smtx_typeof (.eq (.ite (v c') (v t') (v el')) (v t')) = .Bool)
    (hu : Guarded K (v b) fun K' =>
      GapUnknown K' [.eq (.ite (v c') (v t') (v el')) (v t'), .ite (v c') (v t') (v el')]) :
    RowFacts K v c (b, .eq r t', thenTag) :=
  .ifThen hb hr hg he (Guarded.and (guarded_red_of_makes hor hK hm) hu)

/-- **`if-expr else`** of a path that makes its condition false (`makes_else`). -/
theorem rowFacts_ifElse {K : List (SmtTerm × Bool)} {c : Clauses} {v : SmtTerm → SmtTerm}
    {b p c' t' el' r : SmtTerm} (hb : Means c b (andC [p, notC c'])) (hr : Means c r (.ite c' t' el'))
    (hm : Makes (v b) (v c', false)) (hor : ∀ x y, v b ≠ .or x y)
    (hK : red K (v b) ≠ .Boolean false → Consistent (under K (v b)))
    (hg : __smtx_typeof (v b) = .Bool) (he : __smtx_typeof (.eq (.ite (v c') (v t') (v el')) (v el')) = .Bool)
    (hu : Guarded K (v b) fun K' =>
      GapUnknown K' [.eq (.ite (v c') (v t') (v el')) (v el'), .ite (v c') (v t') (v el')]) :
    RowFacts K v c (b, .eq r el', elseTag) :=
  .ifElse hb hr hg he (Guarded.and (guarded_red_of_makes hor hK hm) hu)

/-- **`and last`**, of a chain whose paths make their operands (`StepA`), where the literals give its nodes no
value. -/
theorem rowFacts_andLast {K : List (SmtTerm × Bool)} {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v)
    {g r y p₀ m₀ : SmtTerm} (hr : Means c r m₀) (hpre : Prefix andOf id c p₀ m₀ g y)
    (hor : ∀ x y, v g ≠ .or x y) (hK : red K (v g) ≠ .Boolean false → Consistent (under K (v g)))
    (hs : ∀ p x rest b, Prefix andOf id c p₀ m₀ p (andOf [x, rest]) → Means c b (andC [p, x]) →
      Prefix andOf id c b rest g y → StepA v b p x)
    (hg : __smtx_typeof (v g) = .Bool) (he : __smtx_typeof (.eq (v m₀) (v y)) = .Bool)
    (hu : Guarded K (v g) fun K' => GapUnknown K' [.eq (v m₀) (v y)] ∧
      ∀ p x rest b, Prefix andOf id c p₀ m₀ p (andOf [x, rest]) → Means c b (andC [p, x]) →
        Prefix andOf id c b rest g y → NodeA K' v x rest) :
    RowFacts K v c (g, .eq r y, andLastTag) :=
  .andLast hr hpre hg he (Guarded.mono (Guarded.and (guarded_makes hor hK) hu) fun _ ⟨hk, hgap, hn⟩ =>
    ⟨hgap, red_chainA hv hpre hk fun p x rest b h1 h2 h3 => ⟨hs p x rest b h1 h2 h3, hn p x rest b h1 h2 h3⟩⟩)

/-- **`or last`**, as `and last` (`rowFacts_andLast`). -/
theorem rowFacts_orLast {K : List (SmtTerm × Bool)} {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v)
    {g r y p₀ m₀ : SmtTerm} (hr : Means c r m₀) (hpre : Prefix orOf notC c p₀ m₀ g y)
    (hor : ∀ x y, v g ≠ .or x y) (hK : red K (v g) ≠ .Boolean false → Consistent (under K (v g)))
    (hs : ∀ p x rest b, Prefix orOf notC c p₀ m₀ p (orOf [x, rest]) → Means c b (andC [p, notC x]) →
      Prefix orOf notC c b rest g y → StepO v b p x)
    (hg : __smtx_typeof (v g) = .Bool) (he : __smtx_typeof (.eq (v m₀) (v y)) = .Bool)
    (hu : Guarded K (v g) fun K' => GapUnknown K' [.eq (v m₀) (v y)] ∧
      ∀ p x rest b, Prefix orOf notC c p₀ m₀ p (orOf [x, rest]) → Means c b (andC [p, notC x]) →
        Prefix orOf notC c b rest g y → NodeO K' v x rest) :
    RowFacts K v c (g, .eq r y, orLastTag) :=
  .orLast hr hpre hg he (Guarded.mono (Guarded.and (guarded_makes hor hK) hu) fun _ ⟨hk, hgap, hn⟩ =>
    ⟨hgap, red_chainO hv hpre hk fun p x rest b h1 h2 h3 => ⟨hs p x rest b h1 h2 h3, hn p x rest b h1 h2 h3⟩⟩)

/-- The negation of a path is its only operand. -/
theorem guarded_not {K : List (SmtTerm × Bool)} {n : SmtTerm} {P : List (SmtTerm × Bool) → Prop}
    (h : red K (.not n) ≠ .Boolean false → P (under K (.not n))) : Guarded K (.not n) P := by
  intro l hl
  have hle : l = .not n := by simpa [orLeaves] using hl
  subst hle
  by_cases hf : red K (.not n) = .Boolean false
  · exact .inl hf
  · exact .inr (h hf)

/-- **`and short-circuit`**: under the path `p` before the operand `x`, the negation of the path `b` after it
reduces to a term whose literals make `x` false (`red_not_path`), and under it the chain reduces to false. -/
theorem rowFacts_andShort {K : List (SmtTerm × Bool)} {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v)
    {p b r x rest p₀ m₀ : SmtTerm} (hr : Means c r m₀) (hpre : Prefix andOf id c p₀ m₀ p (andOf [x, rest]))
    (hb : Means c b (andC [p, x])) (hor : ∀ x y, v p ≠ .or x y)
    (hK : red K (v p) ≠ .Boolean false → Consistent (under K (v p)))
    (hs : ∀ p' x' rest' b', Prefix andOf id c p₀ m₀ p' (andOf [x', rest']) → Means c b' (andC [p', x']) →
      Prefix andOf id c b' rest' p (andOf [x, rest]) → StepA v b' p' x')
    (hg : __smtx_typeof (v p) = .Bool) (he : __smtx_typeof (.imp (.not (v b)) (.not (v m₀))) = .Bool)
    (hn : __smtx_typeof (.not (v b)) = .Bool) (hm : __smtx_typeof (.not (v m₀)) = .Bool)
    (hu : Guarded K (v p) fun K' => (v x, false) ∈ lits (red K' (.not (v b))) true ∧
      (red K' (.not (v b)) ≠ .Boolean false → Consistent (under K' (.not (v b))) ∧
        Inox.known (under K' (.not (v b))) (.and (v x) (.and (v rest) (.Boolean true))) = none ∧
        __smtx_typeof (red (under K' (.not (v b))) (.and (v rest) (.Boolean true))) = .Bool ∧
        Inox.known (under K' (.not (v b))) (.not (v m₀)) = none ∧
        ∀ p' x' rest' b', Prefix andOf id c p₀ m₀ p' (andOf [x', rest']) → Means c b' (andC [p', x']) →
          Prefix andOf id c b' rest' p (andOf [x, rest]) → NodeA (under K' (.not (v b))) v x' rest')) :
    RowFacts K v c (p, .imp (.not b) (.not r), andShortTag) :=
  .andShort hr hpre hb hg he hn hm (Guarded.mono (Guarded.and (guarded_makes hor hK) hu) fun K' ⟨hk, hx, hrest⟩ =>
    guarded_not fun hne => by
      obtain ⟨hK'', hu1, ht, hnm, hnodes⟩ := hrest hne
      exact red_shortA hv hpre (fun q hq => known_under_of_known hK'' (hk q hq))
        (fun p' x' rest' b' h1 h2 h3 => ⟨hs p' x' rest' b' h1 h2 h3, hnodes p' x' rest' b' h1 h2 h3⟩)
        (known_of_consistent hK'' (mem_under_of_red_lits hx)) hu1 ht hnm)

/-- **`or short-circuit`**, as `and short-circuit` (`rowFacts_andShort`), with `x` true. -/
theorem rowFacts_orShort {K : List (SmtTerm × Bool)} {c : Clauses} {v : SmtTerm → SmtTerm} (hv : Expands c v)
    {p b r x rest p₀ m₀ : SmtTerm} (hr : Means c r m₀) (hpre : Prefix orOf notC c p₀ m₀ p (orOf [x, rest]))
    (hb : Means c b (andC [p, notC x])) (hor : ∀ x y, v p ≠ .or x y)
    (hK : red K (v p) ≠ .Boolean false → Consistent (under K (v p)))
    (hs : ∀ p' x' rest' b', Prefix orOf notC c p₀ m₀ p' (orOf [x', rest']) → Means c b' (andC [p', notC x']) →
      Prefix orOf notC c b' rest' p (orOf [x, rest]) → StepO v b' p' x')
    (hg : __smtx_typeof (v p) = .Bool) (he : __smtx_typeof (.imp (.not (v b)) (v m₀)) = .Bool)
    (hn : __smtx_typeof (.not (v b)) = .Bool) (hm : __smtx_typeof (v m₀) = .Bool) (hmi : ∀ a q, v m₀ ≠ .imp a q)
    (hu : Guarded K (v p) fun K' => (v x, true) ∈ lits (red K' (.not (v b))) true ∧
      (red K' (.not (v b)) ≠ .Boolean false → Consistent (under K' (.not (v b))) ∧
        Inox.known (under K' (.not (v b))) (.or (v x) (.or (v rest) (.Boolean false))) = none ∧
        __smtx_typeof (red (under K' (.not (v b))) (.or (v rest) (.Boolean false))) = .Bool ∧
        ∀ p' x' rest' b', Prefix orOf notC c p₀ m₀ p' (orOf [x', rest']) → Means c b' (andC [p', notC x']) →
          Prefix orOf notC c b' rest' p (orOf [x, rest]) → NodeO (under K' (.not (v b))) v x' rest')) :
    RowFacts K v c (p, .imp (.not b) r, orShortTag) :=
  .orShort hr hpre hb hg he hn hm hmi (Guarded.mono (Guarded.and (guarded_makes hor hK) hu) fun K' ⟨hk, hx, hrest⟩ =>
    guarded_not fun hne => by
      obtain ⟨hK'', hu1, ht, hnodes⟩ := hrest hne
      exact red_shortO hv hpre (fun q hq => known_under_of_known hK'' (hk q hq))
        (fun p' x' rest' b' h1 h2 h3 => ⟨hs p' x' rest' b' h1 h2 h3, hnodes p' x' rest' b' h1 h2 h3⟩)
        (known_of_consistent hK'' (mem_under_of_red_lits hx)) hu1 ht)

/-- **The rows of the other kinds**, which this module doesn't read yet, by kind: the failures and what holds on
their paths (with the assumptions), the equalities of quotients, the typings by truth, and the definitions of
constructors and selectors. -/
structure OtherRows (K : List (SmtTerm × Bool)) (v : SmtTerm → SmtTerm) (rows : List Row) : Prop where
  failures : ∀ x ∈ rows, (x.2.2.2 = "failure" ∨ x.2.2.2 = "holds" ∨ x.2.2 = ("assume", "assumption")) →
    GenClause K (v (clause x))
  quotients : ∀ x ∈ rows, (x.2.2 = ("equals", "definition") ∨ x.2.2 = ("equals", "quotient-equality")) →
    GenClause K (v (clause x))
  typings : ∀ x ∈ rows, x.2.2 = ("function-invocation", "typing-by-truth") → GenClause K (v (clause x))
  adts : ∀ x ∈ rows, (x.2.2 = ("adt", "definition") ∨ x.2.2 = ("adtselector", "definition")) →
    GenClause K (v (clause x))

/-- A printed row of another kind is of one of those of `OtherRows`. -/
theorem OtherRows.row {K : List (SmtTerm × Bool)} {v : SmtTerm → SmtTerm} {rows : List Row}
    (h : OtherRows K v rows) {x : Row} (hx : x ∈ rows) (ht : OtherTag x.2.2) (hh : hiddenTag x.2.2 = false) :
    GenClause K (v (clause x)) := by
  rcases ht with ht | ht | ht
  · simp only [otherTags, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | ht | ht | ht | ht | ht | ht | ht | ht
    · exact h.adts x hx (.inr ht)
    · rw [ht] at hh; cases hh
    · rw [ht] at hh; cases hh
    · exact h.adts x hx (.inl ht)
    · exact h.typings x hx ht
    · exact h.quotients x hx (.inl ht)
    · exact h.quotients x hx (.inr ht)
    · exact h.failures x hx (.inr (.inr ht))
    · exact h.failures x hx (.inl (by rw [ht]))
  · exact h.failures x hx (.inl ht)
  · exact h.failures x hx (.inr (.inl ht))

/-- **The rows of a template of a body are clauses of the templates**, in a view `v` that expands its clauses:
each path, and each printed row but the body's own, the rows of the connectives, the conditionals and the
definitions where the literals `K` of their guards make known what their roles read (`hF`, from the facts of
`rowFacts_ifThen` and the others), and the rows of the other kinds where they are (`hO`). -/
theorem genBody_genClause {o : Ops} (hM : NoMerge o) (hfr : FreshConst o) {start call e : SmtTerm}
    {failing : Bool} {next fuel : Nat} {K : List (SmtTerm × Bool)} {v : SmtTerm → SmtTerm}
    (hv : Expands (genBody o start call e failing next fuel).1 v)
    (hF : ∀ x ∈ (genBody o start call e failing next fuel).1.guarded,
      Shape (genBody o start call e failing next fuel).1 x → RowFacts K v (genBody o start call e failing next fuel).1 x)
    (hO : OtherRows K v (genBody o start call e failing next fuel).1.guarded) :
    (∀ x ∈ (genBody o start call e failing next fuel).1.guarded, hiddenTag x.2.2 = false →
      x.2.2 ≠ ("function", "body") → GenClause K (v (clause x))) ∧
    ∀ x ∈ (genBody o start call e failing next fuel).1.paths, GenClause K (v (pathClause x)) := by
  obtain ⟨hs, hp⟩ := genBody_rows hM hfr start call e failing next fuel _ (Grow.refl _)
  refine ⟨fun x hx hh hb => ?_, fun x hx => genClause_path hv K (hp x hx)⟩
  have hsx := (hs x hx).resolve_left hb
  cases hd : handled x.2.2
  · cases hsx with
    | other ht => exact hO.row hx ht hh
    | _ => simp [handled, thenTag, elseTag, andLastTag, andShortTag, orLastTag, orShortTag, letTag] at hd
  · exact genClause_row hv (hF x hx hsx) hd

/-- **The rows of a template of a quantifier are clauses of the templates**, as those of a body
(`genBody_genClause`), but its own row (the instance, or the body). -/
theorem genQuant_genClause {o : Ops} (hM : NoMerge o) (hfr : FreshConst o) {start e dom : SmtTerm}
    {inst : Option SmtTerm} {failing : Bool} {next fuel : Nat} {K : List (SmtTerm × Bool)} {v : SmtTerm → SmtTerm}
    (hv : Expands (genQuant o start e dom inst failing next fuel).1 v)
    (hF : ∀ x ∈ (genQuant o start e dom inst failing next fuel).1.guarded,
      Shape (genQuant o start e dom inst failing next fuel).1 x →
        RowFacts K v (genQuant o start e dom inst failing next fuel).1 x)
    (hO : OtherRows K v (genQuant o start e dom inst failing next fuel).1.guarded) :
    (∀ x ∈ (genQuant o start e dom inst failing next fuel).1.guarded, hiddenTag x.2.2 = false →
      x.2.2 ≠ ("forall", "instance") → x.2.2 ≠ ("forall", "body") → GenClause K (v (clause x))) ∧
    ∀ x ∈ (genQuant o start e dom inst failing next fuel).1.paths, GenClause K (v (pathClause x)) := by
  obtain ⟨hs, hp⟩ := genQuant_rows hM hfr start e dom inst failing next fuel _ (Grow.refl _)
  refine ⟨fun x hx hh hi hb => ?_, fun x hx => genClause_path hv K (hp x hx)⟩
  have hsx := (hs x hx).resolve_left (by rintro (h | h) <;> contradiction)
  cases hd : handled x.2.2
  · cases hsx with
    | other ht => exact hO.row hx ht hh
    | _ => simp [handled, thenTag, elseTag, andLastTag, andShortTag, orLastTag, orShortTag, letTag] at hd
  · exact genClause_row hv (hF x hx hsx) hd

/-- The rows of a shape are of no tag of the templates' own rows. -/
theorem Shape.tag_ne {c : Clauses} {x : Row} (h : Shape c x) (t : Tag) (ht : OtherTag t = False)
    (hh : handled t = false) : x.2.2 ≠ t := by
  intro he
  cases h with
  | other ho => rw [he, ht] at ho; exact ho
  | _ => rw [← he] at hh; simp [handled, thenTag, elseTag, andLastTag, andShortTag, orLastTag, orShortTag, letTag] at hh

theorem otherTag_instance : OtherTag ("forall", "instance") = False := by
  simp [OtherTag, otherTags, repTag, meantTag]

/-- **The row of an instance is a definition**: `(=> start (= i body))`, where the view gives the literal `i` of the
instances the view of the body, as the definitions of the instance state. -/
theorem genQuant_instance {o : Ops} (hM : NoMerge o) (hfr : FreshConst o) {start e dom i : SmtTerm}
    {failing : Bool} {next fuel : Nat} {K : List (SmtTerm × Bool)} {v : SmtTerm → SmtTerm}
    (hv : Expands (genQuant o start e dom (some i) failing next fuel).1 v)
    {x : Row} (hx : x ∈ (genQuant o start e dom (some i) failing next fuel).1.guarded)
    (hi : x.2.2 = ("forall", "instance")) (hb : ∀ b, x.2.1 = .eq i b → v i = v b)
    (hg : __smtx_typeof (v start) = .Bool) (ht : ∀ b, x.2.1 = .eq i b → __smtx_typeof (.eq (v b) (v b)) = .Bool) :
    GenClause K (v (clause x)) := by
  have hrow : ∃ b, x = (start, .eq i b, ("forall", "instance")) := by
    have h := rec_rows hM hfr fuel start [] e none next
    unfold genQuant at hx
    generalize (rec o fuel start [] e none).run { next } = r at h hx
    obtain ⟨p, st⟩ := r
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact absurd hi (((h st.clauses (Grow.refl _)).1 x hx).tag_ne _ otherTag_instance (by decide))
    · exact ⟨_, rfl⟩
  obtain ⟨b, rfl⟩ := hrow
  rw [clause, hv.imp, hv.eq, hb b rfl]
  exact .define hg (ht b rfl)

end Rows

end Inox.Rules.Coverage.Gen
