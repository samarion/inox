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
- of the last operand of a chain, the chain reduces as it (`AndTo`, `OrTo`), and the literals give the equation
  no value;
- of a short circuit, the negation of the next path is refuted, or makes the operand false (true) so that the
  chain reduces to false (true) (`AndShort`, `OrShort`), with the Boolean typings of the operands. -/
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
      Guarded K (v g) (fun K' => GapUnknown K' [.eq (v m₀) (v y)] ∧ AndTo K' (v m₀) (v y)) →
      RowFacts K v c (g, .eq r y, andLastTag)
  | orLast {g r y p₀ m₀ : SmtTerm} : Means c r m₀ → Prefix orOf notC c p₀ m₀ g y →
      __smtx_typeof (v g) = .Bool → __smtx_typeof (.eq (v m₀) (v y)) = .Bool →
      Guarded K (v g) (fun K' => GapUnknown K' [.eq (v m₀) (v y)] ∧ OrTo K' (v m₀) (v y)) →
      RowFacts K v c (g, .eq r y, orLastTag)
  | andShort {p b r x rest p₀ m₀ : SmtTerm} : Means c r m₀ → Prefix andOf id c p₀ m₀ p (andOf [x, rest]) →
      Means c b (andC [p, x]) →
      __smtx_typeof (v p) = .Bool → __smtx_typeof (.imp (.not (v b)) (.not (v m₀))) = .Bool →
      __smtx_typeof (.not (v b)) = .Bool → __smtx_typeof (.not (v m₀)) = .Bool →
      Guarded K (v p) (fun K' => red K' (.not (v b)) = .Boolean false ∨ AndShort (under K' (.not (v b))) (v m₀)) →
      RowFacts K v c (p, .imp (.not b) (.not r), andShortTag)
  | orShort {p b r x rest p₀ m₀ : SmtTerm} : Means c r m₀ → Prefix orOf notC c p₀ m₀ p (orOf [x, rest]) →
      Means c b (andC [p, notC x]) →
      __smtx_typeof (v p) = .Bool → __smtx_typeof (.imp (.not (v b)) (v m₀)) = .Bool →
      __smtx_typeof (.not (v b)) = .Bool → __smtx_typeof (v m₀) = .Bool → (∀ a q, v m₀ ≠ .imp a q) →
      Guarded K (v p) (fun K' => red K' (.not (v b)) = .Boolean false ∨ OrShort (under K' (.not (v b))) (v m₀)) →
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
    exact .last hg he (h.mono fun _ ⟨hu, ht⟩ => ⟨hu, .inl ht⟩)
  | orLast hr _ hg he h =>
    rw [clause, hv.imp, hv.eq, Means.view hv hr]
    exact .last hg he (h.mono fun _ ⟨hu, ht⟩ => ⟨hu, .inr ht⟩)
  | andShort hr _ _ hg he hn hm h =>
    rw [clause, hv.imp, hv.imp, hv.not, hv.not, Means.view hv hr]
    exact .andShort hg he hn hm h
  | orShort hr _ _ hg he hn hm hmi h =>
    rw [clause, hv.imp, hv.imp, hv.not, Means.view hv hr]
    exact .orShort hg he hn hm hmi h
  | defn hm hg he =>
    rw [clause, hv.imp, hv.eq, Means.view hv hm]
    exact .define hg he

/-- **The rows of a template of a body are clauses of the templates**, in a view `v` that expands its clauses:
each path, each row of the connectives, the conditionals and the definitions whose role the literals `K` of its
guard read (`hF`), and the rows of the other tags but the body's own that are (`hO`). -/
theorem genBody_genClause {o : Ops} (hM : NoMerge o) (hfr : FreshConst o) {start call e : SmtTerm}
    {failing : Bool} {next fuel : Nat} {K : List (SmtTerm × Bool)} {v : SmtTerm → SmtTerm}
    (hv : Expands (genBody o start call e failing next fuel).1 v)
    (hF : ∀ x ∈ (genBody o start call e failing next fuel).1.guarded,
      Shape (genBody o start call e failing next fuel).1 x → RowFacts K v (genBody o start call e failing next fuel).1 x)
    (hO : ∀ x ∈ (genBody o start call e failing next fuel).1.guarded, handled x.2.2 = false →
      x.2.2 ≠ ("function", "body") → GenClause K (v (clause x))) :
    (∀ x ∈ (genBody o start call e failing next fuel).1.guarded, x.2.2 ≠ ("function", "body") →
      GenClause K (v (clause x))) ∧
    ∀ x ∈ (genBody o start call e failing next fuel).1.paths, GenClause K (v (pathClause x)) := by
  obtain ⟨hs, hp⟩ := genBody_rows hM hfr start call e failing next fuel _ (Grow.refl _)
  refine ⟨fun x hx hb => ?_, fun x hx => genClause_path hv K (hp x hx)⟩
  cases hh : handled x.2.2
  · exact hO x hx hh hb
  · exact genClause_row hv (hF x hx ((hs x hx).resolve_left hb)) hh

/-- **The rows of a template of a quantifier are clauses of the templates**, as those of a body
(`genBody_genClause`), but its own row (the instance, or the body). -/
theorem genQuant_genClause {o : Ops} (hM : NoMerge o) (hfr : FreshConst o) {start e dom : SmtTerm}
    {inst : Option SmtTerm} {failing : Bool} {next fuel : Nat} {K : List (SmtTerm × Bool)} {v : SmtTerm → SmtTerm}
    (hv : Expands (genQuant o start e dom inst failing next fuel).1 v)
    (hF : ∀ x ∈ (genQuant o start e dom inst failing next fuel).1.guarded,
      Shape (genQuant o start e dom inst failing next fuel).1 x →
        RowFacts K v (genQuant o start e dom inst failing next fuel).1 x)
    (hO : ∀ x ∈ (genQuant o start e dom inst failing next fuel).1.guarded, handled x.2.2 = false →
      x.2.2 ≠ ("forall", "instance") → x.2.2 ≠ ("forall", "body") → GenClause K (v (clause x))) :
    (∀ x ∈ (genQuant o start e dom inst failing next fuel).1.guarded, x.2.2 ≠ ("forall", "instance") →
      x.2.2 ≠ ("forall", "body") → GenClause K (v (clause x))) ∧
    ∀ x ∈ (genQuant o start e dom inst failing next fuel).1.paths, GenClause K (v (pathClause x)) := by
  obtain ⟨hs, hp⟩ := genQuant_rows hM hfr start e dom inst failing next fuel _ (Grow.refl _)
  refine ⟨fun x hx hi hb => ?_, fun x hx => genClause_path hv K (hp x hx)⟩
  cases hh : handled x.2.2
  · exact hO x hx hh hi hb
  · exact genClause_row hv (hF x hx (((hs x hx).resolve_left (by rintro (h | h) <;> contradiction)))) hh

end Rows

end Inox.Rules.Coverage.Gen
