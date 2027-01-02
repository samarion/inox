/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Generator

@[expose] public section

/-!
# The shapes of the rows that the generator emits

The clauses of a template are read by role (`GenClause`, `Generated.lean`) once the meanings of their symbols
are in place. This module says, of each printed guarded row of the connectives, the conditionals and the
definitions, what its guard and its symbols mean in the clauses of the run (`Shape`), by the cases of `rec`:

- `(=> b (= r t'))` of `if-expr then`, where `b` means `(and p c')` and `r` means `(ite c' t' el')`, and the same
  of `else` with `(notC c')`;
- `(=> g (= r y))` of `and last` and `or last`, where `r` means the chain `m` of the conjunction (disjunction),
  and the guard `g` is the path of its last operand `y` in the chain (`Prefix`);
- `(=> p (=> (not b) (not r)))` of `and short-circuit`, where `b` means `(and p x)` and the chain of `r` reaches
  `(and x rest)` on the path `p`, and `(=> p (=> (not b) r))` of `or short-circuit`, with `(notC x)`;
- `(=> g (= s m))` of the definitions (`let`), where `s` means `m`.

A meaning is stored after the rows that read it (the result `r` of a conditional after the rows of its
branches), so the shapes are said of the clauses at the end of the run (`RunOk`): a run appends rows, keeps the
meanings, and its new rows have their shapes in any clauses with more meanings.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

namespace Rows

/-- A row of `guarded`: the guard, the conclusion and the tag. -/
abbrev Row := SmtTerm × SmtTerm × Tag

/-- More meanings. -/
def Grow (c c' : Clauses) : Prop := ∀ m ∈ c.meanings, m ∈ c'.meanings

theorem Grow.refl (c : Clauses) : Grow c c := fun _ h => h

theorem Grow.trans {c1 c2 c3 : Clauses} (h1 : Grow c1 c2) (h2 : Grow c2 c3) : Grow c1 c3 :=
  fun m h => h2 m (h1 m h)

/-- `a` means `b`: a meaning stored in the clauses, or the same term. -/
def Means (c : Clauses) (a b : SmtTerm) : Prop := (a, b) ∈ c.meanings ∨ a = b

theorem Means.grow {c c' : Clauses} (h : Grow c c') {a b : SmtTerm} (hm : Means c a b) : Means c' a b :=
  hm.imp_left (h _)

/-- **The chain of a conjunction (`join := andOf`, `cond := id`) or of a disjunction (`orOf`, `notC`)**, from
the path `p₀` where its symbol's meaning is `m₀`, to the path `p` where the rest of the chain is `t`: each
operand `x` before has the path `b` that means `(and p (cond x))` after it. -/
inductive Prefix (join : List SmtTerm → SmtTerm) (cond : SmtTerm → SmtTerm) (c : Clauses) (p₀ m₀ : SmtTerm) :
    SmtTerm → SmtTerm → Prop
  | start : Prefix join cond c p₀ m₀ p₀ m₀
  | step {p x rest b : SmtTerm} : Prefix join cond c p₀ m₀ p (join [x, rest]) → Means c b (andC [p, cond x]) →
      Prefix join cond c p₀ m₀ b rest

theorem Prefix.grow {join : List SmtTerm → SmtTerm} {cond : SmtTerm → SmtTerm} {c c' : Clauses} (h : Grow c c')
    {p₀ m₀ p t : SmtTerm} (hp : Prefix join cond c p₀ m₀ p t) : Prefix join cond c' p₀ m₀ p t := by
  induction hp with
  | start => exact .start
  | step _ hb ih => exact .step ih (hb.grow h)

def thenTag : Tag := ("if-expr", "then")
def elseTag : Tag := ("if-expr", "else")
def andLastTag : Tag := ("and", "last")
def andShortTag : Tag := ("and", "short-circuit")
def orLastTag : Tag := ("or", "last")
def orShortTag : Tag := ("or", "short-circuit")
def letTag : Tag := ("let", "definition")

/-- The tags of the rows whose shapes this module gives. -/
def handled (t : Tag) : Bool :=
  t == thenTag || t == elseTag || t == andLastTag || t == andShortTag || t == orLastTag || t == orShortTag ||
    t == letTag

def otherTags : List Tag := [("adtselector", "definition"), repTag, meantTag, ("adt", "definition"),
  ("function-invocation", "typing-by-truth"), ("equals", "definition"), ("equals", "quotient-equality"),
  ("assume", "assumption"), ("assume", "failure")]

/-- The tags of the other rows that the walk emits: those of `otherTags`, of the failures and of what holds on
their paths. -/
def OtherTag (t : Tag) : Prop := t ∈ otherTags ∨ t.2 = "failure" ∨ t.2 = "holds"

theorem handled_other {t : Tag} (h : t ∈ otherTags) : OtherTag t := .inl h

theorem handled_snd_failure (cs : String) : handled (cs, "failure") = false := by
  simp [handled, thenTag, elseTag, andLastTag, andShortTag, orLastTag, orShortTag, letTag]

theorem handled_snd_holds (cs : String) : handled (cs, "holds") = false := by
  simp [handled, thenTag, elseTag, andLastTag, andShortTag, orLastTag, orShortTag, letTag]

theorem OtherTag.handled {t : Tag} (h : OtherTag t) : handled t = false := by
  rcases h with h | h | h
  · simp only [otherTags, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨cs, r⟩ := t
    change r = "failure" at h
    subst h
    exact handled_snd_failure cs
  · obtain ⟨cs, r⟩ := t
    change r = "holds" at h
    subst h
    exact handled_snd_holds cs

/-- **The shape of a row** in the clauses `c`, by its tag. A row of another tag has none to have. -/
inductive Shape (c : Clauses) : Row → Prop
  | other {x : Row} : OtherTag x.2.2 → Shape c x
  | ifThen {b p c' t' el' r : SmtTerm} : Means c b (andC [p, c']) → Means c r (.ite c' t' el') →
      Shape c (b, .eq r t', thenTag)
  | ifElse {b p c' t' el' r : SmtTerm} : Means c b (andC [p, notC c']) → Means c r (.ite c' t' el') →
      Shape c (b, .eq r el', elseTag)
  | andLast {g r y p₀ m₀ : SmtTerm} : Means c r m₀ → Prefix andOf id c p₀ m₀ g y → Shape c (g, .eq r y, andLastTag)
  | andShort {p b r x rest p₀ m₀ : SmtTerm} : Means c r m₀ → Prefix andOf id c p₀ m₀ p (andOf [x, rest]) →
      Means c b (andC [p, x]) → Shape c (p, .imp (.not b) (.not r), andShortTag)
  | orLast {g r y p₀ m₀ : SmtTerm} : Means c r m₀ → Prefix orOf notC c p₀ m₀ g y → Shape c (g, .eq r y, orLastTag)
  | orShort {p b r x rest p₀ m₀ : SmtTerm} : Means c r m₀ → Prefix orOf notC c p₀ m₀ p (orOf [x, rest]) →
      Means c b (andC [p, notC x]) → Shape c (p, .imp (.not b) r, orShortTag)
  | defn {g s m : SmtTerm} : Means c s m → Shape c (g, .eq s m, letTag)

theorem Shape.grow {c c' : Clauses} (h : Grow c c') {x : Row} (hx : Shape c x) : Shape c' x := by
  cases hx with
  | other ht => exact .other ht
  | ifThen hb hr => exact .ifThen (hb.grow h) (hr.grow h)
  | ifElse hb hr => exact .ifElse (hb.grow h) (hr.grow h)
  | andLast hr hp => exact .andLast (hr.grow h) (hp.grow h)
  | andShort hr hp hb => exact .andShort (hr.grow h) (hp.grow h) (hb.grow h)
  | orLast hr hp => exact .orLast (hr.grow h) (hp.grow h)
  | orShort hr hp hb => exact .orShort (hr.grow h) (hp.grow h) (hb.grow h)
  | defn hm => exact .defn (hm.grow h)

/-! ## Runs -/

/-- A path whose blocker means its definition, `(and g cond)`. -/
def PathOk (c : Clauses) (x : SmtTerm × SmtTerm × SmtTerm × Tag) : Prop := Means c x.1 (andC [x.2.1, x.2.2.1])

/-- **A run that appends rows with their shapes**: from any state, `m` appends the rows `new` to `guarded`, keeps
the meanings, and gives what `Q` says of its last clauses and of what it gives; in any clauses with more meanings
than its last ones, where `C` holds of them and of what it gives, each new row has its shape. -/
def RunOk {α : Type} (C Q : Clauses → α → Prop) (m : G α) : Prop :=
  ∀ s, ∃ new newP, (m s).2.clauses.guarded = s.clauses.guarded ++ new ∧
    (m s).2.clauses.paths = s.clauses.paths ++ newP ∧ Grow s.clauses (m s).2.clauses ∧
    Q (m s).2.clauses (m s).1 ∧ ∀ c, Grow (m s).2.clauses c → C c (m s).1 →
      (∀ x ∈ new, Shape c x) ∧ ∀ x ∈ newP, PathOk c x

/-- A run whose rows have their shapes with no condition. -/
abbrev Ok {α : Type} (m : G α) : Prop := RunOk (fun _ _ => True) (fun _ _ => True) m

theorem bind_run {α β : Type} (m : G α) (f : α → G β) (s : St) : (m >>= f) s = f (m s).1 (m s).2 := rfl

theorem pure_run {α : Type} (a : α) (s : St) : (pure a : G α) s = (a, s) := rfl

theorem runOk_pure {α : Type} {C Q : Clauses → α → Prop} (a : α) (hQ : ∀ c, Q c a) : RunOk C Q (pure a : G α) :=
  fun s => ⟨[], [], by simp [pure_run], by simp [pure_run], Grow.refl _, hQ _, by simp⟩

theorem runOk_mono {α : Type} {C C' Q Q' : Clauses → α → Prop} {m : G α} (h : RunOk C Q m)
    (hC : ∀ c a, C' c a → C c a) (hQ : ∀ c a, Q c a → Q' c a) : RunOk C' Q' m := fun s => by
  obtain ⟨new, newP, hg, hp, hm, hq, hs⟩ := h s
  exact ⟨new, newP, hg, hp, hm, hQ _ _ hq, fun c hc hC' => hs c hc (hC c _ hC')⟩

/-- **The composition of runs**: the rows of `m` have their shapes where `C` holds and those of `f a` where `D a`
holds; `E` of the last clauses and result gives both, with what `m` and `f a` give (`Q`, `R`), and these give `F`. -/
theorem runOk_bind {α β : Type} {m : G α} {f : α → G β} {C Q : Clauses → α → Prop} {D R : α → Clauses → β → Prop}
    {E F : Clauses → β → Prop} (hm : RunOk C Q m) (hf : ∀ a, RunOk (D a) (R a) (f a))
    (hE : ∀ a c₁ b c₂ c, Q c₁ a → Grow c₁ c₂ → R a c₂ b → Grow c₂ c → E c b → C c a ∧ D a c b)
    (hF : ∀ a c₁ b c₂, Q c₁ a → Grow c₁ c₂ → R a c₂ b → F c₂ b) : RunOk E F (m >>= f) := fun s => by
  obtain ⟨n1, p1, hg1, hp1, hm1, hq1, hs1⟩ := hm s
  obtain ⟨n2, p2, hg2, hp2, hm2, hq2, hs2⟩ := hf (m s).1 (m s).2
  refine ⟨n1 ++ n2, p1 ++ p2, by rw [bind_run, hg2, hg1, List.append_assoc],
    by rw [bind_run, hp2, hp1, List.append_assoc], hm1.trans (by rw [bind_run]; exact hm2),
    by rw [bind_run]; exact hF _ _ _ _ hq1 hm2 hq2, fun c hc hE' => ?_⟩
  rw [bind_run] at hc hE'
  obtain ⟨hC, hD⟩ := hE _ _ _ _ c hq1 hm2 hq2 hc hE'
  obtain ⟨hs1a, hs1b⟩ := hs1 c (hm2.trans hc) hC
  obtain ⟨hs2a, hs2b⟩ := hs2 c hc hD
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hs1a x hx
    · exact hs2a x hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact hs1b x hx
    · exact hs2b x hx

/-- The composition of runs whose rows have their shapes with no condition. -/
theorem ok_bind {α β : Type} {m : G α} {f : α → G β} (hm : Ok m) (hf : ∀ a, Ok (f a)) : Ok (m >>= f) :=
  runOk_bind hm hf (fun _ _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩) fun _ _ _ _ _ _ _ => trivial

theorem ok_pure {α : Type} (a : α) : Ok (pure a : G α) := runOk_pure a fun _ => trivial

/-- A run that changes no row, no path and no meaning. -/
theorem runOk_of_same {α : Type} {C : Clauses → α → Prop} {m : G α}
    (h : ∀ s, (m s).2.clauses.guarded = s.clauses.guarded ∧ (m s).2.clauses.paths = s.clauses.paths ∧
      (m s).2.clauses.meanings = s.clauses.meanings) :
    RunOk C (fun _ _ => True) m := fun s =>
  ⟨[], [], by rw [(h s).1, List.append_nil], by rw [(h s).2.1, List.append_nil],
    fun x hx => by rw [(h s).2.2]; exact hx, trivial, by simp⟩

/-- A run that adds rows of no handled tag and meanings. -/
theorem runOk_of_other {α : Type} {C : Clauses → α → Prop} {m : G α}
    (h : ∀ s, ∃ new, (m s).2.clauses.guarded = s.clauses.guarded ++ new ∧
      (m s).2.clauses.paths = s.clauses.paths ∧ Grow s.clauses (m s).2.clauses ∧
      ∀ x ∈ new, OtherTag x.2.2) : RunOk C (fun _ _ => True) m := fun s => by
  obtain ⟨new, hg, hp, hm, hn⟩ := h s
  exact ⟨new, [], hg, by rw [hp, List.append_nil], hm, trivial, fun _ _ _ => ⟨fun x hx => .other (hn x hx), by simp⟩⟩

theorem ok_get : Ok (get : G St) := runOk_of_same fun _ => ⟨rfl, rfl, rfl⟩

theorem ok_fresh (o : Ops) (pfx : String) (T : SmtType) : Ok (G.fresh o pfx T) :=
  runOk_of_same fun _ => ⟨rfl, rfl, rfl⟩

theorem ok_guarded_other {b e : SmtTerm} {t : Tag} (ht : OtherTag t) : Ok (G.guarded b e t) :=
  runOk_of_other fun s => ⟨[(b, e, t)], rfl, rfl, Grow.refl _, by simpa using ht⟩

theorem modifyC_run (f : Clauses → Clauses) (s : St) :
    G.modifyC f s = ((), { s with clauses := f s.clauses }) := rfl

/-- A change of the clauses that keeps the rows, the paths and the meanings. -/
theorem ok_modifyC {f : Clauses → Clauses} (hg : ∀ c, (f c).guarded = c.guarded) (hp : ∀ c, (f c).paths = c.paths)
    (hm : ∀ c, (f c).meanings = c.meanings) : Ok (G.modifyC f) :=
  runOk_of_same fun s => by rw [modifyC_run]; exact ⟨hg _, hp _, hm _⟩

theorem ok_meaning (l r : SmtTerm) : Ok (G.meaning l r) := by
  unfold G.meaning
  split
  · exact ok_pure ()
  · exact runOk_of_other fun s => ⟨[], by rw [modifyC_run]; simp, by rw [modifyC_run],
      fun m hm => by rw [modifyC_run]; simp [hm], by simp⟩

/-- The meaning that `G.meaning` stores. -/
theorem means_meaning (l r : SmtTerm) (s : St) : Means (G.meaning l r s).2.clauses l r := by
  unfold G.meaning
  split
  · next h => exact .inr (by simpa using h)
  · rw [modifyC_run]; exact .inl (by simp)

theorem ok_defn (e : SmtTerm) (t : Tag) : Ok (G.defn e t) := ok_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem ok_outside (e : SmtTerm) : Ok (G.outside e) := ok_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem ok_quant (p : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (q : SmtTerm) : Ok (G.quant p pol inst q) :=
  ok_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem ok_typing (p re : SmtTerm) (t : QTyping) : Ok (G.typing p re t) := ok_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem ok_noteFailure (f : SmtTerm) : Ok (G.noteFailure f) := ok_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem ok_floor (o : Ops) (e : SmtTerm) (T : SmtType) : Ok (G.floor o e T) := by
  unfold G.floor
  exact ok_bind (ok_outside e) fun _ => by split; exact ok_pure e; exact ok_fresh o "floor" T

theorem own_run {α : Type} (m : G α) (s : St) : (G.own m s).1 = (m { s with builds := [], reads := [] }).1 ∧
    (G.own m s).2.clauses = (m { s with builds := [], reads := [] }).2.clauses := ⟨rfl, rfl⟩

theorem runOk_own {α : Type} {C Q : Clauses → α → Prop} {m : G α} (hm : RunOk C Q m) : RunOk C Q (G.own m) :=
  fun s => by
  obtain ⟨new, newP, hg, hp, hmn, hq, hs⟩ := hm { s with builds := [], reads := [] }
  obtain ⟨h1, h2⟩ := own_run m s
  exact ⟨new, newP, by rw [h2]; exact hg, by rw [h2]; exact hp, by rw [h2]; exact hmn, by rw [h1, h2]; exact hq,
    fun c hc hC => hs c (by rw [← h2]; exact hc) (by rw [← h1]; exact hC)⟩

theorem ok_modify {f : St → St} (h : ∀ s, (f s).clauses = s.clauses) : Ok (modify f : G Unit) :=
  runOk_of_same fun s => by
    have : (modify f : G Unit) s = ((), f s) := rfl
    rw [this, h]; exact ⟨rfl, rfl, rfl⟩

theorem ok_noteBuild (cls : Option SmtTerm) (v res : SmtTerm) : Ok (G.noteBuild cls v res) := by
  unfold G.noteBuild; split; exact ok_modify fun _ => rfl; exact ok_pure ()

theorem ok_noteRead (p re rep : SmtTerm) : Ok (G.noteRead p re rep) := ok_modify fun _ => rfl

theorem ok_notePolarized (o : Ops) (d : SmtTerm) (k : Option Bool) : Ok (G.notePolarized o d k) := by
  unfold G.notePolarized; split; exact ok_modify fun _ => rfl; exact ok_pure ()

/-- `define` stores the path and its meaning. -/
theorem ok_define (g id cond : SmtTerm) (cs role : String) : Ok (G.define g id cond cs role) := fun s => by
  unfold G.define
  rw [bind_run, modifyC_run]
  obtain ⟨n, np, h1, hp, h2, -, h4⟩ := ok_meaning id (andC [g, cond])
    { s with clauses := { s.clauses with paths := s.clauses.paths ++ [(id, g, cond, (cs, role))] } }
  refine ⟨n, [(id, g, cond, (cs, role))] ++ np, h1, by rw [hp, List.append_assoc], h2, trivial, fun c hc _ => ?_⟩
  obtain ⟨h4a, h4b⟩ := h4 c hc trivial
  refine ⟨h4a, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · simp only [List.mem_singleton] at hx
    subst hx
    exact (means_meaning _ _ _).grow hc
  · exact h4b x hx

theorem means_define (g id cond : SmtTerm) (cs role : String) (s : St) :
    Means (G.define g id cond cs role s).2.clauses id (andC [g, cond]) := by
  unfold G.define
  rw [bind_run]
  exact means_meaning _ _ _

theorem handled_holds (cs : String) : OtherTag (cs, "holds") := .inr (.inr rfl)

theorem handled_failure (cs : String) : OtherTag (cs, "failure") := .inr (.inl rfl)

theorem ok_failure (o : Ops) (g cond : SmtTerm) (cs : String) : Ok (G.failure o g cond cs) := by
  unfold G.failure
  split
  · exact ok_guarded_other (handled_holds cs)
  · exact ok_bind (ok_fresh _ _ _) fun _ => ok_bind (ok_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) fun _ =>
      ok_bind (ok_guarded_other (handled_failure cs)) fun _ => ok_bind (ok_meaning _ _) fun _ => ok_defn _ _

theorem ok_mapM {α β : Type} {f : α → G β} : ∀ {l : List α}, (∀ a ∈ l, Ok (f a)) → Ok (l.mapM f)
  | [], _ => by simp only [List.mapM_nil]; exact ok_pure _
  | a :: l, h => by
    simp only [List.mapM_cons]
    exact ok_bind (h a (by simp)) fun _ => ok_bind (ok_mapM fun b hb => h b (by simp [hb])) fun _ => ok_pure _

theorem ok_mapArgsM {f : SmtTerm → G SmtTerm} {t : SmtTerm} (h : ∀ a ∈ argsOf t, Ok (f a)) : Ok (mapArgsM f t) := by
  unfold mapArgsM
  exact ok_bind (ok_mapM h) fun _ => ok_pure _

theorem ok_readValue (o : Ops) (p re : SmtTerm) : Ok (G.readValue o p re) := by
  unfold G.readValue
  split
  · exact ok_pure ()
  · exact ok_bind (ok_fresh _ _ _) fun _ => ok_bind (ok_guarded_other (handled_other (by simp [otherTags])))
      fun _ => ok_bind (ok_meaning _ _) fun _ => ok_pure ()

theorem ok_quotRep (o : Ops) (p re : SmtTerm) : Ok (quotRep o p re) := by
  unfold quotRep
  refine ok_bind ok_get fun st => ?_
  split
  · exact ok_pure _
  · split
    · exact ok_pure _
    · exact ok_bind (ok_fresh _ _ _) fun _ => ok_bind (ok_guarded_other (handled_other (by simp [otherTags])))
        fun _ => ok_bind (ok_meaning _ _) fun _ => ok_bind (ok_readValue _ _ _) fun _ =>
          ok_bind (ok_noteRead _ _ _) fun _ => ok_pure _

/-- A row of the shape that `C` says where it holds. -/
theorem runOk_guarded {b e : SmtTerm} {t : Tag} : RunOk (fun c _ => Shape c (b, e, t)) (fun _ _ => True)
    (G.guarded b e t) := fun s =>
  ⟨[(b, e, t)], [], rfl, (List.append_nil _).symm, Grow.refl _, trivial, fun c _ hC =>
    ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hC, by simp⟩⟩

/-- `G.meaning` stores its meaning. -/
theorem runOk_meaning (l r : SmtTerm) : RunOk (fun _ _ => True) (fun c _ => Means c l r) (G.meaning l r) := fun s => by
  obtain ⟨n, np, h1, hp, h2, -, h4⟩ := ok_meaning l r s
  exact ⟨n, np, h1, hp, h2, means_meaning l r s, h4⟩

/-- `define` stores the meaning of the path. -/
theorem runOk_define (g id cond : SmtTerm) (cs role : String) :
    RunOk (fun _ _ => True) (fun c _ => Means c id (andC [g, cond])) (G.define g id cond cs role) := fun s => by
  obtain ⟨n, np, h1, hp, h2, -, h4⟩ := ok_define g id cond cs role s
  exact ⟨n, np, h1, hp, h2, means_define g id cond cs role s, h4⟩

/-- **`(=> g (= s m))` followed by the meaning of `s`**: a definition. -/
theorem ok_guarded_meaning {g s m : SmtTerm} : Ok (do G.guarded g (.eq s m) letTag; G.meaning s m) :=
  runOk_bind runOk_guarded (fun _ => runOk_meaning s m)
    (fun _ _ _ _ _ _ _ hR hc _ => ⟨.defn (hR.grow hc), trivial⟩) fun _ _ _ _ _ _ _ => trivial

theorem ok_letBound (o : Ops) (p re : SmtTerm) : Ok (letBound o p re) := by
  unfold letBound
  split
  · exact ok_pure _
  · refine ok_bind (ok_fresh _ _ _) fun lt => ?_
    have h := ok_bind (ok_guarded_meaning (g := p) (s := lt) (m := re)) fun _ => ok_pure lt
    simp only [bind_assoc] at h
    exact h

theorem ok_recOp (o : Ops) {r : SmtTerm → G SmtTerm} (hr : ∀ a, Ok (r a)) (p : SmtTerm) (fs : List SmtTerm)
    (e : SmtTerm) : Ok (recOp o r p fs e) := by
  unfold recOp
  refine ok_bind (ok_mapArgsM fun a _ => hr a) fun res => ?_
  split
  · split
    · exact ok_pure _
    · split
      · exact ok_bind (ok_failure _ _ _ _) fun _ => ok_pure _
      · exact ok_pure _
  · exact ok_pure _

theorem ok_recTruth (o : Ops) {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm}
    (hr : ∀ a, Ok (r a)) (hq : ∀ a q, Ok (rq a q)) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm)
    (pol : Option Bool) : Ok (recTruth o r rq p fs e pol) := by
  have ht : OtherTag ("function-invocation", "typing-by-truth") := handled_other (by simp [otherTags])
  unfold recTruth
  refine ok_bind (ok_recOp o hr p fs e) fun call => ?_
  split
  · exact ok_pure _
  · split
    · exact ok_bind (hq _ _) fun _ => ok_bind (ok_guarded_other ht) fun _ => ok_pure _
    · exact ok_bind (hq _ _) fun _ => ok_bind (ok_guarded_other ht) fun _ => ok_pure _
    · exact ok_bind (hq _ _) fun _ => ok_bind (ok_guarded_other ht) fun _ =>
        ok_bind (ok_guarded_other ht) fun _ => ok_pure _

theorem ok_recCons (o : Ops) {r : SmtTerm → G SmtTerm} (hr : ∀ a, Ok (r a)) (p : SmtTerm) (fs : List SmtTerm)
    (e : SmtTerm) : Ok (recCons o r p fs e) := by
  unfold recCons
  refine ok_bind (ok_mapArgsM fun a _ => hr a) fun res => ok_bind (ok_fresh _ _ _) fun v =>
    ok_bind (ok_guarded_other (handled_other (by simp [otherTags]))) fun _ => ok_bind (ok_meaning _ _) fun _ =>
      ok_bind (ok_noteBuild _ _ _) fun _ => ?_
  split
  · split
    · exact ok_pure _
    · split
      · exact ok_bind (hr _) fun _ => ok_bind (ok_failure _ _ _ _) fun _ => ok_pure _
      · exact ok_pure _
  · exact ok_pure _

theorem ok_recTail (o : Ops) {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm}
    (hr : ∀ a, Ok (r a)) (hq : ∀ a q, Ok (rq a q)) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm)
    (pol : Option Bool) : Ok (recTail o r rq p fs e pol) := by
  unfold recTail
  split
  · exact ok_bind (hr _) fun _ => ok_bind (ok_quotRep _ _ _) fun _ => ok_pure _
  · split
    · exact ok_recTruth o hr hq p fs e pol
    · split
      · exact ok_recCons o hr p fs e
      · exact ok_recOp o hr p fs e

theorem handled_hidden {t : Tag} (h : hiddenTag t = true) : OtherTag t := by
  simp only [hiddenTag, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> exact .inl (by simp [otherTags])

theorem ok_recForall (o : Ops) {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm} (hr : ∀ p a pol, Ok (r p a pol))
    (p e : SmtTerm) (pol : Option Bool) : Ok (recForall o r p e pol) := by
  have hm : OtherTag meantTag := handled_hidden (by decide)
  unfold recForall
  refine ok_bind (ok_mapM fun a _ => hr _ _ _) fun _ => ok_bind (ok_mapM fun x _ => ?_) fun _ => ok_pure _
  obtain ⟨c, args⟩ := x
  dsimp only
  split
  · exact hr _ _ _
  · split
    · exact ok_bind (ok_quant _ _ _ _) fun _ => ok_pure _
    · exact ok_bind (ok_fresh _ _ _) fun _ => ok_bind (ok_guarded_other hm) fun _ => ok_bind (ok_meaning _ _) fun _ =>
        ok_bind (ok_quant _ _ _ _) fun _ => ok_pure _
    · exact ok_bind (ok_fresh _ _ _) fun _ => ok_bind (ok_guarded_other hm) fun _ => ok_bind (ok_meaning _ _) fun _ =>
        ok_bind (ok_fresh _ _ _) fun _ => ok_bind (ok_defn _ _) fun _ => ok_bind (ok_quant _ _ _ _) fun _ =>
          ok_bind (ok_quant _ _ _ _) fun _ => ok_pure _

/-- No calls are merged: `mergeCalls` keeps the clauses as they are. -/
def NoMerge (o : Ops) : Prop := ∀ T E, toMerge o T E = []

theorem mergeCalls_run {o : Ops} (hM : NoMerge o) (r : SmtTerm → SmtTerm → G SmtTerm) (cond : SmtTerm) (k0 k1 : Nat)
    (s : St) : G.mergeCalls o r cond k0 k1 s = ((), s) := by
  unfold G.mergeCalls
  rw [bind_run, hM]
  rfl

theorem ok_mergeCalls {o : Ops} (hM : NoMerge o) (r : SmtTerm → SmtTerm → G SmtTerm) (cond : SmtTerm) (k0 k1 : Nat) :
    Ok (G.mergeCalls o r cond k0 k1) :=
  runOk_of_same fun s => by rw [mergeCalls_run hM]; exact ⟨rfl, rfl, rfl⟩

/-- A constant, as the fresh symbols are. -/
def IsConst (t : SmtTerm) : Prop := ∃ s U, t = .UConst s U

/-- Fresh symbols are constants. -/
def FreshConst (o : Ops) : Prop := ∀ n pfx T, IsConst (o.fresh n pfx T)

theorem runOk_fresh {o : Ops} (hfr : FreshConst o) (pfx : String) (T : SmtType) :
    RunOk (fun _ _ => True) (fun _ a => IsConst a) (G.fresh o pfx T) := fun s => by
  have h : G.fresh o pfx T s = (o.fresh s.next pfx T, { s with next := s.next + 1 }) := rfl
  exact ⟨[], [], by rw [h, List.append_nil], by rw [h, List.append_nil], by rw [h]; exact Grow.refl _,
    by rw [h]; exact hfr _ _ _, by simp⟩

theorem notC_const {t : SmtTerm} (h : IsConst t) : notC t = .not t := by
  obtain ⟨s, U, rfl⟩ := h; rfl

theorem impliesC_not_const {b r : SmtTerm} (hb : IsConst b) (hr : IsConst r) :
    impliesC 1000 (notC b) (notC r) = .imp (.not b) (.not r) := by
  obtain ⟨s, U, rfl⟩ := hb; obtain ⟨s', U', rfl⟩ := hr; rfl

theorem impliesC_const {b r : SmtTerm} (hb : IsConst b) (hr : IsConst r) :
    impliesC 1000 (notC b) r = .imp (.not b) r := by
  obtain ⟨s, U, rfl⟩ := hb; obtain ⟨s', U', rfl⟩ := hr; rfl

/-- What the rows of a chain of a conjunction need of the clauses: the symbol `r` of the conjunction means a
chain that reaches the path `p` with what the chain gives. -/
def AndAt (r p : SmtTerm) (c : Clauses) (a : SmtTerm) : Prop :=
  IsConst r ∧ ∃ p₀ m₀, Means c r m₀ ∧ Prefix andOf id c p₀ m₀ p a

/-- The same of a disjunction. -/
def OrAt (r p : SmtTerm) (c : Clauses) (a : SmtTerm) : Prop :=
  IsConst r ∧ ∃ p₀ m₀, Means c r m₀ ∧ Prefix orOf notC c p₀ m₀ p a

theorem runOk_last {r p y : SmtTerm} :
    RunOk (AndAt r p) (fun _ _ => True) (do G.guarded p (.eq r y) andLastTag; pure y) :=
  runOk_bind (D := fun _ _ _ => True) (R := fun _ _ a => a = y) runOk_guarded (fun _ => runOk_pure (Q := fun _ a => a = y) y fun _ => rfl)
    (fun _ _ _ _ _ _ _ hR _ hE => by
      subst hR; obtain ⟨-, p₀, m₀, hm, hp⟩ := hE; exact ⟨.andLast hm hp, trivial⟩) fun _ _ _ _ _ _ _ => trivial

theorem runOk_orLast {r p y : SmtTerm} :
    RunOk (OrAt r p) (fun _ _ => True) (do G.guarded p (.eq r y) orLastTag; pure y) :=
  runOk_bind (D := fun _ _ _ => True) (R := fun _ _ a => a = y) runOk_guarded (fun _ => runOk_pure (Q := fun _ a => a = y) y fun _ => rfl)
    (fun _ _ _ _ _ _ _ hR _ hE => by
      subst hR; obtain ⟨-, p₀, m₀, hm, hp⟩ := hE; exact ⟨.orLast hm hp, trivial⟩) fun _ _ _ _ _ _ _ => trivial

/-- **A step of the chain of a conjunction**: the operand `x'`, the path `b` of the rest, the short circuit, and the
rest, which reaches `b`. -/
theorem runOk_andStep {o : Ops} (hfr : FreshConst o) {r p x' : SmtTerm}
    {rest : SmtTerm → G SmtTerm} (hrest : ∀ b, RunOk (AndAt r b) (fun _ _ => True) (rest b)) :
    RunOk (AndAt r p) (fun _ _ => True) (do
      let b ← G.fresh o "b" .Bool
      G.define p b x' "and"
      G.guarded p (impliesC 1000 (notC b) (notC r)) ("and", "short-circuit")
      let rs ← rest b
      pure (andOf [x', rs])) := by
  refine runOk_bind (D := fun b c a => AndAt r p c a ∧ IsConst b) (R := fun _ _ _ => True) (runOk_fresh hfr "b" .Bool) (fun b => ?_) (fun _ _ _ _ _ hb _ _ _ hE => ⟨trivial, hE, hb⟩)
    fun _ _ _ _ _ _ _ => trivial
  · exact runOk_bind (D := fun _ c a => AndAt r p c a ∧ IsConst b ∧ Means c b (andC [p, x'])) (R := fun _ _ _ => True)
      (runOk_define p b x' "and" "path")
      (fun _ => runOk_bind (D := fun _ c a => AndAt r p c a ∧ IsConst b ∧ Means c b (andC [p, x']))
        (R := fun _ _ a => ∃ rs, a = andOf [x', rs])
        runOk_guarded (fun _ => runOk_bind (D := fun _ _ _ => True) (R := fun rs _ a => a = andOf [x', rs])
          (F := fun _ a => ∃ rs, a = andOf [x', rs]) (hrest b)
          (fun rs => runOk_pure (Q := fun _ a => a = andOf [x', rs]) _ fun _ => rfl)
          (fun rs _ _ _ _ _ _ hR _ hE => by
            subst hR
            obtain ⟨⟨hrc, p₀, m₀, hm, hp⟩, -, hb⟩ := hE
            exact ⟨⟨hrc, p₀, m₀, hm, .step hp hb⟩, trivial⟩) fun rs _ _ _ _ _ hR => ⟨rs, hR⟩)
        (fun _ _ _ _ _ _ _ hR _ hE => by
          obtain ⟨rs, rfl⟩ := hR
          obtain ⟨hA, hbc, hb⟩ := hE
          obtain ⟨hrc, p₀, m₀, hm, hp⟩ := hA
          exact ⟨by rw [impliesC_not_const hbc hrc]; exact .andShort hm hp hb, ⟨hrc, p₀, m₀, hm, hp⟩, hbc, hb⟩)
        fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ hQ hg _ hg' hE => ⟨trivial, hE.1, hE.2, (hQ.grow hg).grow hg'⟩) fun _ _ _ _ _ _ _ => trivial

/-- The same of a disjunction, whose paths are those of the negations of the operands. -/
theorem runOk_orStep {o : Ops} (hfr : FreshConst o) {r p x' : SmtTerm}
    {rest : SmtTerm → G SmtTerm} (hrest : ∀ b, RunOk (OrAt r b) (fun _ _ => True) (rest b)) :
    RunOk (OrAt r p) (fun _ _ => True) (do
      let b ← G.fresh o "b" .Bool
      G.define p b (notC x') "or"
      G.guarded p (impliesC 1000 (notC b) r) ("or", "short-circuit")
      let rs ← rest b
      pure (orOf [x', rs])) := by
  refine runOk_bind (D := fun b c a => OrAt r p c a ∧ IsConst b) (R := fun _ _ _ => True) (runOk_fresh hfr "b" .Bool) (fun b => ?_) (fun _ _ _ _ _ hb _ _ _ hE => ⟨trivial, hE, hb⟩)
    fun _ _ _ _ _ _ _ => trivial
  · exact runOk_bind (D := fun _ c a => OrAt r p c a ∧ IsConst b ∧ Means c b (andC [p, notC x'])) (R := fun _ _ _ => True)
      (runOk_define p b (notC x') "or" "path")
      (fun _ => runOk_bind (D := fun _ c a => OrAt r p c a ∧ IsConst b ∧ Means c b (andC [p, notC x']))
        (R := fun _ _ a => ∃ rs, a = orOf [x', rs])
        runOk_guarded (fun _ => runOk_bind (D := fun _ _ _ => True) (R := fun rs _ a => a = orOf [x', rs])
          (F := fun _ a => ∃ rs, a = orOf [x', rs]) (hrest b)
          (fun rs => runOk_pure (Q := fun _ a => a = orOf [x', rs]) _ fun _ => rfl)
          (fun rs _ _ _ _ _ _ hR _ hE => by
            subst hR
            obtain ⟨⟨hrc, p₀, m₀, hm, hp⟩, -, hb⟩ := hE
            exact ⟨⟨hrc, p₀, m₀, hm, .step hp hb⟩, trivial⟩) fun rs _ _ _ _ _ hR => ⟨rs, hR⟩)
        (fun _ _ _ _ _ _ _ hR _ hE => by
          obtain ⟨rs, rfl⟩ := hR
          obtain ⟨hA, hbc, hb⟩ := hE
          obtain ⟨hrc, p₀, m₀, hm, hp⟩ := hA
          exact ⟨by rw [impliesC_const hbc hrc]; exact .orShort hm hp hb, ⟨hrc, p₀, m₀, hm, hp⟩, hbc, hb⟩)
        fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ hQ hg _ hg' hE => ⟨trivial, hE.1, hE.2, (hQ.grow hg).grow hg'⟩) fun _ _ _ _ _ _ _ => trivial

/-- A run with no condition and no guarantee, then one with both. -/
theorem runOk_bind_ok {α β : Type} {m : G α} {f : α → G β} {E F : Clauses → β → Prop} (hm : Ok m)
    (hf : ∀ a, RunOk E F (f a)) : RunOk E F (m >>= f) :=
  runOk_bind (D := fun _ => E) (R := fun _ => F) hm hf (fun _ _ _ _ _ _ _ _ _ hE => ⟨trivial, hE⟩)
    fun _ _ _ _ _ _ hR => hR

/-- A run that stores the meaning of `l`, then one whose rows may need it. -/
theorem runOk_bind_means {α β : Type} {m : G α} {f : α → G β} {E F : Clauses → β → Prop} {l r : SmtTerm}
    (hm : RunOk (fun _ _ => True) (fun c _ => Means c l r) m) (hf : ∀ a, RunOk (fun c b => E c b ∧ Means c l r) F (f a)) :
    RunOk E F (m >>= f) :=
  runOk_bind (D := fun _ c b => E c b ∧ Means c l r) (R := fun _ => F) hm hf
    (fun _ _ _ _ _ hQ hg _ hg' hE => ⟨trivial, hE, (hQ.grow hg).grow hg'⟩) fun _ _ _ _ _ _ hR => hR

/-- A row, then a run whose guarantee, with what the last clauses give, gives the row its shape. -/
theorem runOk_bind_row {β : Type} {b e : SmtTerm} {t : Tag} {f : Unit → G β} {E E' F F' : Clauses → β → Prop}
    (hf : RunOk E' F' (f ())) (hrow : ∀ c₂ v c, F' c₂ v → Grow c₂ c → E c v → Shape c (b, e, t) ∧ E' c v)
    (hF : ∀ c v, F' c v → F c v) : RunOk E F (G.guarded b e t >>= f) :=
  runOk_bind (D := fun _ => E') (R := fun _ => F') runOk_guarded (fun u => by cases u; exact hf)
    (fun _ _ _ _ _ _ _ hR hg hE => hrow _ _ _ hR hg hE) fun _ _ _ _ _ _ hR => hF _ _ hR

/-- **The rows of a conditional**: its condition, the paths of its branches, the branches and their rows
`(=> b1 (= r t'))` and `(=> b2 (= r el'))`, no merge, and the meaning of `r`. -/
theorem ok_ite {o : Ops} (hM : NoMerge o) {p : SmtTerm} {T : SmtType} {mc : G SmtTerm} {mt me : SmtTerm → G SmtTerm}
    (rr : SmtTerm → SmtTerm → G SmtTerm) (hc : Ok mc) (ht : ∀ b, Ok (mt b)) (he : ∀ b, Ok (me b)) :
    Ok (do
      let b1 ← G.fresh o "b" .Bool
      let b2 ← G.fresh o "b" .Bool
      let r ← G.fresh o "e" T
      let c' ← mc
      G.define p b1 c' "if-expr" "then-path"
      G.define p b2 (notC c') "if-expr" "else-path"
      let k0 := (← get).clauses.guarded.length
      let t' ← G.own (mt b1)
      G.guarded b1 (.eq r t') ("if-expr", "then")
      let k1 := (← get).clauses.guarded.length
      let el' ← G.own (me b2)
      G.guarded b2 (.eq r el') ("if-expr", "else")
      G.mergeCalls o rr b1 k0 k1
      G.meaning r (.ite c' t' el')
      pure r) := by
  refine runOk_bind_ok (ok_fresh _ _ _) fun b1 => runOk_bind_ok (ok_fresh _ _ _) fun b2 =>
    runOk_bind_ok (ok_fresh _ _ _) fun r => runOk_bind_ok hc fun c' => ?_
  refine runOk_bind_means (runOk_define p b1 c' "if-expr" "then-path") fun _ => ?_
  refine runOk_bind_means (runOk_define p b2 (notC c') "if-expr" "else-path") fun _ => ?_
  refine runOk_bind_ok ok_get fun s0 => ?_
  refine runOk_bind_ok (runOk_own (ht b1)) fun t' => ?_
  refine runOk_bind_row (E' := fun c _ => Means c b2 (andC [p, notC c']))
    (F' := fun c _ => ∃ el', Means c r (.ite c' t' el')) ?_
    (fun _ _ _ ⟨el', hr⟩ hg hE => ⟨.ifThen hE.1.2 (hr.grow hg), hE.2⟩) fun _ _ _ => trivial
  refine runOk_bind_ok ok_get fun s1 => ?_
  refine runOk_bind (D := fun _ c _ => Means c b2 (andC [p, notC c'])) (R := fun el' c _ => Means c r (.ite c' t' el'))
    (runOk_own (he b2)) (fun el' => ?_) (fun _ _ _ _ _ _ _ _ _ hE => ⟨trivial, hE⟩) fun el' _ _ _ _ _ hR => ⟨el', hR⟩
  refine runOk_bind_row (E' := fun _ _ => True) (F' := fun c _ => Means c r (.ite c' t' el')) ?_
    (fun _ _ _ hr hg hE => ⟨.ifElse hE (hr.grow hg), trivial⟩) fun _ _ h => h
  refine runOk_bind_ok (ok_mergeCalls hM _ _ _ _) fun _ => ?_
  exact runOk_bind (D := fun _ _ _ => True) (R := fun _ _ _ => True) (runOk_meaning r (.ite c' t' el'))
    (fun _ => runOk_pure r fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)
    fun _ _ _ _ hQ hg _ => hQ.grow hg

/-- **The symbol of a conjunction and its chain**: the chain reaches the path of the conjunction from its meaning. -/
theorem ok_chainBlock {o : Ops} (hfr : FreshConst o) {p : SmtTerm} {At : SmtTerm → SmtTerm → Clauses → SmtTerm → Prop}
    (hAt : ∀ r c m, IsConst r → Means c r m → At r p c m) {ch : SmtTerm → G SmtTerm}
    (hch : ∀ r, RunOk (At r p) (fun _ _ => True) (ch r)) :
    Ok (do
      let r ← G.fresh o "e" .Bool
      let m ← ch r
      G.meaning r m
      pure r) := by
  refine runOk_bind (D := fun r _ _ => IsConst r) (R := fun _ _ _ => True) (runOk_fresh hfr "e" .Bool) (fun r => ?_)
    (fun _ _ _ _ _ hr _ _ _ _ => ⟨trivial, hr⟩) fun _ _ _ _ _ _ _ => trivial
  exact runOk_bind (D := fun _ _ _ => True) (R := fun m c _ => Means c r m) (hch r)
    (fun m => runOk_bind (D := fun _ _ _ => True) (R := fun _ _ _ => True) (runOk_meaning r m)
      (fun _ => runOk_pure r fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)
      fun _ _ _ _ hQ hg _ => hQ.grow hg)
    (fun m _ _ _ _ _ _ hR hg hE => ⟨hAt r _ m hE (hR.grow hg), trivial⟩) fun _ _ _ _ _ _ _ => trivial

theorem andAt_start {r p : SmtTerm} {c : Clauses} {m : SmtTerm} (hr : IsConst r) (hm : Means c r m) :
    AndAt r p c m := ⟨hr, p, m, hm, .start⟩

theorem orAt_start {r p : SmtTerm} {c : Clauses} {m : SmtTerm} (hr : IsConst r) (hm : Means c r m) :
    OrAt r p c m := ⟨hr, p, m, hm, .start⟩

/-- **The rows of the generator have their shapes**: every row that `rec` and its cases append has its shape in
the clauses at the end of the run, where no calls are merged and the fresh symbols are constants. -/
theorem ok_rec {o : Ops} (hM : NoMerge o) (hfr : FreshConst o) : ∀ n : Nat,
    (∀ p fs e pol, Ok (rec o n p fs e pol)) ∧
    (∀ p fs ms b pol, Ok (recLets o n p fs ms b pol)) ∧
    (∀ p fs ps pol, Ok (recAnd o n p fs ps pol)) ∧
    (∀ r p fs xs pol, RunOk (AndAt r p) (fun _ _ => True) (andChain o n r p fs xs pol)) ∧
    (∀ p fs ps pol, Ok (recOr o n p fs ps pol)) ∧
    (∀ r p fs xs pol, RunOk (OrAt r p) (fun _ _ => True) (orChain o n r p fs xs pol))
  | 0 => by
    refine ⟨fun p fs e pol => ?_, fun p fs ms b pol => ?_, fun p fs ps pol => ?_, fun r p fs xs pol => ?_,
      fun p fs ps pol => ?_, fun r p fs xs pol => ?_⟩
    · rw [rec]; exact ok_floor _ _ _
    · rw [recLets]; exact ok_floor _ _ _
    · rw [recAnd]; exact ok_floor _ _ _
    · rw [andChain]; exact runOk_bind_ok (ok_floor _ _ _) fun _ => runOk_last
    · rw [recOr]; exact ok_floor _ _ _
    · rw [orChain]; exact runOk_bind_ok (ok_floor _ _ _) fun _ => runOk_orLast
  | n + 1 => by
    obtain ⟨hrec, hlets, hand, hach, hor, hoch⟩ := ok_rec hM hfr n
    refine ⟨fun p fs e pol => ?_, fun p fs ms b pol => ?_, fun p fs ps pol => ?_, fun r p fs xs pol => ?_,
      fun p fs ps pol => ?_, fun r p fs xs pol => ?_⟩
    · unfold rec
      by_cases hs : o.special e = true
      · simp only [hs, ↓reduceIte]; exact ok_bind (ok_outside e) fun _ => ok_pure _
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hmt : OtherTag meantTag := handled_hidden (by decide)
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]; exact ok_bind (ok_outside e) fun _ => ok_pure _
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · exact ok_bind (ok_fresh _ _ _) fun f => ok_bind (ok_guarded_other hmt) fun _ =>
              ok_bind (ok_meaning _ _) fun _ => ok_bind (ok_noteFailure _) fun _ => ok_bind (ok_defn _ _) fun _ =>
              ok_bind (ok_fresh _ _ _) fun h => ok_bind (ok_define _ _ _ _ _) fun _ =>
              ok_bind (hrec _ _ _ _) fun _ => ok_bind (ok_guarded_other (handled_other (by simp [otherTags]))) fun _ => hrec _ _ _ _
          · split
            · exact ok_bind (hrec _ _ _ _) fun _ => ok_bind (ok_failure _ _ _ _) fun _ => hrec _ _ _ _
            · exact ok_bind (ok_fresh _ _ _) fun f => ok_bind (ok_noteFailure _) fun _ => ok_bind (ok_defn _ _) fun _ =>
                ok_bind (ok_fresh _ _ _) fun h => ok_bind (ok_fresh _ _ _) fun fl =>
                ok_bind (ok_define _ _ _ _ _) fun _ => ok_bind (ok_define _ _ _ _ _) fun _ =>
                ok_bind (hrec _ _ _ _) fun _ => ok_bind (ok_guarded_other (handled_other (by simp [otherTags]))) fun _ =>
                ok_bind (hrec _ _ _ _) fun _ => ok_bind (ok_guarded_other (handled_other (by simp [otherTags]))) fun _ =>
                ok_bind (ok_guarded_other hmt) fun _ => ok_bind (ok_meaning _ _) fun _ => hrec _ _ _ _
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb => exact hlets _ _ _ _ _
      | none =>
      dsimp only
      have htail : Ok (recTail o (fun a => rec o n p fs a none) (fun a q => rec o n p fs a q) p fs e pol) :=
        ok_recTail o (fun a => hrec _ _ _ _) (fun a q => hrec _ _ _ _) p fs e pol
      cases e
      all_goals try dsimp only
      all_goals first
        | exact htail
        | skip
      case eq a b =>
        cases hq : o.quotEq (.eq a b)
        · exact htail
        · exact ok_bind (hrec _ _ _ _) fun _ => ok_bind (hrec _ _ _ _) fun _ => ok_bind (ok_fresh _ _ _) fun _ =>
            ok_bind (ok_guarded_other (handled_other (by simp [otherTags]))) fun _ => ok_bind (ok_meaning _ _) fun _ =>
            ok_bind (hrec _ _ _ _) fun _ => ok_bind (hrec _ _ _ _) fun _ => ok_bind (hrec _ _ _ _) fun _ =>
            ok_bind (ok_notePolarized _ _ _) fun _ => ok_bind (ok_guarded_other (handled_other (by simp [otherTags]))) fun _ =>
            ok_bind (ok_typing _ _ _) fun _ => ok_pure _
      case not x =>
        split
        · exact ok_recForall o (fun _ _ _ => hrec _ _ _ _) _ _ _
        · exact ok_bind (hrec _ _ _ _) fun _ => ok_pure _
      case imp l r =>
        split
        · exact hor _ _ _ _
        · exact ok_bind (hrec _ _ _ _) fun _ => ok_bind (hrec _ _ _ _) fun _ => ok_pure _
      case and => exact hand _ _ _ _
      case or => exact hor _ _ _ _
      case ite c t el =>
        split
        · exact ok_pure _
        · exact ok_ite hM _ (hrec _ _ _ _) (fun _ => hrec _ _ _ _) (fun _ => hrec _ _ _ _)
    · cases ms with
      | nil => rw [recLets]; exact hrec _ _ _ _
      | cons m ms =>
        rw [recLets]
        split
        · exact hlets _ _ _ _ _
        · exact ok_bind (hrec _ _ _ _) fun re => ok_bind (ok_letBound _ _ _) fun _ => hlets _ _ _ _ _
    · rw [recAnd]
      split
      · exact ok_pure _
      · exact ok_chainBlock hfr (fun _ _ _ hr hm => andAt_start hr hm) fun r => hach r _ _ _ _
    · match xs with
      | [] => rw [andChain]; exact runOk_last
      | [x] => rw [andChain]; exact runOk_bind_ok (hrec _ _ _ _) fun _ => runOk_last
      | x :: y :: xs => rw [andChain.eq_4 _ _ _ _ _ _ _ _ (by simp)]; exact runOk_bind_ok (hrec _ _ _ _) fun _ => runOk_andStep hfr fun b => hach r b _ _ _
    · rw [recOr]
      split
      · exact ok_pure _
      · exact ok_chainBlock hfr (fun _ _ _ hr hm => orAt_start hr hm) fun r => hoch r _ _ _ _
    · match xs with
      | [] => rw [orChain]; exact runOk_orLast
      | [x] => rw [orChain]; exact runOk_bind_ok (hrec _ _ _ _) fun _ => runOk_orLast
      | x :: y :: xs => rw [orChain.eq_4 _ _ _ _ _ _ _ _ (by simp)]; exact runOk_bind_ok (hrec _ _ _ _) fun _ => runOk_orStep hfr fun b => hoch r b _ _ _


/-! ## The rows of the templates -/

/-- **The rows of a walk from no clauses**: in any clauses with more meanings than its last ones, each of its
guarded rows has its shape and each of its paths means its definition. -/
theorem rec_rows {o : Ops} (hM : NoMerge o) (hfr : FreshConst o) (n : Nat) (p : SmtTerm) (fs : List SmtTerm)
    (e : SmtTerm) (pol : Option Bool) (next : Nat) (c : Clauses)
    (hc : Grow ((rec o n p fs e pol).run { next }).2.clauses c) :
    (∀ x ∈ ((rec o n p fs e pol).run { next }).2.clauses.guarded, Shape c x) ∧
      ∀ x ∈ ((rec o n p fs e pol).run { next }).2.clauses.paths, PathOk c x := by
  obtain ⟨new, newP, hg, hp, -, -, hs⟩ := (ok_rec hM hfr n).1 p fs e pol { next }
  obtain ⟨h1, h2⟩ := hs c hc trivial
  exact ⟨fun x hx => h1 x (by simpa [StateT.run, hg] using hx), fun x hx => h2 x (by simpa [StateT.run, hp] using hx)⟩

/-- **The rows of the template of a body**: in any clauses with more meanings than it, each guarded row but the
body's own has its shape, and each path means its definition. -/
theorem genBody_rows {o : Ops} (hM : NoMerge o) (hfr : FreshConst o) (start call e : SmtTerm) (failing : Bool)
    (next fuel : Nat) (c : Clauses) (hc : Grow (genBody o start call e failing next fuel).1 c) :
    (∀ x ∈ (genBody o start call e failing next fuel).1.guarded, x.2.2 = ("function", "body") ∨ Shape c x) ∧
      ∀ x ∈ (genBody o start call e failing next fuel).1.paths, PathOk c x := by
  have h := rec_rows hM hfr fuel start [] e none next c
  unfold genBody at hc ⊢
  generalize (rec o fuel start [] e none).run { next } = r at h hc ⊢
  obtain ⟨p, st⟩ := r
  have h := h hc
  refine ⟨fun x hx => ?_, h.2⟩
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact .inr (h.1 x hx)
  · exact .inl rfl

/-- **The rows of the template of a quantifier**: in any clauses with more meanings than it, each guarded row but
its own (an instance or the body) has its shape, and each path means its definition. -/
theorem genQuant_rows {o : Ops} (hM : NoMerge o) (hfr : FreshConst o) (start e dom : SmtTerm)
    (inst : Option SmtTerm) (failing : Bool) (next fuel : Nat) (c : Clauses)
    (hc : Grow (genQuant o start e dom inst failing next fuel).1 c) :
    (∀ x ∈ (genQuant o start e dom inst failing next fuel).1.guarded,
        (x.2.2 = ("forall", "instance") ∨ x.2.2 = ("forall", "body")) ∨ Shape c x) ∧
      ∀ x ∈ (genQuant o start e dom inst failing next fuel).1.paths, PathOk c x := by
  have h := rec_rows hM hfr fuel start [] e none next c
  unfold genQuant at hc ⊢
  generalize (rec o fuel start [] e none).run { next } = r at h hc ⊢
  obtain ⟨p, st⟩ := r
  cases inst <;> dsimp only at hc ⊢ <;> have h := h hc <;> refine ⟨fun x hx => ?_, h.2⟩ <;>
    simp only [List.mem_append, List.mem_singleton] at hx <;> rcases hx with hx | rfl
  all_goals first | exact .inr (h.1 x hx) | simp

end Rows

end Inox.Rules.Coverage.Gen
