/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorPaths
public import Inox.RuleSteps

@[expose] public section

/-!
# The symbols of the generator's steps have levels

The checker reads the clauses of an instance as steps (`RuleAcc.inst`): a clause `(=> g (= c rhs))`
is the step of `c` when the instance made `c` and no earlier clause defines it, and a path
definition `(= b (and g c))` is the step of `b` (a `Define` rule). The rank of a symbol is when the
generator stores its meaning: after all its definitions, those of its path and of its value.

**The first-order core of the generator ranks its steps** (`genClauses_ranked`): the step of a
symbol mentions the other symbols that the instance makes only if their meaning is stored first.
So the steps of one instance have an order (`Acyclic`); the symbols that they mention but the
instance doesn't make are those of its start and of its expression.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

/-! ## The steps of the clauses -/

/-- The name of a constant. -/
def nameOf : SmtTerm → Option native_String
  | .UConst s _ => some s
  | _ => none

/-- The clause `(=> g e)` of `guarded` as the checker reads the clauses of an instance
(`RuleAcc.inst`): the step of its constant `c` when `e` is `(= c rhs)`, the instance made `c`
(`mk`), and no earlier clause defines it. -/
def addStep (mk : native_String → Bool) (acc : List (native_String × SmtTerm))
    (x : SmtTerm × SmtTerm × Tag) : List (native_String × SmtTerm) :=
  match x.2.1 with
  | .eq (.UConst c _) _ => if mk c && !(acc.any (·.1 == c)) then acc ++ [(c, .imp x.1 x.2.1)] else acc
  | _ => acc

/-- The steps of the clauses of `guarded`. -/
def guardedSteps (mk : native_String → Bool) (gs : List (SmtTerm × SmtTerm × Tag)) :
    List (native_String × SmtTerm) :=
  gs.foldl (addStep mk) []

/-- The steps of the paths: `(= b (and g c))` for each. -/
def pathSteps (ps : List (SmtTerm × SmtTerm × SmtTerm × Tag)) : List (native_String × SmtTerm) :=
  ps.filterMap fun q => (nameOf q.1).map fun n => (n, .eq q.1 (andC [q.2.1, q.2.2.1]))

/-- The steps of the definitions `(= c rhs)` of symbols of `mk` among `defs`, which the checker reads
as steps of the instances of counterexamples (`RuleAcc.counterexample`). -/
def defSteps (mk : native_String → Bool) (ds : List (SmtTerm × Tag)) : List (native_String × SmtTerm) :=
  ds.filterMap fun x => match x.1 with
    | .eq (.UConst c _) _ => if mk c then some (c, x.1) else none
    | _ => none

/-- The symbols that the paths define: the blockers of the paths. -/
def Clauses.pathNames (c : Clauses) : List native_String := c.paths.filterMap fun q => nameOf q.1

/-- A step of a guarded clause or of a definition that the checker reads: of no symbol that a path
defines (`RuleAcc.inst` skips the symbols of `E.defined`, and the blockers of the paths are defined by
rules of their own). -/
def Clauses.keeps (c : Clauses) (st : native_String × SmtTerm) : Bool := !(c.pathNames.contains st.1)

/-- The steps of the clauses, by the symbol that each defines. -/
def Clauses.steps (mk : native_String → Bool) (c : Clauses) : List (native_String × SmtTerm) :=
  pathSteps c.paths ++ (guardedSteps mk c.guarded).filter c.keeps ++ (defSteps mk c.defs).filter c.keeps

theorem Clauses.mem_steps {mk : native_String → Bool} {c : Clauses} {st : native_String × SmtTerm} :
    st ∈ c.steps mk ↔ st ∈ pathSteps c.paths ∨ (st ∈ guardedSteps mk c.guarded ∧ c.keeps st = true) ∨
      (st ∈ defSteps mk c.defs ∧ c.keeps st = true) := by
  simp only [Clauses.steps, List.mem_append, List.mem_filter, or_assoc]

theorem Clauses.keeps_of_sub {c c' : Clauses} (h : ∀ d ∈ c.pathNames, d ∈ c'.pathNames)
    {st : native_String × SmtTerm} (hk : c'.keeps st = true) : c.keeps st = true := by
  have h2 : st.1 ∉ c'.pathNames := by simpa [Clauses.keeps] using hk
  simpa [Clauses.keeps] using fun h' => h2 (h _ h')

theorem Clauses.keeps_congr {c c' : Clauses} (h : c'.paths = c.paths) : c'.keeps = c.keeps := by
  unfold Clauses.keeps Clauses.pathNames; rw [h]

/-- The symbols that the guarded clauses define. -/
def Clauses.lhs (mk : native_String → Bool) (c : Clauses) : List native_String :=
  (guardedSteps mk c.guarded).map (·.1)

/-- The symbols whose meaning is stored, in order: their ranks. -/
def Clauses.closed (c : Clauses) : List native_String := c.meanings.filterMap fun m => nameOf m.1

/-- The name `d` occurs in the term, also under binders (`mentionsName`, as `Mentions` reads the steps). -/
def Occurs (d : native_String) (t : SmtTerm) : Prop := mentionsName d t = true

/-- The symbols whose meaning is stored among the first `i` meanings. -/
def closedTake (c : Clauses) (i : Nat) : List native_String := (c.meanings.take i).filterMap fun m => nameOf m.1

/-- **A rank of the symbols that orders the steps**: the symbols whose meaning is stored have ranks
below `B`, the others `B`; the step of a symbol, and the first meaning stored for a symbol, mention other
symbols that the instance makes only of lower ranks. The order of the meanings is one such rank until
`mergeCalls` merges calls: the clauses of a branch then read the merged calls, whose meanings are stored
after them. -/
structure RankOk (mk hd : native_String → Bool) (c : Clauses) (ρ : native_String → Nat) (B : Nat) : Prop where
  bound : ∀ d ∈ c.closed, hd d = false → ρ d < B
  top : ∀ d, (d ∉ c.closed ∨ hd d = true) → ρ d = B
  steps : ∀ st ∈ c.steps mk, hd st.1 = false → ∀ d, mk d = true → d ≠ st.1 → Occurs d st.2 → ρ d < ρ st.1
  firsts : ∀ i (h : i < c.meanings.length) s, nameOf c.meanings[i].1 = some s → s ∉ closedTake c i → hd s = false →
    ∀ d, mk d = true → d ≠ s → Occurs d c.meanings[i].2 → ρ d < ρ s

/-- **The steps are ranked**: some rank orders the steps and the first meanings, but of the symbols
that `hd` hides, which count as of no stored meaning (the symbols of the branches that a merged call
may not read). -/
def Ranked (mk : native_String → Bool) (c : Clauses) (hd : native_String → Bool := fun _ => false) : Prop :=
  ∃ ρ B, RankOk mk hd c ρ B

/-! ## Terms -/

section
variable {P Q : SmtTerm → Prop}

theorem Free.mono (hPQ : ∀ u, Q u → P u) : ∀ {t : SmtTerm}, Free P t → Free Q t
  | _, .mk hn ha hb => .mk (fun h => hn (hPQ _ h)) (fun a h => Free.mono hPQ (ha a h)) (fun b h => Free.mono hPQ (hb b h))

theorem free_uconst {d : native_String} {T : SmtType} (h : ¬ P (.UConst d T)) : Free P (.UConst d T) :=
  .mk h (by simp [argsOf]) (by simp [bodiesOf])

theorem occurs_imp {d : native_String} {a b : SmtTerm} (h : Occurs d (.imp a b)) : Occurs d a ∨ Occurs d b := by
  simpa [Occurs, mentionsName] using h

theorem occurs_eq {d : native_String} {a b : SmtTerm} (h : Occurs d (.eq a b)) : Occurs d a ∨ Occurs d b := by
  simpa [Occurs, mentionsName] using h

theorem occurs_uconst {d c : native_String} {T : SmtType} (h : Occurs d (.UConst c T)) : d = c := by
  simp only [Occurs, mentionsName, beq_iff_eq] at h; exact h.symm

/-- A name that a term with arguments mentions is mentioned by one of them. -/
theorem mentionsName_args {d : native_String} {t : SmtTerm} (h0 : argsOf t ≠ []) (h : mentionsName d t = true) :
    ∃ a ∈ argsOf t, mentionsName d a = true := by
  cases t <;> simp_all [argsOf, mentionsName, or_assoc]
end

theorem idxOf_append_of_mem {l l' : List native_String} {a : native_String} (h : a ∈ l) :
    (l ++ l').idxOf a = l.idxOf a := by
  rw [List.idxOf_append]; simp [h]

theorem length_le_idxOf_append {l l' : List native_String} {a : native_String} (h : a ∉ l) :
    l.length ≤ (l ++ l').idxOf a := by
  rw [List.idxOf_append]; simp [h]

/-! ## The clauses that the generator adds -/

theorem mem_addStep {mk : native_String → Bool} {acc : List (native_String × SmtTerm)}
    {x : SmtTerm × SmtTerm × Tag} {st : native_String × SmtTerm} (h : st ∈ addStep mk acc x) :
    st ∈ acc ∨ ∃ c T rhs, x.2.1 = .eq (.UConst c T) rhs ∧ mk c = true ∧ c ∉ acc.map (·.1) ∧
      st = (c, .imp x.1 x.2.1) := by
  unfold addStep at h
  split at h
  · next c T rhs he =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hc
      rcases List.mem_append.mp h with h | h
      · exact .inl h
      · refine .inr ⟨c, T, rhs, he, hc.1, fun hm => ?_, List.mem_singleton.mp h⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        exact hc.2 q hq rfl
    · exact .inl h
  · exact .inl h

theorem addStep_sub {mk : native_String → Bool} {acc : List (native_String × SmtTerm)}
    {x : SmtTerm × SmtTerm × Tag} {st : native_String × SmtTerm} (h : st ∈ acc) : st ∈ addStep mk acc x := by
  unfold addStep
  split
  · split
    · exact List.mem_append_left _ h
    · exact h
  · exact h

theorem lhs_addStep {mk : native_String → Bool} {acc : List (native_String × SmtTerm)}
    {x : SmtTerm × SmtTerm × Tag} {c : native_String} {T : SmtType} {rhs : SmtTerm}
    (he : x.2.1 = .eq (.UConst c T) rhs) (hc : mk c = true) : c ∈ (addStep mk acc x).map (·.1) := by
  unfold addStep
  rw [he]
  dsimp only
  by_cases ha : (acc.any fun q => q.1 == c) = true
  · simp only [ha, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨q, hq, e⟩ := List.any_eq_true.mp ha
    exact List.mem_map.mpr ⟨q, hq, by simpa using e⟩
  · simp only [Bool.not_eq_true] at ha
    simp [hc, ha]

theorem guardedSteps_append (mk : native_String → Bool) (gs : List (SmtTerm × SmtTerm × Tag))
    (x : SmtTerm × SmtTerm × Tag) : guardedSteps mk (gs ++ [x]) = addStep mk (guardedSteps mk gs) x := by
  simp [guardedSteps]

theorem pathSteps_append (ps : List (SmtTerm × SmtTerm × SmtTerm × Tag)) (q : SmtTerm × SmtTerm × SmtTerm × Tag) :
    pathSteps (ps ++ [q]) = pathSteps ps ++ ((nameOf q.1).map fun n => (n, .eq q.1 (andC [q.2.1, q.2.2.1]))).toList := by
  simp only [pathSteps, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases nameOf q.1 <;> rfl

theorem closed_append (c : Clauses) (m : SmtTerm × SmtTerm) :
    ({ c with meanings := c.meanings ++ [m] } : Clauses).closed = c.closed ++ (nameOf m.1).toList := by
  simp only [Clauses.closed, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases nameOf m.1 <;> rfl

theorem RankOk.le {mk hd : native_String → Bool} {c : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk hd c ρ B) (d : native_String) : ρ d ≤ B := by
  by_cases hc : d ∈ c.closed ∧ hd d = false
  · exact Nat.le_of_lt (h.bound d hc.1 hc.2)
  · refine Nat.le_of_eq (h.top d ?_)
    by_cases h1 : d ∈ c.closed
    · exact .inr (by simpa [h1] using hc)
    · exact .inl h1

theorem RankOk.closed_of_lt {mk hd : native_String → Bool} {c : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk hd c ρ B) {d : native_String} (hlt : ρ d < B) : d ∈ c.closed ∧ hd d = false := by
  refine Classical.byContradiction fun hn => ?_
  have : d ∉ c.closed ∨ hd d = true := by
    by_cases h1 : d ∈ c.closed
    · exact .inr (by cases e : hd d <;> simp_all)
    · exact .inl h1
  rw [h.top d this] at hlt; exact Nat.lt_irrefl _ hlt

/-- The steps mention only symbols whose meaning is stored, and that aren't hidden. -/
theorem RankOk.mem_closed {mk hd : native_String → Bool} {c : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk hd c ρ B) {st : native_String × SmtTerm} (hst : st ∈ c.steps mk) (hs : hd st.1 = false)
    {d : native_String} (hm : mk d = true) (hne : d ≠ st.1) (ho : Occurs d st.2) : d ∈ c.closed ∧ hd d = false :=
  h.closed_of_lt (Nat.lt_of_lt_of_le (h.steps st hst hs d hm hne ho) (h.le _))

theorem Ranked.plain {mk hd : native_String → Bool} {c : Clauses} (h : Ranked mk c hd) (hh : ∀ d, hd d = false) :
    Ranked mk c := by
  have : hd = fun _ => false := funext hh
  subst this; exact h

theorem Ranked.mem_closed {mk : native_String → Bool} {c : Clauses} (h : Ranked mk c) {st : native_String × SmtTerm}
    (hst : st ∈ c.steps mk) {d : native_String} (hd : mk d = true) (hne : d ≠ st.1) (ho : Occurs d st.2) :
    d ∈ c.closed :=
  let ⟨_, _, h⟩ := h; (h.mem_closed hst rfl hd hne ho).1

theorem closedTake_length (c : Clauses) : closedTake c c.meanings.length = c.closed := by
  simp [closedTake, Clauses.closed]

theorem mem_closed_of_closedTake {c : Clauses} {i : Nat} {d : native_String} (h : d ∈ closedTake c i) : d ∈ c.closed := by
  unfold closedTake at h; unfold Clauses.closed
  obtain ⟨m, hm, hn⟩ := List.mem_filterMap.mp h
  exact List.mem_filterMap.mpr ⟨m, List.mem_of_mem_take hm, hn⟩

theorem name_mem_closed {c : Clauses} {i : Nat} (hi : i < c.meanings.length) {s : native_String}
    (hs : nameOf c.meanings[i].1 = some s) : s ∈ c.closed :=
  List.mem_filterMap.mpr ⟨_, List.getElem_mem hi, hs⟩

/-- Clauses of the same meanings, whose steps are those of `c` or of symbols of no stored meaning that
mention only symbols whose meaning is stored, keep a rank. -/
theorem RankOk.of_steps {mk hd : native_String → Bool} {c c' : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk hd c ρ B) (hm : c'.meanings = c.meanings)
    (hs : ∀ st ∈ c'.steps mk, st ∈ c.steps mk ∨ ((st.1 ∉ c.closed ∨ hd st.1 = true) ∧
      ∀ d, mk d = true → d ≠ st.1 → Occurs d st.2 → d ∈ c.closed ∧ hd d = false)) : RankOk mk hd c' ρ B := by
  have hc : c'.closed = c.closed := by simp only [Clauses.closed, hm]
  have ht : ∀ i, closedTake c' i = closedTake c i := fun i => by simp only [closedTake, hm]
  refine ⟨fun d hd' hh => h.bound d (hc ▸ hd') hh, fun d hd' => h.top d (by rw [hc] at hd'; exact hd'),
    fun st hst hs1 d hd' hne ho => ?_, fun i hi s hs hn hsh d hd' hne ho => ?_⟩
  · rcases hs st hst with hs | ⟨hn, hcl⟩
    · exact h.steps st hs hs1 d hd' hne ho
    · rw [h.top _ hn]; exact h.bound d (hcl d hd' hne ho).1 (hcl d hd' hne ho).2
  · have hi' : i < c.meanings.length := hm ▸ hi
    have e : c'.meanings[i] = c.meanings[i] := by simp only [hm]
    rw [e] at hs ho; rw [ht] at hn
    exact h.firsts i hi' s hs hn hsh d hd' hne ho

/-- The rank after storing the meaning `m`: the symbol of the meaning, where it had none and isn't
hidden, is ranked above those that had one. -/
def bumpRank (c : Clauses) (hd : native_String → Bool) (ρ : native_String → Nat) (B : Nat) (m : SmtTerm × SmtTerm)
    (d : native_String) : Nat :=
  if d ∈ c.closed ∧ hd d = false then ρ d else if nameOf m.1 = some d ∧ hd d = false then B else B + 1

/-- **Storing a meaning keeps a rank**, of what mentions only symbols whose meaning is stored. -/
theorem RankOk.meaning {mk hd : native_String → Bool} {c : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk hd c ρ B) (m : SmtTerm × SmtTerm)
    (hm : ∀ d, mk d = true → Occurs d m.2 → nameOf m.1 ≠ some d → d ∈ c.closed ∧ hd d = false) :
    RankOk mk hd { c with meanings := c.meanings ++ [m] } (bumpRank c hd ρ B m) (B + 1) := by
  have hc := closed_append c m
  have hcl : ∀ d, d ∈ c.closed ∧ hd d = false → bumpRank c hd ρ B m d = ρ d := fun d h' => by
    simp [bumpRank, h'.1, h'.2]
  have hge : ∀ d, ¬ (d ∈ c.closed ∧ hd d = false) → B ≤ bumpRank c hd ρ B m d := fun d h' => by
    unfold bumpRank; split
    · exact absurd ‹_› h'
    · split <;> omega
  refine ⟨fun d hd' hh => ?_, fun d hd' => ?_, fun st hst hs1 d hd' hne ho => ?_,
    fun i hi s hs hn hsh d hd' hne ho => ?_⟩
  · rw [hc] at hd'
    unfold bumpRank
    split
    · rename_i hv; exact Nat.lt_succ_of_lt (h.bound d hv.1 hv.2)
    · rename_i hv
      rcases List.mem_append.mp hd' with hd' | hd'
      · exact absurd ⟨hd', hh⟩ hv
      · cases e : nameOf m.1 with
        | none => rw [e] at hd'; cases hd'
        | some x => rw [e] at hd'; simp only [Option.toList_some, List.mem_singleton] at hd'; subst hd'; simp [hh]
  · rw [hc] at hd'
    unfold bumpRank
    rcases hd' with hd' | hd'
    · have h1 : d ∉ c.closed := fun h' => hd' (List.mem_append_left _ h')
      have h2 : nameOf m.1 ≠ some d := fun e => hd' (List.mem_append_right _ (by rw [e]; simp))
      simp [h1, h2]
    · simp [hd']
  · have hst' : st ∈ c.steps mk := hst
    have hdc := h.mem_closed hst' hs1 hd' hne ho
    rw [hcl d hdc]
    by_cases hs : st.1 ∈ c.closed ∧ hd st.1 = false
    · rw [hcl _ hs]; exact h.steps st hst' hs1 d hd' hne ho
    · exact Nat.lt_of_lt_of_le (h.bound d hdc.1 hdc.2) (hge _ hs)
  · dsimp only at hi hs ho hn
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < c.meanings.length
    · rw [List.getElem_append_left hlt] at hs ho
      have hn' : s ∉ closedTake c i := by
        unfold closedTake at hn ⊢; rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hn
      have hsc := name_mem_closed hlt hs
      have hlt' := h.firsts i hlt s hs hn' hsh d hd' hne ho
      have hdc := h.closed_of_lt (Nat.lt_of_lt_of_le hlt' (Nat.le_of_lt (h.bound s hsc hsh)))
      rw [hcl d hdc, hcl s ⟨hsc, hsh⟩]; exact hlt'
    · have hi' : i = c.meanings.length := by omega
      subst hi'
      rw [List.getElem_append_right (Nat.le_refl _)] at hs ho
      simp only [Nat.sub_self, List.getElem_singleton] at hs ho
      have hn' : s ∉ c.closed := by
        unfold closedTake at hn; rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hn
        exact hn
      have hdc := hm d hd' ho (by rw [hs]; exact fun e => hne (Option.some.inj e).symm)
      rw [hcl d hdc]
      exact Nat.lt_of_lt_of_le (h.bound d hdc.1 hdc.2) (hge _ fun h' => hn' h'.1)

/-! ## What the generator keeps -/

/-- What the proof is about: the blockers, the numbers of the fresh symbols, and the first number
of the instance: it makes the symbols of the numbers from `k0` on. Of these, the free ones (`free`)
have neither a meaning nor a step: the symbols that the type clauses pick freely, as the arguments
at which a function is checked or the parts of a collection, which the steps mention without a
rank. Within the merge of calls, the symbols of the branches whose steps come after the merged
clauses are set apart (`res`: not made here), and the others may not be read (`hid`: read as symbols
whose meaning isn't stored). -/
structure Ctx where
  isB : SmtTerm → Prop
  idx : native_String → Option Nat
  k0 : Nat
  free : native_String → Bool := fun _ => false
  res : native_String → Bool := fun _ => false
  hid : native_String → Bool := fun _ => false
  /-- the calls of functions (`Ops.fnCall`), which `mergeCalls` merges -/
  call : SmtTerm → Bool := fun _ => false

/-- The calls: the applications that the context calls calls. -/
def Ctx.isCall (X : Ctx) : SmtTerm → Bool
  | .Apply f a => X.call (.Apply f a)
  | _ => false

/-- No symbol is set apart or hidden: the context of a whole instance. -/
def Ctx.Plain (X : Ctx) : Prop := ∀ d, X.res d = false ∧ X.hid d = false

/-- The instance makes the symbol, and it isn't free: the symbols whose steps are ranked. -/
def Ctx.made (X : Ctx) (d : native_String) : Bool :=
  match X.idx d with
  | some n => decide (X.k0 ≤ n) && !X.free d && !X.res d
  | none => false

/-- The prefixes of the free symbols of the type clauses (`Ctx.free`). -/
def freePfx (pfx : String) : Bool :=
  pfx ∈ ["choice", "x", "key", "elem", "mapKey", "mapValue", "mapDefault", "mapRest", "setElem", "setRest",
    "bagElem", "bagMult", "bagRest"]

variable (X : Ctx)

/-- A term without arguments (`argsOf`), such as a constant or a binder, that mentions a symbol
that the instance makes whose meaning isn't stored yet. -/
def Unclosed (s : St) (u : SmtTerm) : Prop :=
  argsOf u = [] ∧ (∀ b, u ≠ .Boolean b) ∧ ∃ d, mentionsName d u = true ∧ X.made d = true ∧
    (d ∉ s.clauses.closed ∨ X.hid d = true)

/-- A constant that the instance makes, no blocker, whose meaning is stored but that no step
defines (yet): the typings that other templates define, the check of an ADT none of whose
constructors has a field to check. No later step may define it. -/
def Sealed (s : St) (u : SmtTerm) : Prop :=
  ∃ d T, u = .UConst d T ∧ X.made d = true ∧ d ∈ s.clauses.closed ∧ d ∉ s.clauses.lhs X.made ∧
    ∀ T', ¬ X.isB (.UConst d T')

/-- A blocker of a path. -/
def PathB (s : St) (u : SmtTerm) : Prop := ∃ d T, u = .UConst d T ∧ d ∈ s.clauses.pathNames

/-- A blocker of no path, a constant whose meaning isn't stored yet, or a sealed one. A blocker of a
path, whose meaning is stored, is known: no step of the checker defines it but its path. -/
def Bad (s : St) (u : SmtTerm) : Prop := (X.isB u ∧ ¬ PathB s u) ∨ Unclosed X s u ∨ Sealed X s u

/-- The term mentions no blocker and no constant whose meaning isn't stored yet. -/
def Known (s : St) (t : SmtTerm) : Prop := Free (Bad X s) t

/-- `u` is a subterm of `t`, outside of binders. -/
inductive SubT (u : SmtTerm) : SmtTerm → Prop
  | refl : SubT u u
  | arg {t a : SmtTerm} : a ∈ argsOf t → SubT u a → SubT u t

/-- The calls in the term are known: the merged calls are read off the printed clauses. -/
def CallsKnown (s : St) (t : SmtTerm) : Prop := ∀ u, SubT u t → X.isCall u = true → Known X s u

/-- **The meanings are ranked**: the meaning stored for a symbol mentions another symbol that the
instance makes only if a meaning of that symbol was stored before. -/
def MRanked (mk : native_String → Bool) (c : Clauses) : Prop :=
  ∀ i (h : i < c.meanings.length), ∀ d, mk d = true → Occurs d c.meanings[i].2 → nameOf c.meanings[i].1 ≠ some d →
    d ∈ (c.meanings.take i).filterMap fun m => nameOf m.1

theorem MRanked.append {mk : native_String → Bool} {c : Clauses} (h : MRanked mk c) (m : SmtTerm × SmtTerm)
    (hm : ∀ d, mk d = true → Occurs d m.2 → nameOf m.1 ≠ some d → d ∈ c.closed) :
    MRanked mk { c with meanings := c.meanings ++ [m] } := by
  intro i hi d hd ho hn
  dsimp only at hi ho hn ⊢
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < c.meanings.length
  · rw [List.getElem_append_left hlt] at ho hn
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact h i hlt d hd ho hn
  · have hi' : i = c.meanings.length := by omega
    subst hi'
    rw [List.getElem_append_right (Nat.le_refl _)] at ho hn
    simp only [Nat.sub_self, List.getElem_singleton] at ho hn
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    exact hm d hd ho hn

theorem MRanked.of_meanings {mk : native_String → Bool} {c c' : Clauses} (h : MRanked mk c)
    (e : c'.meanings = c.meanings) : MRanked mk c' := by
  unfold MRanked at *; rw [e]; exact h

/-- The clauses whose right side is an equation of a constant of the instance, a possible step. -/
def EqForm (X : Ctx) (e : SmtTerm) : Prop := ∃ c T rhs, e = .eq (.UConst c T) rhs ∧ X.made c = true

/-- The clause `e`, where it is an equation of a symbol that the instance makes, is of a symbol made
before the state: no later fresh symbol has a clause before it is made. -/
def HeadsOk (s : St) (e : SmtTerm) : Prop :=
  ∀ c T rhs, e = .eq (.UConst c T) rhs → X.made c = true → ∀ n, X.idx c = some n → n < s.next

/-- What the state keeps: the steps are ranked, the meanings are of symbols made before. -/
structure Inv2 (s : St) : Prop where
  start : X.k0 ≤ s.next
  ranked : Ranked X.made s.clauses X.hid
  below : ∀ d ∈ s.clauses.closed, ∀ n, X.idx d = some n → X.free d = false → n < s.next
  mranked : MRanked X.made s.clauses
  /-- the constructions of quotients that their symbols stand for are known -/
  builds : ∀ x ∈ s.builds, Known X s x.2
  /-- the representatives read are known -/
  reads : ∀ x ∈ s.reads, Known X s x.2
  /-- the symbols set apart or hidden are older than the fresh ones -/
  young : ∀ d n, X.idx d = some n → s.next ≤ n → X.res d = false ∧ X.hid d = false
  /-- the calls of the printed guarded clauses are known -/
  calls : ∀ x ∈ s.clauses.guarded, hiddenTag x.2.2 = false → CallsKnown X s x.2.1
  /-- the symbols that the guarded clauses define were made before -/
  heads : ∀ x ∈ s.clauses.guarded, HeadsOk X s x.2.1
  /-- the blockers of the paths were made before -/
  pathsLt : ∀ d ∈ s.clauses.pathNames, X.made d = true → ∀ n, X.idx d = some n → n < s.next

/-- A rank of `s'` that extends one of `s`: the symbols whose meaning `s` stores keep their ranks, and
those whose meaning `s'` stores after are ranked above them. -/
def RankGrows (X : Ctx) (s s' : St) : Prop :=
  ∀ ρ B, RankOk X.made X.hid s.clauses ρ B → ∃ ρ' B', RankOk X.made X.hid s'.clauses ρ' B' ∧ B ≤ B' ∧
    (∀ d ∈ s.clauses.closed, X.hid d = false → ρ' d = ρ d) ∧
    ∀ d ∈ s'.clauses.closed, d ∉ s.clauses.closed → X.hid d = false → B ≤ ρ' d

/-- The state grows: from `s` to `s'`, the meanings stored are of symbols of numbers from `k` on, the
guarded clauses of `s` stay the first ones, no guarded clause newly defines a symbol whose meaning `s`
stores, and the ranks of `s` extend to `s'`. -/
structure Grows (k : Nat) (s s' : St) : Prop where
  next : s.next ≤ s'.next
  closed : ∃ l, s'.clauses.closed = s.clauses.closed ++ l ∧
    ∀ d ∈ l, X.made d = true → ∀ n, X.idx d = some n → k ≤ n
  lhs : ∀ d ∈ s.clauses.lhs X.made, d ∈ s'.clauses.lhs X.made
  guarded : s.clauses.guarded <+: s'.clauses.guarded
  lhsClosed : ∀ d ∈ s'.clauses.lhs X.made, d ∈ s.clauses.closed → d ∉ s'.clauses.pathNames → d ∈ s.clauses.lhs X.made
  rank : RankGrows X s s'
  /-- the blockers of paths stay so -/
  paths : ∀ d ∈ s.clauses.pathNames, d ∈ s'.clauses.pathNames

/-- From `s`, `m` keeps `Inv2`, grows the state, and gives what `Q` says. -/
def OkAt {α : Type} (k : Nat) (s : St) (m : G α) (Q : St → α → Prop) : Prop :=
  Inv2 X (m s).2 ∧ Grows X k s (m s).2 ∧ Q (m s).2 (m s).1

variable {X}

theorem HeadsOk.grows {s s' : St} (h : s.next ≤ s'.next) {e : SmtTerm} (he : HeadsOk X s e) : HeadsOk X s' e :=
  fun c T rhs e' hm n hn => Nat.lt_of_lt_of_le (he c T rhs e' hm n hn) h

theorem HeadsOk.of_not {s : St} {e : SmtTerm} (h : ¬ EqForm X e) : HeadsOk X s e :=
  fun c T rhs e' hm _ _ => absurd ⟨c, T, rhs, e', hm⟩ h

theorem RankGrows.refl (s : St) : RankGrows X s s :=
  fun ρ B h => ⟨ρ, B, h, Nat.le_refl _, fun _ _ _ => rfl, fun _ h1 h2 => absurd h1 h2⟩

theorem RankGrows.trans {s1 s2 s3 : St} (h1 : RankGrows X s1 s2) (h2 : RankGrows X s2 s3)
    (hc : ∀ d ∈ s1.clauses.closed, d ∈ s2.clauses.closed) : RankGrows X s1 s3 := by
  intro ρ B h
  obtain ⟨ρ2, B2, r2, b2, e2, g2⟩ := h1 ρ B h
  obtain ⟨ρ3, B3, r3, b3, e3, g3⟩ := h2 ρ2 B2 r2
  refine ⟨ρ3, B3, r3, Nat.le_trans b2 b3, fun d hd hh => by rw [e3 d (hc d hd) hh, e2 d hd hh],
    fun d hd hn hh => ?_⟩
  by_cases h2d : d ∈ s2.clauses.closed
  · rw [e3 d h2d hh]; exact g2 d h2d hn hh
  · exact Nat.le_trans b2 (g3 d hd h2d hh)

/-- A rank of the same clauses. -/
theorem RankGrows.of_rank {s s' : St} (hc : s'.clauses.closed = s.clauses.closed)
    (h : ∀ ρ B, RankOk X.made X.hid s.clauses ρ B → RankOk X.made X.hid s'.clauses ρ B) : RankGrows X s s' :=
  fun ρ B hr => ⟨ρ, B, h ρ B hr, Nat.le_refl _, fun _ _ _ => rfl, fun _ h1 h2 => absurd (hc ▸ h1) h2⟩

theorem Grows.refl (k : Nat) (s : St) : Grows X k s s :=
  ⟨Nat.le_refl _, ⟨[], by simp, by simp⟩, fun _ h => h, List.prefix_refl _, fun _ h _ _ => h, RankGrows.refl s,
    fun _ h => h⟩

theorem Grows.trans {k : Nat} {s1 s2 s3 : St} (h1 : Grows X k s1 s2) (h2 : Grows X k s2 s3) : Grows X k s1 s3 := by
  obtain ⟨n1, ⟨l1, e1, h1c⟩, l1s, p1, c1, r1, q1⟩ := h1
  obtain ⟨n2, ⟨l2, e2, h2c⟩, l2s, p2, c2, r2, q2⟩ := h2
  have hc : ∀ d ∈ s1.clauses.closed, d ∈ s2.clauses.closed := fun d h => by rw [e1]; exact List.mem_append_left _ h
  refine ⟨Nat.le_trans n1 n2, ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc], fun d hd => ?_⟩, fun d h => l2s d (l1s d h),
    p1.trans p2, fun d h hc1 hp3 => c1 d (c2 d h (hc d hc1) hp3) hc1 (fun h' => hp3 (q2 d h')), r1.trans r2 hc, fun d h => q2 d (q1 d h)⟩
  rcases List.mem_append.mp hd with hd | hd
  · exact h1c d hd
  · exact h2c d hd

theorem Grows.weaken {k k' : Nat} {s s' : St} (h : Grows X k' s s') (hk : k ≤ k') : Grows X k s s' :=
  ⟨h.next, let ⟨l, e, hl⟩ := h.closed; ⟨l, e, fun d hd hm n hn => Nat.le_trans hk (hl d hd hm n hn)⟩, h.lhs,
    h.guarded, h.lhsClosed, h.rank, h.paths⟩

theorem Grows.mem_closed {k : Nat} {s s' : St} (h : Grows X k s s') {d : native_String} (hd : d ∈ s.clauses.closed) :
    d ∈ s'.clauses.closed := by
  obtain ⟨l, e, _⟩ := h.closed
  rw [e]; exact List.mem_append_left _ hd

/-- A symbol made before the numbers from `k`, whose meaning isn't stored, stays so. -/
theorem Grows.not_closed {k : Nat} {s s' : St} (h : Grows X k s s') {d : native_String} (hd : d ∉ s.clauses.closed)
    (hm : X.made d = true) {n : Nat} (hn : X.idx d = some n) (hk : n < k) : d ∉ s'.clauses.closed := by
  obtain ⟨l, e, hl⟩ := h.closed
  rw [e]
  intro hm'
  rcases List.mem_append.mp hm' with h' | h'
  · exact hd h'
  · exact absurd (hl d h' hm n hn) (by omega)

theorem Unclosed.of_grows {k : Nat} {s s' : St} (h : Grows X k s s') {u : SmtTerm} (hu : Unclosed X s' u) :
    Unclosed X s u := by
  obtain ⟨h1, h2, d, hn, hm, hc⟩ := hu
  exact ⟨h1, h2, d, hn, hm, hc.imp_left fun hc h' => hc (h.mem_closed h')⟩

theorem unclosed_uconst {s : St} {d : native_String} {T : SmtType} (hm : X.made d = true) (hc : d ∉ s.clauses.closed) :
    Unclosed X s (.UConst d T) :=
  ⟨by simp [argsOf], (fun _ h => nomatch h), d, by simp [mentionsName], hm, .inl hc⟩

theorem not_unclosed_uconst {s : St} {d : native_String} {T : SmtType}
    (hc : X.made d = true → d ∈ s.clauses.closed ∧ X.hid d = false) :
    ¬ Unclosed X s (.UConst d T) := by
  rintro ⟨_, _, d', hn, hm, hnc⟩
  simp only [mentionsName, beq_iff_eq] at hn
  subst hn
  rcases hnc with hnc | hnc
  · exact hnc (hc hm).1
  · rw [(hc hm).2] at hnc; cases hnc

/-- A sealed constant was sealed before, or its meaning wasn't stored yet. -/
theorem Sealed.back {s s' : St} (hl : ∀ d ∈ s.clauses.lhs X.made, d ∈ s'.clauses.lhs X.made) {u : SmtTerm} (hu : Sealed X s' u) :
    Unclosed X s u ∨ Sealed X s u := by
  obtain ⟨d, T, rfl, hm, _, hnl, hb⟩ := hu
  by_cases hd : d ∈ s.clauses.closed
  · exact .inr ⟨d, T, rfl, hm, hd, fun h => hnl (hl d h), hb⟩
  · exact .inl (unclosed_uconst hm hd)

theorem Known.of_closed {s s' : St} (h : ∀ d ∈ s.clauses.closed, d ∈ s'.clauses.closed)
    (hl : ∀ d ∈ s.clauses.lhs X.made, d ∈ s'.clauses.lhs X.made)
    (hp : ∀ d ∈ s.clauses.pathNames, d ∈ s'.clauses.pathNames) {t : SmtTerm}
    (ht : Known X s t) : Known X s' t :=
  Free.mono (fun _ hu => hu.imp (fun ⟨hb, hnp⟩ => ⟨hb, fun ⟨d, T, e, hd⟩ => hnp ⟨d, T, e, hp d hd⟩⟩) fun hu => hu.elim
    (fun ⟨h1, h2, d, hn, hm, hc⟩ => .inl ⟨h1, h2, d, hn, hm, hc.imp_left fun hc h' => hc (h d h')⟩)
    (Sealed.back hl)) ht

theorem Known.grows {k : Nat} {s s' : St} (h : Grows X k s s') {t : SmtTerm} (ht : Known X s t) : Known X s' t :=
  Known.of_closed (fun _ hd => h.mem_closed hd) h.lhs h.paths ht

theorem Known.sub {s : St} {t u : SmtTerm} (h : SubT u t) (ht : Known X s t) : Known X s u := by
  induction h with
  | refl => exact ht
  | arg ha _ ih => exact ih (ht.args _ ha)

theorem CallsKnown.of_known {s : St} {t : SmtTerm} (ht : Known X s t) : CallsKnown X s t :=
  fun _ h _ => ht.sub h

theorem CallsKnown.of_closed {s s' : St} (h : ∀ d ∈ s.clauses.closed, d ∈ s'.clauses.closed)
    (hl : ∀ d ∈ s.clauses.lhs X.made, d ∈ s'.clauses.lhs X.made)
    (hp : ∀ d ∈ s.clauses.pathNames, d ∈ s'.clauses.pathNames) {t : SmtTerm}
    (ht : CallsKnown X s t) : CallsKnown X s' t :=
  fun u hu hc => Known.of_closed h hl hp (ht u hu hc)

theorem CallsKnown.grows {k : Nat} {s s' : St} (h : Grows X k s s') {t : SmtTerm} (ht : CallsKnown X s t) :
    CallsKnown X s' t :=
  fun u hu hc => (ht u hu hc).grows h

/-- A term that is no call, of arguments whose calls are known. -/
theorem CallsKnown.node {s : St} {t : SmtTerm} (hc : X.isCall t = false) (ha : ∀ a ∈ argsOf t, CallsKnown X s a) :
    CallsKnown X s t := by
  intro u hu hcu
  cases hu with
  | refl => rw [hc] at hcu; cases hcu
  | arg hat hua => exact ha _ hat u hua hcu

/-- A term that is no application, of arguments whose calls are known. -/
theorem CallsKnown.op {s : St} {t : SmtTerm} (hc : ∀ f a, t ≠ .Apply f a) (ha : ∀ a ∈ argsOf t, CallsKnown X s a) :
    CallsKnown X s t :=
  .node (by cases t <;> first | rfl | exact absurd rfl (hc _ _)) ha

theorem CallsKnown.uconst {s : St} {d : native_String} {T : SmtType} : CallsKnown X s (.UConst d T) :=
  .op (fun _ _ h => by cases h) (fun _ h => by simp [argsOf] at h)

theorem CallsKnown.bool {s : St} {b : Bool} : CallsKnown X s (.Boolean b) :=
  .op (fun _ _ h => by cases h) (fun _ h => by simp [argsOf] at h)

theorem CallsKnown.eqC {s : St} {d : native_String} {T : SmtType} {rhs : SmtTerm} (h : CallsKnown X s rhs) :
    CallsKnown X s (.eq (.UConst d T) rhs) :=
  .op (fun _ _ h => by cases h) fun a ha => by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .uconst
    · exact h

theorem CallsKnown.not {s : St} {a : SmtTerm} (h : CallsKnown X s a) : CallsKnown X s (.not a) :=
  .op (fun _ _ h => by cases h) fun b hb => by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact h

theorem CallsKnown.or {s : St} {a b : SmtTerm} (ha : CallsKnown X s a) (hb : CallsKnown X s b) :
    CallsKnown X s (.or a b) :=
  .op (fun _ _ h => by cases h) fun c hc => by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb

theorem CallsKnown.imp {s : St} {a b : SmtTerm} (ha : CallsKnown X s a) (hb : CallsKnown X s b) :
    CallsKnown X s (.imp a b) :=
  .op (fun _ _ h => by cases h) fun c hc => by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb

theorem CallsKnown.and {s : St} {a b : SmtTerm} (ha : CallsKnown X s a) (hb : CallsKnown X s b) :
    CallsKnown X s (.and a b) :=
  .op (fun _ _ h => by cases h) fun c hc => by
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb

theorem CallsKnown.argOf {s : St} {t a : SmtTerm} (h : CallsKnown X s t) (ha : a ∈ argsOf t) : CallsKnown X s a :=
  fun u hu hc => h u (.arg ha hu) hc

theorem CallsKnown.argClosed {s : St} : ArgClosed (CallsKnown X s) := fun h ha => h.argOf ha

/-- A term of the arguments of `t`, under connectives of no call, whose calls are known. -/
theorem CallsKnown.sameArgs {s : St} {t t' : SmtTerm} (h : CallsKnown X s t) (hc : ∀ f a, t' ≠ .Apply f a)
    (ha : ∀ a ∈ argsOf t', a ∈ argsOf t) : CallsKnown X s t' :=
  .op hc fun a h' => h.argOf (ha a h')

theorem ck_andOf {s : St} : ∀ {xs : List SmtTerm}, (∀ x ∈ xs, CallsKnown X s x) → CallsKnown X s (andOf xs)
  | [], _ => .bool
  | x :: xs, h => by
    have key : ∀ ys : List SmtTerm, (∀ y ∈ ys, CallsKnown X s y) →
        CallsKnown X s (ys.foldr .and (.Boolean true)) := by
      intro ys
      induction ys with
      | nil => intro _; exact .bool
      | cons y ys ih => intro hy; exact .and (hy y (by simp)) (ih fun z hz => hy z (by simp [hz]))
    exact key _ h

theorem ck_orOf {s : St} : ∀ {xs : List SmtTerm}, (∀ x ∈ xs, CallsKnown X s x) → CallsKnown X s (orOf xs)
  | [], _ => .bool
  | x :: xs, h => by
    have key : ∀ ys : List SmtTerm, (∀ y ∈ ys, CallsKnown X s y) →
        CallsKnown X s (ys.foldr .or (.Boolean false)) := by
      intro ys
      induction ys with
      | nil => intro _; exact .bool
      | cons y ys ih => intro hy; exact .or (hy y (by simp)) (ih fun z hz => hy z (by simp [hz]))
    exact key _ h

theorem ck_andC {s : St} {es : List SmtTerm} (h : ∀ x ∈ es, CallsKnown X s x) : CallsKnown X s (andC es) := by
  have hf : ∀ x ∈ es.flatMap (fun e => match e with
      | .and _ _ => andParts e
      | e => [e]), CallsKnown X s x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · exact andParts_closed CallsKnown.argClosed (h _ he) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ he
  unfold andC
  split
  · exact .bool
  · next x hx => exact hf x (mem_simpler (hx ▸ List.mem_singleton_self x))
  · exact ck_andOf fun x hx => hf x (mem_simpler hx)

theorem ck_orC {s : St} {es : List SmtTerm} (h : ∀ x ∈ es, CallsKnown X s x) : CallsKnown X s (orC es) := by
  have hf : ∀ x ∈ es.flatMap (fun e => match e with
      | .or _ _ => orParts e
      | e => [e]), CallsKnown X s x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · exact orParts_closed CallsKnown.argClosed (h _ he) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ he
  unfold orC
  split
  · exact .bool
  · next x hx => exact hf x (mem_simpler (hx ▸ List.mem_singleton_self x))
  · exact ck_orOf fun x hx => hf x (mem_simpler hx)

theorem ck_negate {s : St} : ∀ (n : Nat) {e : SmtTerm}, CallsKnown X s e → CallsKnown X s (negate n e)
  | 0, _, h => .not h
  | n + 1, e, h => by
    unfold negate
    split
    · exact h.argOf (by simp [argsOf])
    · exact ck_andC (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact h.argOf (by simp [argsOf])
        · exact ck_negate n (h.argOf (by simp [argsOf])))
    · exact ck_andC (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ck_negate n (orParts_closed CallsKnown.argClosed h y hy))
    · exact ck_orC (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ck_negate n (andParts_closed CallsKnown.argClosed h y hy))
    all_goals first
      | exact .not h
      | exact .bool
      | exact h.sameArgs (fun _ _ h => by cases h) (by
          intro a ha; simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> simp [argsOf])
      | exact .op (fun _ _ h => by cases h) (by
          intro a ha; simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact h.argOf (by simp [argsOf])
          · exact ck_negate n (h.argOf (by simp [argsOf]))
          · exact ck_negate n (h.argOf (by simp [argsOf])))

theorem ck_notC {s : St} {e : SmtTerm} (h : CallsKnown X s e) : CallsKnown X s (notC e) := ck_negate 1000 h

theorem ck_impliesC {s : St} : ∀ (n : Nat) {l r : SmtTerm}, CallsKnown X s l → CallsKnown X s r →
    CallsKnown X s (impliesC n l r)
  | 0, _, _, hl, hr => .imp hl hr
  | n + 1, l, r, hl, hr => by
    unfold impliesC
    split
    · exact .bool
    · exact .bool
    · exact hr
    · exact .not hl
    · exact ck_impliesC n (ck_andC (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hl
        · exact hr.argOf (by simp [argsOf]))) (hr.argOf (by simp [argsOf]))
    · exact .imp hl hr

theorem free_unclosed_grows {k : Nat} {s s' : St} (h : Grows X k s s') {t : SmtTerm} (ht : Free (Unclosed X s) t) :
    Free (Unclosed X s') t :=
  Free.mono (fun _ hu => hu.of_grows h) ht

theorem Known.unclosed {s : St} {t : SmtTerm} (ht : Known X s t) : Free (Unclosed X s) t :=
  Free.mono (fun _ hu => .inr (.inl hu)) ht

theorem unclosed_leaf (s : St) : Leafy (Unclosed X s) := fun _ h => ⟨h.1, h.2.1⟩

/-- A symbol that a term of no symbol of no stored meaning mentions has a stored meaning, and isn't
hidden. -/
theorem seen_of_occurs {s : St} {d : native_String} (hm : X.made d = true) :
    ∀ {t : SmtTerm}, Free (Unclosed X s) t → Occurs d t → d ∈ s.clauses.closed ∧ X.hid d = false
  | t, .mk hn ha _, ho => by
    by_cases h0 : argsOf t = []
    · by_cases hb : ∃ b, t = .Boolean b
      · obtain ⟨b, rfl⟩ := hb; simp [Occurs, mentionsName] at ho
      · refine Classical.byContradiction fun hc => hn ⟨h0, fun b e => hb ⟨b, e⟩, d, ho, hm, ?_⟩
        by_cases hd : d ∈ s.clauses.closed
        · right
          cases h : X.hid d
          · exact absurd ⟨hd, h⟩ hc
          · rfl
        · exact .inl hd
    · obtain ⟨a, haa, hoa⟩ := mentionsName_args h0 ho
      exact seen_of_occurs hm (ha a haa) hoa

theorem mem_closed_of_occurs {s : St} {d : native_String} (hm : X.made d = true) {t : SmtTerm}
    (ht : Free (Unclosed X s) t) (ho : Occurs d t) : d ∈ s.clauses.closed :=
  (seen_of_occurs hm ht ho).1

theorem okAt_pure {α : Type} {k : Nat} {s : St} {Q : St → α → Prop} {a : α} (hs : Inv2 X s) (h : Q s a) :
    OkAt X k s (pure a : G α) Q :=
  ⟨hs, Grows.refl k s, h⟩

theorem okAt_bind {α β : Type} {k : Nat} {s : St} {m : G α} {f : α → G β} {Q : St → α → Prop}
    {R : St → β → Prop} (hm : OkAt X k s m Q)
    (hf : ∀ s1 a, Inv2 X s1 → Grows X k s s1 → Q s1 a → OkAt X k s1 (f a) R) : OkAt X k s (m >>= f) R := by
  obtain ⟨h1, h2, h3⟩ := hm
  obtain ⟨h4, h5, h6⟩ := hf _ _ h1 h2 h3
  exact ⟨h4, h2.trans h5, h6⟩

theorem okAt_weaken {α : Type} {k k' : Nat} {s : St} {m : G α} {Q : St → α → Prop} (h : OkAt X k' s m Q)
    (hk : k ≤ k') : OkAt X k s m Q :=
  ⟨h.1, h.2.1.weaken hk, h.2.2⟩

theorem okAt_mono {α : Type} {k : Nat} {s : St} {m : G α} {Q R : St → α → Prop} (h : OkAt X k s m Q)
    (hQR : ∀ s' a, Q s' a → R s' a) : OkAt X k s m R :=
  ⟨h.1, h.2.1, hQR _ _ h.2.2⟩

/-- The steps of `c'` are those of `c`, or steps of symbols of no stored meaning that mention only
symbols whose meaning is stored. -/
def NewSteps (mk hd : native_String → Bool) (c c' : Clauses) : Prop :=
  ∀ st ∈ c'.steps mk, st ∈ c.steps mk ∨ ((st.1 ∉ c.closed ∨ hd st.1 = true) ∧
    ∀ d, mk d = true → d ≠ st.1 → Occurs d st.2 → d ∈ c.closed ∧ hd d = false)

theorem Ranked.of_steps {mk hd : native_String → Bool} {c c' : Clauses} (h : Ranked mk c hd)
    (hm : c'.meanings = c.meanings) (hst : NewSteps mk hd c c') : Ranked mk c' hd :=
  let ⟨ρ, B, h⟩ := h; ⟨ρ, B, h.of_steps hm hst⟩

/-- **Clauses of the same meanings grow the state**, where their guarded clauses extend those of `s`,
define no symbol whose meaning `s` stores anew, and add only steps of symbols of no stored meaning. -/
theorem grows_of_steps {k : Nat} {s s' : St} (hn : s.next ≤ s'.next) (hm : s'.clauses.meanings = s.clauses.meanings)
    (hg : s.clauses.guarded <+: s'.clauses.guarded) (hl : ∀ d ∈ s.clauses.lhs X.made, d ∈ s'.clauses.lhs X.made)
    (hlc : ∀ d ∈ s'.clauses.lhs X.made, d ∈ s.clauses.closed → d ∉ s'.clauses.pathNames → d ∈ s.clauses.lhs X.made)
    (hst : NewSteps X.made X.hid s.clauses s'.clauses) (hp : ∀ d ∈ s.clauses.pathNames, d ∈ s'.clauses.pathNames) :
    Grows X k s s' := by
  have hc : s'.clauses.closed = s.clauses.closed := by simp only [Clauses.closed, hm]
  exact ⟨hn, ⟨[], by simp [hc], by simp⟩, hl, hg, hlc, RankGrows.of_rank hc fun ρ B h => h.of_steps hm hst, hp⟩

/-- `Inv2` of such clauses, where the constructions and the reads are known. -/
theorem inv2_of_steps {s s' : St} (hs : Inv2 X s) (hn : s.next ≤ s'.next) (hm : s'.clauses.meanings = s.clauses.meanings)
    (hl : ∀ d ∈ s.clauses.lhs X.made, d ∈ s'.clauses.lhs X.made) (hst : NewSteps X.made X.hid s.clauses s'.clauses)
    (hp : ∀ d ∈ s.clauses.pathNames, d ∈ s'.clauses.pathNames)
    (hb : ∀ x ∈ s'.builds, Known X s x.2) (hr : ∀ x ∈ s'.reads, Known X s x.2)
    (hk : ∀ x ∈ s'.clauses.guarded, hiddenTag x.2.2 = false → CallsKnown X s x.2.1)
    (hh : ∀ x ∈ s'.clauses.guarded, HeadsOk X s' x.2.1)
    (hpl : ∀ d ∈ s'.clauses.pathNames, X.made d = true → ∀ n, X.idx d = some n → n < s'.next) : Inv2 X s' := by
  have hc : s'.clauses.closed = s.clauses.closed := by simp only [Clauses.closed, hm]
  have hcl : ∀ d ∈ s.clauses.closed, d ∈ s'.clauses.closed := fun _ h => by rw [hc]; exact h
  exact ⟨Nat.le_trans hs.start hn, hs.ranked.of_steps hm hst,
    fun d hd n hi hf => Nat.lt_of_lt_of_le (hs.below d (hc ▸ hd) n hi hf) hn, hs.mranked.of_meanings hm,
    fun x hx => Known.of_closed hcl hl hp (hb x hx), fun x hx => Known.of_closed hcl hl hp (hr x hx),
    fun d m hd hle => hs.young d m hd (Nat.le_trans hn hle),
    fun x hx ht => (hk x hx ht).of_closed hcl hl hp, hh, hpl⟩

/-- The same clauses. -/
theorem grows_of_clauses {k : Nat} {s s' : St} (hn : s.next ≤ s'.next) (hc : s'.clauses = s.clauses) : Grows X k s s' :=
  grows_of_steps hn (by rw [hc]) (by rw [hc]) (fun _ h => by rw [hc]; exact h)
    (fun _ h _ _ => by rw [hc] at h; exact h) (fun st h => .inl (by rw [hc] at h; exact h)) (fun _ h => by rw [hc]; exact h)

/-- A change of the clauses that keeps the guarded clauses, the paths and the meanings. -/
theorem okAt_modifyC {k : Nat} {s : St} (hs : Inv2 X s) {f : Clauses → Clauses} (hg : (f s.clauses).guarded = s.clauses.guarded)
    (hp : (f s.clauses).paths = s.clauses.paths) (hm : (f s.clauses).meanings = s.clauses.meanings)
    (hd : ∀ st ∈ defSteps X.made (f s.clauses).defs, st ∈ defSteps X.made s.clauses.defs ∨
      ((st.1 ∉ s.clauses.closed ∨ X.hid st.1 = true) ∧
        ∀ d, X.made d = true → d ≠ st.1 → Occurs d st.2 → d ∈ s.clauses.closed ∧ X.hid d = false)) :
    OkAt X k s (G.modifyC f) (fun _ _ => True) := by
  rw [OkAt, modifyC_run]
  have hl : (f s.clauses).lhs X.made = s.clauses.lhs X.made := by simp only [Clauses.lhs, hg]
  have hst : NewSteps X.made X.hid s.clauses (f s.clauses) := by
    intro st h
    rw [Clauses.mem_steps, Clauses.keeps_congr hp, hg, hp] at h
    rcases h with h | ⟨h, hk⟩ | ⟨h, hk⟩
    · exact .inl (Clauses.mem_steps.mpr (.inl h))
    · exact .inl (Clauses.mem_steps.mpr (.inr (.inl ⟨h, hk⟩)))
    · rcases hd st h with h | h
      · exact .inl (Clauses.mem_steps.mpr (.inr (.inr ⟨h, hk⟩)))
      · exact .inr h
  have hll : ∀ d ∈ s.clauses.lhs X.made, d ∈ (f s.clauses).lhs X.made := fun _ h => by rw [hl]; exact h
  have hpp : ∀ d ∈ s.clauses.pathNames, d ∈ (f s.clauses).pathNames := fun _ h => by
    simp only [Clauses.pathNames, hp] at h ⊢; exact h
  exact ⟨inv2_of_steps (s' := { s with clauses := f s.clauses }) hs (Nat.le_refl _) hm hll hst hpp hs.builds hs.reads
    (by dsimp only; rw [hg]; exact hs.calls) (by dsimp only; rw [hg]; exact hs.heads)
    (by intro d hd; simp only [Clauses.pathNames, hp] at hd; exact hs.pathsLt d hd),
    grows_of_steps (Nat.le_refl _) hm (by dsimp only; rw [hg]) hll
      (fun d h _ _ => by dsimp only at h; rw [hl] at h; exact h) hst hpp, trivial⟩

theorem okAt_outside {k : Nat} {s : St} (hs : Inv2 X s) (e : SmtTerm) :
    OkAt X k s (G.outside e) (fun _ _ => True) :=
  okAt_modifyC hs rfl rfl rfl (fun _ h => .inl h)

theorem mem_defSteps {mk : native_String → Bool} {ds : List (SmtTerm × Tag)} {st : native_String × SmtTerm}
    (h : st ∈ defSteps mk ds) : ∃ x ∈ ds, ∃ c T rhs, x.1 = .eq (.UConst c T) rhs ∧ mk c = true ∧ st = (c, x.1) := by
  unfold defSteps at h
  rw [List.mem_filterMap] at h
  obtain ⟨x, hx, hxs⟩ := h
  refine ⟨x, hx, ?_⟩
  split at hxs
  · rename_i c T rhs heq
    split at hxs
    · cases hxs; exact ⟨c, T, rhs, heq, by assumption, by rw [heq]⟩
    · cases hxs
  · cases hxs

theorem defSteps_append (mk : native_String → Bool) (ds ds' : List (SmtTerm × Tag)) :
    defSteps mk (ds ++ ds') = defSteps mk ds ++ defSteps mk ds' := by
  simp only [defSteps, List.filterMap_append]

/-- A definition that is no equation of a symbol of the instance adds no step. -/
theorem okAt_defn {k : Nat} {s : St} (hs : Inv2 X s) (e : SmtTerm) (t : Tag)
    (he : ∀ c T rhs, e = .eq (.UConst c T) rhs → X.made c = false) : OkAt X k s (G.defn e t) (fun _ _ => True) :=
  okAt_modifyC hs rfl rfl rfl fun st h => by
    rw [defSteps_append, List.mem_append] at h
    rcases h with h | h
    · exact .inl h
    · obtain ⟨x, hx, c, T, rhs, hxe, hc, -⟩ := mem_defSteps h
      simp only [List.mem_singleton] at hx; subst hx
      rw [he c T rhs hxe] at hc; cases hc

/-- The definition `(= c rhs)` of a symbol whose meaning isn't stored, by what mentions only symbols
whose meanings are. -/
theorem okAt_defnEq {k : Nat} {s : St} (hs : Inv2 X s) {c : native_String} {T : SmtType} {rhs : SmtTerm} (t : Tag)
    (hc : c ∉ s.clauses.closed) (hrhs : Free (Unclosed X s) rhs) :
    OkAt X k s (G.defn (.eq (.UConst c T) rhs) t) (fun _ _ => True) :=
  okAt_modifyC hs rfl rfl rfl fun st h => by
    rw [defSteps_append, List.mem_append] at h
    rcases h with h | h
    · exact .inl h
    · obtain ⟨x, hx, c', T', rhs', hxe, _, rfl⟩ := mem_defSteps h
      simp only [List.mem_singleton] at hx; subst hx
      dsimp only at hxe
      cases hxe
      refine .inr ⟨.inl hc, fun d hd hne ho => ?_⟩
      rcases occurs_eq ho with ho | ho
      · exact absurd (occurs_uconst ho) hne
      · exact seen_of_occurs hd hrhs ho

/-- What the instance needs of the blockers and of its fresh symbols. -/
structure Good2 (o : Ops) (X : Ctx) : Prop where
  leaf : ∀ t, X.isB t → ∃ s T, t = SmtTerm.UConst s T
  name : ∀ d T T', X.isB (.UConst d T) → X.isB (.UConst d T')
  fresh : ∀ n pfx T, ∃ d, o.fresh n pfx T = .UConst d T ∧ X.idx d = some n
  freshB : ∀ n, X.isB (o.fresh n "b" .Bool)
  freshNotB : ∀ n pfx T, pfx ≠ "b" → ¬ X.isB (o.fresh n pfx T)
  /-- the free symbols are those of the free prefixes -/
  kind : ∀ n pfx T d, o.fresh n pfx T = .UConst d T → X.free d = freePfx pfx
  guard : ∀ (P : SmtTerm → Prop), Leafy P → ∀ t g, o.guard t = some g → Free P t → Free P g
  /-- the invariant of a construction mentions only what it and its symbol do -/
  inv : ∀ (P : SmtTerm → Prop), Leafy P → ∀ res v i, o.invariant res v = some i → Free P res →
    Free P v → Free P i
  /-- the class of a construction of a quotient mentions only what the construction does -/
  cls : ∀ (P : SmtTerm → Prop), Leafy P → ∀ res c, o.classOf res = some c → Free P res → Free P c
  /-- the value that a read of a representative is of is a part of it -/
  quotArg : ∀ (P : SmtTerm → Prop), Leafy P → ∀ e x, o.quotArg e = some x → Free P e → Free P x
  /-- a read of a representative mentions only what it and the representation do -/
  reselect : ∀ (P : SmtTerm → Prop), Leafy P → ∀ e r, Free P e → Free P r → Free P (o.reselect e r)
  /-- the read of a representative of a value mentions only what the value does -/
  repSel : ∀ (P : SmtTerm → Prop), Leafy P → ∀ re, Free P re → Free P (o.repSel re)
  /-- the call of an equivalence mentions only what the equality and the representatives do -/
  eqv : ∀ (P : SmtTerm → Prop), Leafy P → ∀ e r1 r2, Free P e → Free P r1 → Free P r2 →
    Free P (o.eqvCall e r1 r2)
  /-- the assumptions lifted out of a quantifier, and what is left of it, are parts of it -/
  lift : ∀ (P : SmtTerm → Prop), Leafy P → ∀ e, Free P e → (∀ a ∈ (o.liftAsm e).1, Free P a) ∧ Free P (o.liftAsm e).2
  /-- no call is merged (`mergeCalls`): a gap. A merge makes the clauses of a branch whose symbols were
  closed in it read the merged call, whose meaning is stored after the branches, so the order of the
  meanings no longer ranks the steps, although they stay acyclic. -/
  noMerge : ∀ t, o.fnCall t = false
  /-- the calls are those of the context, which are applications -/
  call : ∀ t, o.fnCall t = X.isCall t

theorem fnCalls_none {o : Ops} (h : ∀ t, o.fnCall t = false) : ∀ n t, fnCalls o n t = []
  | 0, _ => rfl
  | n + 1, t => by
    unfold fnCalls
    simp only [h, Bool.false_eq_true, ↓reduceIte, List.flatMap_eq_nil_iff]
    exact fun a _ => fnCalls_none h n a

/-- Where no call is merged, `mergeCalls` keeps the state. -/
theorem mergeCalls_none {o : Ops} (h : ∀ t, o.fnCall t = false) (r : SmtTerm → SmtTerm → G SmtTerm)
    (cond : SmtTerm) (k0 k1 : Nat) : G.mergeCalls o r cond k0 k1 = pure () := by
  have hc : ∀ gs, callsOf o gs = [] := fun gs => by
    unfold callsOf
    simp only [fnCalls_none h, List.map_nil]
    rw [List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)]
    rfl
  have ht : ∀ T E, toMerge o T E = [] := fun T E => by unfold toMerge; simp [hc, callsByFn]
  funext s
  simp only [G.mergeCalls, ht, List.isEmpty_nil, ↓reduceIte]
  rfl

theorem ck_of_isB {o : Ops} (hG : Good2 o X) {s : St} {w : SmtTerm} (h : X.isB w) : CallsKnown X s w := by
  obtain ⟨d, T, rfl⟩ := hG.leaf _ h; exact .uconst

theorem bad_leaf {o : Ops} (hG : Good2 o X) (s : St) : Leafy (Bad X s) :=
  fun u hu => hu.elim (fun h => Leafy.of_uconst hG.leaf u h.1) fun hu => hu.elim (unclosed_leaf s u)
    fun ⟨_, _, e, _⟩ => by subst e; exact ⟨by simp [argsOf], fun _ h => nomatch h⟩

/-- A fresh symbol: made by the instance, of the next number, of no stored meaning. -/
structure FreshAt (X : Ctx) (s : St) (r : SmtTerm) (d : native_String) (T : SmtType) : Prop where
  eq : r = .UConst d T
  idx : X.idx d = some s.next
  made : X.made d = true
  notClosed : d ∉ s.clauses.closed
  vis : X.hid d = false

theorem Ctx.free_of_made {d : native_String} (h : X.made d = true) : X.free d = false := by
  unfold Ctx.made at h
  split at h
  · cases hf : X.free d <;> simp_all
  · cases h

theorem HeadsOk.of_known {s : St} (hs : Inv2 X s) {e : SmtTerm} (h : Known X s e) : HeadsOk X s e := by
  intro c T rhs he hm n hn
  subst he
  have hu : Known X s (.UConst c T) := h.arg (by simp [argsOf])
  have hcl : c ∈ s.clauses.closed := by
    refine Classical.byContradiction fun hn' => hu.not (.inr (.inl ⟨by simp [argsOf], (fun _ h => by cases h), c,
      by simp [mentionsName], hm, .inl hn'⟩))
  exact hs.below c hcl n hn (Ctx.free_of_made hm)

theorem head_of_guardedSteps {mk : native_String → Bool} (gs : List (SmtTerm × SmtTerm × Tag)) :
    ∀ st ∈ guardedSteps mk gs, ∃ x ∈ gs, ∃ T rhs, x.2.1 = .eq (.UConst st.1 T) rhs := by
  unfold guardedSteps
  suffices ∀ (ys : List (SmtTerm × SmtTerm × Tag)) (acc : List (native_String × SmtTerm)), (∀ y ∈ ys, y ∈ gs) →
      (∀ st ∈ acc, ∃ x ∈ gs, ∃ T rhs, x.2.1 = .eq (.UConst st.1 T) rhs) →
      ∀ st ∈ ys.foldl (addStep mk) acc, ∃ x ∈ gs, ∃ T rhs, x.2.1 = .eq (.UConst st.1 T) rhs from
    this gs [] (fun _ h => h) (by simp)
  intro ys
  induction ys with
  | nil => intro acc _ h; exact h
  | cons y ys ih =>
    intro acc hy h
    refine ih _ (fun z hz => hy z (List.mem_cons_of_mem _ hz)) fun st hst => ?_
    rcases mem_addStep hst with hst | ⟨c, T, rhs, he, _, _, rfl⟩
    · exact h st hst
    · exact ⟨y, hy y (List.mem_cons_self ..), T, rhs, he⟩

/-- The symbols that the guarded clauses define were made before. -/
theorem Inv2.lhs_lt {s : St} (hs : Inv2 X s) {c : native_String} (hc : c ∈ s.clauses.lhs X.made) (hm : X.made c = true)
    {n : Nat} (hn : X.idx c = some n) : n < s.next := by
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hc
  obtain ⟨x, hx, T, rhs, he⟩ := head_of_guardedSteps _ st hst
  exact hs.heads x hx st.1 T rhs he hm n hn

theorem HeadsOk.of_fresh {s sf : St} {r rhs e : SmtTerm} {d : native_String} {T : SmtType} (hf : FreshAt X sf r d T)
    (hlt : sf.next < s.next) (he : e = .eq r rhs) : HeadsOk X s e := by
  intro c T' rhs' he' _ n hn
  rw [he, hf.eq] at he'; cases he'
  rw [hf.idx] at hn; cases hn; exact hlt

theorem fresh_run (o : Ops) (pfx : String) (T : SmtType) (s : St) :
    G.fresh o pfx T s = (o.fresh s.next pfx T, { s with next := s.next + 1 }) := rfl

theorem okAt_fresh {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (pfx : String) (T : SmtType)
    (hpfx : freePfx pfx = false := by decide) :
    OkAt X k s (G.fresh o pfx T)
      (fun s' r => ∃ d, FreshAt X s r d T ∧ s'.next = s.next + 1 ∧ s'.clauses = s.clauses ∧ r = o.fresh s.next pfx T) := by
  obtain ⟨d, hd, hi⟩ := hG.fresh s.next pfx T
  have hy := hs.young d _ hi (Nat.le_refl _)
  have hmk : X.made d = true := by simp [Ctx.made, hi, hs.start, hG.kind _ _ _ _ hd, hpfx, hy.1]
  rw [OkAt, fresh_run]
  refine ⟨⟨by show X.k0 ≤ s.next + 1; have := hs.start; omega, hs.ranked,
      fun d' h n hn hf => by have := hs.below d' h n hn hf; show n < s.next + 1; omega, hs.mranked,
      hs.builds, hs.reads, fun d' m hm hle => hs.young d' m hm (by show s.next ≤ m; change s.next + 1 ≤ m at hle; omega),
      hs.calls, fun x hx => (hs.heads x hx).grows (Nat.le_succ _),
      fun d h hm n hn => Nat.lt_succ_of_lt (hs.pathsLt d h hm n hn)⟩,
    grows_of_clauses (by show s.next ≤ s.next + 1; omega) rfl,
    d, ⟨hd, hi, hmk, fun h => by have := hs.below d h _ hi (by rw [hG.kind _ _ _ _ hd, hpfx]); omega, hy.2⟩,
    rfl, rfl, rfl⟩

theorem guarded_run (b e : SmtTerm) (t : Tag) (s : St) :
    G.guarded b e t s = ((), { s with clauses := { s.clauses with guarded := s.clauses.guarded ++ [(b, e, t)] } }) := rfl


/-- **A guarded clause keeps the steps ranked**, on a path whose symbols' meanings are stored, when it
mentions no symbol whose meaning isn't stored, or defines a symbol that is no blocker by what
mentions none, or is no equation, or defines the blocker of a path, of which the checker reads no step
but the path. -/
theorem okAt_guarded' {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) {g e : SmtTerm} (t : Tag)
    (hg : Free (Unclosed X s) g)
    (he : Known X s e ∨ (∃ c T rhs, e = .eq (.UConst c T) rhs ∧ (∀ T', ¬ X.isB (.UConst c T')) ∧
      (c ∈ s.clauses.closed → c ∈ s.clauses.lhs X.made) ∧ Free (Unclosed X s) rhs) ∨ ¬ EqForm X e ∨
      ∃ c T rhs, e = .eq (.UConst c T) rhs ∧ c ∈ s.clauses.pathNames)
    (hk : hiddenTag t = false → CallsKnown X s e) (hh : HeadsOk X s e) :
    OkAt X k s (G.guarded g e t)
      (fun s' _ => ∀ c T rhs, e = .eq (.UConst c T) rhs → X.made c = true → c ∈ s'.clauses.lhs X.made) := by
  rw [OkAt, guarded_run]
  have hsteps : ∀ st ∈ ({ s.clauses with guarded := s.clauses.guarded ++ [(g, e, t)] } : Clauses).steps X.made,
      st ∈ s.clauses.steps X.made ∨ ∃ c T rhs, e = .eq (.UConst c T) rhs ∧ X.made c = true ∧
        c ∉ s.clauses.lhs X.made ∧ c ∉ s.clauses.pathNames ∧ st = (c, .imp g e) := by
    intro st hst
    rw [Clauses.mem_steps] at hst
    dsimp only at hst
    simp only [guardedSteps_append] at hst
    rcases hst with h | ⟨h, hk⟩ | ⟨h, hk⟩
    · exact .inl (Clauses.mem_steps.mpr (.inl h))
    · rcases mem_addStep h with h | ⟨c, T, rhs, he', hc, hnl, rfl⟩
      · exact .inl (Clauses.mem_steps.mpr (.inr (.inl ⟨h, hk⟩)))
      · exact .inr ⟨c, T, rhs, he', hc, hnl, by simpa [Clauses.keeps, Clauses.pathNames] using hk, rfl⟩
    · exact .inl (Clauses.mem_steps.mpr (.inr (.inr ⟨h, hk⟩)))
  have hlhs : ∀ d ∈ s.clauses.lhs X.made,
      d ∈ ({ s.clauses with guarded := s.clauses.guarded ++ [(g, e, t)] } : Clauses).lhs X.made := by
    intro d hd
    simp only [Clauses.lhs, guardedSteps_append] at hd ⊢
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    exact List.mem_map_of_mem (addStep_sub hq)
  -- a symbol that the clause defines anew is none whose meaning is stored, and its step mentions only
  -- symbols whose meaning is
  have hnew : ∀ c T rhs, e = .eq (.UConst c T) rhs → X.made c = true → c ∉ s.clauses.lhs X.made →
      c ∉ s.clauses.pathNames → c ∉ s.clauses.closed ∧ Free (Unclosed X s) rhs := by
    intro c T rhs he' hc hnl hnp
    rcases he with he | ⟨c', T', rhs', he'', hnb, hcl, hr⟩ | he | ⟨c', T', rhs', he'', hp⟩
    · subst he'
      have hu : Free (Bad X s) (.UConst c T) := he.arg (by simp [argsOf])
      refine ⟨fun h => ?_, Free.mono (fun _ h => .inr (.inl h)) (he.arg (by simp [argsOf]))⟩
      by_cases hb : ∃ T', X.isB (.UConst c T')
      · obtain ⟨T', hb⟩ := hb
        exact hu.not (.inl ⟨hG.name c T' T hb, fun ⟨d, T'', e, hd⟩ => by cases e; exact hnp hd⟩)
      · exact hu.not (.inr (.inr ⟨c, T, rfl, hc, h, hnl, fun T' h' => hb ⟨T', h'⟩⟩))
    · rw [he'] at he''; cases he''
      exact ⟨fun h => hnl (hcl h), hr⟩
    · exact absurd ⟨c, T, rhs, he', hc⟩ he
    · rw [he'] at he''; cases he''
      exact absurd hp hnp
  have hst : NewSteps X.made X.hid s.clauses { s.clauses with guarded := s.clauses.guarded ++ [(g, e, t)] } := by
    intro st hst
    rcases hsteps st hst with h | ⟨c, T, rhs, rfl, hc, hnl, hnp, rfl⟩
    · exact .inl h
    · obtain ⟨hcl, hr⟩ := hnew c T rhs rfl hc hnl hnp
      refine .inr ⟨.inl hcl, fun d hd hne ho => ?_⟩
      rcases occurs_imp ho with ho | ho
      · exact seen_of_occurs hd hg ho
      · rcases occurs_eq ho with ho | ho
        · exact absurd (occurs_uconst ho) hne
        · exact seen_of_occurs hd hr ho
  have hlc : ∀ d ∈ ({ s.clauses with guarded := s.clauses.guarded ++ [(g, e, t)] } : Clauses).lhs X.made,
      d ∈ s.clauses.closed → d ∉ s.clauses.pathNames → d ∈ s.clauses.lhs X.made := by
    intro d hd hdc hdp
    simp only [Clauses.lhs, guardedSteps_append] at hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    rcases mem_addStep hq with hq | ⟨c, T, rhs, he', hc, hnl, rfl⟩
    · exact List.mem_map_of_mem hq
    · exact absurd hdc (hnew c T rhs he' hc (by simpa [Clauses.lhs] using hnl) hdp).1
  refine ⟨inv2_of_steps (s' := { s with clauses := { s.clauses with guarded := s.clauses.guarded ++ [(g, e, t)] } })
      hs (Nat.le_refl _) rfl hlhs hst (fun _ h => h) hs.builds hs.reads (fun x hx ht => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hs.calls x hx ht
        · simp only [List.mem_singleton] at hx; subst hx; exact hk ht) (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hs.heads x hx
        · simp only [List.mem_singleton] at hx; subst hx; exact hh) hs.pathsLt,
    grows_of_steps (Nat.le_refl _) rfl (List.prefix_append _ _) hlhs hlc hst (fun _ h => h), fun c T rhs he' hc => ?_⟩
  simp only [Clauses.lhs, guardedSteps_append]
  exact lhs_addStep (x := (g, e, t)) he' hc

/-- **A guarded clause keeps the steps ranked**, on a path whose symbols' meanings are stored, when it
mentions no symbol whose meaning isn't stored, or defines a symbol that is no blocker by what
mentions none, or is no equation. -/
theorem okAt_guarded {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) {g e : SmtTerm} (t : Tag)
    (hg : Free (Unclosed X s) g)
    (he : Known X s e ∨ (∃ c T rhs, e = .eq (.UConst c T) rhs ∧ (∀ T', ¬ X.isB (.UConst c T')) ∧
      (c ∈ s.clauses.closed → c ∈ s.clauses.lhs X.made) ∧ Free (Unclosed X s) rhs) ∨ ¬ EqForm X e)
    (hk : hiddenTag t = false → CallsKnown X s e) (hh : HeadsOk X s e) :
    OkAt X k s (G.guarded g e t)
      (fun s' _ => ∀ c T rhs, e = .eq (.UConst c T) rhs → X.made c = true → c ∈ s'.clauses.lhs X.made) :=
  okAt_guarded' hG hs t hg (he.imp_right fun h => h.imp_right .inl) hk hh

theorem meaning_run (l r : SmtTerm) (s : St) :
    G.meaning l r s = if l == r then ((), s) else
      ((), { s with clauses := { s.clauses with meanings := s.clauses.meanings ++ [(l, r)] } }) := by
  unfold G.meaning; split <;> rfl

theorem lt_of_not_made {d : native_String} (hd : X.made d = false) (hf : X.free d = false)
    (hr : X.res d = false) {n : Nat} (hn : X.idx d = some n) : n < X.k0 := by
  simp only [Ctx.made, hn, hf, hr, Bool.not_false, Bool.and_true, decide_eq_false_iff_not, Nat.not_le] at hd
  exact hd

/-- **Storing a meaning keeps the state**, of a symbol made before, from the number `k` on, whether or
not a step defines it. -/
theorem okAt_meaningU {k : Nat} {s : St} (hs : Inv2 X s) (l r : SmtTerm)
    (hl : ∀ d T, l = .UConst d T → X.made d = true → ∀ n, X.idx d = some n → n < s.next ∧ k ≤ n)
    (hr : Free (Unclosed X s) r) :
    OkAt X k s (G.meaning l r) (fun s' _ => (l ≠ r → ∀ d T, l = .UConst d T → d ∈ s'.clauses.closed) ∧
      (l ≠ r → s'.clauses.closed = s.clauses.closed ++ (nameOf l).toList)) := by
  rw [OkAt, meaning_run]
  by_cases he : (l == r) = true
  · simp only [he, ↓reduceIte]
    exact ⟨hs, Grows.refl k s, fun h => absurd (eq_of_beq he) h, fun h => absurd (eq_of_beq he) h⟩
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    have hc := closed_append s.clauses (l, r)
    have hnew : ∀ d ∈ (nameOf l).toList, ∃ T, l = .UConst d T := by
      intro d hd
      unfold nameOf at hd
      split at hd
      · next d' T => simp only [Option.toList_some, List.mem_singleton] at hd; exact ⟨T, by rw [hd]⟩
      · simp at hd
    have hcl : ∀ d ∈ s.clauses.closed, d ∈ (s.clauses.closed ++ (nameOf l).toList) :=
      fun d h => List.mem_append_left _ h
    have hm : ∀ d, X.made d = true → Occurs d (l, r).2 → nameOf (l, r).1 ≠ some d →
        d ∈ s.clauses.closed ∧ X.hid d = false :=
      fun d hd ho _ => seen_of_occurs hd hr ho
    refine ⟨⟨hs.start, let ⟨ρ, B, h⟩ := hs.ranked; ⟨_, _, h.meaning _ hm⟩, fun d hd n hn hf => ?_,
      hs.mranked.append _ fun d hd ho _ => mem_closed_of_occurs hd hr ho,
      fun x hx => Known.of_closed (fun d h => by dsimp only; rw [hc]; exact hcl d h) (by exact fun _ h => h)
        (by exact fun _ h => h) (hs.builds x hx),
      fun x hx => Known.of_closed (fun d h => by dsimp only; rw [hc]; exact hcl d h) (by exact fun _ h => h)
        (by exact fun _ h => h) (hs.reads x hx), hs.young,
      fun x hx ht => (hs.calls x hx ht).of_closed (fun d h => by dsimp only; rw [hc]; exact hcl d h)
        (by exact fun _ h => h) (by exact fun _ h => h), hs.heads, hs.pathsLt⟩,
      ⟨Nat.le_refl _, ⟨_, hc, fun d hd hm n hn => ?_⟩, fun _ h => h, List.prefix_refl _, fun _ h _ _ => h,
        fun ρ B h => ⟨_, _, h.meaning _ hm, Nat.le_succ _, fun d hd hh => by simp [bumpRank, hd, hh],
          fun d _ hd hh => by simp only [bumpRank, hd, false_and, ↓reduceIte]; split <;> omega⟩, fun _ h => h⟩,
        fun _ d T e => ?_, fun _ => hc⟩
    · dsimp only at hd; rw [hc] at hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hs.below d hd n hn hf
      · obtain ⟨T, e⟩ := hnew d hd
        cases hm : X.made d
        · by_cases hr : X.res d = true
          · exact Classical.byContradiction fun hlt => by
              have := (hs.young d n hn (Nat.le_of_not_lt hlt)).1; rw [hr] at this; cases this
          · have := lt_of_not_made hm hf (by simpa using hr) hn; have := hs.start; exact Nat.lt_of_lt_of_le ‹_› this
        · exact (hl d T e hm n hn).1
    · obtain ⟨T, e⟩ := hnew d hd
      exact (hl d T e hm n hn).2
    · rw [hc, e]; simp [nameOf]

/-- **Storing a meaning keeps the state**, of a symbol made before, from the number `k` on, of which a
guarded clause is a step unless it is a blocker. -/
theorem okAt_meaning {k : Nat} {s : St} (hs : Inv2 X s) (l r : SmtTerm)
    (hl : ∀ d T, l = .UConst d T → X.made d = true → (∀ n, X.idx d = some n → n < s.next ∧ k ≤ n) ∧
      ((∃ T', X.isB (.UConst d T')) ∨ d ∈ s.clauses.lhs X.made)) (hr : Free (Unclosed X s) r) :
    OkAt X k s (G.meaning l r) (fun s' _ => (l ≠ r → ∀ d T, l = .UConst d T → d ∈ s'.clauses.closed) ∧
      (l ≠ r → s'.clauses.closed = s.clauses.closed ++ (nameOf l).toList)) :=
  okAt_meaningU hs l r (fun d T e hm => (hl d T e hm).1) hr

theorem okAt_bind' {α β : Type} {k k' : Nat} {s : St} {m : G α} {f : α → G β} {Q : St → α → Prop}
    {R : St → β → Prop} (hm : OkAt X k' s m Q) (hk : k ≤ k')
    (hf : ∀ s1 a, Inv2 X s1 → Grows X k' s s1 → Q s1 a → OkAt X k s1 (f a) R) : OkAt X k s (m >>= f) R := by
  obtain ⟨h1, h2, h3⟩ := hm
  obtain ⟨h4, h5, h6⟩ := hf _ _ h1 h2 h3
  exact ⟨h4, (h2.weaken hk).trans h5, h6⟩

/-- **A path keeps the state**: the definition of a blocker made before, from the number `k` on, of
no stored meaning, on a path and under a condition that mention no symbol of no stored meaning. -/
theorem okAt_define {k : Nat} {s : St} (hs : Inv2 X s) {g id cond : SmtTerm} {b : native_String} {T : SmtType}
    (cs role : String) (he : id = .UConst b T) (hm : X.made b = true) (hnc : b ∉ s.clauses.closed)
    (hi : ∀ n, X.idx b = some n → n < s.next ∧ k ≤ n) (hB : X.isB id)
    (hg : Free (Unclosed X s) g) (hc : Free (Unclosed X s) cond) :
    OkAt X k s (G.define g id cond cs role) (fun s' _ => s'.clauses.closed = s.clauses.closed ++ [b]) := by
  unfold G.define
  have hand : Free (Unclosed X s) (andC [g, cond]) := free_andC (unclosed_leaf s) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hg
    · exact hc)
  let s1 : St := { s with clauses := { s.clauses with paths := s.clauses.paths ++ [(id, g, cond, (cs, role))] } }
  have hc1 : s1.clauses.closed = s.clauses.closed := rfl
  have hl1 : s1.clauses.lhs X.made = s.clauses.lhs X.made := rfl
  have hp1 : ∀ d ∈ s.clauses.pathNames, d ∈ s1.clauses.pathNames := fun _ h => by
    simp only [s1, Clauses.pathNames, List.filterMap_append, List.mem_append]; exact .inl h
  have h1 : OkAt X k s (G.modifyC fun c => { c with paths := c.paths ++ [(id, g, cond, (cs, role))] })
      (fun s' _ => s' = s1) := by
    rw [OkAt, modifyC_run]
    have hst : NewSteps X.made X.hid s.clauses s1.clauses := by
      intro st hst
      rw [Clauses.mem_steps] at hst
      simp only [s1, pathSteps_append, List.mem_append] at hst
      rcases hst with (hst | hst) | ⟨hst, hk⟩ | ⟨hst, hk⟩
      · exact .inl (Clauses.mem_steps.mpr (.inl hst))
      · rw [he] at hst
        simp only [nameOf, Option.map_some, Option.toList_some, List.mem_singleton] at hst
        subst hst
        refine .inr ⟨.inl hnc, fun d hd hne ho => ?_⟩
        rcases occurs_eq ho with ho | ho
        · exact absurd (occurs_uconst ho) hne
        · exact seen_of_occurs hd hand ho
      · exact .inl (Clauses.mem_steps.mpr (.inr (.inl ⟨hst, Clauses.keeps_of_sub hp1 hk⟩)))
      · exact .inl (Clauses.mem_steps.mpr (.inr (.inr ⟨hst, Clauses.keeps_of_sub hp1 hk⟩)))
    exact ⟨inv2_of_steps (s' := s1) hs (Nat.le_refl _) rfl (fun _ h => h) hst hp1 hs.builds hs.reads hs.calls hs.heads (by
      intro d hd hmd n hn
      simp only [s1, Clauses.pathNames, List.filterMap_append, List.mem_append] at hd
      rcases hd with hd | hd
      · exact hs.pathsLt d hd hmd n hn
      · simp [he, nameOf] at hd; subst hd; exact (hi n hn).1),
      grows_of_steps (s' := s1) (Nat.le_refl _) rfl (List.prefix_refl _) (fun _ h => h) (fun _ h _ _ => h) hst hp1, rfl⟩
  refine okAt_bind h1 fun s2 _ hs2 g2 e2 => ?_
  subst e2
  refine okAt_mono (okAt_meaning hs2 id _ (fun d T' e hm' => ?_) (free_unclosed_grows g2 hand)) fun s' _ h => ?_
  · rw [he] at e; cases e
    exact ⟨hi, .inl ⟨T, he ▸ hB⟩⟩
  · have hne : id ≠ andC [g, cond] := by
      intro e
      have := hand.not
      rw [← e, he] at this
      exact this (unclosed_uconst hm hnc)
    rw [h.2 hne, hc1, he]; rfl

theorem notB_fresh {o : Ops} (hG : Good2 o X) {n : Nat} {pfx : String} {T : SmtType} (hp : pfx ≠ "b")
    {d : native_String} (he : o.fresh n pfx T = .UConst d T) : ∀ T', ¬ X.isB (.UConst d T') :=
  fun T' h => hG.freshNotB n pfx T hp (he ▸ hG.name d T' T h)

/-- **A failure keeps the state**, on a path and of a condition that mention no symbol of no stored
meaning. -/
theorem okAt_failure {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (hk : k ≤ s.next)
    {g c : SmtTerm} (cs : String) (hg : Free (Unclosed X s) g) (hc : Known X s c) :
    OkAt X k s (G.failure o g c cs) (fun _ _ => True) := by
  unfold G.failure
  split
  · exact okAt_mono (okAt_guarded hG hs _ hg (.inl hc) (fun _ => CallsKnown.of_known hc) (.of_known hs hc)) fun _ _ _ => trivial
  · refine okAt_bind (okAt_fresh hG hs "fail" .Bool) fun s1 f hs1 g1 ⟨d, hf, hn, hc1, hfe⟩ => ?_
    refine okAt_bind' (okAt_modifyC (k := s1.next) hs1 rfl rfl rfl (fun _ h => .inl h)) (by rw [hn]; omega)
      fun s2 _ hs2 g2 _ => ?_
    have g12 := g1.trans (g2.weaken (by rw [hn]; omega))
    refine okAt_bind (okAt_guarded hG hs2 _ (free_unclosed_grows g12 hg)
      (.inr (.inl ⟨d, .Bool, _, by rw [hf.eq], notB_fresh hG (by decide) (hfe ▸ hf.eq),
        fun h => absurd h (g2.not_closed (hc1 ▸ hf.notClosed) hf.made hf.idx (by rw [hn]; omega)),
        free_not (unclosed_leaf s2) ((hc.grows g12).unclosed)⟩)) (fun _ => by rw [hf.eq]; exact .eqC (.not (.of_known (hc.grows g12)))) (.of_fresh hf (by have := g2.next; omega) rfl)) fun s3 _ hs3 g3 hl3 => ?_
    have hlhs := hl3 d .Bool _ (by rw [hf.eq]) hf.made
    have g13 := g12.trans g3
    refine okAt_bind (okAt_meaning hs3 f _ (fun d' T' e hm => ?_) (free_andC (unclosed_leaf s3) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact free_unclosed_grows g13 hg
      · exact free_not (unclosed_leaf s3) ((hc.grows g13).unclosed)))) fun s4 _ hs4 _ _ => okAt_defn hs4 _ _ fun _ _ _ h => by cases h
    rw [hf.eq] at e; cases e
    refine ⟨fun n' hn' => ?_, .inr hlhs⟩
    rw [hf.idx] at hn'; cases hn'
    have := g2.next; have := g3.next
    exact ⟨by omega, hk⟩

theorem known_uconst {s : St} {d : native_String} {T : SmtType} (hb : ∀ T', ¬ X.isB (.UConst d T'))
    (hc : d ∈ s.clauses.closed) (hh : X.hid d = false) (hl : X.made d = true → d ∈ s.clauses.lhs X.made) :
    Known X s (.UConst d T) :=
  free_uconst fun h => h.elim (fun h => hb T h.1) fun h => h.elim (not_unclosed_uconst fun _ => ⟨hc, hh⟩)
    fun ⟨_, _, e, hm, _, hnl, _⟩ => by cases e; exact hnl (hl hm)

/-- **A let value keeps the state.** -/
theorem okAt_letBound {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (hk : k ≤ s.next)
    {p re : SmtTerm} (hp : Free (Unclosed X s) p) (hre : Known X s re) :
    OkAt X k s (letBound o p re) (fun s' r => Known X s' r) := by
  unfold letBound
  split
  · exact okAt_pure hs hre
  · next hn =>
    refine okAt_bind (okAt_fresh hG hs "lt" (o.sortOf re)) fun s1 lt hs1 g1 ⟨d, hf, hn1, hc1, hfe⟩ => ?_
    have hnb := notB_fresh hG (by decide) (hfe ▸ hf.eq)
    refine okAt_bind (okAt_guarded hG hs1 _ (free_unclosed_grows g1 hp)
      (.inr (.inl ⟨d, _, _, by rw [hf.eq], hnb, fun h => absurd (hc1 ▸ h) hf.notClosed, (hre.grows g1).unclosed⟩)) (fun _ => by rw [hf.eq]; exact .eqC (.of_known (hre.grows g1))) (.of_fresh hf (by omega) rfl))
      fun s2 _ hs2 g2 hl2 => ?_
    refine okAt_bind (okAt_meaning hs2 lt re (fun d' T' e hm => ?_) ((hre.grows (g1.trans g2)).unclosed))
      fun s3 _ hs3 g3 h3 => ?_
    · rw [hf.eq] at e; cases e
      refine ⟨fun n' hn' => ?_, .inr (hl2 d _ _ (by rw [hf.eq]) hf.made)⟩
      rw [hf.idx] at hn'; cases hn'
      have := g2.next
      exact ⟨by omega, hk⟩
    · have hne : lt ≠ re := fun e => hn d _ (by rw [← e, hf.eq])
      rw [hf.eq] at h3 ⊢
      exact okAt_pure hs3 (known_uconst hnb (h3.1 (hf.eq ▸ hne) d _ rfl) hf.vis
        fun _ => g3.lhs _ (hl2 d _ _ (by rw [hf.eq]) hf.made))

theorem okAt_mapM {k : Nat} {f : SmtTerm → G SmtTerm} :
    ∀ {l : List SmtTerm} {s : St}, Inv2 X s → (∀ a ∈ l, Known X s a) →
      (∀ a ∈ l, ∀ s', Inv2 X s' → Grows X k s s' → OkAt X k s' (f a) (fun s'' r => Known X s'' r)) →
      OkAt X k s (l.mapM f) (fun s' rs => rs.length = l.length ∧ ∀ r ∈ rs, Known X s' r)
  | [], s, hs, _, _ => okAt_pure hs (by simp)
  | a :: l, s, hs, hl, hf => by
    rw [List.mapM_cons]
    refine okAt_bind (hf a (by simp) s hs (Grows.refl k s)) fun s1 b hs1 g1 hb => ?_
    refine okAt_bind (okAt_mapM hs1 (fun a' ha' => (hl a' (by simp [ha'])).grows g1)
      fun a' ha' s' hs' g' => hf a' (by simp [ha']) s' hs' (g1.trans g')) fun s2 bs hs2 g2 hbs => ?_
    refine okAt_pure hs2 ⟨by simp [hbs.1], fun r hr => ?_⟩
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb.grows g2
    · exact hbs.2 r hr

theorem okAt_mapMα {α : Type} {k : Nat} {f : α → G SmtTerm} :
    ∀ {l : List α} {s : St}, Inv2 X s →
      (∀ a ∈ l, ∀ s', Inv2 X s' → Grows X k s s' → OkAt X k s' (f a) (fun s'' r => Known X s'' r)) →
      OkAt X k s (l.mapM f) (fun s' rs => ∀ r ∈ rs, Known X s' r)
  | [], s, hs, _ => okAt_pure hs (by simp)
  | a :: l, s, hs, hf => by
    rw [List.mapM_cons]
    refine okAt_bind (hf a (by simp) s hs (Grows.refl k s)) fun s1 b hs1 g1 hb => ?_
    refine okAt_bind (okAt_mapMα hs1 fun a' ha' s' hs' g' => hf a' (by simp [ha']) s' hs' (g1.trans g'))
      fun s2 bs hs2 g2 hbs => ?_
    refine okAt_pure hs2 fun r hr => ?_
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb.grows g2
    · exact hbs r hr

/-- A quantifier over a term that mentions no symbol of no stored meaning mentions none either. -/
theorem free_unclosed_forall {s : St} {x : native_String} {T : SmtType} {b : SmtTerm}
    (hb : Free (Unclosed X s) b) : Free (Unclosed X s) (.forall x T b) := by
  have hn : ¬ Unclosed X s (.forall x T b) := fun ⟨_, _, d, hn, hm, hc⟩ => by
    have := seen_of_occurs hm hb (by simpa [Occurs, mentionsName] using hn)
    rcases hc with hc | hc
    · exact hc this.1
    · rw [this.2] at hc; cases hc
  refine ⟨hn, by simp [argsOf], fun c hc => ?_⟩
  simp only [bodiesOf, List.mem_singleton] at hc; subst hc; exact hb

theorem free_unclosed_mkForall {s : St} {b : SmtTerm} (hb : Free (Unclosed X s) b) :
    ∀ vs : List (native_String × SmtType), Free (Unclosed X s) (mkForall vs b)
  | [] => hb
  | (x, T) :: vs => by
    simp only [mkForall, List.foldr_cons]
    exact free_unclosed_forall (free_unclosed_mkForall hb vs)

/-- **The other operators keep the state**, when their arguments do. -/
theorem okAt_recOp {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s) {r : SmtTerm → G SmtTerm} {p : SmtTerm}
    {fs : List SmtTerm} {e : SmtTerm} (hp : Free (Unclosed X s) p) (he : Known X s e)
    (hr : ∀ a ∈ argsOf e, ∀ s', Inv2 X s' → Grows X s.next s s' → OkAt X s.next s' (r a) (fun s'' r => Known X s'' r)) :
    OkAt X s.next s (recOp o r p fs e) (fun s' r => Known X s' r) := by
  unfold recOp mapArgsM
  refine okAt_bind (okAt_bind (okAt_mapM hs (fun a ha => he.arg ha) hr) fun s1 as hs1 g1 has =>
    okAt_pure (Q := fun s' res => Known X s' res) hs1 (free_withArgsOf (bad_leaf hG s1) (he.grows g1) has.2 has.1))
    fun s1 res hs1 g1 hres => ?_
  split
  · split
    · exact okAt_pure hs1 hres
    · split
      · next g' hg' =>
        have hk := g1.next
        exact okAt_bind (okAt_failure hG hs1 hk _ (free_unclosed_grows g1 hp)
          (hG.guard _ (bad_leaf hG s1) _ _ hg' hres)) fun s2 _ hs2 g2 _ => okAt_pure hs2 (hres.grows g2)
      · exact okAt_pure hs1 hres
  · exact okAt_pure hs1 hres

/-- **A fresh symbol defined on a path keeps the state**: the symbol, defined as `rhs` on the path `p`
and of the meaning `re`, both known, is known after. -/
theorem okAt_defineFresh {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (hk : k ≤ s.next)
    {pfx : String} {T : SmtType} {p rhs re : SmtTerm} {t : Tag} (hpfx : pfx ≠ "b")
    (hp : Free (Unclosed X s) p) (hrhs : Known X s rhs) (hre : Known X s re) {β : Type}
    {f : SmtTerm → G β} {R : St → β → Prop}
    (hf : ∀ s' v, Inv2 X s' → Grows X k s s' → Known X s' v → OkAt X k s' (f v) R)
    (hfr : freePfx pfx = false := by decide) :
    OkAt X k s (G.fresh o pfx T >>= fun v => G.guarded p (.eq v rhs) t >>= fun _ =>
      G.meaning v re >>= fun _ => f v) R := by
  refine okAt_bind (okAt_fresh hG hs pfx T hfr) fun s2 v hs2 g2 ⟨d, hf', hn2, hc2, hfe⟩ => ?_
  have hnb := notB_fresh hG hpfx (hfe ▸ hf'.eq)
  refine okAt_bind (okAt_guarded hG hs2 _ (free_unclosed_grows g2 hp)
    (.inr (.inl ⟨d, _, _, by rw [hf'.eq], hnb, fun h => absurd (hc2 ▸ h) hf'.notClosed,
      (Known.grows g2 hrhs).unclosed⟩)) (fun _ => by rw [hf'.eq]; exact .eqC (.of_known (Known.grows g2 hrhs))) (.of_fresh hf' (by omega) rfl)) fun s3 _ hs3 g3 hl3 => ?_
  refine okAt_bind (okAt_meaning hs3 v re (fun d' T' e hm => ?_) (Known.grows (g2.trans g3) hre).unclosed)
    fun s4 _ hs4 g4 h4 => ?_
  · rw [hf'.eq] at e; cases e
    refine ⟨fun n' hn' => ?_, .inr (hl3 d _ _ (by rw [hf'.eq]) hf'.made)⟩
    rw [hf'.idx] at hn'; cases hn'
    have := g3.next
    exact ⟨by omega, hk⟩
  have hne : v ≠ re := fun h => by
    have hk : Known X s v := h ▸ hre
    rw [hf'.eq] at hk
    obtain ⟨hk, _⟩ := hk
    exact hk (.inr (.inl ⟨by simp [argsOf], (fun b h => by cases h), d, by simp [mentionsName], hf'.made, .inl hf'.notClosed⟩))
  have hv : Known X s4 v := by
    rw [hf'.eq] at h4 ⊢
    exact known_uconst hnb (h4.1 (hf'.eq ▸ hne) d _ rfl) hf'.vis fun _ => g4.lhs _ (hl3 d _ _ (by rw [hf'.eq]) hf'.made)
  exact hf s4 v hs4 ((g2.trans g3).trans g4) hv

/-- `okAt_defineFresh`, of a definition and a meaning that may mention blockers. -/
theorem okAt_defineFreshU {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (hk : k ≤ s.next)
    {pfx : String} {T : SmtType} {p rhs re : SmtTerm} {t : Tag} (hpfx : pfx ≠ "b")
    (hp : Free (Unclosed X s) p) (hrhs : Free (Unclosed X s) rhs) (hre : Free (Unclosed X s) re)
    (hrk : hiddenTag t = false → CallsKnown X s rhs) {β : Type}
    {f : SmtTerm → G β} {R : St → β → Prop}
    (hf : ∀ s' v, Inv2 X s' → Grows X k s s' → Known X s' v → OkAt X k s' (f v) R)
    (hfr : freePfx pfx = false := by decide) :
    OkAt X k s (G.fresh o pfx T >>= fun v => G.guarded p (.eq v rhs) t >>= fun _ =>
      G.meaning v re >>= fun _ => f v) R := by
  refine okAt_bind (okAt_fresh hG hs pfx T hfr) fun s2 v hs2 g2 ⟨d, hf', hn2, hc2, hfe⟩ => ?_
  have hnb := notB_fresh hG hpfx (hfe ▸ hf'.eq)
  refine okAt_bind (okAt_guarded hG hs2 _ (free_unclosed_grows g2 hp)
    (.inr (.inl ⟨d, _, _, by rw [hf'.eq], hnb, fun h => absurd (hc2 ▸ h) hf'.notClosed,
      free_unclosed_grows g2 hrhs⟩)) (fun h => by rw [hf'.eq]; exact .eqC ((hrk h).grows g2)) (.of_fresh hf' (by omega) rfl)) fun s3 _ hs3 g3 hl3 => ?_
  refine okAt_bind (okAt_meaning hs3 v re (fun d' T' e hm => ?_) (free_unclosed_grows (g2.trans g3) hre))
    fun s4 _ hs4 g4 h4 => ?_
  · rw [hf'.eq] at e; cases e
    refine ⟨fun n' hn' => ?_, .inr (hl3 d _ _ (by rw [hf'.eq]) hf'.made)⟩
    rw [hf'.idx] at hn'; cases hn'
    have := g3.next
    exact ⟨by omega, hk⟩
  have hne : v ≠ re := fun h => by
    have hk : Free (Unclosed X s) v := h ▸ hre
    rw [hf'.eq] at hk
    exact hk.not ⟨by simp [argsOf], (fun b h => by cases h), d, by simp [mentionsName], hf'.made, .inl hf'.notClosed⟩
  have hv : Known X s4 v := by
    rw [hf'.eq] at h4 ⊢
    exact known_uconst hnb (h4.1 (hf'.eq ▸ hne) d _ rfl) hf'.vis fun _ => g4.lhs _ (hl3 d _ _ (by rw [hf'.eq]) hf'.made)
  exact hf s4 v hs4 ((g2.trans g3).trans g4) hv

theorem okAt_noteBuild {k : Nat} {s : St} (hs : Inv2 X s) (cls : Option SmtTerm) (v : SmtTerm) {res : SmtTerm}
    (hr : Known X s res) : OkAt X k s (G.noteBuild cls v res) (fun _ _ => True) := by
  unfold G.noteBuild
  split
  · refine ⟨⟨hs.start, hs.ranked, hs.below, hs.mranked, fun x hx => ?_, hs.reads, hs.young, hs.calls, hs.heads, hs.pathsLt⟩,
      grows_of_clauses (Nat.le_refl _) rfl, trivial⟩
    change x ∈ s.builds ++ [(v, res)] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hs.builds x hx
    · exact hr
  · exact okAt_pure hs trivial

theorem okAt_noteRead {k : Nat} {s : St} (hs : Inv2 X s) (p re : SmtTerm) {rep : SmtTerm}
    (hr : Known X s rep) : OkAt X k s (G.noteRead p re rep) (fun _ _ => True) := by
  refine ⟨⟨hs.start, hs.ranked, hs.below, hs.mranked, hs.builds, fun x hx => ?_, hs.young, hs.calls, hs.heads, hs.pathsLt⟩,
    grows_of_clauses (Nat.le_refl _) rfl, trivial⟩
  change x ∈ s.reads ++ [((p, re), rep)] at hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hs.reads x hx
  · exact hr

theorem okAt_get {k : Nat} {s : St} (hs : Inv2 X s) : OkAt X k s (get : G St) (fun s' st => st = s') :=
  ⟨hs, Grows.refl k s, rfl⟩

theorem okAt_get_bind {α : Type} {k : Nat} {s : St} {f : St → G α} {R : St → α → Prop} (h : OkAt X k s (f s) R) :
    OkAt X k s (get >>= f) R := h

theorem inv2_clear {s : St} (hs : Inv2 X s) : Inv2 X { s with builds := [], reads := [] } :=
  ⟨hs.start, hs.ranked, hs.below, hs.mranked, (fun _ h => by cases h), (fun _ h => by cases h), hs.young, hs.calls, hs.heads, hs.pathsLt⟩

theorem own_run {α : Type} (m : G α) (s : St) : G.own m s =
    ((m { s with builds := [], reads := [] }).1,
      { (m { s with builds := [], reads := [] }).2 with builds := s.builds, reads := s.reads }) := rfl

/-- **Clauses of a builder of their own keep the state**, when they do from the state with no
construction or read of quotients. -/
theorem okAt_own {k : Nat} {s : St} (hs : Inv2 X s) {m : G SmtTerm}
    (hm : OkAt X k { s with builds := [], reads := [] } m (fun s' r => Known X s' r)) :
    OkAt X k s (G.own m) (fun s' r => Known X s' r) := by
  obtain ⟨hi, hg, hq⟩ := hm
  rw [OkAt, own_run]
  have hcl : ∀ d ∈ s.clauses.closed, d ∈ (m { s with builds := [], reads := [] }).2.clauses.closed :=
    fun d h => hg.mem_closed h
  exact ⟨⟨hi.start, hi.ranked, hi.below, hi.mranked,
    fun x hx => Known.of_closed hcl hg.lhs hg.paths (hs.builds x hx),
    fun x hx => Known.of_closed hcl hg.lhs hg.paths (hs.reads x hx), hi.young, hi.calls, hi.heads, hi.pathsLt⟩,
    ⟨hg.next, hg.closed, hg.lhs, hg.guarded, hg.lhsClosed, hg.rank, hg.paths⟩,
    Known.of_closed (by exact fun _ h => h) (by exact fun _ h => h) (by exact fun _ h => h) hq⟩

/-- **A read of a representative keeps the state.** -/
theorem okAt_quotRep {o : Ops} (hG : Good2 o X) {k : Nat} {s : St} (hs : Inv2 X s) (hk : k ≤ s.next)
    {p re : SmtTerm} (hp : Free (Unclosed X s) p) (hre : Known X s re) :
    OkAt X k s (quotRep o p re) (fun s' r => Known X s' r) := by
  unfold quotRep
  refine okAt_bind (okAt_get hs) fun s1 st hs1 g1 hst => ?_
  subst hst
  split
  · next rr h => obtain ⟨_, h⟩ := mem_of_lookup h; exact okAt_pure hs1 (hs1.builds _ h)
  · split
    · next rep h => obtain ⟨_, h⟩ := mem_of_lookup h; exact okAt_pure hs1 (hs1.reads _ h)
    · have hre1 := Known.grows g1 hre
      refine okAt_defineFresh hG hs1 (Nat.le_trans hk g1.next) (by decide)
        (free_unclosed_grows g1 hp) hre1 hre1 fun s2 rep hs2 g2 hrep => ?_
      have hre2 := Known.grows g2 hre1
      refine okAt_bind (Q := fun _ _ => True) ?_ fun s3 _ hs3 g3 _ =>
        okAt_bind (okAt_noteRead hs3 p re (Known.grows g3 hrep)) fun s4 _ hs4 g4 _ =>
          okAt_pure hs4 (Known.grows (g3.trans g4) hrep)
      unfold G.readValue
      split
      · exact okAt_pure hs2 trivial
      · exact okAt_defineFresh hG hs2 (Nat.le_trans (Nat.le_trans hk g1.next) g2.next) (by decide)
          (free_unclosed_grows (g1.trans g2) hp) hre2 hre2 fun s3 _ hs3 _ _ => okAt_pure hs3 trivial

/-- **The constructions with an invariant keep the state**, when their arguments and `r` do. -/
theorem okAt_recCons {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s) {r : SmtTerm → G SmtTerm}
    {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm} (hp : Free (Unclosed X s) p) (he : Known X s e)
    (hr : ∀ a s', Inv2 X s' → Grows X s.next s s' → Known X s' a →
      OkAt X s.next s' (r a) (fun s'' r => Known X s'' r)) :
    OkAt X s.next s (recCons o r p fs e) (fun s' r => Known X s' r) := by
  unfold recCons mapArgsM
  refine okAt_bind (okAt_bind (okAt_mapM hs (fun a ha => he.arg ha)
    fun a ha s' hs' g' => hr a s' hs' g' (Known.grows g' (he.arg ha))) fun s1 as hs1 g1 has =>
    okAt_pure (Q := fun s' res => Known X s' res) hs1 (free_withArgsOf (bad_leaf hG s1) (he.grows g1) has.2 has.1))
    fun s1 res hs1 g1 hres => ?_
  have hcls : Known X s1 ((o.classOf res).getD res) := by
    cases hc : o.classOf res with
    | none => exact hres
    | some c => exact hG.cls _ (bad_leaf hG s1) _ _ hc hres
  refine okAt_defineFresh hG hs1 g1.next (by split <;> decide) (free_unclosed_grows g1 hp) hcls hres
    (fun s4 v hs4 g14' hv => ?_) (by split <;> decide)
  have g14 := g1.trans g14'
  refine okAt_bind (okAt_noteBuild hs4 _ v (Known.grows g14' hres)) fun s5 _ hs5 g5 _ => ?_
  have hv5 := Known.grows g5 hv
  have g15 := g14.trans g5
  split
  · split
    · exact okAt_pure hs5 hv5
    · split
      · next i hi =>
        refine okAt_bind (hr i s5 hs5 g15 (hG.inv _ (bad_leaf hG s5) _ _ _ hi
          (Known.grows (g14'.trans g5) hres) hv5)) fun s6 c hs6 g6 hc => ?_
        exact okAt_bind (okAt_failure hG hs6 (g15.trans g6).next _
          (free_unclosed_grows (g15.trans g6) hp) hc) fun s7 _ hs7 g7 _ =>
          okAt_pure hs7 (Known.grows (g6.trans g7) hv5)
      · exact okAt_pure hs5 hv5
  · exact okAt_pure hs5 hv5

theorem not_eqForm_imp {a b : SmtTerm} : ¬ EqForm X (.imp a b) := fun ⟨_, _, _, h, _⟩ => by cases h

theorem shortAnd_imp (a : native_String) (A : SmtType) (c : native_String) (C : SmtType) :
    impliesC 1000 (notC (.UConst a A)) (notC (.UConst c C)) = .imp (.not (.UConst a A)) (.not (.UConst c C)) := rfl

theorem shortOr_imp (a : native_String) (A : SmtType) (c : native_String) (C : SmtType) :
    impliesC 1000 (notC (.UConst a A)) (.UConst c C) = .imp (.not (.UConst a A)) (.UConst c C) := rfl

theorem free_closed_uconst {s : St} {d : native_String} {T : SmtType} (hh : X.hid d = false)
    (hc : d ∈ s.clauses.closed) : Free (Unclosed X s) (.UConst d T) :=
  free_uconst (not_unclosed_uconst fun _ => ⟨hc, hh⟩)

/-- The symbol `r` of a conjunction or a disjunction: a constant of no blocker. -/
def Result (X : Ctx) (s : St) (r : SmtTerm) : Prop := ∃ d T, r = .UConst d T ∧ (∀ T', ¬ X.isB (.UConst d T')) ∧
  X.made d = true ∧ d ∉ s.clauses.closed ∧ ∃ n, X.idx d = some n ∧ n < s.next

theorem Result.grows {s s' : St} {r : SmtTerm} (h : Result X s r) (g : Grows X s.next s s') : Result X s' r :=
  let ⟨d, T, e, hb, hm, hc, n, hi, hn⟩ := h
  ⟨d, T, e, hb, hm, g.not_closed hc hm hi hn, n, hi, Nat.lt_of_lt_of_le hn g.next⟩

theorem Result.heads {s : St} {r rhs e : SmtTerm} (h : Result X s r) (he : e = .eq r rhs) : HeadsOk X s e := by
  intro c T' rhs' he' _ n hn
  obtain ⟨d, T, e', _, _, _, m, hm, hlt⟩ := h
  rw [he, e'] at he'; cases he'
  rw [hm] at hn; cases hn; exact hlt

theorem Result.notClosed {s : St} {r : SmtTerm} (h : Result X s r) {d : native_String} {T : SmtType}
    (e : r = .UConst d T) : d ∈ s.clauses.closed → d ∈ s.clauses.lhs X.made := by
  obtain ⟨d', T', e', _, _, hc, _⟩ := h
  rw [e] at e'; cases e'
  exact fun h => absurd h hc

/-- The symbol `r` is defined by a guarded clause. -/
def Defined (X : Ctx) (s : St) (r : SmtTerm) : Prop := ∀ d T, r = .UConst d T → X.made d = true → d ∈ s.clauses.lhs X.made

theorem Defined.grows {k : Nat} {s s' : St} {r : SmtTerm} (h : Defined X s r) (g : Grows X k s s') : Defined X s' r :=
  fun d T e hm => g.lhs d (h d T e hm)

set_option linter.unusedTactic false in
/-- **A failure literal left free on its path keeps the state**: defined as its meaning, the failure of
the condition on the path. -/
theorem okAt_freeFail {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s) {p c : SmtTerm}
    (hp : Free (Unclosed X s) p) (hc : Known X s c) {β : Type} {f : SmtTerm → G β} {R : St → β → Prop}
    (hf : ∀ s' v, Inv2 X s' → Grows X s.next s s' → Known X s' v → OkAt X s.next s' (f v) R) :
    OkAt X s.next s (G.fresh o "fail" .Bool >>= fun v => G.guarded p (.eq v (andC [p, .not c])) meantTag >>= fun _ =>
      G.meaning v (andC [p, .not c]) >>= fun _ => G.noteFailure v >>= fun _ =>
      G.defn (.imp v p) ("assume", "failure-path") >>= fun _ => f v) R := by
  have hm0 : Free (Unclosed X s) (andC [p, .not c]) := free_andC (unclosed_leaf s) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact free_not (unclosed_leaf s) hc.unclosed)
  exact okAt_defineFreshU hG hs (Nat.le_refl _) (by decide) hp hm0 hm0 (fun h => absurd h (by decide)) fun s1 v hs1 g1 hv =>
    okAt_bind (okAt_modifyC hs1 rfl rfl rfl (fun _ h => .inl h)) fun s2 _ hs2 g2 _ => okAt_bind (okAt_defn hs2 _ _ fun _ _ _ h => by cases h) fun s3 _ hs3 g3 _ =>
    hf s3 v hs3 ((g1.trans g2).trans g3) (hv.grows (g2.trans g3))

/-- **A quantifier keeps the state**, when what its conjuncts without variables are does: its literals
are defined as their meanings. -/
theorem okAt_recForall {o : Ops} (hG : Good2 o X) {s : St} (hs : Inv2 X s)
    {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm} {p e : SmtTerm} {pol : Option Bool}
    (hp : Free (Unclosed X s) p) (he : Known X s e)
    (hr : ∀ p' a pol' s', Inv2 X s' → Grows X s.next s s' → Free (Unclosed X s') p' → Known X s' a →
      OkAt X s.next s' (r p' a pol') (fun s'' r => Known X s'' r)) :
    OkAt X s.next s (recForall o r p e pol) (fun s' r => Known X s' r) := by
  unfold recForall
  obtain ⟨hasm, hq⟩ := hG.lift _ (bad_leaf hG s) e he
  generalize o.liftAsm e = lq at hasm hq
  obtain ⟨asms, q⟩ := lq
  dsimp only at hasm hq ⊢
  refine okAt_bind (okAt_mapM hs hasm fun a ha s' hs' g' =>
    hr p a _ s' hs' g' (free_unclosed_grows g' hp) (Known.grows g' (hasm a ha))) fun s1 _ hs1 g1 _ => ?_
  generalize hvb : forallVars q = vb
  obtain ⟨vs, b⟩ := vb
  have hb : Known X s b := by have := free_forallVars _ hq; rw [hvb] at this; exact this
  dsimp only
  refine okAt_bind (okAt_mapMα hs1 fun x hx s' hs' g' => ?_) fun s2 res hs2 _ hres =>
    okAt_pure hs2 (free_andC (bad_leaf hG s2) hres)
  obtain ⟨c, args⟩ := x
  have g0 := g1.trans g'
  have hc : Known X s' c := Known.grows g0 (free_forallConjuncts (bad_leaf hG s) hb _ hx)
  have hp' := free_unclosed_grows g0 hp
  have hfa : Free (Unclosed X s') (mkForall args c) := free_unclosed_mkForall hc.unclosed args
  have hk := g0.next
  dsimp only
  split
  · exact hr p c pol s' hs' g0 hp' hc
  · split
    · exact okAt_bind (okAt_modifyC hs' rfl rfl rfl (fun _ h => .inl h)) fun s3 _ hs3 _ _ => okAt_pure hs3 (free_bool (bad_leaf hG s3) true)
    · exact okAt_defineFreshU hG hs' hk (by decide) hp' hfa hfa (fun h => absurd h (by decide)) fun s3 v hs3 _ hv =>
        okAt_bind (okAt_modifyC hs3 rfl rfl rfl (fun _ h => .inl h)) fun s4 _ hs4 g4 _ => okAt_pure hs4 (hv.grows g4)
    · exact okAt_defineFreshU hG hs' hk (by decide) hp' hfa hfa (fun h => absurd h (by decide)) fun s3 v hs3 _ hv =>
        okAt_bind (okAt_fresh hG hs3 _ _) fun s4 ni hs4 g4 ⟨d, hfa, _, hcl, _⟩ => by
        rw [hfa.eq]
        exact okAt_bind (okAt_defnEq hs4 _ (by rw [hcl]; exact hfa.notClosed) (hv.grows g4).unclosed) fun s5 _ hs5 g5 _ =>
        okAt_bind (okAt_modifyC hs5 rfl rfl rfl (fun _ h => .inl h)) fun s6 _ hs6 g6 _ =>
        okAt_bind (okAt_modifyC hs6 rfl rfl rfl (fun _ h => .inl h)) fun s7 _ hs7 g7 _ =>
        okAt_pure hs7 (hv.grows (((g4.trans g5).trans g6).trans g7))

/-- **The generator ranks its steps**: on a path whose symbols' meanings are stored, of an expression
that mentions no blocker and no symbol of no stored meaning, what each case gives mentions none
either, and it keeps the steps ranked. -/
def LevelsAt (o : Ops) (X : Ctx) (n : Nat) : Prop :=
    (∀ p fs e pol s, Inv2 X s → Free (Unclosed X s) p → Known X s e →
      OkAt X s.next s (rec o n p fs e pol) (fun s' r => Known X s' r)) ∧
    (∀ p fs ms b pol s, Inv2 X s → Free (Unclosed X s) p → (∀ m ∈ ms, Known X s m) → Known X s b →
      OkAt X s.next s (recLets o n p fs ms b pol) (fun s' r => Known X s' r)) ∧
    (∀ p fs ps pol s, Inv2 X s → Free (Unclosed X s) p → (∀ x ∈ ps, Known X s x) →
      OkAt X s.next s (recAnd o n p fs ps pol) (fun s' r => Known X s' r)) ∧
    (∀ r p fs xs pol s, Inv2 X s → Free (Unclosed X s) p → (∀ x ∈ xs, Known X s x) → Result X s r →
      OkAt X s.next s (andChain o n r p fs xs pol) (fun s' res => Known X s' res ∧ Defined X s' r)) ∧
    (∀ p fs ps pol s, Inv2 X s → Free (Unclosed X s) p → (∀ x ∈ ps, Known X s x) →
      OkAt X s.next s (recOr o n p fs ps pol) (fun s' r => Known X s' r)) ∧
    (∀ r p fs xs pol s, Inv2 X s → Free (Unclosed X s) p → (∀ x ∈ xs, Known X s x) → Result X s r →
      OkAt X s.next s (orChain o n r p fs xs pol) (fun s' res => Known X s' res ∧ Defined X s' r))

set_option maxHeartbeats 1000000 in
set_option linter.unusedTactic false in
/-- `ok_levels`, in every context (the merge of calls runs `rec` in contexts of its own). -/
theorem ok_levels_all {o : Ops} : ∀ (n : Nat) (X : Ctx), Good2 o X → LevelsAt o X n
  | 0, X, hG => by
    unfold LevelsAt
    have hL := bad_leaf hG
    refine ⟨fun p fs e pol s hs _ he => ?_, fun p fs ms b pol s hs _ _ hb => ?_, fun p fs ps pol s hs _ hps => ?_,
      fun r p fs xs pol s hs hp hxs hr => ?_, fun p fs ps pol s hs _ hps => ?_, fun r p fs xs pol s hs hp hxs hr => ?_⟩
    · rw [rec]; exact okAt_bind (okAt_outside hs e) fun s1 _ hs1 g1 _ => okAt_pure hs1 (he.grows g1)
    · rw [recLets]; exact okAt_bind (okAt_outside hs b) fun s1 _ hs1 g1 _ => okAt_pure hs1 (hb.grows g1)
    · rw [recAnd]
      exact okAt_bind (okAt_outside hs _) fun s1 _ hs1 g1 _ =>
        okAt_pure hs1 (free_andOf (hL s1) fun x hx => (hps x hx).grows g1)
    · rw [andChain]
      have hrs := hr
      obtain ⟨d, T, rfl, hnb, -⟩ := hr
      exact okAt_bind (okAt_guarded hG hs _ hp (.inr (.inl ⟨d, T, _, rfl, hnb, hrs.notClosed rfl,
        Known.unclosed (free_andOf (hL s) hxs)⟩)) (fun _ => .eqC (.of_known (free_andOf (hL s) hxs))) (hrs.heads rfl)) fun s1 _ hs1 g1 hl1 =>
        okAt_pure hs1 ⟨free_andOf (hL s1) fun x hx => (hxs x hx).grows g1, fun d' T' e hm => hl1 d' T' _ (by rw [e]) hm⟩
    · rw [recOr]
      exact okAt_bind (okAt_outside hs _) fun s1 _ hs1 g1 _ =>
        okAt_pure hs1 (free_orOf (hL s1) fun x hx => (hps x hx).grows g1)
    · rw [orChain]
      have hrs := hr
      obtain ⟨d, T, rfl, hnb, -⟩ := hr
      exact okAt_bind (okAt_guarded hG hs _ hp (.inr (.inl ⟨d, T, _, rfl, hnb, hrs.notClosed rfl,
        Known.unclosed (free_orOf (hL s) hxs)⟩)) (fun _ => .eqC (.of_known (free_orOf (hL s) hxs))) (hrs.heads rfl)) fun s1 _ hs1 g1 hl1 =>
        okAt_pure hs1 ⟨free_orOf (hL s1) fun x hx => (hxs x hx).grows g1, fun d' T' e hm => hl1 d' T' _ (by rw [e]) hm⟩
  | n + 1, X, hG => by
    unfold LevelsAt
    have hIH : ∀ X', Good2 o X' → LevelsAt o X' n := fun X' hG' => ok_levels_all n X' hG'
    obtain ⟨hrec, hlets, hand, hachain, hor, hochain⟩ := ok_levels_all n X hG
    have hL := bad_leaf hG
    -- a call of the generator on a later state, whose frame starts at `k`
    have sub : ∀ {α : Type} {k : Nat} {s : St} {m : G α} {Q : St → α → Prop}, OkAt X s.next s m Q → k ≤ s.next →
        OkAt X k s m Q := fun h hk => okAt_weaken h hk
    refine ⟨fun p fs e pol s hs hp he => ?_, fun p fs ms b pol s hs hp hms hb => ?_, fun p fs ps pol s hs hp hps => ?_,
      fun r p fs xs pol s hs hp hxs hr => ?_, fun p fs ps pol s hs hp hps => ?_, fun r p fs xs pol s hs hp hxs hr => ?_⟩
    · unfold rec
      by_cases hsp : o.special e = true
      · simp only [hsp, ↓reduceIte]
        exact okAt_bind (okAt_outside hs e) fun s1 _ hs1 g1 _ => okAt_pure hs1 (he.grows g1)
      simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        obtain ⟨hc, hb⟩ := free_assumeOf hab he
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]
          exact okAt_bind (okAt_outside hs e) fun s1 _ hs1 g1 _ => okAt_pure hs1 (he.grows g1)
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · refine okAt_freeFail hG hs hp hc fun s3 f hs3 g3 hf => ?_
            refine okAt_bind (okAt_fresh hG hs3 "b" .Bool) fun s4 h hs4 g4 ⟨d, fh, nh, ch, eh⟩ => ?_
            refine okAt_bind (okAt_define hs4 _ _ fh.eq fh.made (by rw [ch]; exact fh.notClosed)
              (fun n' hn => by rw [fh.idx] at hn; cases hn; have := g3.next; exact ⟨by omega, by omega⟩)
              (eh ▸ hG.freshB _) (free_unclosed_grows (g3.trans g4) hp)
              (free_not (unclosed_leaf s4) (hf.grows g4).unclosed)) fun s5 _ hs5 g5 h5 => ?_
            have hh : Free (Unclosed X s5) h := by rw [fh.eq]; refine free_closed_uconst fh.vis ?_; rw [h5]; simp
            have g05 := (g3.trans g4).trans g5
            refine okAt_bind (sub (hrec h fs c _ s5 hs5 hh (Known.grows g05 hc)) g05.next) fun s6 c' hs6 g6 hc' => ?_
            refine okAt_bind (okAt_guarded hG hs6 _ (free_unclosed_grows g6 hh) (.inl hc') (fun _ => CallsKnown.of_known hc') (.of_known hs6 hc')) fun s7 _ hs7 g7 _ => ?_
            have g07 := (g05.trans g6).trans g7
            exact sub (hrec p fs b pol s7 hs7 (free_unclosed_grows g07 hp) (Known.grows g07 hb)) g07.next
          · split
            · refine okAt_bind (hrec p fs c _ s hs hp hc) fun s1 c' hs1 g1 hc' => ?_
              refine okAt_bind (okAt_failure hG hs1 g1.next _ (free_unclosed_grows g1 hp) hc') fun s2 _ hs2 g2 _ => ?_
              have g12 := g1.trans g2
              exact sub (hrec p fs b pol s2 hs2 (free_unclosed_grows g12 hp) (Known.grows g12 hb)) g12.next
            · refine okAt_freeFail hG hs hp hc fun s3 f hs3 g3 hf => ?_
              refine okAt_bind (okAt_fresh hG hs3 "b" .Bool) fun s4 h hs4 g4 ⟨d, fh, nh, ch, eh⟩ => ?_
              refine okAt_bind (okAt_fresh hG hs4 "b" .Bool) fun s4' l hs4' g4' ⟨d', fl, nl, cl, el⟩ => ?_
              have g34 := g4.trans g4'
              refine okAt_bind (okAt_define hs4' _ _ fh.eq fh.made (by rw [cl, ch]; exact fh.notClosed)
                (fun n' hn => by rw [fh.idx] at hn; cases hn; have := g3.next; exact ⟨by omega, by omega⟩)
                (eh ▸ hG.freshB _) (free_unclosed_grows (g3.trans g34) hp)
                (free_not (unclosed_leaf s4') (hf.grows g34).unclosed)) fun s5 _ hs5 g5 h5 => ?_
              have hdl : d' ≠ d := fun e => by
                have := fh.idx; rw [← e, fl.idx, nh] at this; have := Option.some.inj this; omega
              refine okAt_bind (okAt_define hs5 _ _ fl.eq fl.made (by
                  rw [h5, cl]; intro hm
                  rcases List.mem_append.mp hm with hm | hm
                  · exact fl.notClosed hm
                  · exact hdl (List.mem_singleton.mp hm))
                (fun n' hn => by rw [fl.idx] at hn; cases hn; have := g3.next; have := g5.next; exact ⟨by omega, by omega⟩)
                (el ▸ hG.freshB _) (free_unclosed_grows ((g3.trans g34).trans g5) hp)
                ((hf.grows (g34.trans g5)).unclosed)) fun s6 _ hs6 g6 h6 => ?_
              have hh : Free (Unclosed X s6) h := by rw [fh.eq]; refine free_closed_uconst fh.vis ?_; rw [h6, h5]; simp
              have hl : Free (Unclosed X s6) l := by rw [fl.eq]; refine free_closed_uconst fl.vis ?_; rw [h6]; simp
              have g06 := ((g3.trans g34).trans g5).trans g6
              refine okAt_bind (sub (hrec h fs c _ s6 hs6 hh (Known.grows g06 hc)) g06.next) fun s7 c' hs7 g7 hc' => ?_
              refine okAt_bind (okAt_guarded hG hs7 _ (free_unclosed_grows g7 hh) (.inl hc') (fun _ => CallsKnown.of_known hc') (.of_known hs7 hc')) fun s8 _ hs8 g8 _ => ?_
              have g08 := (g06.trans g7).trans g8
              refine okAt_bind (sub (hrec l fs c _ s8 hs8 (free_unclosed_grows (g7.trans g8) hl) (Known.grows g08 hc))
                g08.next) fun s9 e' hs9 g9 he' => ?_
              refine okAt_bind (okAt_guarded hG hs9 _ (free_unclosed_grows ((g7.trans g8).trans g9) hl)
                (.inl (free_not (hL s9) he')) (fun _ => CallsKnown.of_known (free_not (hL s9) he')) (.of_known hs9 (free_not (hL s9) he'))) fun s10 _ hs10 g10 _ => ?_
              have g010 := (g08.trans g9).trans g10
              exact sub (hrec p fs b pol s10 hs10 (free_unclosed_grows g010 hp) (Known.grows g010 hb)) g010.next
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb =>
        obtain ⟨marks, b⟩ := mb
        obtain ⟨hms, hb⟩ := free_letOf hl he
        exact hlets p fs marks b pol s hs hp hms hb
      | none =>
      dsimp only
      cases e
      all_goals try dsimp only
      all_goals first
        | exact okAt_recOp hG hs hp he fun a ha s' hs' g' =>
            sub (hrec p fs a none s' hs' (free_unclosed_grows g' hp) (Known.grows g' (he.arg ha))) g'.next
        | (split
           · next x hx =>
             exact okAt_bind (hrec p fs x none s hs hp (hG.quotArg _ (bad_leaf hG s) _ _ hx he))
               fun s1 x' hs1 g1 hx' => okAt_bind (okAt_quotRep hG hs1 g1.next (free_unclosed_grows g1 hp) hx')
               fun s2 r hs2 g2 hr => okAt_pure hs2 (hG.reselect _ (bad_leaf hG s2) _ _ (Known.grows (g1.trans g2) he) hr)
           · split
             · exact okAt_recCons hG hs hp he fun a s' hs' g' ha =>
                 sub (hrec p fs a none s' hs' (free_unclosed_grows g' hp) ha) g'.next
             · exact okAt_recOp hG hs hp he fun a ha s' hs' g' =>
                 sub (hrec p fs a none s' hs' (free_unclosed_grows g' hp) (Known.grows g' (he.arg ha))) g'.next)
        | skip
      case eq a b =>
        have ha : Known X s a := he.arg (by simp [argsOf])
        have hb : Known X s b := he.arg (by simp [argsOf])
        cases hq : o.quotEq (.eq a b)
        rotate_left
        · refine okAt_bind (hrec p fs a none s hs hp ha) fun s1 re1 hs1 g1 h1 => ?_
          refine okAt_bind (sub (hrec p fs b none s1 hs1 (free_unclosed_grows g1 hp) (Known.grows g1 hb)) g1.next)
            fun s2 re2 hs2 g2 h2 => ?_
          have g12 := g1.trans g2
          have hre : Known X s2 (.eq re1 re2) := free_eq (bad_leaf hG s2) (Known.grows g2 h1) h2
          refine okAt_defineFresh hG hs2 g12.next (by decide) (free_unclosed_grows g12 hp) hre hre
            fun s3 qe hs3 g3 hqe => ?_
          have g13 := g12.trans g3
          refine okAt_bind (sub (hrec p fs _ none s3 hs3 (free_unclosed_grows g13 hp)
            (hG.repSel _ (bad_leaf hG s3) _ (Known.grows (g2.trans g3) h1))) g13.next) fun s4 r1 hs4 g4 hr1 => ?_
          have g14 := g13.trans g4
          refine okAt_bind (sub (hrec p fs _ none s4 hs4 (free_unclosed_grows g14 hp)
            (hG.repSel _ (bad_leaf hG s4) _ (Known.grows (g3.trans g4) h2))) g14.next) fun s5 r2 hs5 g5 hr2 => ?_
          have g15 := g14.trans g5
          refine okAt_bind (sub (hrec p fs _ none s5 hs5 (free_unclosed_grows g15 hp)
            (hG.eqv _ (bad_leaf hG s5) _ _ _ (Known.grows g15 he) (Known.grows g5 hr1) hr2)) g15.next)
            fun s6 d hs6 g6 hd => ?_
          have g16 := g15.trans g6
          have g36 := (g4.trans g5).trans g6
          exact okAt_bind (okAt_guarded hG hs6 _ (free_unclosed_grows g16 hp)
            (.inl (free_eq (bad_leaf hG s6) (Known.grows g36 hqe) hd)) (fun _ => CallsKnown.of_known (free_eq (bad_leaf hG s6) (Known.grows g36 hqe) hd)) (.of_known hs6 (free_eq (bad_leaf hG s6) (Known.grows g36 hqe) hd))) fun s7 _ hs7 g7 _ =>
            okAt_pure hs7 (Known.grows (g36.trans g7) hqe)
        · dsimp only
          split
          · next x hx =>
            exact okAt_bind (hrec p fs x none s hs hp (hG.quotArg _ (bad_leaf hG s) _ _ hx he))
              fun s1 x' hs1 g1 hx' => okAt_bind (okAt_quotRep hG hs1 g1.next (free_unclosed_grows g1 hp) hx')
              fun s2 r hs2 g2 hr => okAt_pure hs2 (hG.reselect _ (bad_leaf hG s2) _ _ (Known.grows (g1.trans g2) he) hr)
          · split
            · exact okAt_recCons hG hs hp he fun a s' hs' g' ha =>
                sub (hrec p fs a none s' hs' (free_unclosed_grows g' hp) ha) g'.next
            · exact okAt_recOp hG hs hp he fun a ha s' hs' g' =>
                sub (hrec p fs a none s' hs' (free_unclosed_grows g' hp) (Known.grows g' (he.arg ha))) g'.next
      case not x =>
        exact okAt_bind (hrec p fs x _ s hs hp (he.arg (by simp [argsOf]))) fun s1 x' hs1 _ hx' =>
          okAt_pure hs1 (free_not (hL s1) hx')
      case imp l r =>
        have hl : Known X s l := he.arg (by simp [argsOf])
        have hr : Known X s r := he.arg (by simp [argsOf])
        split
        · exact hor p fs _ pol s hs hp (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact free_not (hL s) hl
            · exact hr)
        · refine okAt_bind (hrec p fs l none s hs hp hl) fun s1 l' hs1 g1 hl' => ?_
          refine okAt_bind (sub (hrec p fs r none s1 hs1 (free_unclosed_grows g1 hp) (hr.grows g1)) g1.next)
            fun s2 r' hs2 g2 hr' => okAt_pure hs2 (free_impliesC (hL s2) 1000 (hl'.grows g2) hr')
      case and => exact hand p fs _ pol s hs hp (free_andParts he)
      case or => exact hor p fs _ pol s hs hp (free_orParts he)
      case «forall» x T b =>
        exact okAt_recForall hG hs hp he fun p' a pol' s' hs' g' hp' ha => sub (hrec p' fs a pol' s' hs' hp' ha) g'.next
      case ite c t el =>
        have hc : Known X s c := he.arg (by simp [argsOf])
        have ht : Known X s t := he.arg (by simp [argsOf])
        have hel : Known X s el := he.arg (by simp [argsOf])
        split
        · exact okAt_pure hs he
        · refine okAt_bind (okAt_fresh hG hs "b" .Bool) fun s1 b1 hs1 g1 ⟨d1, f1, n1, c1, e1⟩ => ?_
          refine okAt_bind (okAt_fresh hG hs1 "b" .Bool) fun s2 b2 hs2 g2 ⟨d2, f2, n2, c2, e2⟩ => ?_
          refine okAt_bind (okAt_fresh hG hs2 "e" (o.sortOf _)) fun s3 r hs3 g3 ⟨d3, f3, n3, c3, e3⟩ => ?_
          have g03 := (g1.trans g2).trans g3
          have hcl3 : s3.clauses.closed = s.clauses.closed := by rw [c3, c2, c1]
          refine okAt_bind' (hrec p fs c none s3 hs3 (free_unclosed_grows g03 hp) (Known.grows g03 hc))
            (by rw [n3, n2, n1]; omega) fun s4 c' hs4 g4 hc' => ?_
          have g04 := g03.trans (g4.weaken (by rw [n3, n2, n1]; omega))
          have hnc : ∀ {d : native_String} {n : Nat}, X.idx d = some n → n < s3.next → d ∉ s.clauses.closed →
              X.made d = true → d ∉ s4.clauses.closed := fun hi hn hd hm =>
            g4.not_closed (by rw [hcl3]; exact hd) hm hi hn
          have hn1 : s.next < s4.next := by have := g4.next; rw [n3, n2, n1] at this; omega
          refine okAt_bind (okAt_define hs4 _ _ f1.eq f1.made
            (hnc f1.idx (by rw [n3, n2, n1]; omega) f1.notClosed f1.made)
            (fun n' h => by rw [f1.idx] at h; cases h; exact ⟨hn1, Nat.le_refl _⟩) (e1 ▸ hG.freshB _)
            (free_unclosed_grows g04 hp) hc'.unclosed) fun s5 _ hs5 g5 h5 => ?_
          have hd12 : d2 ≠ d1 := fun h => by
            have := f1.idx; rw [← h, f2.idx, n1] at this; have := Option.some.inj this; omega
          have hnc2 : d2 ∉ s5.clauses.closed := by
            rw [h5]; intro hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hnc f2.idx (by rw [n3, n2]; omega) (by rw [← c1]; exact f2.notClosed) f2.made hm
            · exact hd12 (List.mem_singleton.mp hm)
          refine okAt_bind (okAt_define hs5 _ _ f2.eq f2.made hnc2
            (fun n' h => by rw [f2.idx] at h; cases h; have := g4.next; have := g5.next; exact ⟨by omega, by omega⟩)
            (e2 ▸ hG.freshB _) (free_unclosed_grows (g04.trans g5) hp)
            (free_notC (unclosed_leaf s5) (free_unclosed_grows g5 hc'.unclosed))) fun s6 _ hs6 g6 h6 => ?_
          have g06 := (g04.trans g5).trans g6
          have hb1 : Free (Unclosed X s6) b1 := by
            rw [f1.eq]; refine free_closed_uconst f1.vis ?_; rw [h6, h5]; simp
          have hb2 : Free (Unclosed X s6) b2 := by
            rw [f2.eq]; refine free_closed_uconst f2.vis ?_; rw [h6]; simp
          have hd31 : d3 ≠ d1 := fun h => by
            have := f1.idx; rw [← h, f3.idx, n2, n1] at this; have := Option.some.inj this; omega
          have hd32 : d3 ≠ d2 := fun h => by
            have := f2.idx; rw [← h, f3.idx, n2] at this; have := Option.some.inj this; omega
          have hnc3 : d3 ∉ s6.clauses.closed := by
            rw [h6, h5]; intro hm
            rcases List.mem_append.mp hm with hm | hm
            · rcases List.mem_append.mp hm with hm | hm
              · exact hnc f3.idx (by rw [n3]; omega) (by rw [← c1, ← c2]; exact f3.notClosed) f3.made hm
              · exact hd31 (List.mem_singleton.mp hm)
            · exact hd32 (List.mem_singleton.mp hm)
          refine okAt_get_bind ?_
          refine okAt_bind' (okAt_own hs6 (hrec b1 _ t pol _ (inv2_clear hs6) hb1 (ht.grows g06))) g06.next
            fun s7 t' hs7 g7' ht' => ?_
          have g7 := g7'.weaken g06.next
          have hnb3 := notB_fresh hG (by decide) (e3 ▸ f3.eq)
          have hlt3 : s2.next < s6.next := by
            have := g4.next; have := g5.next; have := g6.next; rw [n3] at *; omega
          have hnc7 := g7'.not_closed hnc3 f3.made f3.idx hlt3
          refine okAt_bind (okAt_guarded hG hs7 _ (free_unclosed_grows g7 hb1)
            (.inr (.inl ⟨d3, _, _, by rw [f3.eq], hnb3, fun h => absurd h hnc7, ht'.unclosed⟩)) (fun _ => by rw [f3.eq]; exact .eqC (.of_known ht')) (.of_fresh f3 (by have := g7.next; omega) rfl))
            fun s8 _ hs8 g8 hl8 => ?_
          have g68 := g7.trans g8
          refine okAt_get_bind ?_
          refine okAt_bind (okAt_own hs8 (sub (hrec b2 _ el pol _ (inv2_clear hs8) (free_unclosed_grows g68 hb2)
            (hel.grows (g06.trans g68))) (g06.trans g68).next)) fun s9 el' hs9 g9 hel' => ?_
          refine okAt_bind (okAt_guarded hG hs9 _ (free_unclosed_grows (g68.trans g9) hb2)
            (.inr (.inl ⟨d3, _, _, by rw [f3.eq], hnb3, fun _ => g9.lhs _ (hl8 d3 _ _ (by rw [f3.eq]) f3.made),
              hel'.unclosed⟩)) (fun _ => by rw [f3.eq]; exact .eqC (.of_known hel')) (.of_fresh f3 (by have := g7.next; have := g8.next; have := g9.next; omega) rfl)) fun s10 _ hs10 g10 _ => ?_
          have hlhs : d3 ∈ s10.clauses.lhs X.made := g10.lhs _ (g9.lhs _ (hl8 d3 _ _ (by rw [f3.eq]) f3.made))
          rw [mergeCalls_none hG.noMerge, pure_bind]
          refine okAt_bind (okAt_meaning hs10 r (.ite c' t' el') (fun d' T' e hm => ?_)
            (free_ite (unclosed_leaf s10)
              (free_unclosed_grows (g5.trans g6 |>.trans g7 |>.trans g8 |>.trans g9 |>.trans g10) hc'.unclosed)
              (free_unclosed_grows (g8.trans g9 |>.trans g10) ht'.unclosed)
              (free_unclosed_grows g10 hel'.unclosed))) fun s11 _ hs11 g11 h11 => ?_
          · rw [f3.eq] at e; cases e
            refine ⟨fun n' h => ?_, .inr hlhs⟩
            rw [f3.idx] at h; cases h
            have := g4.next; have := g5.next; have := g6.next; have := g7.next; have := g8.next
            have := g9.next; have := g10.next
            exact ⟨by omega, by omega⟩
          · rw [f3.eq] at h11 ⊢
            exact okAt_pure hs11 (known_uconst hnb3 (h11.1 (fun h => by cases h) d3 _ rfl) f3.vis fun _ => g11.lhs _ hlhs)
    · cases ms with
      | nil => rw [recLets]; exact hrec p fs b pol s hs hp hb
      | cons m ms =>
        rw [recLets]
        split
        · exact hlets p fs ms b pol s hs hp (fun m' h => hms m' (by simp [h])) hb
        · next x v hv =>
          have hvf := free_letVarOf hv (hms m (by simp))
          refine okAt_bind (hrec p fs v none s hs hp hvf) fun s1 re hs1 g1 hre => ?_
          refine okAt_bind (okAt_letBound hG hs1 g1.next (free_unclosed_grows g1 hp) hre) fun s2 bound hs2 g2 hbound => ?_
          have g12 := g1.trans g2
          exact sub (hlets p fs ms _ pol s2 hs2 (free_unclosed_grows g12 hp)
            (fun m' h => (hms m' (by simp [h])).grows g12) (free_replaceT (hL s2) hbound 1000 (hb.grows g12))) g12.next
    · rw [recAnd]
      have hg : ∀ x ∈ (simpleGroups o fs ps conjunctsF).map andC, Known X s x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact free_andC (hL s) fun y hy => hps y (mem_simpleGroups hg hy)
      split
      · next x hx => exact okAt_pure hs (hg x (by rw [hx]; simp))
      · refine okAt_bind (okAt_fresh hG hs "e" .Bool) fun s1 r hs1 g1 ⟨d, f, n1, c1, e⟩ => ?_
        have hnb := notB_fresh hG (by decide) (e ▸ f.eq)
        refine okAt_bind (sub (hachain r p fs _ pol s1 hs1 (free_unclosed_grows g1 hp) (fun x hx => (hg x hx).grows g1)
          ⟨d, _, f.eq, hnb, f.made, fun h => f.notClosed (c1 ▸ h), _, f.idx, by rw [n1]; omega⟩) g1.next) fun s2 m hs2 g2 ⟨hm, hdef⟩ => ?_
        refine okAt_bind (okAt_meaning hs2 r m (fun d' T' e' hmd => ?_) hm.unclosed) fun s3 _ hs3 g3 h3 => ?_
        · rw [f.eq] at e'; cases e'
          refine ⟨fun n' h => ?_, .inr (hdef d _ f.eq f.made)⟩
          rw [f.idx] at h; cases h
          have := g2.next; exact ⟨by omega, Nat.le_refl _⟩
        · refine okAt_pure hs3 ?_
          rw [f.eq]
          refine known_uconst hnb ?_ f.vis fun _ => g3.lhs _ (hdef d _ f.eq f.made)
          by_cases hrm : r = m
          · refine g3.mem_closed (Classical.byContradiction fun hc => ?_)
            have := hm.not; rw [← hrm, f.eq] at this
            exact this (.inr (.inl (unclosed_uconst f.made hc)))
          · exact h3.1 hrm d _ f.eq
    · cases xs with
      | nil =>
        rw [andChain]
        have hrs := hr
        obtain ⟨d, T, rfl, hnb, -⟩ := hr
        exact okAt_bind (okAt_guarded hG hs _ hp (.inr (.inl ⟨d, T, _, rfl, hnb, hrs.notClosed rfl, free_bool (unclosed_leaf s) true⟩)) (fun _ => .eqC .bool) (hrs.heads rfl))
          fun s1 _ hs1 _ hl1 => okAt_pure hs1 ⟨free_bool (hL s1) true, fun d' T' e hm => hl1 d' T' _ (by rw [e]) hm⟩
      | cons x xs =>
        cases xs with
        | nil =>
          rw [andChain]
          have hrs := hr
          obtain ⟨d, T, rfl, hnb, -⟩ := hr
          refine okAt_bind (hrec p fs x pol s hs hp (hxs x (by simp))) fun s1 x' hs1 g1 hx' => ?_
          exact okAt_bind (okAt_guarded hG hs1 _ (free_unclosed_grows g1 hp)
            (.inr (.inl ⟨d, T, _, rfl, hnb, (hrs.grows g1).notClosed rfl, hx'.unclosed⟩)) (fun _ => .eqC (.of_known hx')) ((hrs.grows g1).heads rfl)) fun s2 _ hs2 g2 hl2 =>
            okAt_pure hs2 ⟨hx'.grows g2, fun d' T' e hm => hl2 d' T' _ (by rw [e]) hm⟩
        | cons y ys =>
          rw [andChain]
          rotate_left
          · simp
          have hrs := hr
          obtain ⟨d, T, rfl, hnb, -⟩ := hr
          refine okAt_bind (hrec p fs x _ s hs hp (hxs x (by simp))) fun s1 x' hs1 g1 hx' => ?_
          refine okAt_bind (okAt_fresh hG hs1 "b" .Bool) fun s2 b hs2 g2 ⟨db, fb, n2, _, eb⟩ => ?_
          have g02 := g1.trans g2
          refine okAt_bind (okAt_define hs2 _ _ fb.eq fb.made (by rw [show s2.clauses = s1.clauses from ‹_›]; exact fb.notClosed)
            (fun n' h => by rw [fb.idx] at h; cases h; exact ⟨by omega, g1.next⟩) (eb ▸ hG.freshB _)
            (free_unclosed_grows g02 hp) (hx'.grows g2).unclosed) fun s3 _ hs3 g3 h3 => ?_
          have hbc : Free (Unclosed X s3) b := by rw [fb.eq]; exact free_closed_uconst fb.vis (by rw [h3]; simp)
          refine okAt_bind (okAt_guarded hG hs3 _ (free_unclosed_grows (g02.trans g3) hp)
            (.inr (.inr (by rw [fb.eq, shortAnd_imp]; exact not_eqForm_imp))) (fun _ => by rw [fb.eq, shortAnd_imp]; exact .imp (.not .uconst) (.not .uconst)) (.of_not (by rw [fb.eq, shortAnd_imp]; exact not_eqForm_imp))) fun s4 _ hs4 g4 _ => ?_
          have g04 := (g02.trans g3).trans g4
          refine okAt_bind (sub (hachain _ b _ (y :: ys) pol s4 hs4 (free_unclosed_grows g4 hbc)
            (fun z hz => (hxs z (by simp_all)).grows g04) (hrs.grows g04)) g04.next) fun s5 rest hs5 g5 ⟨hrest, hdef⟩ => ?_
          exact okAt_pure hs5 ⟨free_and (hL s5) (hx'.grows ((g2.trans g3).trans (g4.trans g5))) hrest, hdef⟩
    · rw [recOr]
      have hg : ∀ x ∈ (simpleGroups o fs ps negatedF).map orC, Known X s x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact free_orC (hL s) fun y hy => hps y (mem_simpleGroups hg hy)
      split
      · next x hx => exact okAt_pure hs (hg x (by rw [hx]; simp))
      · refine okAt_bind (okAt_fresh hG hs "e" .Bool) fun s1 r hs1 g1 ⟨d, f, n1, c1, e⟩ => ?_
        have hnb := notB_fresh hG (by decide) (e ▸ f.eq)
        refine okAt_bind (sub (hochain r p fs _ pol s1 hs1 (free_unclosed_grows g1 hp) (fun x hx => (hg x hx).grows g1)
          ⟨d, _, f.eq, hnb, f.made, fun h => f.notClosed (c1 ▸ h), _, f.idx, by rw [n1]; omega⟩) g1.next) fun s2 m hs2 g2 ⟨hm, hdef⟩ => ?_
        refine okAt_bind (okAt_meaning hs2 r m (fun d' T' e' hmd => ?_) hm.unclosed) fun s3 _ hs3 g3 h3 => ?_
        · rw [f.eq] at e'; cases e'
          refine ⟨fun n' h => ?_, .inr (hdef d _ f.eq f.made)⟩
          rw [f.idx] at h; cases h
          have := g2.next; exact ⟨by omega, Nat.le_refl _⟩
        · refine okAt_pure hs3 ?_
          rw [f.eq]
          refine known_uconst hnb ?_ f.vis fun _ => g3.lhs _ (hdef d _ f.eq f.made)
          by_cases hrm : r = m
          · refine g3.mem_closed (Classical.byContradiction fun hc => ?_)
            have := hm.not; rw [← hrm, f.eq] at this
            exact this (.inr (.inl (unclosed_uconst f.made hc)))
          · exact h3.1 hrm d _ f.eq
    · cases xs with
      | nil =>
        rw [orChain]
        have hrs := hr
        obtain ⟨d, T, rfl, hnb, -⟩ := hr
        exact okAt_bind (okAt_guarded hG hs _ hp (.inr (.inl ⟨d, T, _, rfl, hnb, hrs.notClosed rfl, free_bool (unclosed_leaf s) false⟩)) (fun _ => .eqC .bool) (hrs.heads rfl))
          fun s1 _ hs1 _ hl1 => okAt_pure hs1 ⟨free_bool (hL s1) false, fun d' T' e hm => hl1 d' T' _ (by rw [e]) hm⟩
      | cons x xs =>
        cases xs with
        | nil =>
          rw [orChain]
          have hrs := hr
          obtain ⟨d, T, rfl, hnb, -⟩ := hr
          refine okAt_bind (hrec p fs x pol s hs hp (hxs x (by simp))) fun s1 x' hs1 g1 hx' => ?_
          exact okAt_bind (okAt_guarded hG hs1 _ (free_unclosed_grows g1 hp)
            (.inr (.inl ⟨d, T, _, rfl, hnb, (hrs.grows g1).notClosed rfl, hx'.unclosed⟩)) (fun _ => .eqC (.of_known hx')) ((hrs.grows g1).heads rfl)) fun s2 _ hs2 g2 hl2 =>
            okAt_pure hs2 ⟨hx'.grows g2, fun d' T' e hm => hl2 d' T' _ (by rw [e]) hm⟩
        | cons y ys =>
          rw [orChain]
          rotate_left
          · simp
          have hrs := hr
          obtain ⟨d, T, rfl, hnb, -⟩ := hr
          refine okAt_bind (hrec p fs x _ s hs hp (hxs x (by simp))) fun s1 x' hs1 g1 hx' => ?_
          refine okAt_bind (okAt_fresh hG hs1 "b" .Bool) fun s2 b hs2 g2 ⟨db, fb, n2, _, eb⟩ => ?_
          have g02 := g1.trans g2
          refine okAt_bind (okAt_define hs2 _ _ fb.eq fb.made (by rw [show s2.clauses = s1.clauses from ‹_›]; exact fb.notClosed)
            (fun n' h => by rw [fb.idx] at h; cases h; exact ⟨by omega, g1.next⟩) (eb ▸ hG.freshB _)
            (free_unclosed_grows g02 hp) (free_notC (unclosed_leaf s2) (hx'.grows g2).unclosed)) fun s3 _ hs3 g3 h3 => ?_
          have hbc : Free (Unclosed X s3) b := by rw [fb.eq]; exact free_closed_uconst fb.vis (by rw [h3]; simp)
          refine okAt_bind (okAt_guarded hG hs3 _ (free_unclosed_grows (g02.trans g3) hp)
            (.inr (.inr (by rw [fb.eq, shortOr_imp]; exact not_eqForm_imp))) (fun _ => by rw [fb.eq, shortOr_imp]; exact .imp (.not .uconst) .uconst) (.of_not (by rw [fb.eq, shortOr_imp]; exact not_eqForm_imp))) fun s4 _ hs4 g4 _ => ?_
          have g04 := (g02.trans g3).trans g4
          refine okAt_bind (sub (hochain _ b _ (y :: ys) pol s4 hs4 (free_unclosed_grows g4 hbc)
            (fun z hz => (hxs z (by simp_all)).grows g04) (hrs.grows g04)) g04.next) fun s5 rest hs5 g5 ⟨hrest, hdef⟩ => ?_
          exact okAt_pure hs5 ⟨free_or (hL s5) (hx'.grows ((g2.trans g3).trans (g4.trans g5))) hrest, hdef⟩

/-! ## The clauses of an instance -/

theorem inv2_start (X : Ctx) (hX : X.Plain) : Inv2 X { next := X.k0 } :=
  ⟨Nat.le_refl _, ⟨fun _ => 0, 0, fun d h => by simp [Clauses.closed] at h, fun _ _ => rfl,
      fun st h => by simp [Clauses.steps, pathSteps, guardedSteps, defSteps] at h, fun i h => by simp at h⟩,
    fun d h => by simp [Clauses.closed] at h,
    fun i h => by simp at h, fun x h => by simp at h, fun x h => by simp at h, fun d _ _ _ => hX d,
    fun x h => by simp at h, fun x h => by simp at h, fun d h => by simp [Clauses.pathNames] at h⟩

theorem ok_levels {o : Ops} (hG : Good2 o X) (n : Nat) : LevelsAt o X n := ok_levels_all n X hG

/-- Other definitions, with no more steps, keep the steps ranked. -/
theorem Ranked.of_defs {mk : native_String → Bool} {c c' : Clauses} (h : Ranked mk c) (hg : c'.guarded = c.guarded)
    (hp : c'.paths = c.paths) (hm : c'.meanings = c.meanings)
    (hd : ∀ st ∈ defSteps mk c'.defs, st ∈ defSteps mk c.defs) : Ranked mk c' := by
  refine h.of_steps hm fun st hst => .inl ?_
  rw [Clauses.mem_steps, Clauses.keeps_congr hp, hg, hp] at hst
  rcases hst with h1 | ⟨h1, hk⟩ | ⟨h1, hk⟩
  · exact Clauses.mem_steps.mpr (.inl h1)
  · exact Clauses.mem_steps.mpr (.inr (.inl ⟨h1, hk⟩))
  · exact Clauses.mem_steps.mpr (.inr (.inr ⟨hd st h1, hk⟩))

/-- The definitions that the failures do not hold add no step. -/
theorem defSteps_nots (mk : native_String → Bool) (ds : List (SmtTerm × Tag)) (fs : List SmtTerm) (t : Tag) :
    defSteps mk (ds ++ fs.map fun f => (.not f, t)) = defSteps mk ds := by
  rw [defSteps_append]
  suffices h : defSteps mk (fs.map fun f => (.not f, t)) = [] by rw [h, List.append_nil]
  induction fs with
  | nil => rfl
  | cons f fs ih => unfold defSteps at ih ⊢; rw [List.map_cons, List.filterMap_cons]; exact ih

/-- **The steps of an instance are ranked** (`genClauses`): from a start and of an expression that
mention no symbol that the instance makes, and of an expression that mentions no blocker, the step of
each symbol that its clauses define mentions another symbol that the instance makes only if that
symbol's meaning is stored before. -/
theorem genClauses_ranked {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e) (pol : Option Bool) :
    Ranked X.made (genClauses o start e pol X.k0).1 := by
  obtain ⟨hs1, g1, hp⟩ := (ok_levels hG (genFuel e)).1 start [] e pol { next := X.k0 } (inv2_start X hX) hs he
  have h2 := (okAt_guarded (k := 0) hG hs1 ("root", "holds") (free_unclosed_grows g1 hs) (.inl hp) (fun _ => CallsKnown.of_known hp) (.of_known hs1 hp)).1
  rw [guarded_run] at h2
  refine (h2.ranked.plain fun d => (hX d).2).of_defs rfl rfl rfl fun st h => ?_
  have hdefs : (genClauses o start e pol X.k0).1.defs =
      (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses.defs ++
        (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses.failures.map
          fun f => (.not f, ("root", "no-failure")) := rfl
  rw [hdefs, defSteps_nots] at h
  exact h

/-- **The steps of a function body are ranked** (`genBody`), where its call mentions no blocker and no
symbol that the instance makes. -/
theorem genBody_ranked {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start call e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (hc : Known X { next := X.k0 } call)
    (he : Known X { next := X.k0 } e) (failing : Bool) :
    Ranked X.made (genBody o start call e failing X.k0).1 := by
  obtain ⟨hs1, g1, hp⟩ := (ok_levels hG (genFuel e)).1 start [] e none { next := X.k0 } (inv2_start X hX) hs he
  have hres : ∀ st : St, Inv2 X st → Known X st call → Known X st (rec o (genFuel e) start [] e none { next := X.k0 }).1 →
      Known X st (if failing then SmtTerm.imp (.not (o.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool))
        (.eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) else .eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) ∨
      ¬ EqForm X (if failing then SmtTerm.imp (.not (o.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool))
        (.eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) else .eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) := by
    intro st _ hc' hp'
    cases failing
    · exact .inl (free_eq (bad_leaf hG st) hc' hp')
    · exact .inr not_eqForm_imp
  have h2 := (okAt_guarded (k := 0) hG hs1 ("function", "body") (free_unclosed_grows g1 hs)
    ((hres _ hs1 (Known.grows g1 hc) hp).elim .inl (fun h => .inr (.inr h))) (fun _ => by
      obtain ⟨d, hd, -⟩ := hG.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool
      cases failing
      · exact .of_known (free_eq (bad_leaf hG _) (Known.grows g1 hc) hp)
      · simp only [↓reduceIte]; rw [hd]
        exact .imp (.not .uconst) (.of_known (free_eq (bad_leaf hG _) (Known.grows g1 hc) hp))) ((hres _ hs1 (Known.grows g1 hc) hp).elim (.of_known hs1) .of_not)).1
  rw [guarded_run] at h2
  exact h2.ranked.plain fun d => (hX d).2

/-- **The meanings of an instance are ranked** (`genClauses`): the meaning stored for a symbol
mentions another symbol that the instance makes only if one of that symbol was stored before. -/
theorem genClauses_mranked {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e) (pol : Option Bool) :
    MRanked X.made (genClauses o start e pol X.k0).1 := by
  obtain ⟨hs1, g1, hp⟩ := (ok_levels hG (genFuel e)).1 start [] e pol { next := X.k0 } (inv2_start X hX) hs he
  have h2 := (okAt_guarded (k := 0) hG hs1 ("root", "holds") (free_unclosed_grows g1 hs) (.inl hp) (fun _ => CallsKnown.of_known hp) (.of_known hs1 hp)).1
  rw [guarded_run] at h2
  exact h2.mranked

/-- The meanings of a function body are ranked (`genBody`). -/
theorem genBody_mranked {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start call e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (hc : Known X { next := X.k0 } call)
    (he : Known X { next := X.k0 } e) (failing : Bool) :
    MRanked X.made (genBody o start call e failing X.k0).1 := by
  obtain ⟨hs1, g1, hp⟩ := (ok_levels hG (genFuel e)).1 start [] e none { next := X.k0 } (inv2_start X hX) hs he
  have hres : ∀ st : St, Inv2 X st → Known X st call → Known X st (rec o (genFuel e) start [] e none { next := X.k0 }).1 →
      Known X st (if failing then SmtTerm.imp (.not (o.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool))
        (.eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) else .eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) ∨
      ¬ EqForm X (if failing then SmtTerm.imp (.not (o.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool))
        (.eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) else .eq call (rec o (genFuel e) start [] e none { next := X.k0 }).1) := by
    intro st _ hc' hp'
    cases failing
    · exact .inl (free_eq (bad_leaf hG st) hc' hp')
    · exact .inr not_eqForm_imp
  have h2 := (okAt_guarded (k := 0) hG hs1 ("function", "body") (free_unclosed_grows g1 hs)
    ((hres _ hs1 (Known.grows g1 hc) hp).elim .inl (fun h => .inr (.inr h))) (fun _ => by
      obtain ⟨d, hd, -⟩ := hG.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool
      cases failing
      · exact .of_known (free_eq (bad_leaf hG _) (Known.grows g1 hc) hp)
      · simp only [↓reduceIte]; rw [hd]
        exact .imp (.not .uconst) (.of_known (free_eq (bad_leaf hG _) (Known.grows g1 hc) hp))) ((hres _ hs1 (Known.grows g1 hc) hp).elim (.of_known hs1) .of_not)).1
  rw [guarded_run] at h2
  exact h2.mranked

/-- The clauses of an instance with one more guarded clause under its start, of no symbol of the
instance, are ranked, and so are their meanings. -/
theorem ranked_root {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start e : SmtTerm} (pol : Option Bool)
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e) {x : SmtTerm} {t : Tag}
    (hx : ¬ EqForm X x) (hxk : hiddenTag t = false → CallsKnown X (rec o (genFuel e) start [] e pol { next := X.k0 }).2 x)
    (d : List (SmtTerm × Tag))
    (hd : ∀ st ∈ defSteps X.made d,
      st ∈ defSteps X.made (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses.defs) :
    let c := (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses
    Ranked X.made { c with guarded := c.guarded ++ [(start, x, t)], defs := d } ∧
      MRanked X.made { c with guarded := c.guarded ++ [(start, x, t)], defs := d } := by
  obtain ⟨hs1, g1, _⟩ := (ok_levels hG (genFuel e)).1 start [] e pol { next := X.k0 } (inv2_start X hX) hs he
  have h2 := (okAt_guarded (k := 0) hG hs1 t (free_unclosed_grows g1 hs) (.inr (.inr hx)) hxk (.of_not hx)).1
  rw [guarded_run] at h2
  exact ⟨(h2.ranked.plain fun d => (hX d).2).of_defs rfl rfl rfl hd, h2.mranked⟩

/-- **The steps of an instance of a quantifier are ranked, and so are its meanings** (`genQuant`), at
any matcher and blocker: its body is the template's at the arguments of the matcher, under the blocker
`start`, and the literal of its instances, where negative, is the template's. -/
theorem genQuant_ranked {o : Ops} (hG : Good2 o X) (hX : X.Plain) {start e dom : SmtTerm} {inst : Option SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e)
    (hi : ∀ i c T, inst = some i → i = .UConst c T → X.made c = false)
    (hdk : CallsKnown X { next := X.k0 } dom) (hik : ∀ i, inst = some i → CallsKnown X { next := X.k0 } i)
    (failing : Bool) :
    Ranked X.made (genQuant o start e dom inst failing X.k0).1 ∧
      MRanked X.made (genQuant o start e dom inst failing X.k0).1 := by
  obtain ⟨hs1, g1, hp⟩ := (ok_levels hG (genFuel e)).1 start [] e none { next := X.k0 } (inv2_start X hX) hs he
  have hb : CallsKnown X (rec o (genFuel e) start [] e none { next := X.k0 }).2
      (.imp dom (if failing then orOf [(rec o (genFuel e) start [] e none { next := X.k0 }).1,
        o.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool]
        else (rec o (genFuel e) start [] e none { next := X.k0 }).1)) := by
    refine .imp (hdk.grows g1) ?_
    obtain ⟨d, hd, -⟩ := hG.fresh (rec o (genFuel e) start [] e none { next := X.k0 }).2.next "fails" .Bool
    cases failing
    · exact .of_known hp
    · simp only [↓reduceIte, orOf]; rw [hd]
      exact .or (.of_known hp) (.or .uconst .bool)
  unfold genQuant
  cases inst with
  | none =>
    refine ranked_root hG hX none hs he not_eqForm_imp (fun _ => hb) _ fun st h => ?_
    revert h; cases failing <;> intro h <;> simp only [Bool.false_eq_true, ↓reduceIte, defSteps_nots] at h <;> exact h
  | some i =>
    have hd : ∀ st ∈ defSteps X.made (if failing then (rec o (genFuel e) start [] e none { next := X.k0 }).2.clauses.defs
        else (rec o (genFuel e) start [] e none { next := X.k0 }).2.clauses.defs ++
          (rec o (genFuel e) start [] e none { next := X.k0 }).2.clauses.failures.map
            fun f => (.not f, ("root", "no-failure"))),
        st ∈ defSteps X.made (rec o (genFuel e) start [] e none { next := X.k0 }).2.clauses.defs := by
      intro st h
      revert h; cases failing <;> intro h <;> simp only [Bool.false_eq_true, ↓reduceIte, defSteps_nots] at h <;> exact h
    refine ranked_root hG hX none hs he (fun ⟨c, T, rhs, h, hm⟩ => ?_)
      (fun _ => .op (fun _ _ h => by cases h) fun a ha => by
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact (hik _ rfl).grows g1
        · exact hb) _ hd
    cases h
    rw [hi _ c T rfl rfl] at hm; cases hm

/-- The place of the first meaning of the symbol `d`. -/
def firstMeaning (c : Clauses) (d : native_String) : Nat := c.meanings.findIdx fun m => nameOf m.1 == some d

theorem findIdx_le_of {α : Type} {p : α → Bool} {xs : List α} {j : Nat} (hj : j < xs.length)
    (hp : p xs[j] = true) : xs.findIdx p ≤ j :=
  Classical.byContradiction fun h => by have := List.not_of_lt_findIdx (Nat.lt_of_not_le h); rw [hp] at this; cases this

theorem findIdx_lt_of_mem_filterMap {ms : List (SmtTerm × SmtTerm)} {d : native_String} {i : Nat}
    (h : d ∈ (ms.take i).filterMap fun m => nameOf m.1) : ms.findIdx (fun m => nameOf m.1 == some d) < i := by
  obtain ⟨m, hm, hn⟩ := List.mem_filterMap.mp h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  have hj' : j < i := by simp at hj; omega
  have hji : j < ms.length := by simp at hj; omega
  have := findIdx_le_of (xs := ms) (p := fun m => nameOf m.1 == some d) hji
    (by rw [List.getElem_take] at hn; simp [hn])
  omega

/-- **An order of the meanings**: where a symbol has one meaning, the symbols that the instance makes
and that it mentions have their first meanings before it. So the definitions of the symbols of one
meaning (`addDefinitions`) have an order. -/
theorem MRanked.lt {mk : native_String → Bool} {c : Clauses} (h : MRanked mk c) {i : Nat}
    (hi : i < c.meanings.length) {s : native_String} (hs : nameOf c.meanings[i].1 = some s)
    (hu : ∀ j (hj : j < c.meanings.length), nameOf c.meanings[j].1 = some s → j = i)
    {d : native_String} (hd : mk d = true) (hne : d ≠ s) (ho : Occurs d c.meanings[i].2) :
    firstMeaning c d < firstMeaning c s := by
  have h1 := findIdx_lt_of_mem_filterMap (h i hi d hd ho (by rw [hs]; exact fun e => hne (Option.some.inj e).symm))
  have h2 : firstMeaning c s = i := by
    unfold firstMeaning
    have hle := findIdx_le_of (xs := c.meanings) (p := fun m => nameOf m.1 == some s) hi (by simp [hs])
    have hlt : c.meanings.findIdx (fun m => nameOf m.1 == some s) < c.meanings.length := by omega
    have hp := List.findIdx_getElem (w := hlt)
    exact hu _ hlt (by simpa using hp)
  unfold firstMeaning at *
  omega

/-- The ranks of the closed symbols are in the order of their first meanings. -/
theorem firstMeaning_lt_of_idxOf {c : Clauses} {d s : native_String} (hd : d ∈ c.closed)
    (h : c.closed.idxOf d < c.closed.idxOf s) : firstMeaning c d < firstMeaning c s := by
  unfold firstMeaning
  unfold Clauses.closed at hd h
  generalize c.meanings = ms at hd h
  induction ms with
  | nil => simp at hd
  | cons m ms ih =>
    rw [List.findIdx_cons, List.findIdx_cons]
    cases hm : nameOf m.1 with
    | none =>
      simp only [List.filterMap_cons, hm] at hd h
      simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte, hm] at *
      have := ih hd h
      omega
    | some x =>
      simp only [List.filterMap_cons, hm, List.idxOf_cons] at hd h
      by_cases hx : x = d
      · subst hx
        have hs : x ≠ s := fun e => by subst e; simp at h
        simp [hs]
      · have hs : x ≠ s := fun e => by subst e; simp [hx] at h
        simp only [beq_iff_eq, hx, hs, ↓reduceIte, Option.some.injEq] at h ⊢
        rcases List.mem_cons.mp hd with hd | hd
        · exact absurd hd.symm hx
        · have := ih hd (by omega)
          omega

/-- **A rank orders the meaning of a symbol of one meaning.** -/
theorem RankOk.unique {mk : native_String → Bool} {c : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk (fun _ => false) c ρ B) {i : Nat} (hi : i < c.meanings.length) {s : native_String}
    (hs : nameOf c.meanings[i].1 = some s) (hu : ∀ j (hj : j < c.meanings.length), nameOf c.meanings[j].1 = some s → j = i)
    {d : native_String} (hd : mk d = true) (hne : d ≠ s) (ho : Occurs d c.meanings[i].2) : ρ d < ρ s := by
  refine h.firsts i hi s hs (fun hm => ?_) rfl d hd hne ho
  unfold closedTake at hm
  obtain ⟨m, hm, hn⟩ := List.mem_filterMap.mp hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  have hj' : j < i := by simp at hj; omega
  have hji : j < c.meanings.length := by omega
  have := hu j hji (by rw [List.getElem_take] at hn; exact hn)
  omega

/-! ## The steps of several instances -/

/-- The steps have an order: each mentions another symbol of `mk` only if that one's rank is lower. -/
def OrderedBy (rank : native_String → Nat) (mk : native_String → Bool) (sts : List (native_String × SmtTerm)) : Prop :=
  ∀ st ∈ sts, ∀ d, mk d = true → d ≠ st.1 → Occurs d st.2 → rank d < rank st.1

/-- **The steps of an instance have an order**, bounded. -/
theorem Ranked.orderedBy {mk : native_String → Bool} {c : Clauses} (h : Ranked mk c) :
    ∃ rank B, (∀ d, mk d = true → rank d < B) ∧ OrderedBy rank mk (c.steps mk) :=
  let ⟨ρ, B, h⟩ := h; ⟨ρ, B + 1, fun d _ => Nat.lt_succ_of_le (h.le d), fun st hst => h.steps st hst rfl⟩

/-- **The steps of two instances have an order**, where each has one, and the first mentions no symbol
that the second makes: the ranks of the second come after those of the first. -/
theorem OrderedBy.append {r1 r2 : native_String → Nat} {m1 m2 : native_String → Bool}
    {S1 S2 : List (native_String × SmtTerm)} (h1 : OrderedBy r1 m1 S1) (h2 : OrderedBy r2 m2 S2)
    (hd : ∀ d, m1 d = true → m2 d = false) (hl1 : ∀ st ∈ S1, m1 st.1 = true) (hl2 : ∀ st ∈ S2, m2 st.1 = true)
    (hx : ∀ st ∈ S1, ∀ d, m2 d = true → ¬ Occurs d st.2) {B : Nat} (hB : ∀ d, m1 d = true → r1 d < B) :
    OrderedBy (fun d => if m2 d then B + r2 d else r1 d) (fun d => m1 d || m2 d) (S1 ++ S2) := by
  intro st hst d hm hne ho
  rcases List.mem_append.mp hst with hst | hst
  · have hs1 := hl1 st hst
    have hm2 : m2 d = false := by
      cases h : m2 d
      · rfl
      · exact absurd ho (hx st hst d h)
    simp only [hm2, Bool.or_false] at hm
    simp only [hm2, hd _ hs1, Bool.false_eq_true, ↓reduceIte]
    exact h1 st hst d hm hne ho
  · have hs2 := hl2 st hst
    simp only [hs2, ↓reduceIte]
    cases h : m2 d
    · simp only [h, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      exact Nat.lt_of_lt_of_le (hB d hm) (Nat.le_add_right _ _)
    · simp only [↓reduceIte]
      exact Nat.add_lt_add_left (h2 st hst d h hne ho) _

theorem Ranked.lt_bound {c : Clauses} (d : native_String) : c.closed.idxOf d < c.closed.length + 1 :=
  Nat.lt_succ_of_le List.idxOf_le_length

theorem lhs_made_guarded {mk : native_String → Bool} (gs : List (SmtTerm × SmtTerm × Tag)) :
    ∀ st ∈ guardedSteps mk gs, mk st.1 = true := by
  unfold guardedSteps
  suffices ∀ acc : List (native_String × SmtTerm), (∀ st ∈ acc, mk st.1 = true) →
      ∀ st ∈ gs.foldl (addStep mk) acc, mk st.1 = true from this [] (by simp)
  induction gs with
  | nil => intro acc h; exact h
  | cons x gs ih =>
    intro acc h
    refine ih _ fun st hst => ?_
    rcases mem_addStep hst with hst | ⟨c, _, _, _, hc, _, rfl⟩
    · exact h st hst
    · exact hc

end Inox.Rules.Coverage.Gen
