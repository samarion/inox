/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RuleSteps
public import Std.Data.String.ToNat
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtTranslate
import all Cpc.SmtTyping

@[expose] public section

/-!
# The clauses that introduce new symbols are accepted

The rules `Define`, `Hypothesis`, `Root`, `Enables` and `Outside` of Inox each introduce a symbol
(`Intro`). The checker reads their clauses with `ruleSteps`, which makes a step of each symbol,
puts the steps in an order with `orderSteps`, and accepts them where each is fresh in turn
(`stepsFreshB`). This module proves that it does, for terms of any types:

- `ruleSteps_read`: `ruleSteps` reads any sequence of rules, of these kinds and of others, where no
  two rules but `Enables` rules introduce the same symbol, which `RuleChecker` checks in Inox.
  The clause of a `Define`, `Hypothesis`, `Root` or `Outside` rule is that of its step; that of an
  `Enables` rule is one of the step of its target, or follows from the definition of its blocker, or
  is a fact; and no two steps introduce the same constant.
- `orderSteps_fresh`: `orderSteps` finds an order in which the steps are fresh wherever there is
  one (`Acyclic`), whatever order Inox applies the rules in.
- `Read.fresh` puts the two together, and `addDefinitions_fresh` adds the definitions of the local
  symbols of the instances.

What Inox has to meet is `InOrder`: that the symbols have an order in which each comes after those
that the other arguments of its step mention. The solver may apply the rule that defines a symbol
after rules that mention it, as for the `rest` of an open conjunction. An `Enables` rule is a step
only as the first of its target, so that the blockers found later may depend on the target; that the
first one doesn't is up to Inox, as `QuantificationTemplates` sees to for the blockers of matchers.
-/

namespace Inox.Rules.Coverage.Introduced

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-! ## The order of the steps -/

/-- A clause of the step mentions the name `s`. -/
def Mentions (st : Step) (s : native_String) : Prop :=
  ∃ t ∈ st.clauses, mentionsName s (__eo_to_smt t) = true

/-- The symbols of the steps have an order in which each step comes after those whose constants
its clauses mention. -/
def Acyclic (sts : List Step) : Prop :=
  ∃ rank : native_String → Nat, ∀ st ∈ sts, ∀ st' ∈ sts, ∀ s s', symName st = some s →
    symName st' = some s' → s ≠ s' → Mentions st s' → rank s' < rank s

/-- What makes a step fresh but for its place: its constant is one, which nothing else of the step
mentions, and its clauses are Booleans. -/
structure Introduces (st : Step) : Prop where
  notFact : st.isFact = false
  const : ∃ s T, __eo_to_smt st.const = .UConst s T ∧ Unreserved s ∧
    ∀ t ∈ st.parts, mentions s T (__eo_to_smt t) = false
  bool : ∀ t ∈ st.clauses, __smtx_typeof (__eo_to_smt t) = SmtType.Bool
  wf : st.wf = true

theorem Introduces.name {st : Step} (h : Introduces st) : ∃ s, symName st = some s := by
  obtain ⟨s, T, hc, -⟩ := h.const
  exact ⟨s, by simp [symName, hc, asConst]⟩

theorem Introduces.freshB {st : Step} (h : Introduces st) {names : Std.HashSet native_String}
    (hn : ∀ s, symName st = some s → names.contains s = false) : freshB st names = true := by
  obtain ⟨s, T, hc, hr, hp⟩ := h.const
  have hs := hn s (by simp [symName, hc, asConst])
  simp only [Inox.freshB, hc, asConst, h.notFact, hs, h.wf, Bool.not_false, Bool.true_and,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨hr, fun t ht => by rw [hp t ht]; rfl⟩, h.bool⟩

theorem mem_introducedNames {s : native_String} (sts : List Step) :
    (introducedNames sts).contains s = true ↔ ∃ st ∈ sts, symName st = some s := by
  have key : ∀ (sts : List Step) (acc : Std.HashSet native_String),
      (sts.foldl (fun acc st => match symName st with
        | some s => acc.insert s
        | none => acc) acc).contains s = true ↔
      acc.contains s = true ∨ ∃ st ∈ sts, symName st = some s := by
    intro sts
    induction sts with
    | nil => intro acc; simp
    | cons st sts ih =>
      intro acc
      rw [List.foldl_cons, ih]
      cases hs : symName st with
      | none => simp [hs]
      | some s' =>
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons,
          exists_eq_or_imp, hs, Option.some.injEq]
        constructor
        · rintro ((h | h) | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inl (.inr h)
          · exact .inl (.inl h)
          · exact .inr h
  exact (key sts {}).trans (by simp)

theorem mentions_iff {st : Step} {s : native_String} {acc : Std.HashSet native_String} :
    (addClauseNames acc st.clauses).contains s = true ↔ acc.contains s = true ∨ Mentions st s := by
  rw [contains_addClauseNames, Bool.or_eq_true, List.any_eq_true]; rfl

theorem readyB_iff {names : Std.HashSet native_String} {st : Step} :
    readyB names st = true ↔
      ∀ s, Mentions st s → symName st = some s ∨ names.contains s = false := by
  simp only [readyB, List.all_eq_true, Std.HashSet.mem_toList, ← Std.HashSet.contains_iff_mem,
    mentions_iff, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true]
  simp

/-- Each step comes after those whose constants its clauses mention, and its constant is not of
`names`. -/
def Ordered (names : native_String → Prop) (sts : List Step) : Prop :=
  (∀ st ∈ sts, ∀ s, symName st = some s → ¬ names s) ∧
    sts.Pairwise fun st st' => ∀ s', symName st' = some s' → ¬ Mentions st s'

theorem orderedB_iff : ∀ {names : Std.HashSet native_String} {sts : List Step},
    orderedB names sts = true ↔ Ordered (names.contains · = true) sts
  | _, [] => by simp [orderedB, Ordered]
  | names, st :: sts => by
    rw [orderedB, Bool.and_eq_true, orderedB_iff]
    simp only [Ordered, mentions_iff, not_or, List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun s hs => ?_, fun st' h s hs => (h2 st' h s hs).1⟩,
        fun st' h s hs => (h2 st' h s hs).2, h3⟩
      rw [hs] at h1; simpa using h1
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨?_, fun st' h s hs => ⟨h2 st' h s hs, h3 st' h s hs⟩, h4⟩
      split
      · next s hs => simpa using h1 s hs
      · rfl

/-- Steps in their order are fresh in turn. -/
theorem stepsFreshB_of_ordered : ∀ {sts : List Step} {names : Std.HashSet native_String},
    (∀ st ∈ sts, Introduces st) → Ordered (names.contains · = true) sts →
      stepsFreshB names sts = true
  | [], _, _, _ => rfl
  | st :: sts, names, hi, ho => by
    have h := orderedB_iff.mpr ho
    rw [orderedB, Bool.and_eq_true] at h
    rw [stepsFreshB, Bool.and_eq_true]
    refine ⟨(hi st List.mem_cons_self).freshB fun s hs => ?_,
      stepsFreshB_of_ordered (fun st' h' => hi st' (List.mem_cons_of_mem _ h'))
        (orderedB_iff.mp h.2)⟩
    simpa using ho.1 st List.mem_cons_self s hs

/-- Steps of different names with the same name are the same. -/
theorem eq_of_symName {sts : List Step} (hd : sts.Pairwise fun a b => symName a ≠ symName b)
    {a b : Step} (ha : a ∈ sts) (hb : b ∈ sts) (h : symName a = symName b) : a = b :=
  List.Pairwise.forall_of_forall_of_flip (R := fun a b => symName a = symName b → a = b)
    (fun _ _ _ => rfl) (hd.imp fun h h' => absurd h' h) (hd.imp fun h h' => absurd h'.symm h)
    ha hb h

/-- What the rounds give: a permutation of the steps, those placed in their order and before those
that are left. -/
theorem placeRounds_spec : ∀ (n : Nat) (sts : List Step),
    ((placeRounds n sts).1 ++ (placeRounds n sts).2).Perm sts ∧
      (sts.Pairwise (fun a b => symName a ≠ symName b) →
        (placeRounds n sts).1.Pairwise (fun st st' => ∀ s', symName st' = some s' → ¬ Mentions st s'))
  | 0, sts => by simp [placeRounds]
  | n + 1, sts => by
    rw [placeRounds]
    split
    · simp
    · obtain ⟨hp, ho⟩ := placeRounds_spec n (sts.filter (!readyB (introducedNames sts) ·))
      have hall := (List.filter_append_perm (readyB (introducedNames sts)) sts)
      refine ⟨?_, fun hd => ?_⟩
      · simp only [List.append_assoc]
        exact (List.Perm.append_left _ hp).trans hall
      · have hsub : ∀ st ∈ (placeRounds n (sts.filter (!readyB (introducedNames sts) ·))).1,
            st ∈ sts ∧ readyB (introducedNames sts) st = false := fun st h => by
          have := hp.mem_iff.mp (List.mem_append_left _ h)
          simpa using List.mem_filter.mp this
        have hready : ∀ st ∈ sts, readyB (introducedNames sts) st = true → ∀ st' ∈ sts,
            symName st ≠ symName st' → ∀ s', symName st' = some s' → ¬ Mentions st s' := by
          intro st _ hr st' h' hne s' hs' hm
          rcases readyB_iff.mp hr s' hm with h | h
          · exact hne (h.trans hs'.symm)
          · rw [(mem_introducedNames sts).mpr ⟨st', h', hs'⟩] at h; cases h
        refine List.pairwise_append.mpr ⟨?_, ho (hd.sublist List.filter_sublist), ?_⟩
        · refine (hd.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hne => ?_
          have ha := List.mem_filter.mp ha
          exact hready a ha.1 ha.2 b (List.mem_filter.mp hb).1 hne
        · intro a ha b hb
          have ha := List.mem_filter.mp ha
          obtain ⟨hb1, hb2⟩ := hsub b hb
          refine hready a ha.1 ha.2 b hb1 fun he => ?_
          -- the steps have different names, so that these two are the same
          have : a = b := eq_of_symName hd ha.1 hb1 he
          rw [this, hb2] at ha; cases ha.2

theorem Acyclic.sublist {sts sts' : List Step} (h : Acyclic sts) (hs : ∀ st ∈ sts', st ∈ sts) :
    Acyclic sts' :=
  h.imp fun _ h st hst st' hst' => h st (hs st hst) st' (hs st' hst')

/-- The rounds place all the steps where they have an order. -/
theorem placeRounds_complete : ∀ {n : Nat} {sts : List Step}, sts.length ≤ n → Acyclic sts →
    (∀ st ∈ sts, ∃ s, symName st = some s) → (placeRounds n sts).2 = []
  | 0, sts, hn, _, _ => by
    simpa [placeRounds] using hn
  | n + 1, sts, hn, ha, hname => by
    rw [placeRounds]
    split
    · next hemp =>
      -- no step is ready, so that each mentions the constant of one of a lower rank
      obtain ⟨rank, hr⟩ := ha
      have hno : ∀ st ∈ sts, readyB (introducedNames sts) st = false := by
        simpa [List.filter_eq_nil_iff] using hemp
      have key : ∀ k, ∀ st ∈ sts, ∀ s, symName st = some s → rank s = k → False := by
        intro k
        induction k using Nat.strongRecOn with
        | _ k ih =>
          intro st hst s hs hk
          have hnr : ¬ ∀ s, Mentions st s → symName st = some s ∨ (introducedNames sts).contains s = false :=
            fun h => absurd (hno st hst) (by simp [readyB_iff.mpr h])
          refine hnr fun s' hm => ?_
          by_cases he : symName st = some s'
          · exact .inl he
          · refine .inr ?_
            cases hc : (introducedNames sts).contains s' with
            | false => rfl
            | true =>
              obtain ⟨st', hst', hs'⟩ := (mem_introducedNames sts).mp hc
              exact (ih (rank s') (hk ▸ hr st hst st' hst' s s' hs hs'
                (fun h => he (h ▸ hs)) hm) st' hst' s' hs' rfl).elim
      cases sts with
      | nil => rfl
      | cons st sts =>
        obtain ⟨s, hs⟩ := hname st List.mem_cons_self
        exact (key _ st List.mem_cons_self s hs rfl).elim
    · next hemp =>
      have hlen : (sts.filter (!readyB (introducedNames sts) ·)).length < sts.length := by
        have h := (List.filter_append_perm (readyB (introducedNames sts)) sts).length_eq
        have hpos : 0 < (sts.filter (readyB (introducedNames sts))).length := by
          rw [List.length_pos_iff]; simpa using hemp
        rw [List.length_append] at h; omega
      exact placeRounds_complete (by omega) (ha.sublist fun _ h => List.mem_of_mem_filter h)
        fun st h => hname st (List.mem_of_mem_filter h)

theorem filterMap_range_getElem? : ∀ l : List Step,
    (List.range l.length).filterMap (l.toArray[·]?) = l
  | [] => rfl
  | a :: l => by
    have h := filterMap_range_getElem? l
    simp only [List.getElem?_toArray] at h ⊢
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp [List.filterMap_map, h]

/-- `orderSteps` keeps the steps, and puts them in an order where they have one. -/
theorem orderSteps_spec (sts : List Step) :
    (orderSteps sts).Perm sts ∧ (Acyclic sts → (∀ st ∈ sts, ∃ s, symName st = some s) →
      sts.Pairwise (fun a b => symName a ≠ symName b) →
        (orderSteps sts).Pairwise (fun st st' => ∀ s', symName st' = some s' → ¬ Mentions st s')) := by
  unfold orderSteps orderStepsPlaced
  generalize orderTried sts = p
  obtain ⟨places, n⟩ := p
  dsimp only
  split
  · next h =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨hp, ho⟩, hl⟩ := h
    have hperm : (places.filterMap (sts.toArray[·]?)).Perm sts := by
      have h := (hp ▸ List.mergeSort_perm places (fun a b => decide (a ≤ b))).filterMap
        (sts.toArray[·]?)
      rw [filterMap_range_getElem?] at h
      exact h.symm
    generalize places.filterMap (sts.toArray[·]?) = ord at hperm ho hl ⊢
    have hd := List.take_append_drop n ord
    generalize ord.take n = done at ho hl hd ⊢
    generalize ord.drop n = left at hl hd ⊢
    subst hd
    obtain ⟨hq, hw⟩ := placeRounds_spec left.length left
    refine ⟨by rw [List.append_assoc]; exact (List.Perm.append_left _ hq).trans hperm,
      fun ha hname hdis => ?_⟩
    have hin : ∀ st ∈ left, st ∈ sts := fun st h =>
      hperm.mem_iff.mp (List.mem_append_right _ h)
    have hdis' := (hperm.symm.pairwise hdis fun h => h.symm)
    rw [placeRounds_complete (Nat.le_refl _) (ha.sublist hin) fun st h => hname st (hin st h)] at hq ⊢
    rw [List.append_nil] at hq ⊢
    refine List.pairwise_append.mpr ⟨(orderedB_iff.mp ho).2, hw (List.pairwise_append.mp hdis').2.1,
      fun a ha b hb s' hs' hm => ?_⟩
    have hb := hq.mem_iff.mp hb
    rcases hl with hl | hl
    · rw [List.isEmpty_iff.mp hl] at hb; cases hb
    · refine (orderedB_iff.mp hl).1 (.root b.const) (List.mem_map_of_mem hb) s' hs' ?_
      obtain ⟨t, ht, hm⟩ := hm
      rw [contains_addClauseNames, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨t, List.mem_flatMap.mpr ⟨a, ha, ht⟩, hm⟩
  · obtain ⟨hq, hw⟩ := placeRounds_spec sts.length sts
    refine ⟨hq, fun ha hname hdis => ?_⟩
    rw [placeRounds_complete (Nat.le_refl _) ha hname, List.append_nil]
    exact hw hdis

/-- **The steps are fresh in the order that the checker puts them in**: those of any constants,
each introduced once and not by a base clause, and that have an order at all. -/
theorem orderSteps_fresh {base : List Term} {sts : List Step} (hi : ∀ st ∈ sts, Introduces st)
    (hb : ∀ st ∈ sts, ∀ s, symName st = some s → (addClauseNames {} base).contains s = false)
    (hd : sts.Pairwise fun a b => symName a ≠ symName b) (ha : Acyclic sts) :
    stepsFreshB (addClauseNames {} base) (orderSteps sts) = true := by
  obtain ⟨hp, ho⟩ := orderSteps_spec sts
  refine stepsFreshB_of_ordered (fun st h => hi st (hp.mem_iff.mp h)) ⟨fun st h s hs => ?_,
    ho ha (fun st h => (hi st h).name) hd⟩
  simp [hb st (hp.mem_iff.mp h) s hs]

/-! ## The rules that introduce a symbol -/

/-- The rules of Inox that introduce a symbol (`Rule` of `RuleKernel.scala`), on the terms that
Logos reads: the condition of a `Hypothesis` is what follows the literal in the conjunction. -/
inductive Intro where
  | define (guard : Option Term) (literal value : Term)
  | hypothesis (literal condition fact : Term)
  | root (start : Term)
  | enables (blocker target : Term)
  | outside (start element set : Term) (sets : List Term)

namespace Intro

/-- The name of the kind. -/
def kind : Intro → String
  | define .. => "Define" | hypothesis .. => "Hypothesis" | root .. => "Root"
  | enables .. => "Enables" | outside .. => "Outside"

/-- The symbol that the rule introduces. -/
def sym : Intro → Term
  | define _ l _ => l | hypothesis l _ _ => l | root s => s | enables _ t => t | outside _ e _ _ => e

/-- The other arguments. -/
def others : Intro → List Term
  | define g _ v => g.toList ++ [v]
  | hypothesis _ c f => [c, f]
  | root _ => []
  | enables b _ => [b]
  | outside s _ c cs => s :: c :: cs

/-- The clauses that the rule builds. -/
def clauses : Intro → List Term
  | define none l v => [Extend.mkEq l v]
  | define (some g) l v => [Extend.mkImp g (Extend.mkEq l v)]
  | hypothesis l c f => [Extend.mkImp (Extend.mkAnd l c) f]
  | root s => [s]
  | enables b t => [Extend.mkImp b t]
  | outside s e c cs => (c :: cs).map fun c => Extend.mkImp s (mkNotMember e c)

/-- The step of the rule. -/
def step : Intro → Step
  | define none l v => .define l v
  | define (some g) l v => .defineGuarded l g v
  | hypothesis l c f => .hypothesis l c f
  | root s => .root s
  | enables b t => .enables t [b]
  | outside s e c cs => .outside e s (c :: cs)

def isEnables : Intro → Bool
  | enables .. => true
  | _ => false

theorem step_const (ρ : Intro) : ρ.step.const = ρ.sym := by
  cases ρ with
  | define g => cases g <;> rfl
  | _ => rfl

theorem step_clauses (ρ : Intro) : ρ.step.clauses = ρ.clauses := by
  cases ρ with
  | define g => cases g <;> rfl
  | _ => rfl

theorem step_parts (ρ : Intro) : ρ.step.parts = ρ.others := by
  cases ρ with
  | define g => cases g <;> rfl
  | _ => rfl

end Intro

/-- An application of a rule: one that introduces a symbol, or one of another kind with its
clauses. -/
abbrev App := Intro ⊕ String × List Term

namespace App

/-- The kinds of the rules that introduce a symbol. -/
def introKinds : List String := ["Define", "Hypothesis", "Root", "Enables", "Outside"]

/-- The kind and the clauses, as the certificate gives them. -/
def group : App → String × List Term
  | .inl ρ => (ρ.kind, ρ.clauses)
  | .inr g => g

/-- What Inox applies: a rule that introduces a constant, of an infinite sort if it is an `Outside`
rule, or a rule of another kind. -/
def Ok : App → Prop
  | .inl ρ => (∃ i T, ρ.sym = .UConst i T) ∧ ρ.step.wf = true
  | .inr g => g.1 ∉ introKinds

/-- The number of the literal of the rule, but for the `Enables` rules, which may share their
target: `RuleChecker` checks that no two rules introduce the same one. -/
def literal : App → Option Nat
  | .inl ρ => if ρ.isEnables then none else constNumber ρ.sym
  | .inr _ => none

end App

theorem ruleGroups_apps : ∀ (apps : List App) (rest : List Term),
    ruleGroups (apps.map fun p => (p.group.1, p.group.2.length))
      (apps.flatMap (·.group.2) ++ rest) = apps.map App.group
  | [], _ => rfl
  | p :: apps, rest => by
    simp [ruleGroups, ruleGroups_apps apps rest]

/-! ## Reading the rules -/

/-- Where a clause of a rule goes: to the clauses of a step, to those that follow from a
definition, to the blockers of a target, or to the facts. -/
def Placed (a : RuleAcc) (t : Term) : Prop :=
  (∃ st ∈ a.fresh.toList, t ∈ st.clauses) ∨ (∃ d ∈ a.derived.toList, t = d.clause) ∨
    (∃ i c bs, a.targets.get? i = some (c, bs) ∧ ∃ b ∈ bs.toList, t = Extend.mkImp b c) ∨
    t ∈ a.facts.toList

/-- A clause of the rules. -/
def Has (done : List App) (t : Term) : Prop := ∃ p ∈ done, t ∈ p.group.2

/-- The step is of no counterexample, and its constant is of a sort that the step allows. -/
def Plain (st : Step) : Prop := (∀ c q ψ, st ≠ .skolem c q ψ) ∧ st.wf = true

/-- What holds of the steps once the rules `done` are read. -/
structure Inv (E : RuleEnv) (done : List App) (a : RuleAcc) : Prop where
  /-- each step is of a constant, by one of the shapes that a rule gives -/
  const : ∀ st ∈ a.fresh.toList, ∃ i T, st.const = .UConst i T ∧
    (E.defined.contains i = false ∨ i ∈ done.filterMap App.literal)
  shape : ∀ st ∈ a.fresh.toList, st.isFact = false ∧ Plain st ∧
    ∀ t ∈ st.clauses, Has done t
  /-- no two steps introduce the same constant -/
  nodup : a.fresh.toList.Pairwise fun st st' => constNumber st.const ≠ constNumber st'.const
  target : ∀ i c bs, a.targets.get? i = some (c, bs) → i ∈ a.targetOrder.toList ∧
    (∃ T, c = .UConst i T) ∧ ∀ b ∈ bs.toList, Has done (Extend.mkImp b c)
  known : ∀ i ∈ a.targetOrder.toList, (a.targets.get? i).isSome = true
  order : a.targetOrder.toList.Nodup
  /-- every clause is somewhere -/
  placed : ∀ t, Has done t → Placed a t
  /-- the clauses of the rules that introduce a symbol by themselves are those of its step -/
  steps : ∀ ρ : Intro, .inl ρ ∈ done → ρ.isEnables = false → ρ.step ∈ a.fresh.toList

theorem has_eq_false {a : RuleAcc} {c : Term} :
    a.has c = false ↔ ∀ st ∈ a.fresh.toList, constNumber st.const ≠ constNumber c := by
  simp only [RuleAcc.has, ← Array.any_toList, List.any_eq_false, beq_iff_eq, ne_eq]

/-- What the clause `t` of a rule of another kind gives: a fact, or the step of a constant that no
rule introduces and no step has. -/
def Other (E : RuleEnv) (a a' : RuleAcc) (t : Term) : Prop :=
  a' = a.fact t ∨ ∃ st i T, a' = a.step st ∧ st.const = .UConst i T ∧
    E.defined.contains i = false ∧ a.has st.const = false ∧ st.clauses = [t] ∧
    st.isFact = false ∧ Plain st

theorem freshStep_define_ok {t : Term} {st : Step} (h : freshStep "Define" t = .ok st) :
    st.clauses = [t] ∧ st.isFact = false ∧ Plain st := by
  unfold freshStep at h
  split at h <;> cases h
  · exact ⟨rfl, rfl, nofun, rfl⟩
  · exact ⟨rfl, rfl, nofun, rfl⟩
  all_goals simp_all

theorem constNumber_eq {c : Term} {i : Nat} (h : constNumber c = some i) : ∃ T, c = .UConst i T := by
  unfold constNumber at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem clause_other {E : RuleEnv} {r : Nat} {kind : String} (hk : kind ∉ App.introKinds)
    (a : RuleAcc) (t : Term) : ∃ a', RuleAcc.clause E r kind a t = .ok a' ∧ Other E a a' t := by
  simp only [App.introKinds, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  unfold RuleAcc.clause
  split
  · exact absurd rfl hk.1
  · exact absurd rfl hk.2.1
  · exact absurd rfl hk.2.2.1
  · exact absurd rfl hk.2.2.2.1
  · refine ⟨_, rfl, ?_⟩
    unfold RuleAcc.counterexample
    split
    · next st hst =>
      split
      · next i hi =>
        obtain ⟨T, hc⟩ := constNumber_eq hi
        split
        · exact .inl rfl
        · next h =>
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
          obtain ⟨h1, h2, h3⟩ := freshStep_define_ok hst
          exact .inr ⟨st, i, T, rfl, hc, h.1.1.1, h.1.2, h1, h2, h3⟩
      · exact .inl rfl
    · exact .inl rfl
  · refine ⟨_, rfl, ?_⟩
    unfold RuleAcc.inst
    split
    · next g i T rhs =>
      split
      · next h =>
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
        exact .inr ⟨_, i, T, rfl, rfl, h.1.2, h.2, rfl, rfl, nofun, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · refine ⟨_, rfl, ?_⟩
    unfold RuleAcc.sameLambda
    split
    · next g l i T =>
      split
      · exact .inl rfl
      · next h =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
        exact .inr ⟨_, i, T, rfl, rfl, h.1, h.2, rfl, rfl, nofun, rfl⟩
    · exact .inl rfl
  · exact ⟨_, rfl, .inl rfl⟩

/-- `done'` has what `done` has. -/
structure Sub (done done' : List App) : Prop where
  lit : ∀ i ∈ done.filterMap App.literal, i ∈ done'.filterMap App.literal
  has : ∀ t, Has done t → Has done' t

theorem Placed.mono {a a' : RuleAcc} {t : Term} (h : Placed a t)
    (hf : ∀ st ∈ a.fresh.toList, st ∈ a'.fresh.toList)
    (hd : ∀ d ∈ a.derived.toList, d ∈ a'.derived.toList)
    (ht : ∀ i c bs, a.targets.get? i = some (c, bs) → ∃ bs', a'.targets.get? i = some (c, bs') ∧
      ∀ b ∈ bs.toList, b ∈ bs'.toList)
    (hx : ∀ t ∈ a.facts.toList, t ∈ a'.facts.toList) : Placed a' t := by
  rcases h with ⟨st, h, h'⟩ | ⟨d, h, h'⟩ | ⟨i, c, bs, h, b, hb, h'⟩ | h
  · exact .inl ⟨st, hf st h, h'⟩
  · exact .inr (.inl ⟨d, hd d h, h'⟩)
  · obtain ⟨bs', h1, h2⟩ := ht i c bs h
    exact .inr (.inr (.inl ⟨i, c, bs', h1, b, h2 b hb, h'⟩))
  · exact .inr (.inr (.inr (hx t h)))

/-- One more step, of a constant that no step has. -/
theorem Inv.addStep {E : RuleEnv} {done done' : List App} {a : RuleAcc} (h : Inv E done a)
    (hs : Sub done done') {st : Step} {i : Nat} {T : Term} (hc : st.const = .UConst i T)
    (hd : E.defined.contains i = false ∨ i ∈ done'.filterMap App.literal)
    (hn : a.has st.const = false) (hf : st.isFact = false) (hk : Plain st)
    (hcl : ∀ t ∈ st.clauses, Has done' t)
    (hnew : ∀ t, Has done' t → Has done t ∨ t ∈ st.clauses)
    (hsteps : ∀ ρ : Intro, .inl ρ ∈ done' → ρ.isEnables = false → .inl ρ ∈ done ∨ ρ.step = st) :
    Inv E done' (a.step st) where
  const st' h' := by
    simp only [RuleAcc.step, Array.toList_push, List.mem_append, List.mem_singleton] at h'
    rcases h' with h' | rfl
    · obtain ⟨i, T, h1, h2⟩ := h.const st' h'
      exact ⟨i, T, h1, h2.imp_right (hs.lit i)⟩
    · exact ⟨i, T, hc, hd⟩
  shape st' h' := by
    simp only [RuleAcc.step, Array.toList_push, List.mem_append, List.mem_singleton] at h'
    rcases h' with h' | rfl
    · obtain ⟨h1, h2, h3⟩ := h.shape st' h'
      exact ⟨h1, h2, fun t ht => hs.has t (h3 t ht)⟩
    · exact ⟨hf, hk, hcl⟩
  nodup := by
    simp only [RuleAcc.step, Array.toList_push]
    refine List.pairwise_append.mpr ⟨h.nodup, List.pairwise_singleton .., fun st' h' b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    exact has_eq_false.mp hn st' h'
  target i c bs hi := by
    obtain ⟨h1, h2, h3⟩ := h.target i c bs hi
    exact ⟨h1, h2, fun b hb => hs.has _ (h3 b hb)⟩
  known := h.known
  order := h.order
  placed t ht := by
    rcases hnew t ht with ht | ht
    · exact (h.placed t ht).mono (fun st h => by simp [RuleAcc.step, Array.mem_toList_iff.mp h])
        (fun _ h => h) (fun _ _ bs h => ⟨bs, h, fun _ h => h⟩) fun _ h => h
    · exact .inl ⟨st, by simp [RuleAcc.step], ht⟩
  steps ρ hρ he := by
    simp only [RuleAcc.step, Array.toList_push, List.mem_append, List.mem_singleton]
    exact (hsteps ρ hρ he).imp (h.steps ρ · he) id

/-- More facts. -/
theorem Inv.addFacts {E : RuleEnv} {done done' : List App} {a : RuleAcc} (h : Inv E done a)
    (hs : Sub done done') (fs : Array Term)
    (hnew : ∀ t, Has done' t → Has done t ∨ t ∈ fs.toList)
    (hsteps : ∀ ρ : Intro, .inl ρ ∈ done' → ρ.isEnables = false → .inl ρ ∈ done) :
    Inv E done' { a with facts := a.facts ++ fs } where
  const st h' := by
    obtain ⟨i, T, h1, h2⟩ := h.const st h'
    exact ⟨i, T, h1, h2.imp_right (hs.lit i)⟩
  shape st h' := by
    obtain ⟨h1, h2, h3⟩ := h.shape st h'
    exact ⟨h1, h2, fun t ht => hs.has t (h3 t ht)⟩
  nodup := h.nodup
  target i c bs hi := by
    obtain ⟨h1, h2, h3⟩ := h.target i c bs hi
    exact ⟨h1, h2, fun b hb => hs.has _ (h3 b hb)⟩
  known := h.known
  order := h.order
  placed t ht := by
    rcases hnew t ht with ht | ht
    · refine (h.placed t ht).mono (fun _ h => h) (fun _ h => h)
        (fun _ _ bs h => ⟨bs, h, fun _ h => h⟩) fun _ h => ?_
      rw [Array.toList_append]; exact List.mem_append_left _ h
    · refine .inr (.inr (.inr ?_))
      rw [Array.toList_append]; exact List.mem_append_right _ ht
  steps ρ hρ he := h.steps ρ (hsteps ρ hρ he) he

theorem push_eq_append (a : RuleAcc) (t : Term) :
    a.fact t = { a with facts := a.facts ++ #[t] } := by
  simp [RuleAcc.fact]

theorem has_append {l l' : List App} {t : Term} : Has (l ++ l') t ↔ Has l t ∨ Has l' t := by
  simp only [Has, List.mem_append, or_and_right, exists_or]

theorem has_singleton {p : App} {t : Term} : Has [p] t ↔ t ∈ p.group.2 := by
  simp [Has]

theorem Sub.append (done l : List App) : Sub done (done ++ l) where
  lit i h := by rw [List.filterMap_append]; exact List.mem_append_left _ h
  has _ h := has_append.mpr (.inl h)

/-- A rule of another kind. -/
theorem Inv.other {E : RuleEnv} {done : List App} {a : RuleAcc} {kind : String} {r : Nat}
    (hk : kind ∉ App.introKinds) : ∀ {ts ts0 : List Term},
    Inv E (done ++ [.inr (kind, ts0)]) a → ∃ a', ts.foldlM (RuleAcc.clause E r kind) a = .ok a' ∧
      Inv E (done ++ [.inr (kind, ts0 ++ ts)]) a'
  | [], ts0, h => ⟨a, rfl, by simpa using h⟩
  | t :: ts, ts0, h => by
    obtain ⟨a1, h1, h2⟩ := clause_other (E := E) (r := r) hk a t
    have hs : Sub (done ++ [.inr (kind, ts0)]) (done ++ [.inr (kind, ts0 ++ [t])]) :=
      ⟨fun i h => by simpa [List.filterMap_append, App.literal] using h, fun t' h => by
        rw [has_append, has_singleton] at h ⊢
        exact h.imp_right fun h => List.mem_append_left _ h⟩
    have hnew : ∀ t', Has (done ++ [.inr (kind, ts0 ++ [t])]) t' →
        Has (done ++ [.inr (kind, ts0)]) t' ∨ t' = t := fun t' h => by
      rw [has_append, has_singleton] at h ⊢
      simp only [App.group, List.mem_append, List.mem_singleton] at h ⊢
      exact or_assoc.mpr h
    have hst : ∀ ρ : Intro, (.inl ρ : App) ∈ done ++ [.inr (kind, ts0 ++ [t])] →
        ρ.isEnables = false → (.inl ρ : App) ∈ done ++ [.inr (kind, ts0)] := fun ρ h _ => by
      simpa using h
    have hinv : Inv E (done ++ [.inr (kind, ts0 ++ [t])]) a1 := by
      rcases h2 with rfl | ⟨st, i, T, rfl, hc, hd, hn, hcl, hf, hk⟩
      · rw [push_eq_append]
        exact h.addFacts hs _ (fun t' h => by simpa using hnew t' h) hst
      · refine h.addStep hs hc (.inl hd) hn hf hk (fun t' ht => ?_)
          (fun t' h => by simpa [hcl] using hnew t' h) fun ρ h he => .inl (hst ρ h he)
        rw [hcl, List.mem_singleton] at ht
        rw [has_append, has_singleton, ht]; exact .inr (by simp [App.group])
    obtain ⟨a2, h3, h4⟩ := Inv.other hk (ts := ts) hinv
    refine ⟨a2, ?_, by simpa using h4⟩
    rw [List.foldlM_cons, h1]; exact h3

/-- An `Enables` rule. -/
theorem Inv.enables {E : RuleEnv} {done : List App} {a : RuleAcc} (h : Inv E done a) (b : Term)
    (i : Nat) (T : Term) : ∃ a', a.enables E (Extend.mkImp b (.UConst i T)) = .ok a' ∧
      Inv E (done ++ [.inl (.enables b (.UConst i T))]) a' := by
  have hs := Sub.append done [.inl (.enables b (.UConst i T))]
  have hnew : ∀ t, Has (done ++ [.inl (.enables b (.UConst i T))]) t →
      Has done t ∨ t = Extend.mkImp b (.UConst i T) := fun t h => by
    rw [has_append, has_singleton] at h
    simpa [App.group, Intro.clauses] using h
  have hself : Has (done ++ [.inl (.enables b (.UConst i T))]) (Extend.mkImp b (.UConst i T)) :=
    has_append.mpr (.inr (has_singleton.mpr (by simp [App.group, Intro.clauses])))
  have hst : ∀ ρ : Intro, (.inl ρ : App) ∈ done ++ [.inl (.enables b (.UConst i T))] →
      ρ.isEnables = false → (.inl ρ : App) ∈ done := fun ρ h he => by
    simp only [List.mem_append, List.mem_singleton, Sum.inl.injEq] at h
    rcases h with h | rfl
    · exact h
    · cases he
  have key : ∃ a', RuleAcc.enables.blocker a (Extend.mkImp b (.UConst i T)) i b (.UConst i T) = .ok a' ∧
      Inv E (done ++ [.inl (.enables b (.UConst i T))]) a' := by
    unfold RuleAcc.enables.blocker
    split
    · next c' bs hget =>
      split
      · next he =>
        obtain rfl := eq_of_beq he
        refine ⟨_, rfl, ?_⟩
        refine {
          const := fun st h' => ?_, shape := fun st h' => ?_, nodup := h.nodup,
          target := fun j c bs' hj => ?_, order := h.order, placed := fun t ht => ?_,
          known := fun j hj => ?_,
          steps := fun ρ hρ he => h.steps ρ (hst ρ hρ he) he }
        · obtain ⟨i, T, h1, h2⟩ := h.const st h'
          exact ⟨i, T, h1, h2.imp_right (hs.lit i)⟩
        · obtain ⟨h1, h2, h3⟩ := h.shape st h'
          exact ⟨h1, h2, fun t ht => hs.has t (h3 t ht)⟩
        · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj
          split at hj
          · next hij =>
            obtain rfl := eq_of_beq hij
            cases hj
            obtain ⟨h1, h2, h3⟩ := h.target i _ bs hget
            refine ⟨h1, h2, fun b' hb => ?_⟩
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hb
            rcases hb with hb | rfl
            · exact hs.has _ (h3 b' hb)
            · exact hself
          · obtain ⟨h1, h2, h3⟩ := h.target j c bs' hj
            exact ⟨h1, h2, fun b hb => hs.has _ (h3 b hb)⟩
        · have := h.known j hj
          simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at this ⊢
          split
          · rfl
          · exact this
        · rcases hnew t ht with ht | rfl
          · refine (h.placed t ht).mono (fun _ h => h) (fun _ h => h) (fun j c bs' hj => ?_)
              fun _ h => h
            simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj hget ⊢
            split
            · next hij =>
              obtain rfl := eq_of_beq hij
              rw [hget] at hj; cases hj
              exact ⟨_, rfl, fun b hb => by simp [Array.mem_toList_iff.mp hb]⟩
            · exact ⟨bs', hj, fun _ h => h⟩
          · exact .inr (.inr (.inl ⟨i, .UConst i T, bs.push b, by simp, b, by simp, rfl⟩))
      · refine ⟨_, rfl, ?_⟩
        rw [push_eq_append]
        exact h.addFacts hs _ (fun t h => by simpa using hnew t h) hst
    · next hget =>
      refine ⟨_, rfl, ?_⟩
      refine {
        const := fun st h' => ?_, shape := fun st h' => ?_, nodup := h.nodup,
        target := fun j c bs' hj => ?_, known := fun j hj => ?_, order := ?_, placed := fun t ht => ?_,
        steps := fun ρ hρ he => h.steps ρ (hst ρ hρ he) he }
      · obtain ⟨i, T, h1, h2⟩ := h.const st h'
        exact ⟨i, T, h1, h2.imp_right (hs.lit i)⟩
      · obtain ⟨h1, h2, h3⟩ := h.shape st h'
        exact ⟨h1, h2, fun t ht => hs.has t (h3 t ht)⟩
      · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj
        split at hj
        · next hij =>
          obtain rfl := eq_of_beq hij
          cases hj
          exact ⟨by simp, ⟨T, rfl⟩, fun b' hb => by
            obtain rfl : b' = b := by simpa using hb
            exact hself⟩
        · obtain ⟨h1, h2, h3⟩ := h.target j c bs' hj
          exact ⟨by simp [Array.mem_toList_iff.mp h1], h2, fun b hb => hs.has _ (h3 b hb)⟩
      · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        split
        · rfl
        · next hij =>
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hj
          rcases hj with hj | rfl
          · exact h.known j hj
          · simp at hij
      · simp only [Array.toList_push]
        refine List.nodup_append.mpr ⟨h.order, List.pairwise_singleton .., fun j hj j' hj' he => ?_⟩
        have := h.known j hj
        rw [he, List.mem_singleton.mp hj', hget] at this; cases this
      · rcases hnew t ht with ht | rfl
        · refine (h.placed t ht).mono (fun _ h => h) (fun _ h => h) (fun j c bs' hj => ?_)
            fun _ h => h
          simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj hget ⊢
          split
          · next hij =>
            obtain rfl := eq_of_beq hij
            rw [hget] at hj; cases hj
          · exact ⟨bs', hj, fun _ h => h⟩
        · exact .inr (.inr (.inl ⟨i, .UConst i T, #[b], by simp, b, by simp, rfl⟩))
  show ∃ a', (match (constNumber b).bind E.defs.get? with
      | some rhs => if inConj (.UConst i T) rhs then
          Except.ok { a with derived := a.derived.push ⟨b, rhs, .UConst i T⟩ }
        else RuleAcc.enables.blocker a (Extend.mkImp b (.UConst i T)) i b (.UConst i T)
      | none => RuleAcc.enables.blocker a (Extend.mkImp b (.UConst i T)) i b (.UConst i T)) = .ok a' ∧ _
  split
  · next rhs _ =>
    split
    · refine ⟨_, rfl, ?_⟩
      refine {
        const := fun st h' => ?_, shape := fun st h' => ?_, nodup := h.nodup, known := h.known,
        target := fun j c bs' hj => ?_, order := h.order, placed := fun t ht => ?_,
        steps := fun ρ hρ he => h.steps ρ (hst ρ hρ he) he }
      · obtain ⟨i, T, h1, h2⟩ := h.const st h'
        exact ⟨i, T, h1, h2.imp_right (hs.lit i)⟩
      · obtain ⟨h1, h2, h3⟩ := h.shape st h'
        exact ⟨h1, h2, fun t ht => hs.has t (h3 t ht)⟩
      · obtain ⟨h1, h2, h3⟩ := h.target j c bs' hj
        exact ⟨h1, h2, fun b hb => hs.has _ (h3 b hb)⟩
      · rcases hnew t ht with ht | rfl
        · exact (h.placed t ht).mono (fun _ h => h) (fun d h => by simp [Array.mem_toList_iff.mp h])
            (fun _ _ bs h => ⟨bs, h, fun _ h => h⟩) fun _ h => h
        · exact .inr (.inl ⟨⟨b, rhs, .UConst i T⟩, by simp, rfl⟩)
    · exact key
  · exact key

theorem outsideParts_clause (s e c : Term) :
    RuleAcc.outsideParts (Extend.mkImp s (mkNotMember e c)) = some (e, s, c) := rfl

theorem outsideParts_clauses (s e c : Term) (cs : List Term) :
    (Intro.outside s e c cs).clauses.map RuleAcc.outsideParts =
      (c :: cs).map fun c => some (e, s, c) := by
  simp only [Intro.clauses, List.map_map]; rfl

/-- What a rule that introduces a symbol by itself gives, where no step has the symbol: its step. -/
theorem rule_intro (E : RuleEnv) (a : RuleAcc) {ρ : Intro} (he : ρ.isEnables = false)
    (hn : a.has ρ.sym = false) (r : Nat) :
    a.rule E (App.group (.inl ρ), r) = .ok (a.step ρ.step) := by
  cases ρ with
  | define g l v => cases g <;> rfl
  | hypothesis l c f => rfl
  | root s => rfl
  | enables b t => cases he
  | outside s e c cs =>
    show Except.ok (a.outside (Intro.outside s e c cs).clauses) = _
    have h1 : (Intro.outside s e c cs).clauses.filterMap RuleAcc.outsideParts =
        (c :: cs).map fun c => (e, s, c) := by
      have := congrArg (List.filterMap id) (outsideParts_clauses s e c cs)
      simpa [List.filterMap_map, Function.comp_def] using this
    have hn' : a.has e = false := hn
    unfold RuleAcc.outside
    rw [outsideParts_clauses, h1]
    simp [hn', Intro.step, Function.comp_def]

/-- **Every rule is read**, and each clause goes where `Inv` says. -/
theorem rules_read {E : RuleEnv} : ∀ {todo done : List App} {a : RuleAcc} (k : Nat), Inv E done a →
    (∀ p ∈ todo, p.Ok) → ((done ++ todo).filterMap App.literal).Nodup →
    (∀ p ∈ todo, ∀ i, App.literal p = some i → E.defined.contains i = true) →
    ∃ a', ((todo.map App.group).zipIdx k).foldlM (RuleAcc.rule E) a = .ok a' ∧ Inv E (done ++ todo) a'
  | [], done, a, _, h, _, _, _ => ⟨a, rfl, by simpa using h⟩
  | p :: todo, done, a, k, h, hok, hd, hdef => by
    have hone : ∃ a', a.rule E (p.group, k) = .ok a' ∧ Inv E (done ++ [p]) a' := by
      have hp := hok p List.mem_cons_self
      cases p with
      | inr g =>
        obtain ⟨kind, ts⟩ := g
        have h0 : Inv E (done ++ [.inr (kind, [])]) a := by
          have := h.addFacts (Sub.append done [.inr (kind, [])]) #[]
            (fun t h => by rw [has_append, has_singleton] at h; simpa [App.group] using h)
            (fun ρ h _ => by simpa using h)
          simpa using this
        obtain ⟨a', h1, h2⟩ := Inv.other hp (r := k) (ts := ts) h0
        refine ⟨a', ?_, by simpa using h2⟩
        rw [← h1]
        unfold RuleAcc.rule
        split
        · next heq =>
          simp only [App.group, Prod.mk.injEq] at heq
          exact absurd (by simp [App.introKinds, heq.1.1]) hp
        · next heq => cases heq; rfl
      | inl ρ =>
        obtain ⟨⟨i, T, hs⟩, hw⟩ := hp
        cases he : ρ.isEnables with
        | true =>
          cases ρ with
          | enables b t =>
            obtain rfl : t = .UConst i T := hs
            obtain ⟨a', h1, h2⟩ := h.enables b i T
            refine ⟨a', ?_, h2⟩
            show [Extend.mkImp b (.UConst i T)].foldlM (RuleAcc.clause E k "Enables") a = _
            rw [List.foldlM_cons]
            show (a.enables E (Extend.mkImp b (.UConst i T)) >>= fun a => pure a) = _
            rw [h1]; rfl
          | _ => cases he
        | false =>
          have hl : App.literal (.inl ρ) = some i := by simp [App.literal, he, hs, constNumber]
          have hn : a.has ρ.sym = false := has_eq_false.mpr fun st hst hc => by
            obtain ⟨j, T', h1, h2⟩ := h.const st hst
            rw [h1, hs] at hc
            obtain rfl : j = i := by simpa [constNumber] using hc
            rcases h2 with h2 | h2
            · rw [hdef _ List.mem_cons_self _ hl] at h2; cases h2
            · rw [List.filterMap_append, List.filterMap_cons, hl, List.nodup_append] at hd
              exact hd.2.2 j h2 j List.mem_cons_self rfl
          have hc : ρ.step.const = .UConst i T := ρ.step_const.trans hs
          refine ⟨_, rule_intro E a he hn k, h.addStep (Sub.append ..) hc (.inr ?_)
            (by rw [ρ.step_const]; exact hn) ?_ ?_ (fun t ht => ?_) (fun t ht => ?_)
            fun ρ' h' _ => ?_⟩
          · rw [List.filterMap_append, List.filterMap_cons, hl]
            exact List.mem_append_right _ List.mem_cons_self
          · cases ρ with
            | define g => cases g <;> rfl
            | _ => rfl
          · cases ρ with
            | define g => cases g <;> exact ⟨nofun, rfl⟩
            | outside s e c cs => exact ⟨nofun, hw⟩
            | enables => cases he
            | _ => exact ⟨nofun, rfl⟩
          · rw [ρ.step_clauses] at ht
            exact has_append.mpr (.inr (has_singleton.mpr ht))
          · rw [has_append, has_singleton] at ht
            rw [ρ.step_clauses]; exact ht
          · simp only [List.mem_append, List.mem_singleton, Sum.inl.injEq] at h'
            exact h'.imp_right (congrArg Intro.step)
    obtain ⟨a1, h1, h2⟩ := hone
    obtain ⟨a2, h3, h4⟩ := rules_read (todo := todo) (k + 1) h2
      (fun p h => hok p (List.mem_cons_of_mem _ h)) (by simpa using hd)
      fun p h => hdef p (List.mem_cons_of_mem _ h)
    refine ⟨a2, ?_, by simpa using h4⟩
    rw [List.map_cons, List.zipIdx_cons, List.foldlM_cons, h1]; exact h3

theorem inv_nil (E : RuleEnv) : Inv E [] {} where
  const := nofun
  shape := nofun
  nodup := List.Pairwise.nil
  target i c bs h := by simp at h
  known := nofun
  order := List.Pairwise.nil
  placed := by rintro t ⟨p, h, -⟩; cases h
  steps := nofun

/-! ## The steps and the facts -/

theorem contains_numbers {i : Nat} (l : List Step) (acc : Std.HashSet Nat) :
    (l.foldl (fun acc st => match constNumber st.const with
      | some i => acc.insert i
      | none => acc) acc).contains i = true ↔
      acc.contains i = true ∨ ∃ st ∈ l, constNumber st.const = some i := by
  induction l generalizing acc with
  | nil => simp
  | cons st l ih =>
    rw [List.foldl_cons, ih]
    cases hs : constNumber st.const with
    | none => simp [hs]
    | some j =>
      simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons,
        exists_eq_or_imp, hs, Option.some.injEq, or_assoc]
      exact or_left_comm

/-- The targets with their blockers. -/
theorem Inv.mem_blockers {E : RuleEnv} {done : List App} {a : RuleAcc} (h : Inv E done a)
    {c : Term} {bs : List Term} {taken : Bool} : (c, bs, taken) ∈ a.blockers ↔
      ∃ i bs', a.targets.get? i = some (c, bs') ∧ bs = bs'.toList ∧
        (taken = true ↔ ∃ st ∈ a.fresh.toList, constNumber st.const = some i) := by
  unfold RuleAcc.blockers
  simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists,
    ← Array.foldl_toList]
  constructor
  · rintro ⟨i, -, c', bs', h1, rfl, rfl, h2⟩
    exact ⟨i, bs', h1, rfl, by rw [← h2]; exact (contains_numbers _ _).trans (by simp)⟩
  · rintro ⟨i, bs', h1, rfl, h2⟩
    refine ⟨i, (h.target i c bs' h1).1, c, bs', h1, rfl, rfl, ?_⟩
    rw [Bool.eq_iff_iff, h2]; exact (contains_numbers _ _).trans (by simp)

/-- The steps that the rules give: of constants, each introduced once, by the clauses of the
rules. -/
structure Read (apps : List App) (sts : List Step) : Prop where
  const : ∀ st ∈ sts, ∃ i T, st.const = .UConst i T
  notFact : ∀ st ∈ sts, st.isFact = false
  notSkolem : ∀ st ∈ sts, Plain st
  clauses : ∀ st ∈ sts, ∀ t ∈ st.clauses, Has apps t
  nodup : sts.Pairwise fun st st' => constNumber st.const ≠ constNumber st'.const

theorem Inv.read {E : RuleEnv} {apps : List App} {a : RuleAcc} (h : Inv E apps a) :
    Read apps a.steps := by
  have hen : ∀ st, st ∈ (a.blockers.filterMap fun (c, bs, taken) =>
      if taken then none else some (Step.enables c (bs.take 1))) → ∃ i T bs',
        a.targets.get? i = some (.UConst i T, bs') ∧ st = .enables (.UConst i T) (bs'.toList.take 1) ∧
        ∀ st ∈ a.fresh.toList, constNumber st.const ≠ some i := by
    intro st hst
    obtain ⟨⟨c, bs, taken⟩, h1, h2⟩ := List.mem_filterMap.mp hst
    obtain ⟨i, bs', h3, rfl, h4⟩ := h.mem_blockers.mp h1
    obtain ⟨-, ⟨T, rfl⟩, -⟩ := h.target i c bs' h3
    cases taken with
    | true => simp at h2
    | false =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and] at h4
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h2
      exact ⟨i, T, bs', h3, h2.symm, h4⟩
  constructor
  · intro st hst
    rcases List.mem_append.mp hst with hst | hst
    · obtain ⟨i, T, h1, -⟩ := h.const st hst; exact ⟨i, T, h1⟩
    · obtain ⟨i, T, bs', -, rfl, -⟩ := hen st hst; exact ⟨i, T, rfl⟩
  · intro st hst
    rcases List.mem_append.mp hst with hst | hst
    · exact (h.shape st hst).1
    · obtain ⟨i, T, bs', -, rfl, -⟩ := hen st hst; rfl
  · intro st hst
    rcases List.mem_append.mp hst with hst | hst
    · exact (h.shape st hst).2.1
    · obtain ⟨i, T, bs', -, rfl, -⟩ := hen st hst; exact ⟨nofun, rfl⟩
  · intro st hst
    rcases List.mem_append.mp hst with hst | hst
    · exact (h.shape st hst).2.2
    · obtain ⟨i, T, bs', h1, rfl, -⟩ := hen st hst
      intro t ht
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
      exact (h.target i _ bs' h1).2.2 b (List.mem_of_mem_take hb)
  · refine List.pairwise_append.mpr ⟨h.nodup, ?_, fun st hst st' hst' => ?_⟩
    · unfold RuleAcc.blockers
      rw [List.filterMap_filterMap]
      refine List.pairwise_filterMap.mpr (h.order.imp fun {i j} hij st hst st' hst' => ?_)
      have key : ∀ i st, ((Option.map (fun x : Term × Array Term => (x.1, x.2.toList,
          (a.fresh.foldl (fun acc st => match constNumber st.const with
            | some i => acc.insert i
            | none => acc) ({} : Std.HashSet Nat)).contains i)) (a.targets.get? i)).bind fun x =>
          if x.2.2 then none else some (Step.enables x.1 (x.2.1.take 1))) = some st →
          constNumber st.const = some i := by
        intro i st h1
        obtain ⟨x, h2, h3⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨⟨c, bs⟩, h4, rfl⟩ := Option.map_eq_some_iff.mp h2
        obtain ⟨-, ⟨T, rfl⟩, -⟩ := h.target i c bs h4
        split at h3
        · cases h3
        · cases h3; rfl
      rw [key i st hst, key j st' hst']
      exact fun h => hij (Option.some.inj h)
    · obtain ⟨i, T, bs', -, rfl, h1⟩ := hen st' hst'
      exact h1 st hst

/-- Every clause of the rules is one of a step, or follows from a definition, or is an `Enables`
clause that is a fact, or another fact. -/
theorem Inv.accounted {E : RuleEnv} {apps : List App} {a : RuleAcc} (h : Inv E apps a) {t : Term}
    (ht : Has apps t) : (∃ st ∈ a.steps, t ∈ st.clauses) ∨ (∃ d ∈ a.derived.toList, t = d.clause) ∨
      t ∈ a.cyclic ∨ t ∈ a.facts.toList := by
  rcases h.placed t ht with ⟨st, h1, h2⟩ | h1 | ⟨i, c, bs, h1, b, hb, rfl⟩ | h1
  · exact .inl ⟨st, List.mem_append_left _ h1, h2⟩
  · exact .inr (.inl h1)
  · have hm := h.mem_blockers (c := c) (bs := bs.toList)
      (taken := decide (∃ st ∈ a.fresh.toList, constNumber st.const = some i)) |>.mpr
        ⟨i, bs, h1, rfl, by simp⟩
    by_cases hk : ∃ st ∈ a.fresh.toList, constNumber st.const = some i
    · refine .inr (.inr (.inl (List.mem_flatMap.mpr ⟨_, hm, ?_⟩)))
      simp only [hk, decide_true, ite_true]
      exact List.mem_map_of_mem hb
    · rw [← List.take_append_drop 1 bs.toList, List.mem_append] at hb
      rcases hb with hb | hb
      · refine .inl ⟨.enables c (bs.toList.take 1), List.mem_append_right _
          (List.mem_filterMap.mpr ⟨_, hm, by rw [decide_eq_false hk]; rfl⟩), ?_⟩
        exact List.mem_map_of_mem hb
      · refine .inr (.inr (.inl (List.mem_flatMap.mpr ⟨_, hm, ?_⟩)))
        simp only [hk, decide_false, Bool.false_eq_true, ite_false]
        exact List.mem_map_of_mem hb
  · exact .inr (.inr (.inr h1))

/-- The constants that the rules introduce are among those that `ruleSteps` finds. -/
theorem introduced_mem {i : Nat} : ∀ (groups : List (String × List Term)) (acc : Std.HashSet Nat),
    (groups.foldl (fun acc (kind, ts) => ts.foldl (fun acc t => match introNumber kind t with
      | some i => acc.insert i
      | none => acc) acc) acc).contains i = true ↔
    acc.contains i = true ∨ ∃ g ∈ groups, ∃ t ∈ g.2, introNumber g.1 t = some i
  | [], acc => by simp
  | (kind, ts) :: groups, acc => by
    have key : ∀ (ts : List Term) (acc : Std.HashSet Nat),
        (ts.foldl (fun acc t => match introNumber kind t with
          | some i => acc.insert i
          | none => acc) acc).contains i = true ↔
        acc.contains i = true ∨ ∃ t ∈ ts, introNumber kind t = some i := by
      intro ts
      induction ts with
      | nil => simp
      | cons t ts ih =>
        intro acc
        rw [List.foldl_cons, ih]
        cases ht : introNumber kind t with
        | none => simp [ht]
        | some j =>
          simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons,
            exists_eq_or_imp, ht, Option.some.injEq, or_assoc]
          exact or_left_comm
    rw [List.foldl_cons]
    refine (introduced_mem groups _).trans ?_
    simp only [List.mem_cons, exists_eq_or_imp, ← or_assoc]
    exact or_congr_left (key ts acc)

theorem introduced_literal {p : App} {i : Nat} (h : p.literal = some i) :
    ∃ t ∈ p.group.2, introNumber p.group.1 t = some i := by
  cases p with
  | inr g => cases h
  | inl ρ =>
    cases ρ with
    | enables b t => cases h
    | define g l v => cases g <;> exact ⟨_, List.mem_cons_self, h⟩
    | outside s e c cs => exact ⟨_, List.mem_cons_self, h⟩
    | _ => exact ⟨_, List.mem_cons_self, h⟩

/-- **What `ruleSteps` gives of the rules that Inox applies**: it reads them all; the rules that
introduce a symbol by themselves become its step; and every clause is one of a step, or follows
from a definition, or is a fact. -/
theorem ruleSteps_read {apps : List App} (rest : List Term) (made : List (Std.HashSet Nat))
    (free : List Nat) (own : Std.HashSet Nat) (hok : ∀ p ∈ apps, p.Ok)
    (hd : (apps.filterMap App.literal).Nodup) :
    ∃ sts facts derived cyclic,
      ruleSteps (apps.map fun p => (p.group.1, p.group.2.length))
        (apps.flatMap (·.group.2) ++ rest) made free own = .ok (sts, facts, derived, cyclic) ∧
      Read apps sts ∧
      (∀ ρ : Intro, .inl ρ ∈ apps → ρ.isEnables = false → ρ.step ∈ sts) ∧
      (∀ t, Has apps t → (∃ st ∈ sts, t ∈ st.clauses) ∨ (∃ d ∈ derived, t = d.clause) ∨
        t ∈ cyclic ∨ t ∈ facts) := by
  unfold ruleSteps
  dsimp only
  rw [ruleGroups_apps, ite_eq_right (by
    simp [List.length_flatMap, List.map_map, Function.comp_def])]
  generalize hE : RuleEnv.mk _ _ _ _ _ = E
  obtain ⟨a, h1, h2⟩ := rules_read (E := E) (todo := apps) 0 (inv_nil E) hok (by simpa using hd)
    fun p hp i hi => by
      obtain ⟨t, h1, h2⟩ := introduced_literal hi
      rw [← hE]
      exact (introduced_mem _ _).mpr (.inr ⟨_, List.mem_map_of_mem hp, t, h1, h2⟩)
  rw [h1]
  rw [List.nil_append] at h2
  refine ⟨_, _, _, _, rfl, h2.read, fun ρ hρ he => List.mem_append_left _ (h2.steps ρ hρ he),
    fun t ht => ?_⟩
  exact (h2.accounted ht).imp_right (.imp_right (.imp_right (List.mem_append_left _)))

/-! ## The steps are accepted -/

theorem uconst_name_inj {i j : Nat} (h : native_uconst_id i = native_uconst_id j) : i = j := by
  have h := List.append_cancel_left h
  have h := (List.map_inj_right fun a b h => Char.toNat_inj.mp h).mp h
  exact Nat.repr_injective (String.toList_inj.mp h)

theorem uconst_unreserved (i : Nat) : Unreserved (native_uconst_id i) := by
  have h : native_string_lit "@u." = [64, 117, 46] := by decide
  show (native_string_lit "@u." ++ _).take 2 ∉ reservedPrefixes
  rw [h]
  show [64, 117] ∉ reservedPrefixes
  decide

/-- The symbols of the steps have an order in which each comes after those that the other
arguments of its step mention. -/
def InOrder (sts : List Step) : Prop :=
  ∃ rank : native_String → Nat, ∀ st ∈ sts, ∀ st' ∈ sts, ∀ s s', symName st = some s →
    symName st' = some s' → (∃ t ∈ st.parts, mentionsName s' (__eo_to_smt t) = true) →
      rank s' < rank s

theorem Read.mentions {apps : List App} {sts : List Step} (h : Read apps sts) {st : Step}
    (hst : st ∈ sts) {s s' : native_String} (hs : symName st = some s) (hne : s ≠ s')
    (hm : Mentions st s') : ∃ t ∈ st.parts, mentionsName s' (__eo_to_smt t) = true := by
  have hc : mentionsName s' (__eo_to_smt st.const) = false := by
    obtain ⟨i, T, hc⟩ := h.const st hst
    have hs : some (native_uconst_id i) = some s := by rw [← hs, symName, hc]; rfl
    rw [hc]
    show (native_uconst_id i == s') = false
    rw [Option.some.inj hs]
    exact beq_eq_false_iff_ne.mpr hne
  obtain ⟨t, ht, hm⟩ := hm
  have h1 := h.notFact st hst
  have h2 := (h.notSkolem st hst).1
  cases st with
  | fact => cases h1
  | skolem c q ψ => exact absurd rfl (h2 c q ψ)
  | define c rhs =>
    obtain rfl := List.mem_singleton.mp ht
    have hm : (mentionsName s' (__eo_to_smt c) || mentionsName s' (__eo_to_smt rhs)) = true := hm
    rw [show mentionsName s' (__eo_to_smt c) = false from hc, Bool.false_or] at hm
    exact ⟨rhs, List.mem_cons_self, hm⟩
  | defineGuarded c g rhs =>
    obtain rfl := List.mem_singleton.mp ht
    have hm : (mentionsName s' (__eo_to_smt g) || (mentionsName s' (__eo_to_smt c) ||
      mentionsName s' (__eo_to_smt rhs))) = true := hm
    rw [show mentionsName s' (__eo_to_smt c) = false from hc, Bool.false_or, Bool.or_eq_true] at hm
    exact hm.elim (⟨g, List.mem_cons_self, ·⟩)
      (⟨rhs, List.mem_cons_of_mem _ List.mem_cons_self, ·⟩)
  | defineGuardedR c g rhs =>
    obtain rfl := List.mem_singleton.mp ht
    have hm : (mentionsName s' (__eo_to_smt g) || (mentionsName s' (__eo_to_smt rhs) ||
      mentionsName s' (__eo_to_smt c))) = true := hm
    rw [show mentionsName s' (__eo_to_smt c) = false from hc, Bool.or_false, Bool.or_eq_true] at hm
    exact hm.elim (⟨g, List.mem_cons_self, ·⟩)
      (⟨rhs, List.mem_cons_of_mem _ List.mem_cons_self, ·⟩)
  | root c =>
    obtain rfl := List.mem_singleton.mp ht
    rw [show mentionsName s' (__eo_to_smt t) = false from hc] at hm; cases hm
  | hypothesis c a f =>
    obtain rfl := List.mem_singleton.mp ht
    have hm : ((mentionsName s' (__eo_to_smt c) || mentionsName s' (__eo_to_smt a)) ||
      mentionsName s' (__eo_to_smt f)) = true := hm
    rw [show mentionsName s' (__eo_to_smt c) = false from hc, Bool.false_or, Bool.or_eq_true] at hm
    exact hm.elim (⟨a, List.mem_cons_self, ·⟩)
      (⟨f, List.mem_cons_of_mem _ List.mem_cons_self, ·⟩)
  | enables c bs =>
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    have hm : (mentionsName s' (__eo_to_smt b) || mentionsName s' (__eo_to_smt c)) = true := hm
    rw [show mentionsName s' (__eo_to_smt c) = false from hc, Bool.or_false] at hm
    exact ⟨b, hb, hm⟩
  | outside c g sets =>
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ht
    have hm : (mentionsName s' (__eo_to_smt g) || (mentionsName s' (__eo_to_smt c) ||
      mentionsName s' (__eo_to_smt S))) = true := hm
    rw [show mentionsName s' (__eo_to_smt c) = false from hc, Bool.false_or, Bool.or_eq_true] at hm
    exact hm.elim (⟨g, List.mem_cons_self, ·⟩) (⟨S, List.mem_cons_of_mem _ hS, ·⟩)

/-- **The steps of the rules are accepted, in the order that the checker puts them in**: where the
clauses are Booleans, as Logos types them, the symbols are new, and they have an order. -/
theorem Read.fresh {apps : List App} {base : List Term} {sts : List Step} (h : Read apps sts)
    (hty : ∀ t, Has apps t → __smtx_typeof (__eo_to_smt t) = SmtType.Bool)
    (hb : ∀ st ∈ sts, ∀ s, symName st = some s → (addClauseNames {} base).contains s = false)
    (ho : InOrder sts) : stepsFreshB (addClauseNames {} base) (orderSteps sts) = true := by
  have hname : ∀ st ∈ sts, ∀ i T, st.const = .UConst i T →
      symName st = some (native_uconst_id i) := fun st _ i T hc => by
    simp only [symName, hc]; rfl
  obtain ⟨rank, hr⟩ := ho
  refine orderSteps_fresh (fun st hst => ?_) hb (h.nodup.imp_of_mem fun {st st'} h1 h2 hne he => ?_)
    ⟨rank, fun st hst st' hst' s s' hs hs' hne hm =>
      hr st hst st' hst' s s' hs hs' (h.mentions hst hs hne hm)⟩
  · obtain ⟨i, T, hc⟩ := h.const st hst
    refine ⟨h.notFact st hst, ⟨native_uconst_id i, __eo_to_smt_type T, by rw [hc]; rfl,
      uconst_unreserved i, fun t ht => ?_⟩, fun t ht => hty t (h.clauses st hst t ht),
      (h.notSkolem st hst).2⟩
    refine mentions_of_mentionsName _ ?_
    cases hm : mentionsName (native_uconst_id i) (__eo_to_smt t) with
    | false => rfl
    | true =>
      have hs := hname st hst i T hc
      exact absurd (hr st hst st hst _ _ hs hs ⟨t, ht, hm⟩) (Nat.lt_irrefl _)
  · obtain ⟨i, T, hc⟩ := h.const st h1
    obtain ⟨j, T', hc'⟩ := h.const st' h2
    rw [hname st h1 i T hc, hname st' h2 j T' hc'] at he
    rw [hc, hc'] at hne
    exact hne (congrArg some (uconst_name_inj (Option.some.inj he)))

/-! ## With the definitions of the instances -/

/-- Of the steps `l`, those whose constant is that of no other are of different constants. -/
theorem once_pairwise (l : List Step) (q : Step → Bool)
    (hq : ∀ st, q st = true → (l.filter (·.const == st.const)).length = 1) :
    (l.filter q).Pairwise fun a b => a.const ≠ b.const := by
  refine List.pairwise_iff_forall_sublist.mpr fun {a b} hs he => ?_
  have ha : q a = true := (List.mem_filter.mp (hs.subset List.mem_cons_self)).2
  have h := ((hs.trans List.filter_sublist).filter (·.const == a.const)).length_le
  rw [hq a ha] at h
  simp [he] at h

/-- **The steps with the definitions of the local symbols of the instances are accepted**: the
steps `fresh` of the rules and of the symbols that are left open, and the definitions `defs` that
`addDefinitions` takes, where they all have an order and each symbol has one sort. -/
theorem addDefinitions_fresh {eqs : List Equation} {base : List Term} {fresh : List Step}
    {defs : List Term} (hi : ∀ st ∈ fresh, Introduces st)
    (hb : ∀ st ∈ fresh, ∀ s, symName st = some s → (addClauseNames {} base).contains s = false)
    (hd : fresh.Pairwise fun a b => symName a ≠ symName b)
    (hdef : ∀ t ∈ defs, ∀ st, freshStep "Define" t = .ok st → Introduces st)
    (hsort : ∀ a b, a ∈ fresh ∨ (∃ t ∈ defs, freshStep "Define" t = .ok a) →
      (∃ t ∈ defs, freshStep "Define" t = .ok b) → symName a = symName b → a.const = b.const)
    (ha : ∀ sts, (∀ st ∈ sts, st ∈ fresh ∨ ∃ t ∈ defs, freshStep "Define" t = .ok st) →
      Acyclic sts) :
    stepsFreshB (addClauseNames {} base) (addDefinitions eqs base fresh defs) = true := by
  unfold addDefinitions
  dsimp only
  generalize hl : List.filterMap _ defs = l
  have hmem : ∀ st ∈ l, ∃ t ∈ defs, freshStep "Define" t = .ok st := fun st h => by
    rw [← hl] at h
    obtain ⟨t, h1, h2⟩ := List.mem_filterMap.mp h
    refine ⟨t, h1, ?_⟩
    split at h2
    · next h3 => rw [h3]; exact congrArg _ (Option.some.inj h2)
    · cases h2
  generalize hq : (fun st : Step => _ && !fresh.any fun x => x.const == st.const) = q
  have hq1 : ∀ st, q st = true → (l.filter (·.const == st.const)).length = 1 ∧
      (∀ s, symName st = some s → (addClauseNames {} base).contains s = false) ∧
      ∀ x ∈ fresh, x.const ≠ st.const := fun st h => by
    rw [← hq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.any_eq_false] at h
    refine ⟨h.1.2, fun s hs => ?_, h.2⟩
    have h2 := h.1.1.2
    unfold symName at hs
    cases hc : asConst (__eo_to_smt st.const) with
    | none => rw [hc] at hs; cases hs
    | some p => rw [hc] at hs h2; cases hs; simpa using h2
  have hfl : ∀ st ∈ l.filter q, st ∈ l ∧ q st = true := fun st h => List.mem_filter.mp h
  refine orderSteps_fresh (fun st h => ?_) (fun st h => ?_) (List.pairwise_append.mpr ⟨hd, ?_, ?_⟩)
    (ha _ fun st h => ?_)
  · rcases List.mem_append.mp h with h | h
    · exact hi st h
    · obtain ⟨t, h1, h2⟩ := hmem st (hfl st h).1; exact hdef t h1 st h2
  · rcases List.mem_append.mp h with h | h
    · exact hb st h
    · exact (hq1 st (hfl st h).2).2.1
  · refine (once_pairwise l q fun st h => (hq1 st h).1).imp_of_mem fun {a b} h1 h2 hne he => ?_
    exact hne (hsort a b (.inr (hmem a (hfl a h1).1)) (hmem b (hfl b h2).1) he)
  · intro a h1 b h2 he
    exact (hq1 b (hfl b h2).2).2.2 a h1 (hsort a b (.inl h1) (hmem b (hfl b h2).1) he)
  · exact (List.mem_append.mp h).imp_right fun h => hmem st (hfl st h).1


end Inox.Rules.Coverage.Introduced
