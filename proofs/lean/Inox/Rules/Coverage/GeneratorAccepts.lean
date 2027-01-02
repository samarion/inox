import Inox.Rules.Coverage.GeneratorLeveled
import Inox.Rules.Coverage.GeneratorFailOrder

/-!
# From the generator's model to the premises of `rulesCheck_accepts`

`rulesCheck_accepts` asks of the steps `r'` that the checker chooses (`choicesOn`: `keepOk (keepGuards R L (arranged r))`)
that they have an intended model (`intendedCheckAny r'`). Here that premise is derived from the way the generator emits
its steps, for any certificate whose steps are in groups, each one the printed steps of an instance of the generator's model
(`genClauses`, `genBody`, `genQuant`) or a step of its own, emitted in the order of the numbers of their symbols:

* `intendedCheck_skolems`, `intendedCheck_guards`: the choice of the counterexamples doesn't change the check of the
  intended model, nor that of the guards where the query assumes no quantifier (`pathsOf_guards`).
* `cutLoops_of_nil`: where no target of a call is in a loop, the cut changes nothing, so that the levels of the steps
  as they are suffice.
* `before_of_numbered`: groups emitted in the order of the numbers of their symbols, each of whose steps mentions,
  but where it is cut, only symbols of numbers below the end of its group, come one before the other (`Before`).
  This is how the generator emits them: each instance makes the symbols of the numbers from the one it starts at on,
  and mentions only those and the ones made before. It replaces the check `groupsInOrderB`.
* `groupOk_genClauses`, `groupOk_genBody`, `groupOk_genQuant`: the printed steps of an instance of the model are a
  group with an order (`GroupOk`), by `instance_cutRanked`, whatever the expression.
* `numbered_genClauses`, `numbered_genBody`: they are emitted between the numbers at which the instance starts and ends
  (`Numbered`), where the certificate numbers the symbols as the model does (`View.Numbers`): the model makes its
  symbols from its first number on (`genClauses_syms`, `genBody_syms`), and its steps mention, of these, only ones whose
  meaning it stored before (`numbered_of_printed`).
* `intendedCheckAny_of_model`: all of it together. What is left as premises is named in `ModelOrder`: the groups, that
  they are emitted in order, and that the steps are given (`StepsGiven`).

Nothing here depends on the kind of the terms: the class of inputs is a parameter of the theorems that take one.
-/

namespace Inox.Rules.Coverage.Gen

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Rules.Coverage.Introduced Inox.Rules.Coverage.Loops
  Inox.Rules.Coverage.PositiveBlocks Inox.Rules.Coverage.Levels

/-! ## The choice of the checker keeps the intended model -/

/-- The counterexamples that the checker keeps (`keepOk`) don't change the check of the intended model. -/
theorem intendedCheck_skolems (r : TermSteps) (k : List (Eo.Term × Eo.Term × Eo.Term × Eo.Term)) :
    Inox.Rules.intendedCheck { r with skolems := k } = Inox.Rules.intendedCheck r := by
  unfold Inox.Rules.intendedCheck Inox.Rules.semTargets Inox.Rules.lateTargets
  rfl

/-- The guards of the instances of quantifiers that the checker keeps (`keepGuards`) don't change the check of the intended
model, where they don't change the paths: the check reads them only in the quantifiers that the query assumes. -/
theorem intendedCheck_guards (r : TermSteps) (g : List String)
    (h : Inox.Bridge.pathsOf { r with guards := g } = Inox.Bridge.pathsOf r) :
    Inox.Rules.intendedCheck { r with guards := g } = Inox.Rules.intendedCheck r := by
  have e1 : Inox.Rules.condSrcOf { r with guards := g } = Inox.Rules.condSrcOf r := rfl
  have e2 : Inox.Rules.startCands { r with guards := g } = Inox.Rules.startCands r := rfl
  have e3 : Inox.Rules.modelBase { r with guards := g } = Inox.Rules.modelBase r := rfl
  have e4 : Inox.Rules.lateTargets { r with guards := g } = Inox.Rules.lateTargets r := rfl
  simp only [Inox.Rules.intendedCheck, Inox.Rules.semTargets, e1, e2, e3, e4, h]

/-- The guards don't change the bodies of the quantifiers that the query assumes where it assumes none of one parameter. -/
theorem allBodies_guards {D : List Inox.Bridge.Data} {S : List Inox.Bridge.Sig} {Γ : List (Semantics.Id × Semantics.Ty)}
    {qs : List Semantics.Expr} (gs gs' : List Semantics.Id)
    (h : ∀ q ∈ qs.flatMap Inox.Bridge.trueParts, ∀ f ∈ Inox.Bridge.assumedAlls q, ∀ x T b,
      f ≠ .Forall [.Param x T] b) :
    Inox.Bridge.allBodies D S Γ qs gs = Inox.Bridge.allBodies D S Γ qs gs' := by
  unfold Inox.Bridge.allBodies
  congr 1
  refine List.flatMap_congr fun q hq => List.filterMap_congr fun f hf => ?_
  split
  · next x T b => exact absurd rfl (h q hq _ hf x T b)
  · rfl

/-- **The guards don't change the paths where the query assumes no quantifier of one parameter.** -/
theorem pathsOf_guards (r : TermSteps) (g : List String)
    (h : ∀ q ∈ (Inox.Bridge.queryEv r).flatMap Inox.Bridge.trueParts, ∀ f ∈ Inox.Bridge.assumedAlls q, ∀ x T b,
      f ≠ .Forall [.Param x T] b) :
    Inox.Bridge.pathsOf { r with guards := g } = Inox.Bridge.pathsOf r := by
  unfold Inox.Bridge.pathsOf
  congr 1
  exact allBodies_guards _ _ h

/-- **The choice of the checker keeps the intended model**: `intendedCheckAny` of the steps as the checker arranges them,
with any counterexamples, and guards that don't change the paths, holds where `intendedCheck` of their arrangement does. -/
theorem intendedCheckAny_with {r : TermSteps} (k : List (Eo.Term × Eo.Term × Eo.Term × Eo.Term)) (g : List String)
    (hg : Inox.Bridge.pathsOf { Inox.Rules.arranged r with guards := g } = Inox.Bridge.pathsOf (Inox.Rules.arranged r))
    (h : Inox.Rules.intendedCheck (Inox.Rules.arranged r) = true) :
    Inox.Rules.intendedCheckAny { { Inox.Rules.arranged r with guards := g } with skolems := k } = true := by
  unfold Inox.Rules.intendedCheckAny
  rw [intendedCheck_skolems, intendedCheck_guards _ _ hg, h, Bool.true_or]

/-! ## Without loops, the cut changes nothing -/

/-- Where no target of `calls` is in a loop, the cut keeps the steps and makes no fact. -/
theorem cutLoops_of_nil {calls : Term → Bool} {sts : List Step} (h : Inox.Rules.loopTargets calls sts = []) :
    Inox.Rules.cutLoops calls sts = (sts, []) := by
  unfold Inox.Rules.cutLoops Inox.Rules.changed
  rw [h]
  refine Prod.ext ?_ ?_
  · conv => rhs; rw [← List.map_id sts]
    refine List.map_congr_left fun st _ => ?_
    cases st <;> simp
  · simp only
    rw [List.filter_eq_nil_iff.mpr fun st _ => by cases st <;> simp]
    rfl

/-! ## Groups emitted in the order of the numbers of their symbols -/

/-- The group `G` of the steps, emitted between the numbers `lo` and `hi`: each of its steps is of a symbol of a number
from `lo` to below `hi`, and each that isn't cut mentions, among the symbols that have a number, only ones below `hi`. -/
structure Numbered (num : native_String → Option Nat) (calls : Term → Bool) (lo hi : Nat) (G : List Step) : Prop where
  syms : ∀ st ∈ G, ∀ s, symName st = some s → ∃ n, num s = some n ∧ lo ≤ n ∧ n < hi
  mentions : ∀ st ∈ G, ¬ Cut calls st → ∀ s n, Mentions st s → num s = some n → n < hi

/-- **A group emitted before another comes before it** (`Before`). -/
theorem before_of_numbered {num : native_String → Option Nat} {calls : Term → Bool} {lo hi lo' hi' : Nat}
    {G H : List Step} (hG : Numbered num calls lo hi G) (hH : Numbered num calls lo' hi' H) (hle : hi ≤ lo') :
    Before calls G H := by
  refine ⟨fun st hst hc st' hst' s' hs' hm => ?_, fun st hst st' hst' s hs hs' => ?_⟩
  · obtain ⟨n, hn, hlo, -⟩ := hH.syms st' hst' s' hs'
    have := hG.mentions st hst hc s' n hm hn
    omega
  · obtain ⟨n, hn, -, hlt⟩ := hG.syms st hst s hs
    obtain ⟨n', hn', hlo', -⟩ := hH.syms st' hst' s hs'
    rw [hn] at hn'
    cases hn'
    omega

/-- **Groups emitted one after the other come each before the later ones**: where each group `(lo, hi, G)` is emitted
between its numbers, and each ends before the later ones start. -/
theorem pairwise_before_of_numbered {num : native_String → Option Nat} {calls : Term → Bool}
    {Gs : List (Nat × Nat × List Step)} (hG : ∀ g ∈ Gs, Numbered num calls g.1 g.2.1 g.2.2)
    (hord : Gs.Pairwise fun g h => g.2.1 ≤ h.1) :
    (Gs.map (·.2.2)).Pairwise (Before calls) := by
  rw [List.pairwise_map]
  exact hord.imp_of_mem fun {g h} hg hh hle => before_of_numbered (hG g hg) (hG h hh) hle

/-- Groups that end each before the next starts, and each start no later than it ends, end each before all the later
ones start. -/
theorem pairwise_of_chain : ∀ {Gs : List (Nat × Nat × List Step)}, Gs.IsChain (fun g h => g.2.1 ≤ h.1) →
    (∀ g ∈ Gs, g.1 ≤ g.2.1) → Gs.Pairwise fun g h => g.2.1 ≤ h.1
  | [], _, _ => .nil
  | [_], _, _ => List.pairwise_singleton _ _
  | g :: g1 :: Gs, hc, hlo => by
    obtain ⟨h1, hc'⟩ := List.isChain_cons_cons.mp hc
    have ih := pairwise_of_chain hc' fun g' hg' => hlo g' (List.mem_cons_of_mem _ hg')
    refine List.Pairwise.cons (fun h hh => ?_) ih
    rcases List.mem_cons.mp hh with rfl | hh
    · exact h1
    · have := List.rel_of_pairwise_cons ih hh
      have := hlo g1 (List.mem_cons_of_mem _ List.mem_cons_self)
      omega

/-! ## The instances of the model are groups with an order -/

/-- A symbol of lower rank than a symbol of the rank has a stored meaning. -/
theorem RankOk.closed_of_lt_rank {mk hd : native_String → Bool} {c : Clauses} {ρ : native_String → Nat} {B : Nat}
    (h : RankOk mk hd c ρ B) {d s : native_String} (hds : ρ d < ρ s) (hd0 : ∀ x, hd x = false) : d ∈ c.closed := by
  by_contra hn
  have h1 := h.top d (.inl hn)
  have h2 : ρ s ≤ B := by
    by_cases hs : s ∈ c.closed
    · exact Nat.le_of_lt (h.bound s hs (hd0 s))
    · exact Nat.le_of_eq (h.top s (.inl hs))
  omega

/-- **No failure literal is reached from what its meaning mentions**, where the model ranks its steps and its meanings
and the failure literals mention what is older (`FailuresOk`): `failsAcyclic_of_rank`, whose premise on the steps the rank
gives. -/
theorem failsAcyclic_of_ranked {mk fl : native_String → Bool} {c : Clauses} (hr : Ranked mk c) (hm : MRanked mk c)
    (hdis : ∀ d, mk d = true → fl d = false) (hF : FailuresOk mk fl c) : FailsAcyclic mk fl c := by
  obtain ⟨ρ, B, hρ⟩ := hr
  exact failsAcyclic_of_rank hm hdis (fun p hp _ d hd hne ho =>
    hρ.closed_of_lt_rank (hρ.steps p hp rfl d hd hne ho) fun _ => rfl) hF

/-- **The printed steps of an instance of an expression are a group with an order**, whatever the expression, where the
generator's operations are good in the context of the instance (`Good2`), the start is free, the expression known, and
its failure literals mention what is older (`FailuresOk`). The view is of the symbols that the instance makes and of
its failure literals. -/
theorem groupOk_genClauses {o : Ops} {X : Ctx} (hG : Good2 o X) (hX : X.Plain) {start e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e) (pol : Option Bool)
    (hF : FailuresOk X.made X.fail (genClauses o start e pol X.k0).1)
    (V : View fun d => X.made d || X.fail d) {G : List Step}
    (hP : ∀ st ∈ G, PrintedStep V (genClauses o start e pol X.k0).1 st)
    (calls : Term → Bool) : GroupOk calls G :=
  .inl ⟨X.made, X.fail, _, V, genClauses_ranked hG hX hs he pol, fun _ h => Ctx.fail_of_made h,
    failsAcyclic_of_ranked (genClauses_ranked hG hX hs he pol) (genClauses_mranked hG hX hs he pol)
      (fun _ h => Ctx.fail_of_made h) hF, hP⟩

/-- **The printed steps of an instance of the body of a function are a group with an order**, where its call mentions no
blocker and no symbol that the instance makes. -/
theorem groupOk_genBody {o : Ops} {X : Ctx} (hG : Good2 o X) (hX : X.Plain) {start call e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (hc : Known X { next := X.k0 } call)
    (he : Known X { next := X.k0 } e) (failing : Bool)
    (hF : FailuresOk X.made X.fail (genBody o start call e failing X.k0).1)
    (V : View fun d => X.made d || X.fail d) {G : List Step}
    (hP : ∀ st ∈ G, PrintedStep V (genBody o start call e failing X.k0).1 st)
    (calls : Term → Bool) : GroupOk calls G :=
  .inl ⟨X.made, X.fail, _, V, genBody_ranked hG hX hs hc he failing, fun _ h => Ctx.fail_of_made h,
    failsAcyclic_of_ranked (genBody_ranked hG hX hs hc he failing) (genBody_mranked hG hX hs hc he failing)
      (fun _ h => Ctx.fail_of_made h) hF, hP⟩

/-- **The printed steps of an instance of a quantifier are a group with an order**, at any matcher and blocker. -/
theorem groupOk_genQuant {o : Ops} {X : Ctx} (hG : Good2 o X) (hX : X.Plain) {start e dom : SmtTerm}
    {inst : Option SmtTerm} (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e)
    (hi : ∀ i c T, inst = some i → i = .UConst c T → X.made c = false)
    (hdk : CallsKnown X { next := X.k0 } dom) (hik : ∀ i, inst = some i → CallsKnown X { next := X.k0 } i)
    (failing : Bool) (hF : FailuresOk X.made X.fail (genQuant o start e dom inst failing X.k0).1)
    (V : View fun d => X.made d || X.fail d) {G : List Step}
    (hP : ∀ st ∈ G, PrintedStep V (genQuant o start e dom inst failing X.k0).1 st)
    (calls : Term → Bool) : GroupOk calls G :=
  .inl ⟨X.made, X.fail, _, V, (genQuant_ranked hG hX hs he hi hdk hik failing).1, fun _ h => Ctx.fail_of_made h,
    failsAcyclic_of_ranked (genQuant_ranked hG hX hs he hi hdk hik failing).1
      (genQuant_ranked hG hX hs he hi hdk hik failing).2 (fun _ h => Ctx.fail_of_made h) hF, hP⟩

/-! ## The instances of the model are emitted in order

An instance of the model makes the symbols of the numbers from the one it starts at (`Ctx.k0`) up to the one it ends at (the
second component of `genClauses`), and its steps mention, of these, only symbols whose meaning it stores, which it made
before (`Inv2.below`). So where the certificate numbers the symbols as the model does, and prints no other numbered name but
older ones (`View.Numbers`), the printed steps of an instance are emitted between its numbers (`Numbered`). -/

/-- The view keeps the numbers `idx` of the symbols of the model as the certificate's numbers `num`, and the other numbered
names that it prints are of numbers below `lo`, where the instance starts. -/
structure View.Numbers {mk : native_String → Bool} (V : View mk) (num idx : native_String → Option Nat) (lo : Nat) :
    Prop where
  name : ∀ d, mk d = true → num (V.name d) = idx d
  older : ∀ u a n, mentionsName a (V.w u) = true → num a = some n →
    (∃ d, mk d = true ∧ a = V.name d ∧ Occurs d u) ∨ n < lo

theorem not_mem_closedTake {c : Clauses} {i : Nat} (hi : i < c.meanings.length) {s : native_String}
    (hu : ∀ j (hj : j < c.meanings.length), nameOf c.meanings[j].1 = some s → j = i) : s ∉ closedTake c i := by
  intro hm
  obtain ⟨m, hm, hn⟩ := List.mem_filterMap.mp hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  have hj' : j < i := by simp at hj; omega
  have hjl : j < c.meanings.length := by omega
  have := hu j hjl (by simpa using hn)
  omega

/-- **The printed steps of an instance are emitted between its numbers**, where its symbols, those of its steps and of
its meanings, have numbers between them, the failure literals that it mentions have numbers below the end (they are made
by the same counter, older ones or its own), its steps are ranked, and the view keeps the numbers. -/
theorem numbered_of_printed {mk fl : native_String → Bool} (V : View fun d => mk d || fl d) {c : Clauses}
    {num idx : native_String → Option Nat} {lo hi : Nat} (hV : V.Numbers num idx lo) (hlo : lo ≤ hi)
    (hsym : ∀ d, (mk d || fl d) = true → (d ∈ c.closed ∨ ∃ p ∈ c.steps mk, p.1 = d) →
      ∃ n, idx d = some n ∧ lo ≤ n ∧ n < hi)
    (hflt : ∀ d, fl d = true → ((∃ p ∈ c.steps mk, Occurs d p.2) ∨ ∃ m ∈ c.meanings, Occurs d m.2) →
      ∀ n, idx d = some n → n < hi)
    (hr : Ranked mk c) (calls : Term → Bool) {G : List Step} (hP : ∀ st ∈ G, PrintedStep V c st) :
    Numbered num calls lo hi G := by
  obtain ⟨ρ, B, hρ⟩ := hr
  -- the numbered names that a printed term of a symbol `s` mentions, where `s`'s term mentions, of the other symbols
  -- that the model ranks, only ones of lower rank
  have older : ∀ u s a n, (mk s || fl s) = true → (s ∈ c.closed ∨ ∃ p ∈ c.steps mk, p.1 = s) →
      ((∃ p ∈ c.steps mk, u = p.2) ∨ ∃ m ∈ c.meanings, u = m.2) →
      (∀ d, mk d = true → d ≠ s → Occurs d u → ρ d < ρ s) →
      mentionsName a (V.w u) = true → num a = some n → n < hi := by
    intro u s a n hs hsc hu hlt hm hn
    rcases hV.older u a n hm hn with ⟨d, hd, rfl, ho⟩ | h
    · rw [hV.name d hd] at hn
      by_cases hds : d = s
      · subst hds
        obtain ⟨n', hn', -, h'⟩ := hsym d hd hsc
        rw [hn'] at hn; cases hn; exact h'
      · cases hfd : fl d
        · have hmd : mk d = true := by simpa [hfd] using hd
          obtain ⟨n', hn', -, h'⟩ := hsym d hd (.inl (hρ.closed_of_lt_rank (hlt d hmd hds ho) fun _ => rfl))
          rw [hn'] at hn; cases hn; exact h'
        · refine hflt d hfd ?_ n hn
          rcases hu with ⟨p, hp, rfl⟩ | ⟨m, hmm, rfl⟩
          · exact .inl ⟨p, hp, ho⟩
          · exact .inr ⟨m, hmm, ho⟩
    · omega
  refine ⟨fun st hst s hs => ?_, fun st hst _ a n hm hn => ?_⟩
  · rcases hP st hst with ⟨p, hp, -, hmk, hn, -⟩ | ⟨B', R, s', T, i, hi, rfl, hl, hB, -, hmk, -⟩
    · rw [hn] at hs
      cases hs
      have hmk' : (mk p.1 || fl p.1) = true := by simp [hmk]
      rw [hV.name _ hmk']
      exact hsym p.1 hmk' (.inr ⟨p, hp, rfl⟩)
    · rw [V.const _ _ hmk] at hB
      simp only [symName, Step.const, hB, asConst, Option.map_some, Option.some.injEq] at hs
      subst hs
      rw [hV.name _ hmk]
      exact hsym s' hmk (.inl (List.mem_filterMap.mpr ⟨c.meanings[i], List.getElem_mem hi, by rw [hl]; rfl⟩))
  · rcases hP st hst with ⟨p, hp, -, hmk, -, t, ht, htr⟩ | ⟨B', R, s', T, i, hi, rfl, hl, hB, hR, hmk, hu⟩
    · obtain ⟨t', ht', hma⟩ := hm
      rw [ht, List.mem_singleton] at ht'
      rw [ht', htr] at hma
      exact older p.2 p.1 a n (by simp [hmk]) (.inr ⟨p, hp, rfl⟩) (.inl ⟨p, hp, rfl⟩)
        (fun d hd hne ho => hρ.steps p hp rfl d hd hne ho) hma hn
    · obtain ⟨t', ht', hma⟩ := hm
      simp only [Step.clauses, List.mem_singleton] at ht'
      subst ht'
      have htr : __eo_to_smt (Extend.mkEq B' R) = .eq (__eo_to_smt B') (__eo_to_smt R) := rfl
      have hsc : s' ∈ c.closed := List.mem_filterMap.mpr ⟨c.meanings[i], List.getElem_mem hi, by rw [hl]; rfl⟩
      rw [htr, hB, hR] at hma
      simp only [mentionsName, Bool.or_eq_true] at hma
      rcases hma with hma | hma
      · rw [V.const _ _ hmk] at hma
        simp only [mentionsName, beq_iff_eq] at hma
        subst hma
        rw [hV.name _ hmk] at hn
        obtain ⟨n', hn', -, h'⟩ := hsym s' hmk (.inl hsc)
        rw [hn'] at hn; cases hn; exact h'
      · exact older c.meanings[i].2 s' a n hmk (.inl hsc) (.inr ⟨_, List.getElem_mem hi, rfl⟩) (fun d hd hne ho =>
          hρ.firsts i hi s' (by rw [hl]; rfl) (not_mem_closedTake hi hu) rfl d hd hne ho) hma hn

/-- The symbols that the instance of an expression makes are of the numbers from the one it starts at to the one it ends
at: those of its steps and of its meanings. -/
theorem genClauses_syms {o : Ops} {X : Ctx} (hG : Good2 o X) (hX : X.Plain) {start e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e) (pol : Option Bool) :
    ∀ d, X.made d = true → (d ∈ (genClauses o start e pol X.k0).1.closed ∨
      ∃ p ∈ (genClauses o start e pol X.k0).1.steps X.made, p.1 = d) →
      ∃ n, X.idx d = some n ∧ X.k0 ≤ n ∧ n < (genClauses o start e pol X.k0).2 := by
  obtain ⟨hs1, g1, hp⟩ := (ok_levels hG (genFuel e)).1 start [] e pol { next := X.k0 } (inv2_start X hX) hs he
  have h2 := (okAt_guarded (k := 0) hG hs1 ("root", "holds") (free_unclosed_grows g1 hs) (.inl hp)
    (fun _ => CallsKnown.of_known hp) (.of_known hs1 hp)).1
  rw [guarded_run] at h2
  intro d hd hc
  have hidx : ∃ n, X.idx d = some n ∧ X.k0 ≤ n := by
    unfold Ctx.made at hd
    split at hd
    · next n hn => simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact ⟨n, hn, hd.1.1.1⟩
    · cases hd
  obtain ⟨n, hn, hk⟩ := hidx
  have hfree : X.free d = false := by
    exact Ctx.free_of_made hd
  refine ⟨n, hn, hk, ?_⟩
  rcases hc with hc | ⟨p, hp', rfl⟩
  · exact h2.below d hc n hn hfree (Ctx.fail_of_made hd)
  · refine h2.step_idx (st := p) ?_ hn
    have hsteps : (genClauses o start e pol X.k0).1.steps X.made =
        Clauses.steps X.made { (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses with
          guarded := (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses.guarded ++
            [(start, (rec o (genFuel e) start [] e pol { next := X.k0 }).1, ("root", "holds"))] } := by
      have he : (genClauses o start e pol X.k0).1 = { (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses with
          guarded := (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses.guarded ++
            [(start, (rec o (genFuel e) start [] e pol { next := X.k0 }).1, ("root", "holds"))],
          defs := (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses.defs ++
            (rec o (genFuel e) start [] e pol { next := X.k0 }).2.clauses.failures.map
              fun f => (.not f, ("root", "no-failure")) } := rfl
      rw [he]
      simp only [Clauses.steps, defSteps_nots]
      rfl
    rw [← hsteps]
    exact hp'

/-- The symbols that the instance of the body of a function makes are of the numbers from the one it starts at to the one
it ends at. -/
theorem genBody_syms {o : Ops} {X : Ctx} (hG : Good2 o X) (hX : X.Plain) {start call e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (hc : Known X { next := X.k0 } call)
    (he : Known X { next := X.k0 } e) (failing : Bool) :
    ∀ d, X.made d = true → (d ∈ (genBody o start call e failing X.k0).1.closed ∨
      ∃ p ∈ (genBody o start call e failing X.k0).1.steps X.made, p.1 = d) →
      ∃ n, X.idx d = some n ∧ X.k0 ≤ n ∧ n < (genBody o start call e failing X.k0).2 := by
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
  intro d hd hcl
  have hidx : ∃ n, X.idx d = some n ∧ X.k0 ≤ n := by
    unfold Ctx.made at hd
    split at hd
    · next n hn => simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact ⟨n, hn, hd.1.1.1⟩
    · cases hd
  obtain ⟨n, hn, hk⟩ := hidx
  have hfree : X.free d = false := by
    exact Ctx.free_of_made hd
  refine ⟨n, hn, hk, Nat.lt_succ_of_lt ?_⟩
  rcases hcl with hcl | ⟨p, hp', rfl⟩
  · exact h2.below d hcl n hn hfree (Ctx.fail_of_made hd)
  · exact h2.step_idx (st := p) hp' hn

/-- The numbers of the failure literals of an instance: those whose meaning it stores are of its numbers, and those
that it mentions are below its end (the generator makes them by the counter of the other symbols). -/
structure FailNumbers (X : Ctx) (c : Clauses) (hi : Nat) : Prop where
  own : ∀ d, X.fail d = true → (d ∈ c.closed ∨ ∃ p ∈ c.steps X.made, p.1 = d) →
    ∃ n, X.idx d = some n ∧ X.k0 ≤ n ∧ n < hi
  mentioned : ∀ d, X.fail d = true → ((∃ p ∈ c.steps X.made, Occurs d p.2) ∨ ∃ m ∈ c.meanings, Occurs d m.2) →
    ∀ n, X.idx d = some n → n < hi

theorem FailNumbers.syms {X : Ctx} {c : Clauses} {hi : Nat} (hF : FailNumbers X c hi)
    (h : ∀ d, X.made d = true → (d ∈ c.closed ∨ ∃ p ∈ c.steps X.made, p.1 = d) →
      ∃ n, X.idx d = some n ∧ X.k0 ≤ n ∧ n < hi) :
    ∀ d, (X.made d || X.fail d) = true → (d ∈ c.closed ∨ ∃ p ∈ c.steps X.made, p.1 = d) →
      ∃ n, X.idx d = some n ∧ X.k0 ≤ n ∧ n < hi := by
  intro d hd hc
  cases hm : X.made d
  · exact hF.own d (by simpa [hm] using hd) hc
  · exact h d hm hc

/-- **The printed steps of an instance of an expression are emitted between its numbers**, where the view keeps them
and its failure literals are numbered by the same counter (`FailNumbers`). -/
theorem numbered_genClauses {o : Ops} {X : Ctx} (hG : Good2 o X) (hX : X.Plain) {start e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e) (pol : Option Bool)
    (V : View fun d => X.made d || X.fail d) {num : native_String → Option Nat} (hV : V.Numbers num X.idx X.k0)
    (hF : FailNumbers X (genClauses o start e pol X.k0).1 (genClauses o start e pol X.k0).2) (calls : Term → Bool)
    {G : List Step} (hP : ∀ st ∈ G, PrintedStep V (genClauses o start e pol X.k0).1 st)
    (hlo : X.k0 ≤ (genClauses o start e pol X.k0).2) :
    Numbered num calls X.k0 (genClauses o start e pol X.k0).2 G :=
  numbered_of_printed V hV hlo (hF.syms (genClauses_syms hG hX hs he pol)) hF.mentioned
    (genClauses_ranked hG hX hs he pol) calls hP

/-- **The printed steps of an instance of the body of a function are emitted between its numbers**, where the view keeps
them. -/
theorem numbered_genBody {o : Ops} {X : Ctx} (hG : Good2 o X) (hX : X.Plain) {start call e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (hc : Known X { next := X.k0 } call)
    (he : Known X { next := X.k0 } e) (failing : Bool)
    (V : View fun d => X.made d || X.fail d) {num : native_String → Option Nat} (hV : V.Numbers num X.idx X.k0)
    (hF : FailNumbers X (genBody o start call e failing X.k0).1 (genBody o start call e failing X.k0).2)
    (calls : Term → Bool)
    {G : List Step} (hP : ∀ st ∈ G, PrintedStep V (genBody o start call e failing X.k0).1 st)
    (hlo : X.k0 ≤ (genBody o start call e failing X.k0).2) :
    Numbered num calls X.k0 (genBody o start call e failing X.k0).2 G :=
  numbered_of_printed V hV hlo (hF.syms (genBody_syms hG hX hs hc he failing)) hF.mentioned
    (genBody_ranked hG hX hs hc he failing) calls hP

/-- The symbols that the instance of a quantifier makes are of the numbers from the one it starts at to the one it ends
at (`genQuant`). -/
theorem genQuant_syms {o : Ops} {X : Ctx} (hG : Good2 o X) (hX : X.Plain) {start e dom : SmtTerm}
    {inst : Option SmtTerm} (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e)
    (hi : ∀ i c T, inst = some i → i = .UConst c T → X.made c = false)
    (hdk : CallsKnown X { next := X.k0 } dom) (hik : ∀ i, inst = some i → CallsKnown X { next := X.k0 } i)
    (failing : Bool) :
    ∀ d, X.made d = true → (d ∈ (genQuant o start e dom inst failing X.k0).1.closed ∨
      ∃ p ∈ (genQuant o start e dom inst failing X.k0).1.steps X.made, p.1 = d) →
      ∃ n, X.idx d = some n ∧ X.k0 ≤ n ∧ n < (genQuant o start e dom inst failing X.k0).2 := by
  obtain ⟨hs1, g1, hp⟩ := (ok_levels hG (genFuel e)).1 start [] e none { next := X.k0 } (inv2_start X hX) hs he
  let s1 := (rec o (genFuel e) start [] e none { next := X.k0 }).2
  let p1 := (rec o (genFuel e) start [] e none { next := X.k0 }).1
  let body := SmtTerm.imp dom (if failing then orOf [p1, o.fresh s1.next "fails" .Bool] else p1)
  have hb : CallsKnown X s1 body := by
    refine .imp (hdk.grows g1) ?_
    obtain ⟨d, hd, -⟩ := hG.fresh s1.next "fails" .Bool
    cases failing
    · exact .of_known hp
    · simp only [↓reduceIte, orOf]; rw [hd]
      exact .or (.of_known hp) (.or .uconst .bool)
  have key : ∀ res tag, ¬ EqForm X res → CallsKnown X s1 res →
      let c' : Clauses := { s1.clauses with
        guarded := s1.clauses.guarded ++ [(start, res, tag)],
        defs := if failing then s1.clauses.defs else
          s1.clauses.defs ++ s1.clauses.failures.map fun f => (.not f, ("root", "no-failure")) }
      ∀ d, X.made d = true → (d ∈ c'.closed ∨ ∃ p ∈ c'.steps X.made, p.1 = d) →
        ∃ n, X.idx d = some n ∧ X.k0 ≤ n ∧ n < s1.next + 1 := by
    intro res tag hneq hck c' d hd hcl
    have h2 := (okAt_guarded (k := 0) hG hs1 tag (free_unclosed_grows g1 hs) (.inr (.inr hneq))
      (fun _ => hck) (.of_not hneq)).1
    rw [guarded_run] at h2
    have hidx : ∃ n, X.idx d = some n ∧ X.k0 ≤ n := by
      unfold Ctx.made at hd
      split at hd
      · next n hn => simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact ⟨n, hn, hd.1.1.1⟩
      · cases hd
    obtain ⟨n, hn, hk⟩ := hidx
    refine ⟨n, hn, hk, Nat.lt_succ_of_lt ?_⟩
    rcases hcl with hcl | ⟨p, hp', rfl⟩
    · exact h2.below d hcl n hn (Ctx.free_of_made hd) (Ctx.fail_of_made hd)
    · have hsteps : c'.steps X.made =
          Clauses.steps X.made { s1.clauses with guarded := s1.clauses.guarded ++ [(start, res, tag)] } := by
        cases failing
        · simp only [c', Bool.false_eq_true, ↓reduceIte, Clauses.steps, defSteps_nots]; rfl
        · simp only [c', ↓reduceIte]
      rw [hsteps] at hp'
      exact h2.step_idx (st := p) hp' hn
  unfold genQuant
  cases inst with
  | none =>
    exact key body ("forall", "body") not_eqForm_imp hb
  | some i =>
    refine key (.eq i body) ("forall", "instance") (fun ⟨c, T, rhs, h, hm⟩ => ?_)
      (.op (fun _ _ h => by cases h) fun a ha => by
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact (hik _ rfl).grows g1
        · exact hb)
    cases h
    rw [hi _ c T rfl rfl] at hm; cases hm

/-- **The printed steps of an instance of a quantifier are emitted between its numbers**, where the view keeps them
and its failure literals are numbered by the same counter (`FailNumbers`). -/
theorem numbered_genQuant {o : Ops} {X : Ctx} (hG : Good2 o X) (hX : X.Plain) {start e dom : SmtTerm}
    {inst : Option SmtTerm} (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e)
    (hi : ∀ i c T, inst = some i → i = .UConst c T → X.made c = false)
    (hdk : CallsKnown X { next := X.k0 } dom) (hik : ∀ i, inst = some i → CallsKnown X { next := X.k0 } i)
    (failing : Bool)
    (V : View fun d => X.made d || X.fail d) {num : native_String → Option Nat} (hV : V.Numbers num X.idx X.k0)
    (hF : FailNumbers X (genQuant o start e dom inst failing X.k0).1 (genQuant o start e dom inst failing X.k0).2)
    (calls : Term → Bool)
    {G : List Step} (hP : ∀ st ∈ G, PrintedStep V (genQuant o start e dom inst failing X.k0).1 st)
    (hlo : X.k0 ≤ (genQuant o start e dom inst failing X.k0).2) :
    Numbered num calls X.k0 (genQuant o start e dom inst failing X.k0).2 G :=
  numbered_of_printed V hV hlo (hF.syms (genQuant_syms hG hX hs he hi hdk hik failing)) hF.mentioned
    (genQuant_ranked hG hX hs he hi hdk hik failing).1 calls hP

/-- **A step of its own is emitted at the number of its symbol**: a step of no instance of the model (the `Enables` steps of
targets that start no call, `Typed`, `Dispatched`, the counterexamples) is a group `(n, n + 1, [st])` where its symbol has the
number `n` and it mentions, where it isn't cut, no symbol of a higher number. -/
theorem numbered_single {num : native_String → Option Nat} {calls : Term → Bool} {st : Step} {n : Nat}
    (hs : ∀ s, symName st = some s → num s = some n)
    (hm : ¬ Cut calls st → ∀ s m, Mentions st s → num s = some m → m ≤ n) :
    Numbered num calls n (n + 1) [st] := by
  refine ⟨fun st' hst' s h => ?_, fun st' hst' hc s m h hn => ?_⟩
  · rw [List.mem_singleton] at hst'
    subst hst'
    exact ⟨n, hs s h, Nat.le_refl _, Nat.lt_succ_self _⟩
  · rw [List.mem_singleton] at hst'
    subst hst'
    exact Nat.lt_succ_of_le (hm hc s m h hn)

/-- **The steps have a symbol each**, where they are in groups one before the other, each of whose steps have a symbol
each, and no step is twice in the list. -/
theorem once_of_groups {calls : Term → Bool} {sts : List Step} (hn : sts.Nodup) (Gs : List (List Step))
    (hcover : ∀ st ∈ sts, ∃ G ∈ Gs, st ∈ G)
    (hone : ∀ G ∈ Gs, ∀ st ∈ G, ∀ st' ∈ G, st ≠ st' → symName st ≠ symName st' ∨ symName st = none)
    (hnone : ∀ st ∈ sts, symName st ≠ none) (hp : Gs.Pairwise (Before calls)) :
    sts.Pairwise fun a b => symName a ≠ symName b := by
  refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {a b} ha hb hab => ?_) (List.nodup_iff_pairwise_ne.mp hn)
  obtain ⟨G, hG, haG⟩ := hcover a ha
  obtain ⟨H, hH, hbH⟩ := hcover b hb
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (hnone a ha)
  by_cases e : G = H
  · subst e
    rcases hone G hG a haG b hbH hab with h | h
    · exact h
    · exact absurd h (hnone a ha)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hG
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hH
    have hij : i ≠ j := fun h => e (by subst h; rfl)
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := (List.pairwise_iff_getElem.mp hp) i j hi hj h
      rw [hs]
      exact fun h' => this.2 a haG b hbH s hs h'.symm
    · have := (List.pairwise_iff_getElem.mp hp) j i hj hi h
      obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists'.mp (hnone b hb)
      rw [hs']
      exact fun h' => this.2 b hbH a haG s' hs' h'

/-! ## The intended model of the steps that the model emits -/

/-- **The steps as the checker arranges them have an intended model**, where they are in groups, each a group with an
order, one before the other, and the steps are given. -/
theorem intendedCheck_arranged_of_groups {r : TermSteps} (Gs : List (List Step))
    (hcover : ∀ st ∈ (Inox.Rules.firstArranged r).1, ∃ G ∈ Gs, st ∈ G)
    (hG : ∀ G ∈ Gs, GroupOk (Inox.Rules.startsCall r) G) (hp : Gs.Pairwise (Before (Inox.Rules.startsCall r)))
    (hg : StepsGiven (Inox.Rules.modelBase (Inox.Rules.withSteps r (Inox.Rules.firstArranged r)))
      (Inox.Rules.firstArranged r).1)
    (hg' : Inox.Rules.loopTargets (Inox.Rules.startsCall r) (Inox.Rules.firstArranged r).1 ≠ [] →
      StepsGiven (Inox.Rules.modelBase (Inox.Rules.withSteps r (Inox.Rules.cutArranged r (Inox.Rules.firstArranged r))))
        (Inox.Rules.firstArranged r).1) :
    Inox.Rules.intendedCheck (Inox.Rules.arranged r) = true := by
  have hl := Leveled.of_loopsCut hg.once hg.introduces (loopsCut_of_groups Gs hcover hG hp)
  refine intendedCheck_arranged_of_leveled ?_
  by_cases hc : Inox.Rules.loopTargets (Inox.Rules.startsCall r) (Inox.Rules.firstArranged r).1 = []
  · rw [cutLoops_of_nil hc] at hl
    exact .inl ⟨hg, hl⟩
  · exact .inr ⟨hc, hg' hc, hl⟩

/-- What the order of the steps of a certificate put together from the generator's model is: the steps, as the checker
arranges them, in groups emitted in the order of the numbers of their symbols (`Numbered`), each the printed steps of an
instance of the model or a group with an order of its own (`GroupOk`), and given (`StepsGiven`). -/
structure ModelOrder (r : TermSteps) where
  /-- the numbers of the symbols of the certificate -/
  num : native_String → Option Nat
  /-- the groups, each with the numbers between which it is emitted -/
  groups : List (Nat × Nat × List Step)
  cover : ∀ st ∈ (Inox.Rules.firstArranged r).1, ∃ g ∈ groups, st ∈ g.2.2
  ok : ∀ g ∈ groups, GroupOk (Inox.Rules.startsCall r) g.2.2
  numbered : ∀ g ∈ groups, Numbered num (Inox.Rules.startsCall r) g.1 g.2.1 g.2.2
  chain : groups.IsChain fun g h => g.2.1 ≤ h.1
  given : StepsGiven (Inox.Rules.modelBase (Inox.Rules.withSteps r (Inox.Rules.firstArranged r)))
    (Inox.Rules.firstArranged r).1
  givenCut : Inox.Rules.loopTargets (Inox.Rules.startsCall r) (Inox.Rules.firstArranged r).1 ≠ [] →
    StepsGiven (Inox.Rules.modelBase (Inox.Rules.withSteps r (Inox.Rules.cutArranged r (Inox.Rules.firstArranged r))))
      (Inox.Rules.firstArranged r).1

/-- A group is emitted between its numbers in the order that they say: from the first to the end. -/
theorem Numbered.lo_le {num : native_String → Option Nat} {calls : Term → Bool} {lo hi : Nat} {G : List Step}
    (h : Numbered num calls lo hi G) (hne : ∃ st ∈ G, ∃ s, symName st = some s) : lo ≤ hi := by
  obtain ⟨st, hst, s, hs⟩ := hne
  obtain ⟨n, -, h1, h2⟩ := h.syms st hst s hs
  omega

/-- **The steps that the checker chooses have an intended model**, where the steps are put together from the generator's
model in the order in which it emits them (`ModelOrder`). No check of the order of the groups is needed. -/
theorem intendedCheckAny_of_model {r : TermSteps} (M : ModelOrder r) (hlo : ∀ g ∈ M.groups, g.1 ≤ g.2.1)
    (k : List (Eo.Term × Eo.Term × Eo.Term × Eo.Term)) (g : List String)
    (hg : Inox.Bridge.pathsOf { Inox.Rules.arranged r with guards := g } = Inox.Bridge.pathsOf (Inox.Rules.arranged r)) :
    Inox.Rules.intendedCheckAny { { Inox.Rules.arranged r with guards := g } with skolems := k } = true := by
  refine intendedCheckAny_with k g hg (intendedCheck_arranged_of_groups (M.groups.map (·.2.2)) (fun st hst => ?_)
    (fun G hG => ?_) (pairwise_before_of_numbered M.numbered (pairwise_of_chain M.chain hlo)) M.given M.givenCut)
  · obtain ⟨g, hg, h⟩ := M.cover st hst
    exact ⟨g.2.2, List.mem_map_of_mem hg, h⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hG
    exact M.ok g hg

/-- **What the certificate prints for each of its steps**: the parts of `StepsGiven` that are about a step on its own (or
the names of the input), and not about the order of the steps. -/
structure PrintGiven (base : List Term) (sts : List Step) : Prop where
  introduces : ∀ st ∈ sts, Introduces st
  new : ∀ st ∈ sts, ∀ s, symName st = some s → (addClauseNames {} base).contains s = false
  blocked : ∀ c bs, Step.enables c bs ∈ sts → bs ≠ []
  given : Inox.Rules.Coverage.CutMeant.ConstsGiven base sts

/-- **The steps have a symbol each**, where they are put together from groups emitted in order, and each group gives
each of its symbols once. -/
theorem stepsGiven_of_groups {calls : Term → Bool} {base : List Term} {sts : List Step}
    (h : PrintGiven base sts) (hn : sts.Nodup) {num : native_String → Option Nat} (Gs : List (Nat × Nat × List Step))
    (hcover : ∀ st ∈ sts, ∃ g ∈ Gs, st ∈ g.2.2) (hG : ∀ g ∈ Gs, Numbered num calls g.1 g.2.1 g.2.2)
    (hord : Gs.Pairwise fun g h => g.2.1 ≤ h.1)
    (hone : ∀ g ∈ Gs, ∀ st ∈ g.2.2, ∀ st' ∈ g.2.2, st ≠ st' → symName st ≠ symName st') :
    StepsGiven base sts := by
  refine ⟨h.introduces, h.new, ?_, h.blocked, h.given⟩
  refine once_of_groups hn (Gs.map (·.2.2)) (fun st hst => ?_) (fun G hG' st hst st' hst' hne => ?_)
    (fun st hst => ?_) (pairwise_before_of_numbered hG hord)
  · obtain ⟨g, hg, h⟩ := hcover st hst
    exact ⟨g.2.2, List.mem_map_of_mem hg, h⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hG'
    exact .inl (hone g hg st hst st' hst' hne)
  · obtain ⟨s, hs⟩ := (h.introduces st hst).name
    rw [hs]
    exact Option.some_ne_none s

/-- **The model's order, from what each step prints**: `ModelOrder` where `StepsGiven` comes from what is printed for each
step, the certificate gives each step once, and each group gives each of its symbols once. -/
def ModelOrder.ofPrinted {r : TermSteps} (num : native_String → Option Nat) (groups : List (Nat × Nat × List Step))
    (cover : ∀ st ∈ (Inox.Rules.firstArranged r).1, ∃ g ∈ groups, st ∈ g.2.2)
    (ok : ∀ g ∈ groups, GroupOk (Inox.Rules.startsCall r) g.2.2)
    (numbered : ∀ g ∈ groups, Numbered num (Inox.Rules.startsCall r) g.1 g.2.1 g.2.2)
    (chain : groups.IsChain fun g h => g.2.1 ≤ h.1) (hlo : ∀ g ∈ groups, g.1 ≤ g.2.1)
    (nodup : (Inox.Rules.firstArranged r).1.Nodup)
    (one : ∀ g ∈ groups, ∀ st ∈ g.2.2, ∀ st' ∈ g.2.2, st ≠ st' → symName st ≠ symName st')
    (printed : PrintGiven (Inox.Rules.modelBase (Inox.Rules.withSteps r (Inox.Rules.firstArranged r)))
      (Inox.Rules.firstArranged r).1)
    (printedCut : Inox.Rules.loopTargets (Inox.Rules.startsCall r) (Inox.Rules.firstArranged r).1 ≠ [] →
      PrintGiven (Inox.Rules.modelBase (Inox.Rules.withSteps r (Inox.Rules.cutArranged r (Inox.Rules.firstArranged r))))
        (Inox.Rules.firstArranged r).1) : ModelOrder r where
  num := num
  groups := groups
  cover := cover
  ok := ok
  numbered := numbered
  chain := chain
  given := stepsGiven_of_groups printed nodup groups cover numbered (pairwise_of_chain chain hlo) one
  givenCut := fun hc => stepsGiven_of_groups (printedCut hc) nodup groups cover numbered (pairwise_of_chain chain hlo) one

end Inox.Rules.Coverage.Gen
