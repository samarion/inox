import Inox.Rules.Coverage.GeneratorLeveled

/-!
# From the generator's model to the premises of `rulesCheck_accepts`

`rulesCheck_accepts` asks of the steps `r'` that the checker chooses (`choicesOn`: `keepOk (keepGuards R L (arranged r))`)
that they have an intended model (`intendedCheckAny r'`). Here that premise is derived from the way the generator emits
its steps, for any certificate whose steps are in groups, each one the printed steps of an instance of the generator's model
(`genClauses`, `genBody`, `genQuant`) or a step of its own, emitted in the order of the numbers of their symbols:

* `intendedCheck_with`: the choice of the counterexamples and of the guards doesn't change the check of the intended model.
* `cutLoops_of_nil`: where no target of a call is in a loop, the cut changes nothing, so that the levels of the steps
  as they are suffice.
* `before_of_numbered`: groups emitted in the order of the numbers of their symbols, each of whose steps mentions,
  but where it is cut, only symbols of numbers below the end of its group, come one before the other (`Before`).
  This is how the generator emits them: each instance makes the symbols of the numbers from the one it starts at on,
  and mentions only those and the ones made before. It replaces the check `groupsInOrderB`.
* `groupOk_genClauses`, `groupOk_genBody`, `groupOk_genQuant`: the printed steps of an instance of the model are a
  group with an order (`GroupOk`), by `instance_cutRanked`, whatever the expression.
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

/-- **The printed steps of an instance of an expression are a group with an order**, whatever the expression, where the
generator's operations are good in the context of the instance (`Good2`), the start is free and the expression known. -/
theorem groupOk_genClauses {o : Ops} {X : Ctx} (hG : Good2 o X) (hX : X.Plain) {start e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e) (pol : Option Bool)
    (V : View X.made) {G : List Step} (hP : ∀ st ∈ G, PrintedStep V (genClauses o start e pol X.k0).1 st)
    (calls : Term → Bool) : GroupOk calls G :=
  .inl ⟨X.made, _, V, genClauses_ranked hG hX hs he pol, genClauses_mranked hG hX hs he pol, hP⟩

/-- **The printed steps of an instance of the body of a function are a group with an order**, where its call mentions no
blocker and no symbol that the instance makes. -/
theorem groupOk_genBody {o : Ops} {X : Ctx} (hG : Good2 o X) (hX : X.Plain) {start call e : SmtTerm}
    (hs : Free (Unclosed X { next := X.k0 }) start) (hc : Known X { next := X.k0 } call)
    (he : Known X { next := X.k0 } e) (failing : Bool)
    (V : View X.made) {G : List Step} (hP : ∀ st ∈ G, PrintedStep V (genBody o start call e failing X.k0).1 st)
    (calls : Term → Bool) : GroupOk calls G :=
  .inl ⟨X.made, _, V, genBody_ranked hG hX hs hc he failing, genBody_mranked hG hX hs hc he failing, hP⟩

/-- **The printed steps of an instance of a quantifier are a group with an order**, at any matcher and blocker. -/
theorem groupOk_genQuant {o : Ops} {X : Ctx} (hG : Good2 o X) (hX : X.Plain) {start e dom : SmtTerm}
    {inst : Option SmtTerm} (hs : Free (Unclosed X { next := X.k0 }) start) (he : Known X { next := X.k0 } e)
    (hi : ∀ i c T, inst = some i → i = .UConst c T → X.made c = false)
    (hdk : CallsKnown X { next := X.k0 } dom) (hik : ∀ i, inst = some i → CallsKnown X { next := X.k0 } i)
    (failing : Bool) (V : View X.made) {G : List Step}
    (hP : ∀ st ∈ G, PrintedStep V (genQuant o start e dom inst failing X.k0).1 st)
    (calls : Term → Bool) : GroupOk calls G :=
  .inl ⟨X.made, _, V, (genQuant_ranked hG hX hs he hi hdk hik failing).1,
    (genQuant_ranked hG hX hs he hi hdk hik failing).2, hP⟩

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

end Inox.Rules.Coverage.Gen
