/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorEnables
public import Inox.Rules.Coverage.GeneratorPicks
public import Inox.Rules.Coverage.GeneratorSiteRepl
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The check accepts the calls at merged sites: the sites that aren't merged

`MergedSiteOk` asks, of each call of a printed instance at a merged site (`MSite`), that it is the call at a site
of the paths (`Site`) or that the check of merged calls accepts it (`MergedAt`). This file does the sites of the
generator's paths (`MSite.site`), whose candidate is the site's call at the parameters or through the naming view
(`site_w_eq`); the merged ones (`MSite.pick`, `MSite.merge`) are L4 and L5 of the plan.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

/-- The sites of the paths up to the replacement of lets (`SiteA`) are sites (`Site`): what the lemmas on merged
sites ask of the sites that aren't merged. `siteAIsSite_of_kept` gives it from `AsmFree` and `KeptWays`, the
ways to the calls of the body kept (`SiteA.site_of_kept`). -/
def SiteAIsSite (I : PrintedInstance) : Prop :=
  ∀ g fi, SiteA I.o I.start I.e₀ I.run.2.clauses.paths g fi → Site I.o I.start I.e₀ I.run.2.clauses.paths g fi

theorem siteAIsSite_of_kept {I : PrintedInstance} (hA : AsmFree I.o I.e₀) (hkept : KeptWays I.o I.e₀) :
    SiteAIsSite I :=
  fun _ _ h => h.site_of_kept hA hkept

/-- **A site, under literals that make its guard hold**, seen through the expanding view, and don't clash: `red`
under them gives the conditions of the way to the call their values (`site_red_ext`, which has the literals of the
guard's own blocker; here any that make it hold, as those of a guard below it do, `MSite.desc`). -/
theorem site_red_hold {o : Ops} (hO : Hyp o) {v : SmtTerm → SmtTerm} (hv : Homo v)
    {start e₀ g fi : SmtTerm} {P : List PathRow} {K' : List (SmtTerm × Bool)} (hg : Holds K' (v g))
    (hcl : clashK K' = false)
    (hexp : ∀ b g' c t, (b, g', c, t) ∈ P → v b = v (andC [g', c]))
    (hkept : KeptWays o e₀) (hs : Site o start e₀ P g fi) :
    Holds K' (v start) ∧ ∃ L s, (∀ x b, (x, b) ∈ L → red K' (v (plainOf x)) = .Boolean b) ∧
      Reach L true e₀ (plainOf s) ∧ o.call s = true ∧ (∃ L', Within L' true e₀ s) ∧
      ((∀ a ∈ argsOf s, ∀ fs, Keep o fs a) → Unmarked s → fi = plainOf s) := by
  have hF : NoFalse K' := noFalse_of_clashK hcl
  obtain ⟨L, s, hL, hwi, hc, as, has, hfi⟩ := hs
  obtain ⟨f, a, rfl, hf⟩ := hO.callApp s hc
  obtain ⟨U, hU, hwu⟩ := Within.used hwi
  have hpl := holds_of_pathLits hF hv hexp hL hg
  refine ⟨hpl.1, U, _, fun x b hx => red_of_dec_clash hcl ?_, hwu.within.reach hf, hc, ⟨L, hwi⟩, fun hk hu => ?_⟩
  · obtain ⟨b', g', c, t, extra, hr, hor, hle, hhc⟩ := hpl.2 (x, b) (hU _ hx)
    exact linkedIn_of_kept hO hF hv ((hkept L _ hwi hc).1 U hwu) c extra hor hhc
      (x, b) hle hx
  · rw [hfi, site_call_keep has hk, plainOf_unmarked hu]

/-- **A site is reached under literals that make its guard hold** and don't clash (`reachedBy_of_site_ext`, for
any such literals). -/
theorem reachedBy_of_site_hold {o : Ops} (hO : Hyp o) (p : Paths) {w v : SmtTerm → SmtTerm} (hv : Homo v)
    {start e₀ g fi : SmtTerm} {P : List PathRow} (hvs : v start = w start) (hsc : ∃ s T, w start = .UConst s T)
    {K' : List (SmtTerm × Bool)} (hg : Holds K' (v g)) (hcl : clashK K' = false)
    {J : List (SmtTerm × SmtTerm)} {j : SmtTerm × SmtTerm} (hj : j ∈ J) (hj1 : j.1 = w start)
    {e : Equation} (he : e ∈ p.eqs) {lhs : SmtTerm} (het : __eo_to_smt e.term = .eq lhs (plainOf e₀))
    (hh : smtHead lhs = smtHead j.2) (hpb : paramsB e.params (smtArgs j.2) = true)
    (hσ : ∀ x, SubIn e₀ x → substSmt (bindParams e.params (smtArgs j.2)) (plainOf x) = v (plainOf x))
    {cq : SmtTerm} (hq2 : cq = substSmt (bindParams e.params (smtArgs j.2)) fi)
    (hexp : ∀ b g' c t, (b, g', c, t) ∈ P → v b = v (andC [g', c]))
    (hkept : KeptWays o e₀) (hs : Site o start e₀ P g fi) :
    reachedBy p.eqs p.base p.alls J K' cq = true := by
  obtain ⟨hst, L, s, hred, hr, hc, ⟨L', hwi⟩, hfi⟩ := site_red_hold hO hv hg hcl hexp hkept hs
  have hk : known K' j.1 = some true := by
    obtain ⟨s', T, hs'⟩ := hsc
    rw [hvs, hs'] at hst
    rw [hj1, hs']
    exact known_of_mem_clash hcl (holds_const hst)
  obtain ⟨-, hk', hu⟩ := hkept L' s hwi hc
  obtain ⟨L'', hL'', hr''⟩ := hr.sub
  refine reachedBy_of_body _ _ _ hj hk ?_
  rw [hq2, hfi hk' hu]
  exact reachesBody_of_reach he het hh hpb
    (fun x y hx => by rw [hσ x (hL'' _ hx).2]; exact hred x y (hL'' _ hx).1) hr''

/-- **The conclusion of `MergedSiteOk` at a site of the paths**: where the literals of the blocker clash the check
of merged calls accepts the call (`MergedAt`), and else a candidate through the naming view is the site's call at
the parameters (`site_w_eq`). -/
theorem mergedSite_of_site {r : TermSteps} {I : PrintedInstance} (ok : I.Ok r) {pre : List Extend.Step}
    (hsts : ∀ st ∈ I.sts, st ∈ pre) (hkept : KeptWays I.o I.e₀)
    (hwv : ∀ L s, Within L true I.e₀ s → I.w (plainOf s) = I.v (plainOf s))
    {b : Eo.Term} {q j : SmtTerm × SmtTerm} {g fi : SmtTerm} (hbg : __eo_to_smt b = I.w g)
    (hj : j ∈ candsOf (startCands r) (semTargets r) pre) (hj1 : j.1 = I.w I.start)
    (hh : smtHead I.lhs = smtHead j.2) (hpb : paramsB I.e.params (smtArgs j.2) = true)
    (hσ : ∀ x, SubIn I.e₀ x → substSmt (I.σ j) (plainOf x) = I.v (plainOf x))
    (hq : q.2 = substSmt (I.σ j) fi ∨ q.2 = I.w fi)
    (hs : Site I.o I.start I.e₀ I.run.2.clauses.paths g fi) :
    let p := pathsSemP (pathsOf r) (semTargets r) pre
    (∀ K', (∀ l ∈ p.withNorm (p.under (__eo_to_smt b)), l ∈ K') → clashK K' = false →
      reachedBy p.eqs p.base p.alls ((candsOf (startCands r) (semTargets r) pre) ++
        (candsOf (startCands r) (semTargets r) pre).map fun j => (j.1, p.normCall j.2)) K' q.2 = true) ∨
      MergedAt (condSrcOf r) p (candsOf (startCands r) (semTargets r) pre) (p.withNorm (p.under (__eo_to_smt b)))
        q.2 := by
  intro p
  by_cases hcl : clashK (p.withNorm (p.under (__eo_to_smt b))) = true
  · refine .inr ?_
    unfold MergedAt
    simp only [reachedInCases, hcl, Bool.true_or]
  have hcl : clashK (p.withNorm (p.under (I.w g))) = false := by rw [← hbg]; simpa using hcl
  have hrow := fun b' g' c' t' hr =>
    defs_of_printedExp ok.printed hsts b' g' c' t' (by rw [genBody_paths]; exact hr)
  have hexp := fun b' g' c' t' hr => ok.printed.exp (b', g', c', t') (by rw [genBody_paths]; exact hr)
  have hq2 : q.2 = substSmt (I.σ j) fi := by
    rcases hq with hq | hq
    · exact hq
    rw [hq]
    exact site_w_eq ok.hyp p ok.homo ok.vstart ok.start hcl hrow hexp hkept hwv hσ hs
  refine .inl fun K' hK hcl' => ?_
  rw [hbg] at hK
  exact reachedBy_of_site_ext ok.hyp p ok.homo ok.vstart ok.start hK hcl' (List.mem_append_left _ hj) hj1 ok.eq
    ok.term hh hpb hσ hq2 hrow hexp hkept hs

/-- **The literals that the check makes of the blocker of a row make the row hold**, seen through the expanding
view. -/
theorem holds_under_row (p : Paths) {w v : SmtTerm → SmtTerm} {b r : SmtTerm} (hrow : (w b, r) ∈ p.defs)
    (hexp : v b = r) : Holds (p.withNorm (p.under (w b))) (v b) := by
  have hlen := List.length_pos_of_mem (List.mem_append_left p.ones hrow)
  obtain ⟨n, hn⟩ : ∃ n, p.defs.length + p.ones.length = n + 1 := ⟨p.defs.length + p.ones.length - 1, by
    rw [List.length_append] at hlen; omega⟩
  rw [hexp]
  refine .lits fun l hl => withNorm_sub p _ l (under_sub p _ l ?_)
  rw [hn]
  exact closeK_def (defs := p.defs ++ p.ones) (by unfold lits; exact List.mem_cons_self)
    (List.mem_append_left _ hrow) n l (closeK_sub _ n l hl)

/-- **The conclusion of `MergedSiteOk` at a site below a guard** (`MSite.desc`): where the literals of the guard `b`
make it hold (`hb`, as `holds_under_row` gives for the blocker of a row) and make one blocker of each merged blocker
that holds hold (`hm`), they make the guard `g` of the site hold, and the call is reached under any literals that
extend them without a clash. -/
theorem mergedSite_of_desc {r : TermSteps} {I : PrintedInstance} (ok : I.Ok r) {pre : List Extend.Step}
    (hkept : KeptWays I.o I.e₀)
    (hwv : ∀ L s, Within L true I.e₀ s → I.w (plainOf s) = I.v (plainOf s))
    {b : Eo.Term} {q j : SmtTerm × SmtTerm} {g b' fi : SmtTerm} (hbg : __eo_to_smt b = I.w b')
    (hj : j ∈ candsOf (startCands r) (semTargets r) pre) (hj1 : j.1 = I.w I.start)
    (hh : smtHead I.lhs = smtHead j.2) (hpb : paramsB I.e.params (smtArgs j.2) = true)
    (hσ : ∀ x, SubIn I.e₀ x → substSmt (I.σ j) (plainOf x) = I.v (plainOf x))
    (hq : q.2 = substSmt (I.σ j) fi ∨ q.2 = I.w fi)
    (hb : let p := pathsSemP (pathsOf r) (semTargets r) pre; Holds (p.withNorm (p.under (I.w b'))) (I.v b'))
    (hm : ∀ K', (∀ l ∈ (pathsSemP (pathsOf r) (semTargets r) pre).withNorm
        ((pathsSemP (pathsOf r) (semTargets r) pre).under (I.w b')), l ∈ K') → clashK K' = false →
      ∀ bm bl t, (.eq (orC bl) bm, t) ∈ I.run.2.clauses.defs → Holds K' (I.v bm) → ∃ b ∈ bl, Holds K' (I.v b))
    (hth : Through I.run.2.clauses g b') (hs : Site I.o I.start I.e₀ I.run.2.clauses.paths g fi) :
    let p := pathsSemP (pathsOf r) (semTargets r) pre
    ∀ K', (∀ l ∈ p.withNorm (p.under (__eo_to_smt b)), l ∈ K') → clashK K' = false →
      reachedBy p.eqs p.base p.alls ((candsOf (startCands r) (semTargets r) pre) ++
        (candsOf (startCands r) (semTargets r) pre).map fun j => (j.1, p.normCall j.2)) K' q.2 = true := by
  intro p K' hK hcl
  rw [hbg] at hK
  have hexp := fun b' g' c' t' hr => ok.printed.exp (b', g', c', t') (by rw [genBody_paths]; exact hr)
  have hg : Holds K' (I.v g) :=
    holds_of_through (noFalse_of_clashK hcl) ok.homo hexp
      (hm K' hK hcl) hth (holds_mono hK hb)
  have hq2 : q.2 = substSmt (I.σ j) fi := by
    rcases hq with hq | hq
    · exact hq
    obtain ⟨-, L, s, -, -, hc, ⟨L', hwi⟩, hfi⟩ := site_red_hold ok.hyp ok.homo hg hcl hexp hkept hs
    obtain ⟨-, hk, hu⟩ := hkept L' s hwi hc
    rw [hq, hfi hk hu, hwv L' s hwi, hσ s (within_subIn hwi)]
  exact reachedBy_of_site_hold ok.hyp p ok.homo ok.vstart ok.start hg hcl (List.mem_append_left _ hj) hj1 ok.eq
    ok.term hh hpb hσ hq2 hexp hkept hs

/-! ### The merged sites: the shape of the check

At a merged blocker `bm`, the literals of the guard make its disjunction hold (`mem_of_holds_or`), and the check
of merged calls accepts where, in each case of the disjunction, the literals clash (a blocker that the guard
excludes, `clashK_of_excl`) or `reachedBy` finds the call with the arguments picked (`pickNorm`) under them. -/

/-- Literals that make a disjunction hold have it. -/
theorem mem_of_holds_or {K : List (SmtTerm × Bool)} {x y : SmtTerm} (h : Holds K (.or x y)) :
    (.or x y, true) ∈ K := by
  cases h with
  | lits h => exact h.self

/-- The leaf of the check of merged calls accepts where its literals clash. -/
theorem mergeLeaf_of_clash (s : CondSrc) (p : Paths) (md : MergeDefs) (J : List (SmtTerm × SmtTerm))
    {K : List (SmtTerm × Bool)} (c : SmtTerm) (h : clashK K = true) : mergeLeaf s p md J K c = true := by
  unfold mergeLeaf; simp only [h, Bool.true_or]

/-- The leaf of the check of merged calls accepts where `reachedBy` finds the call with its arguments picked
under the literals, the calls of `J` too. -/
theorem mergeLeaf_of_reachedBy (s : CondSrc) (p : Paths) (md : MergeDefs) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm)
    (h : reachedBy p.eqs p.base p.alls
      (J ++ J.map fun j => (j.1, Bridge.spine (smtHead j.2) ((smtArgs j.2).map (pickNorm md K))))
      (K ++ K.map fun l => (pickNorm md K l.1, l.2)) (Bridge.spine (smtHead c) ((smtArgs c).map (pickNorm md K))) = true) :
    mergeLeaf s p md J K c = true := by
  unfold mergeLeaf; simp only [h, Bool.true_or, Bool.or_true]

/-- **The check of merged calls accepts at a merged blocker whose disjunction the literals make hold**, where in
each case of it the literals of the case clash, or `reachedBy` finds the picked call under them. -/
theorem mergedAt_of_picked (s : CondSrc) (p : Paths) (J : List (SmtTerm × SmtTerm)) {K : List (SmtTerm × Bool)}
    (c : SmtTerm) {x y : SmtTerm} (hK : Holds K (.or x y))
    (h : ∀ u ∈ orLeaves (.or x y),
      let K' := K ++ p.under u ++ (p.under u).map fun k => (p.norm k.1, k.2)
      clashK K' = true ∨ reachedBy p.eqs p.base p.alls
        (J ++ J.map fun j => (j.1, Bridge.spine (smtHead j.2) ((smtArgs j.2).map (pickNorm p.mergeDefs K'))))
        (K' ++ K'.map fun l => (pickNorm p.mergeDefs K' l.1, l.2))
        (Bridge.spine (smtHead c) ((smtArgs c).map (pickNorm p.mergeDefs K'))) = true) :
    MergedAt s p J K c :=
  mergedAt_of_leaves s p J c (mem_of_holds_or hK) fun u hu => by
    rcases h u hu with h | h
    · exact mergeLeaf_of_clash s p _ J c h
    · exact mergeLeaf_of_reachedBy s p _ J _ c h

/-- The literals of a case of a merged blocker make the case hold. -/
theorem holds_case (p : Paths) (nm : SmtTerm → SmtTerm) (K : List (SmtTerm × Bool)) (u : SmtTerm) :
    Holds (K ++ p.under u ++ (p.under u).map fun k => (nm k.1, k.2)) u :=
  .lits fun l hl => List.mem_append_left _ (List.mem_append_right _ (under_sub p u l (closeK_sub _ _ l hl)))

/-- **A step of the check of nested merged calls**: where the literals `new` that a case adds make the disjunction
of a merged blocker true, whose cases are the blockers `bl` seen through `v` (`hleaves`), the check accepts the call
`c` a merge deeper where, in each case, a blocker that the guard excludes makes the literals clash (`hexcl`, as
`clashK_of_excl` gives), and the branch of each other one is accepted under any literals that make it hold
(`hch`, the same step a merge less deep, or a site). -/
theorem reachedMergedN_of_merge (s : CondSrc) (p : Paths) (md : MergeDefs) (nm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (c : SmtTerm) (n : Nat) {v : SmtTerm → SmtTerm} {K new : List (SmtTerm × Bool)}
    {x y : SmtTerm} {bl : List SmtTerm} {X : SmtTerm → Prop} (hK : (.or x y, true) ∈ new)
    (hleaves : ∀ u ∈ orLeaves (.or x y), ∃ b ∈ bl, u = v b)
    (hexcl : ∀ b ∈ bl, X b → ∀ K', (∀ l ∈ K, l ∈ K') → Holds K' (v b) → clashK K' = true)
    (hch : ∀ b ∈ bl, ¬ X b → ∀ K' new', Holds K' (v b) → (∀ l ∈ K, l ∈ K') →
      reachedMergedN s p md nm J c n K' new' = true) :
    reachedMergedN s p md nm J c (n + 1) K new = true := by
  refine reachedMergedN_of_cases s p md nm J c n hK fun u hu => ?_
  obtain ⟨b, hb, rfl⟩ := hleaves u hu
  have hsub : ∀ l ∈ K, l ∈ K ++ p.under (v b) ++ (p.under (v b)).map fun k => (nm k.1, k.2) :=
    fun l hl => List.mem_append_left _ (List.mem_append_left _ hl)
  by_cases hx : X b
  · exact reachedMergedN_of_leaf s p md nm J c n _
      (mergeLeaf_of_clash s p md J c (hexcl b hb hx _ hsub (holds_case p nm K (v b))))
  · exact hch b hb hx _ _ (holds_case p nm K (v b)) hsub

/-- **The merged blockers above a call, as deep as `n`**, below the guards `gs` of the merged blockers above: the
guard `g` is at a leaf (a site, or what the check accepts without splitting, `Leaf`), or it goes through a merged
blocker each of whose blockers that `g` doesn't exclude is, a merge less deep, below `g` too. -/
inductive MergeTree (o : Ops) (c : Clauses) (Leaf : List SmtTerm → SmtTerm → Prop) :
    Nat → List SmtTerm → SmtTerm → Prop
  | leaf {n : Nat} {gs : List SmtTerm} {g : SmtTerm} : Leaf gs g → MergeTree o c Leaf n gs g
  | merge {n : Nat} {gs : List SmtTerm} {g bm : SmtTerm} {bl : List SmtTerm} {t : Tag} :
      (.eq (orC bl) bm, t) ∈ c.defs → Through c bm g →
      (∀ b ∈ bl, ¬ Excl o c g b → MergeTree o c Leaf n (g :: gs) b) → MergeTree o c Leaf (n + 1) gs g

theorem MergeTree.succ {o : Ops} {c : Clauses} {Leaf : List SmtTerm → SmtTerm → Prop} {n : Nat}
    {gs : List SmtTerm} {g : SmtTerm} (h : MergeTree o c Leaf n gs g) : MergeTree o c Leaf (n + 1) gs g := by
  induction h with
  | leaf h => exact .leaf h
  | merge hd ht _ ih => exact .merge hd ht ih

theorem MergeTree.mono {o : Ops} {c : Clauses} {Leaf : List SmtTerm → SmtTerm → Prop} {n m : Nat} (hnm : n ≤ m)
    {gs : List SmtTerm} {g : SmtTerm} (h : MergeTree o c Leaf n gs g) : MergeTree o c Leaf m gs g := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- **The check of nested merged calls accepts a call as deep as its merged blockers are**: where the leaf check
(`mergeLeaf`) accepts under any literals that make a leaf guard and the guards above it hold (`hleaf`), the literals
that a case adds make the disjunction of each merged blocker that a guard goes through true, with the blockers,
seen through `v`, as its cases (`hM`), and a blocker that the guard excludes makes them clash (`hX`,
`clashK_of_excl`). `R` is what holds of the literals and the added literals where the check gets (`hR`: it holds of
those of a case). -/
theorem reachedMergedN_of_tree (s : CondSrc) (p : Paths) (md : MergeDefs) (nm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (c : SmtTerm) {o : Ops} {cl : Clauses} {Leaf : List SmtTerm → SmtTerm → Prop}
    {v : SmtTerm → SmtTerm} {R : List (SmtTerm × Bool) → List (SmtTerm × Bool) → Prop}
    (hR : ∀ K new u, R K new →
      R (K ++ p.under u ++ (p.under u).map fun k => (nm k.1, k.2))
        ((p.under u ++ (p.under u).map fun k => (nm k.1, k.2)).filter fun l => !K.contains l))
    (hleaf : ∀ gs g, Leaf gs g → ∀ K new, R K new → (∀ g' ∈ gs, Holds K (v g')) → Holds K (v g) →
      mergeLeaf s p md J K c = true)
    (hM : ∀ g bm bl t, (.eq (orC bl) bm, t) ∈ cl.defs → Through cl bm g → ∀ K new, R K new → Holds K (v g) →
      ∃ x y, (.or x y, true) ∈ new ∧ ∀ u ∈ orLeaves (.or x y), ∃ b ∈ bl, u = v b)
    (hX : ∀ g b, Excl o cl g b → ∀ K, Holds K (v g) → Holds K (v b) → clashK K = true) :
    ∀ {n gs g}, MergeTree o cl Leaf n gs g → ∀ K new, R K new → (∀ g' ∈ gs, Holds K (v g')) → Holds K (v g) →
      reachedMergedN s p md nm J c n K new = true := by
  intro n gs g h
  induction h with
  | leaf hl => exact fun K new hK hgs hg => reachedMergedN_of_leaf s p md nm J c _ new (hleaf _ _ hl K new hK hgs hg)
  | @merge n gs g bm bl t hd ht _ ih =>
    intro K new hK hgs hg
    obtain ⟨x, y, hor, hlv⟩ := hM g bm bl t hd ht K new hK hg
    refine reachedMergedN_of_cases s p md nm J c n hor fun u hu => ?_
    obtain ⟨b, hb, rfl⟩ := hlv u hu
    have hsub : ∀ l ∈ K, l ∈ K ++ p.under (v b) ++ (p.under (v b)).map fun k => (nm k.1, k.2) :=
      fun l hl => List.mem_append_left _ (List.mem_append_left _ hl)
    have hgu := holds_mono hsub hg
    by_cases hx : Excl o cl g b
    · exact reachedMergedN_of_leaf s p md nm J c n _
        (mergeLeaf_of_clash s p md J c (hX g b hx _ hgu (holds_case p nm K (v b))))
    · refine ih b hb hx _ _ (hR K new (v b) hK) (fun g' hg' => ?_) (holds_case p nm K (v b))
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact hgu
      · exact holds_mono hsub (hgs g' hg')

/-- A chain of picks (`Picks`), each under one of the guards `gs`: how the call at a merged site is a call of its
leaves. -/
inductive PChain (o : Ops) (c : Clauses) (gs : List SmtTerm) : SmtTerm → SmtTerm → Prop
  | refl {t : SmtTerm} : PChain o c gs t t
  | step {g a b t : SmtTerm} : g ∈ gs → Picks o c g a b → PChain o c gs b t → PChain o c gs a t

theorem PChain.mono {o : Ops} {c : Clauses} {gs gs' : List SmtTerm} (hg : ∀ g ∈ gs, g ∈ gs') {a t : SmtTerm}
    (h : PChain o c gs a t) : PChain o c gs' a t := by
  induction h with
  | refl => exact .refl
  | step hm hp _ ih => exact .step (hg _ hm) hp ih

theorem PChain.snoc {o : Ops} {c : Clauses} {gs : List SmtTerm} {a b t g : SmtTerm} (h : PChain o c gs a b)
    (hg : g ∈ gs) (hp : Picks o c g b t) : PChain o c gs a t := by
  induction h with
  | refl => exact .step hg hp .refl
  | step hm hp' _ ih => exact .step hm hp' (ih hp)

/-- **The leaves of a merged site**: where the check accepts the call without splitting on a merged blocker: a site
of the paths up to lets, a site below a guard that goes through its own (`MSite.desc`), or a term taken from a
declaration (`MSite.decl`, `MSite.declAt`, which a base clause of the instance holds), or a call in a refinement of a
call typed by truth (`MSite.truth`). -/
inductive MLeaf (o : Ops) (start e₀ : SmtTerm) (c : Clauses) : SmtTerm → SmtTerm → Prop
  | site {g t : SmtTerm} : SiteA o start e₀ c.paths g t → MLeaf o start e₀ c g t
  | desc {g b t : SmtTerm} : Through c g b → SiteD o start e₀ c.paths g t → MLeaf o start e₀ c b t
  | decl {g x u s fi : SmtTerm} {b : Option Bool} {L : List (SmtTerm × Bool)} {k : Bool} :
      MSite o start e₀ c g x → DeclOf o x u b → WithinA L k true u s →
      (∃ as, List.Forall₂ (Out o) (argsOf s) as ∧ fi = withArgsOf s as) → MLeaf o start e₀ c g fi
  | declAt {g x u s fi : SmtTerm} {b : Option Bool} {L : List (SmtTerm × Bool)} {k : Bool} :
      PlaceA o start e₀ c.paths g x → DeclOf o x u b → WithinA L k true u s →
      (∃ as, List.Forall₂ (Out o) (argsOf s) as ∧ fi = withArgsOf s as) → MLeaf o start e₀ c g fi
  /-- a call in a refinement of a call typed by truth (`MSite.truth`) -/
  | truth {g x u fi : SmtTerm} : MSite o start e₀ c g x → TruthU o x u → CallIn o u fi → MLeaf o start e₀ c g fi

/-- The leaves of the merged site of the call `fi₀`: a leaf whose call `fi₀` picks, under the guards on the way. -/
def LeafOf (o : Ops) (start e₀ : SmtTerm) (c : Clauses) (fi₀ : SmtTerm) (gs : List SmtTerm) (g : SmtTerm) : Prop :=
  ∃ t, MLeaf o start e₀ c g t ∧ PChain o c (g :: gs) fi₀ t

/-- A bound for finitely many trees. -/
theorem MergeTree.bound {o : Ops} {c : Clauses} {Leaf : List SmtTerm → SmtTerm → Prop} {gs : List SmtTerm}
    {P : SmtTerm → Prop} : ∀ (bl : List SmtTerm), (∀ b ∈ bl, P b → ∃ n, MergeTree o c Leaf n gs b) →
      ∃ N, ∀ b ∈ bl, P b → MergeTree o c Leaf N gs b
  | [], _ => ⟨0, fun _ hb => by cases hb⟩
  | b :: bl, h => by
    obtain ⟨N, hN⟩ := MergeTree.bound bl fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    by_cases hp : P b
    · obtain ⟨n, hn⟩ := h b List.mem_cons_self hp
      refine ⟨max n N, fun b' hb' hp' => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact hn.mono (Nat.le_max_left _ _)
      · exact (hN b' hb' hp').mono (Nat.le_max_right _ _)
    · refine ⟨N, fun b' hb' hp' => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact absurd hp' hp
      · exact hN b' hb' hp'

/-- **A merged site is a tree of merged blockers over leaves** (`MergeTree`, `LeafOf`): the call at each leaf is
what the call of the site picks on the way. -/
theorem MSite.tree {o : Ops} {start e₀ : SmtTerm} {c : Clauses} {g fi : SmtTerm} (h : MSite o start e₀ c g fi) :
    ∀ (gs : List SmtTerm) (fi₀ : SmtTerm), PChain o c (g :: gs) fi₀ fi →
      ∃ n, MergeTree o c (LeafOf o start e₀ c fi₀) n gs g := by
  induction h with
  | site h => exact fun gs fi₀ hc => ⟨0, .leaf ⟨_, .site h, hc⟩⟩
  | pick _ hp ih => exact fun gs fi₀ hc => ih gs fi₀ (hc.snoc List.mem_cons_self hp)
  | @merge g fi bm bl t f hd ht _ hpk ih =>
    intro gs fi₀ hc
    obtain ⟨N, hN⟩ := MergeTree.bound (P := fun b => ¬ Excl o c g b) bl fun b hb hx =>
      ih b hb hx (g :: gs) fi₀ ((hc.mono fun g' hg' => List.mem_cons_of_mem _ hg').snoc List.mem_cons_self
        (hpk b hb hx))
    exact ⟨N + 1, .merge hd ht hN⟩
  | desc ht hs => exact fun gs fi₀ hc => ⟨0, .leaf ⟨_, .desc ht hs, hc⟩⟩
  | decl hx hd hw ha => exact fun gs fi₀ hc => ⟨0, .leaf ⟨_, .decl hx hd hw ha, hc⟩⟩
  | declAt hx hd hw ha => exact fun gs fi₀ hc => ⟨0, .leaf ⟨_, .declAt hx hd hw ha, hc⟩⟩
  | truth hx hu hi => exact fun gs fi₀ hc => ⟨0, .leaf ⟨_, .truth hx hu hi, hc⟩⟩

/-- **The check of merged calls accepts the call at a merged site**, as deep as the merged definitions
(`p.mergeDefs.size + 1`, `hT`: the merged blockers above the site nest no deeper than there are definitions), where
the gate lets it run (`hgate`), the leaf check accepts at the leaves (`hleaf`, L4 with the sites), and the cases of
merged blockers are as in `reachedMergedN_of_tree`. -/
theorem mergedAt_of_tree (s : CondSrc) (p : Paths) (J : List (SmtTerm × SmtTerm)) (c : SmtTerm) {o : Ops}
    {cl : Clauses} {Leaf : List SmtTerm → SmtTerm → Prop} {v : SmtTerm → SmtTerm}
    {R : List (SmtTerm × Bool) → List (SmtTerm × Bool) → Prop}
    (hR : ∀ K new u, R K new →
      R (K ++ p.under u ++ (p.under u).map fun k => (p.norm k.1, k.2))
        ((p.under u ++ (p.under u).map fun k => (p.norm k.1, k.2)).filter fun l => !K.contains l))
    (hleaf : ∀ gs g, Leaf gs g → ∀ K new, R K new → (∀ g' ∈ gs, Holds K (v g')) → Holds K (v g) →
      mergeLeaf s p p.mergeDefs J K c = true)
    (hM : ∀ g bm bl t, (.eq (orC bl) bm, t) ∈ cl.defs → Through cl bm g → ∀ K new, R K new → Holds K (v g) →
      ∃ x y, (.or x y, true) ∈ new ∧ ∀ u ∈ orLeaves (.or x y), ∃ b ∈ bl, u = v b)
    (hX : ∀ g b, Excl o cl g b → ∀ K, Holds K (v g) → Holds K (v b) → clashK K = true)
    {g : SmtTerm} (hT : MergeTree o cl Leaf (p.mergeDefs.size + 1) [] g) {K : List (SmtTerm × Bool)}
    (hK : R K K) (hg : Holds K (v g)) (hgate : mergeGate p.mergeDefs K c = true) : MergedAt s p J K c := by
  unfold MergedAt reachedMerged
  rw [hgate, reachedMergedN_of_tree s p _ _ J c hR hleaf hM hX hT K K hK (fun _ h => by cases h) hg]
  simp

end Sites

end Inox.Rules.Coverage.Gen
