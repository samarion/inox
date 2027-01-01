/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorEnables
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
# A check of `PrintedThroughViews` on a certificate

`printedCheck` reads a certificate's steps: for each instance that it finds (`Found`), the generator's template
of the body, the views that print its rows as the certificate's `define` steps, and the steps up to the last of
them; for each `Enables` step of a target that means its calls, a site of an instance for each blocker and
candidate. `printedThroughViews_of_check` shows that the check gives the premise of `enablesSemBP_of_printed`.
The instances are found by a search that the proof doesn't read (`findAll`): the check verifies what it finds.
The generator's operations `O r` are a parameter, with `Hyp` as a premise.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

/-! ## Checks of the parts of the premise -/

/-- `p` holds of each subterm of `t`. -/
def allSub (p : SmtTerm → Bool) (t : SmtTerm) : Bool :=
  p t && (argsOf t).attach.all fun a => allSub p a.1
termination_by sizeOf t
decreasing_by exact argsOf_lt a.2

theorem allSub_sound {p : SmtTerm → Bool} {t : SmtTerm} (h : allSub p t = true) : ∀ x, SubIn t x → p x = true := by
  intro x hx
  induction hx with
  | refl => unfold allSub at h; exact (Bool.and_eq_true _ _ ▸ h).1
  | arg ha _ ih =>
    apply ih
    unfold allSub at h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
    exact h.2 _ ha

/-- No subterm of `t` is a call. -/
def freeB (o : Ops) (t : SmtTerm) : Bool := allSub (fun s => !o.call s) t

theorem free_of_allSub {o : Ops} : ∀ t, (∀ x, SubIn t x → (!o.call x) = true) → Free (fun t => o.call t = true) t
  | t, h => ⟨fun hc => by simpa [hc] using h t .refl, fun a ha => free_of_allSub a fun x hx => h x (.arg ha hx)⟩
termination_by t => sizeOf t
decreasing_by exact argsOf_lt ha

theorem free_of_freeB {o : Ops} {t : SmtTerm} (h : freeB o t = true) : Free (fun t => o.call t = true) t :=
  free_of_allSub t (allSub_sound h)

/-- The conditions of `Tame` at the root of `e`. -/
def tameRootB (o : Ops) (e : SmtTerm) : Bool :=
  !o.special e &&
  (match assumeOf e with
    | some (c, _) => freeB o c && !mentions o.special 1000 c
    | none => true) &&
  (letOf e).isNone && (letVarOf e).isNone &&
  (match e with
    | .Apply f _ => !o.call f && (markOf f).isNone
    | _ => true) &&
  (structural e || (argsOf e).all fun a => (entered e).contains a || freeB o a) &&
  (match e with
    | .and _ _ => decide (2 ≤ (andParts e).length) && (andParts e).all fun q => decide (andC [q] = q)
    | .or _ _ => decide (2 ≤ (orParts e).length) && (orParts e).all fun q => decide (orC [q] = q)
    | .imp _ y => decide (orC [y] = y)
    | _ => true)

/-- `e` is tame: its root and its operands are. -/
def tameB (o : Ops) (e : SmtTerm) : Bool := allSub (tameRootB o) e

theorem tame_of_allSub {o : Ops} : ∀ e, (∀ x, SubIn e x → tameRootB o x = true) → Tame o e
  | e, h => by
      have hr := h e .refl
      unfold tameRootB at hr
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, Bool.or_eq_true,
        List.all_eq_true] at hr
      obtain ⟨⟨⟨⟨⟨⟨hs, ha⟩, hl⟩, hv⟩, hf⟩, hst⟩, hshape⟩ := hr
      refine ⟨hs, fun c b hab => ?_, hl, hv, fun f a he => ?_, fun hs' a ha' hen => ?_, fun x y he => ?_,
        fun x y he => ?_, fun x y he => ?_, fun a ha' => tame_of_allSub a fun x hx => h x (.arg ha' hx)⟩
      · rw [hab] at ha
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
        exact ⟨free_of_freeB ha.1, ha.2⟩
      · subst he
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hf
        exact hf
      · rcases hst with hst | hst
        · rw [hs'] at hst; cases hst
        · rcases hst a ha' with h' | h'
          · exact (hen (List.contains_iff_mem.mp h')).elim
          · exact free_of_freeB h'
      · subst he
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hshape
        exact hshape
      · subst he
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hshape
        exact hshape
      · subst he
        simpa using hshape
termination_by e => sizeOf e
decreasing_by exact argsOf_lt ha'

theorem tame_of_tameB {o : Ops} {e : SmtTerm} (h : tameB o e = true) : Tame o e :=
  tame_of_allSub e (allSub_sound h)

/-- The rows of the paths of `c` are printed by `define` steps of `sts` through `w` and `v`, and `v` expands
each blocker to its row. -/
def printedB (w v : SmtTerm → SmtTerm) (c : Clauses) (sts : List Extend.Step) : Bool :=
  c.paths.all fun x =>
    decide (v x.1 = v (andC [x.2.1, x.2.2.1])) &&
    sts.any fun st => match st with
      | .define B R => decide (__eo_to_smt B = w x.1) && decide (__eo_to_smt R = v (andC [x.2.1, x.2.2.1]))
      | _ => false

theorem printedExp_of_printedB {w v : SmtTerm → SmtTerm} {c : Clauses} {sts : List Extend.Step}
    (h : printedB w v c sts = true) : PrintedExp w v c sts := by
  unfold printedB at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  refine ⟨fun x hx => ?_, fun x hx => (h x hx).1⟩
  obtain ⟨st, hst, hm⟩ := (h x hx).2
  cases st <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact ⟨_, _, hst, hm.1, hm.2⟩

/-! ## The instances -/

/-- What the search finds of an instance: the equation (by its place among the certificate's), its body with the
marks and the left side of its equation, the generator's start and call, the views as substitutions, whether the
body may fail, the first fresh number, and how many of the certificate's steps print it. -/
structure Found where
  ei : Nat
  e₀ : SmtTerm
  lhs : SmtTerm
  start : SmtTerm
  call : SmtTerm
  σw : List (native_String × SmtType × SmtTerm)
  σv : List (native_String × SmtType × SmtTerm)
  failing : Bool
  next : Nat
  k : Nat

instance : Inhabited Equation := ⟨{ term := default, args := [], params := [] }⟩

/-- The instance that `F` describes, with the generator's operations `o`. -/
def Found.inst (r : TermSteps) (o : Ops) (F : Found) : PrintedInstance where
  o := o
  w := substSmt F.σw
  v := substSmt F.σv
  start := F.start
  call := F.call
  e₀ := F.e₀
  failing := F.failing
  next := F.next
  sts := r.fresh.take F.k
  e := (pathsOf r).eqs.getD F.ei default
  lhs := F.lhs

/-- The check of `PrintedInstance.Ok` but for `Hyp`. -/
def okB (r : TermSteps) (o : Ops) (F : Found) : Bool :=
  let I := F.inst r o
  decide (F.ei < (pathsOf r).eqs.length) &&
  tameB o F.e₀ &&
  printedB I.w I.v (genBody o F.start F.call F.e₀ F.failing F.next).1 I.sts &&
  decide (I.v F.start = I.w F.start) &&
  (match I.w F.start with | .UConst _ _ => true | _ => false) &&
  decide (__eo_to_smt I.e.term = .eq F.lhs (plainOf F.e₀))

theorem ok_of_okB {r : TermSteps} {o : Ops} (hO : Hyp o) {F : Found} (h : okB r o F = true) : (F.inst r o).Ok r := by
  unfold okB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hi, ht⟩, hp⟩, hvs⟩, hs⟩, hterm⟩ := h
  refine ⟨hO, .inr (tame_of_tameB ht), printedExp_of_printedB hp, homo_substSmt _, hvs, ?_, ?_, hterm⟩
  · have key : ∀ t : SmtTerm, (match t with | .UConst _ _ => true | _ => false) = true → ∃ s T, t = .UConst s T := by
      intro t ht; cases t <;> simp_all
    exact key _ hs
  · show (pathsOf r).eqs.getD F.ei default ∈ (pathsOf r).eqs
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi

/-- The check of a blocker `b` and a candidate `q` of an `Enables` step at the place `i`, after the steps `pre`:
the literals under `b` clash, or `b` is the image of the blocker of a site of an instance printed before the step,
whose activation is that of a call `j` that the steps before activate, the view being the substitution of the
arguments of `j` on the body, and `q` the site's call with them. -/
def siteB (r : TermSteps) (o : Ops) (Fs : List Found) (cyc : List SmtTerm) (pre : List Extend.Step) (i : Nat)
    (b : Eo.Term) (q : SmtTerm × SmtTerm) : Bool :=
  let p := pathsSemP (pathsOf r) cyc pre
  clashK (p.withNorm (p.under (__eo_to_smt b))) ||
  Fs.any fun F =>
    let I := F.inst r o
    decide (F.k ≤ i) &&
    I.sites.any fun s =>
      decide (__eo_to_smt b = I.w s.1) &&
      (candsOf (startCands r) cyc pre).any fun j =>
        decide (j.1 = I.w I.start) && decide (smtHead I.lhs = smtHead j.2) && paramsB I.e.params (smtArgs j.2) &&
        allSub (fun x => decide (substSmt (I.σ j) (plainOf x) = I.v (plainOf x))) I.e₀ &&
        decide (q.2 = substSmt (I.σ j) s.2)

/-- The check of the `Enables` steps of the targets that mean their calls. -/
def enablesB (r : TermSteps) (o : Ops) (Fs : List Found) : Bool :=
  let cyc := semTargets r
  (List.range r.fresh.length).all fun i =>
    match r.fresh[i]? with
    | some (.enables c bs) =>
      !isCyc cyc c || bs.all fun b => (startCands r).all fun q =>
        !decide (q.1 = __eo_to_smt c) || siteB r o Fs cyc (r.fresh.take i) i b q
    | _ => true

/-- **The check of `PrintedThroughViews`** on the instances `Fs`. -/
def printedCheckOn (r : TermSteps) (o : Ops) (Fs : List Found) : Bool :=
  Fs.all (okB r o) && enablesB r o Fs

theorem printedThroughViews_of_checkOn {r : TermSteps} {o : Ops} (hO : Hyp o) {Fs : List Found}
    (h : printedCheckOn r o Fs = true) : PrintedThroughViews r (Fs.map (Found.inst r o)) := by
  unfold printedCheckOn at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hok, hen⟩ := h
  refine ⟨fun I hI => ?_, fun pre c bs post hfr hc b hb q hq hqc => ?_⟩
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hI
    exact ok_of_okB hO (hok F hF)
  · have hi : pre.length < r.fresh.length := by rw [hfr]; simp
    have hget : r.fresh[pre.length]? = some (.enables c bs) := by rw [hfr]; simp
    have hpre : r.fresh.take pre.length = pre := by rw [hfr]; simp
    unfold enablesB at hen
    simp only [List.all_eq_true, List.mem_range] at hen
    have h1 := hen pre.length hi
    rw [hget] at h1
    simp only [hc, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 b hb q hq
    simp only [hqc, decide_true, Bool.not_true, Bool.false_or] at h2
    rw [hpre] at h2
    unfold siteB at h2
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    rcases h2 with h2 | ⟨F, hF, hk, s, hs, hbs, j, hj, ⟨⟨⟨⟨hj1, hh⟩, hpb⟩, hσ⟩, hq2⟩⟩
    · exact .inl h2
    refine .inr ⟨F.inst r o, List.mem_map_of_mem hF, s.1, s.2, hs, fun st hst => ?_, hbs, j, hj, hj1, hh, hpb,
      fun x hx => of_decide_eq_true (allSub_sound hσ x hx), hq2⟩
    rw [← hpre]
    exact List.take_subset_take_left _ hk hst

end Sites

end Inox.Rules.Coverage.Gen
