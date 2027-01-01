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

theorem bodiesOf_lt {t b : SmtTerm} (h : b ∈ bodiesOf t) : sizeOf b < sizeOf t := by
  unfold bodiesOf at h
  split at h <;> simp at h
  subst h; simp

/-- `p` holds of each subterm of `t`, in the bodies of its quantifiers too: the Bool form of `Free`. -/
def allFree (p : SmtTerm → Bool) (t : SmtTerm) : Bool :=
  p t && (argsOf t).attach.all (fun a => allFree p a.1) && (bodiesOf t).attach.all (fun b => allFree p b.1)
termination_by sizeOf t
decreasing_by
  · exact argsOf_lt a.2
  · exact bodiesOf_lt b.2

theorem free_of_allFree {p : SmtTerm → Bool} : ∀ t, allFree p t = true → Free (fun t => p t = false) t
  | t, h => by
    unfold allFree at h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨by simp [h1], fun a ha => free_of_allFree a (h2 a ha), fun b hb => free_of_allFree b (h3 b hb)⟩
termination_by t => sizeOf t
decreasing_by
  · exact argsOf_lt ha
  · exact bodiesOf_lt hb

/-- No subterm of `t` is a call. -/
def freeB (o : Ops) (t : SmtTerm) : Bool := allFree (fun s => !o.call s) t

theorem free_of_freeB {o : Ops} {t : SmtTerm} (h : freeB o t = true) : Free (fun t => o.call t = true) t :=
  free_weakenP (fun u hu => by simp [hu]) (free_of_allFree t h)

/-- No let in `t` binds a variable of the name `x` again: the Bool form of `NoShadow`. -/
def noShadowB (x : native_String) (t : SmtTerm) : Bool :=
  allSub (fun u => match letOf u with
    | some (ms, _) => ms.all fun m => match letVarOf m with
      | some (y, _) => y != x
      | none => true
    | none => true) t

theorem noShadow_of_noShadowB {x : native_String} {t : SmtTerm} (h : noShadowB x t = true) : NoShadow x t := by
  intro u hu ms b hl m hm v hv
  have := allSub_sound h u hu
  simp only [hl, List.all_eq_true] at this
  have := this m hm
  simp [hv] at this

/-- The conditions of `Tame` at the root of `e`, where `hd` tells the symbols that may be the functions of calls
(`hd t = false` only where `t` is `Headless`). -/
def tameRootB (o : Ops) (hd : SmtTerm → Bool) (v : Bool) (e : SmtTerm) : Bool :=
  !o.special e &&
  (match assumeOf e with
    | some (c, _) => freeB o c && !mentions o.special 1000 c && allFree (fun s => (letVarOf s).isNone) c
    | none => true) &&
  (match letVarOf e with
    | some (x, w) => decide (e = .ite (.xor (.eq (.String x) (.String x)) (.Boolean true)) w w)
    | none => true) &&
  (match letOf e with
    | some (ms, b) => ms.all fun m => match letVarOf m with
      | some (x, w) => noShadowB x b && !mayConst w
      | none => true
    | none => true) &&
  (match e with
    | .Apply f _ => !o.call f && (markOf f).isNone
    | _ => true) &&
  (match e with
    | .and _ _ => (!v || decide (2 ≤ (andParts e).length)) && (andParts e).all fun q => decide (andC [q] = q)
    | .or _ _ => (!v || decide (2 ≤ (orParts e).length)) && (orParts e).all fun q => decide (orC [q] = q)
    | .imp _ y => decide (orC [y] = y)
    | _ => true) &&
  (bodiesOf e).all (fun b => allFree (fun s => !o.call s && (letVarOf s).isNone && !hd s) b) &&
  (argsOf e).all fun a => !hd (spine a).1 || o.call a || (match e with
    | .Apply f _ => decide (f = a)
    | _ => false)

/-- `e` is tame where `v` says whether `rec` visits it: its root and its operands are. -/
def tameAtB (o : Ops) (hd : SmtTerm → Bool) (v : Bool) (e : SmtTerm) : Bool :=
  tameRootB o hd v e && (argsOf e).attach.all fun a => tameAtB o hd (decide (a.1 ∈ visited e)) a.1
termination_by sizeOf e
decreasing_by exact argsOf_lt a.2

def tameB (o : Ops) (hd : SmtTerm → Bool) (e : SmtTerm) : Bool := tameAtB o hd true e

theorem tameAt_of_tameAtB {o : Ops} {hd : SmtTerm → Bool} (hhd : ∀ t, hd t = false → Headless o t) :
    ∀ v e, tameAtB o hd v e = true → TameAt o true v e
  | v, e, h => by
      unfold tameAtB at h
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at h
      obtain ⟨hr, hargs⟩ := h
      unfold tameRootB at hr
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hr
      obtain ⟨⟨⟨⟨⟨⟨⟨hs, ha⟩, hl⟩, hns⟩, hf⟩, hshape⟩, hbod⟩, hhead⟩ := hr
      refine ⟨hs, fun c b hab => ?_, fun x w hv => ?_, fun ms b hlo m hm x w hv => ?_, fun f a he => ?_,
        fun x y he => ?_, fun x y he => ?_, fun x y he => ?_, fun b hb => ?_, fun a ha' hn hc => ?_,
        fun a ha' => tameAt_of_tameAtB hhd _ a (hargs a ha')⟩
      · rw [hab] at ha
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
        exact ⟨fun _ => free_of_freeB ha.1.1, ha.1.2,
          free_weakenP (fun u hu => by simp_all) (free_of_allFree c ha.2)⟩
      · rw [hv] at hl; simpa using hl
      · rw [hlo] at hns
        simp only [List.all_eq_true] at hns
        have := hns m hm
        rw [hv] at this
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        exact ⟨noShadow_of_noShadowB this.1, this.2⟩
      · subst he
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hf
        exact hf
      · subst he
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hshape
        exact ⟨fun hv => by rcases hshape.1 with h | h <;> simp_all, hshape.2⟩
      · subst he
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hshape
        exact ⟨fun hv => by rcases hshape.1 with h | h <;> simp_all, hshape.2⟩
      · subst he
        simpa using hshape
      · refine free_weakenP (fun u hu => ?_) (free_of_allFree b (hbod b hb))
        rcases hu with hu | hu | hu
        · simp [hu]
        · cases hlv : letVarOf u <;> simp_all
        · cases hh : hd u
          · exact (hu (hhd u hh)).elim
          · simp
      · have := hhead a ha'
        cases hh : hd (spine a).1
        · exact (hn (hhd _ hh)).elim
        · rw [hh, hc] at this
          simp only [Bool.not_true, Bool.false_or] at this
          split at this
          · next f y => exact ⟨y, by simp only [decide_eq_true_eq] at this; rw [this]⟩
          · cases this
termination_by _ e => sizeOf e
decreasing_by exact argsOf_lt ha'

theorem tame_of_tameB {o : Ops} {hd : SmtTerm → Bool} (hhd : ∀ t, hd t = false → Headless o t) {e : SmtTerm}
    (h : tameB o hd e = true) : Tame o e :=
  tameAt_of_tameAtB hhd true e h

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
def okB (r : TermSteps) (o : Ops) (hd : SmtTerm → Bool) (F : Found) : Bool :=
  let I := F.inst r o
  decide (F.ei < (pathsOf r).eqs.length) &&
  tameB o hd F.e₀ &&
  printedB I.w I.v (genBody o F.start F.call F.e₀ F.failing F.next).1 I.sts &&
  decide (I.v F.start = I.w F.start) &&
  (match I.w F.start with | .UConst _ _ => true | _ => false) &&
  decide (__eo_to_smt I.e.term = .eq F.lhs (plainOf F.e₀))

theorem ok_of_okB {r : TermSteps} {o : Ops} (hO : Hyp o) {hd : SmtTerm → Bool} (hhd : ∀ t, hd t = false → Headless o t)
    {F : Found} (h : okB r o hd F = true) : (F.inst r o).Ok r := by
  unfold okB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hi, ht⟩, hp⟩, hvs⟩, hs⟩, hterm⟩ := h
  refine ⟨hO, .inr (tame_of_tameB hhd ht), printedExp_of_printedB hp, homo_substSmt _, hvs, ?_, ?_, hterm⟩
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
def printedCheckOn (r : TermSteps) (o : Ops) (hd : SmtTerm → Bool) (Fs : List Found) : Bool :=
  Fs.all (okB r o hd) && enablesB r o Fs

theorem printedThroughViews_of_checkOn {r : TermSteps} {o : Ops} (hO : Hyp o) {hd : SmtTerm → Bool}
    (hhd : ∀ t, hd t = false → Headless o t) {Fs : List Found}
    (h : printedCheckOn r o hd Fs = true) : PrintedThroughViews r (Fs.map (Found.inst r o)) := by
  unfold printedCheckOn at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hok, hen⟩ := h
  refine ⟨fun I hI => ?_, fun pre c bs post hfr hc b hb q hq hqc => ?_⟩
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hI
    exact ok_of_okB hO hhd (hok F hF)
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

/-- **The `Enables` steps of the calls hold of a certificate that the check accepts**, where the conditions and
calls of the bodies of its instances are kept. -/
theorem enablesSemBP_of_checkOn {r : TermSteps} {o : Ops} (hO : Hyp o) {hd : SmtTerm → Bool}
    (hhd : ∀ t, hd t = false → Headless o t) {Fs : List Found}
    (h : printedCheckOn r o hd Fs = true) (hk : ∀ F ∈ Fs, KeptConds o F.e₀ ∧ KeptCalls o F.e₀)
    (hm : MergedSitesOk r (Fs.map (Found.inst r o))) (hR : ∀ n, ArgRun o (fun q a => rec o n q [] a none))
    (hRp : LetsTame.ReplHyp o) (hfr : ∀ F ∈ Fs, FreshBelow o F.next F.e₀) :
    ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
      enablesSemBP (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) pre c bs = true :=
  enablesSemBP_of_printed (printedThroughViews_of_checkOn hO hhd h) (fun I hI => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hI
    exact hk F hF) hm (fun I hI => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hI
    exact hR) (fun I hI => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hI
    exact hRp) fun I hI => by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hI
    exact hfr F hF

/-! ## The search for the instances

What the proof doesn't read: it finds, for each call that a start activates and each equation of its function,
the views that print the rows of the template as `define` steps, by matching the template's rows against the
steps, the fresh symbols and the parameters being the variables of the patterns. -/

/-- A binding of the variables of the patterns: a name and a sort, and a term. -/
abbrev Binding := List (native_String × SmtType × SmtTerm)

/-- Matches the pattern `p` against `t`, where the constants that `pv` says are variables. -/
partial def matchT (pv : native_String → Bool) (σ : Binding) : SmtTerm → SmtTerm → Option Binding
  | .UConst s T, t =>
    if pv s then
      match σ.find? (fun e => e.1 == s && e.2.1 == T) with
      | some e => if e.2.2 == t then some σ else none
      | none => some ((s, T, t) :: σ)
    else if t == .UConst s T then some σ else none
  | p, t =>
    let ps := argsOf p
    let ts := argsOf t
    if ps.isEmpty then (if p == t then some σ else none)
    else if ps.length != ts.length || withArgsOf p ts != t then none
    else (ps.zip ts).foldlM (fun σ (x, y) => matchT pv σ x y) σ

/-- The names of the constants of `t`. -/
def constNames (t : SmtTerm) : List native_String :=
  (match t with | .UConst s _ => [s] | _ => []) ++ (argsOf t).attach.flatMap fun a => constNames a.1
termination_by sizeOf t
decreasing_by exact argsOf_lt a.2

/-- The left side and the body with its marks of an equation. -/
def bodyOf (e : Equation) : Option (SmtTerm × SmtTerm) :=
  match __eo_to_smt e.term with
  | .eq lhs rhs =>
    match e.source.map __eo_to_smt with
    | some (.eq _ src) => if plainOf src == rhs then some (lhs, src) else none
    | some _ => none
    | none => some (lhs, rhs)
  | _ => none

/-- The instance of the equation `e` (the `ei`-th) for the start `st` of the call `call`, if the rows of its
template are printed: each row is matched against the first `define` step that prints it, with the blockers
that the row mentions seen as their own rows. -/
def findOne (r : TermSteps) (o : Ops) (ei : Nat) (e : Equation) (st call : SmtTerm) : Option Found := do
  let (lhs, e₀) ← bodyOf e
  let params := e.params.map (·.1)
  let fixed := (constNames e₀ ++ constNames lhs).filter fun s => !params.contains s
  let mstart := SmtTerm.UConst (native_string_lit "m.start") .Bool
  let mcall := SmtTerm.UConst (native_string_lit "m.call") (__smtx_typeof lhs)
  let cl := (genBody o mstart mcall e₀ true 0).1
  -- the variables: the parameters, and the symbols of the template that are not the body's own
  let made := [native_string_lit "m.start", native_string_lit "m.call"] ++
    cl.paths.flatMap fun (b, g, c, _) => constNames b ++ constNames g ++ constNames c
  let pv (s : native_String) : Bool := params.contains s || (made.contains s && !fixed.contains s)
  let σ0 ← matchT pv [(native_string_lit "m.start", .Bool, st)] lhs call
  let defs : List (Nat × SmtTerm × SmtTerm) := r.fresh.zipIdx.filterMap fun (s, i) => match s with
    | .define c rhs => some (i, __eo_to_smt c, __eo_to_smt rhs)
    | _ => none
  -- the rows, each blocker bound to the certificate's constant (`w`) and to its expanded row (`v`)
  let (σw, σx, k) ← cl.paths.foldlM (init := (σ0, ([] : Binding), 0)) fun (σw, σx, k) x => do
    let (b, g, c, _) := x
    let row := substSmt (σx ++ σw) (andC [g, c])
    defs.findSome? fun (i, B, R) => do
      let σw' ← matchT pv σw b B
      let σw'' ← matchT pv σw' row R
      let .UConst s T := b | none
      some (σw'', (s, T, R) :: σx, max k (i + 1))
  some { ei, e₀, lhs, start := mstart, call := mcall, σw, σv := σx ++ σw, failing := true, next := 0, k }

/-- The instances of the certificate that the search finds. -/
def findAll (r : TermSteps) (o : Ops) : List Found :=
  (pathsOf r).eqs.zipIdx.flatMap fun (e, ei) =>
    (startCands r).filterMap fun (st, call) =>
      match bodyOf e with
      | some (lhs, _) => if smtHead lhs == smtHead call then findOne r o ei e st call else none
      | none => none

/-- **The check of `PrintedThroughViews`** on a certificate, with the generator's operations `o`, where `hd` tells
the symbols that may be the functions of calls. -/
def printedCheck (r : TermSteps) (o : Ops) (hd : SmtTerm → Bool) : Bool := printedCheckOn r o hd (findAll r o)

theorem printedThroughViews_of_check {r : TermSteps} {o : Ops} (hO : Hyp o) {hd : SmtTerm → Bool}
    (hhd : ∀ t, hd t = false → Headless o t) (h : printedCheck r o hd = true) :
    PrintedThroughViews r ((findAll r o).map (Found.inst r o)) :=
  printedThroughViews_of_checkOn hO hhd h

end Sites

end Inox.Rules.Coverage.Gen
