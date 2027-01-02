/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorCheck
public import Inox.Rules.Coverage.GeneratorQuantInstances
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval

@[expose] public section

/-!
# The check of the instances of the templates of quantifiers

`printedCheckOn` with the instances of the templates of quantifiers next to those of the functions' bodies: what
the search finds of each (`QFound`), the check that it is printed through its views (`quantOkB`) and placed
(`placedCheckOn`), and
the check of the `Enables` steps that reads the sites of both (`enablesQB`). `printedThroughViewsQ_of_checkOn` says
that a certificate that the check accepts is `PrintedThroughViewsQ`.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

/-- Where the search finds the parent of a quantifier's instance: among the instances of functions, the expressions
or the instances of quantifiers. -/
inductive QParent where
  | body (i : Nat)
  | expr (i : Nat)
  | quant (i : Nat)

/-- What the search finds of the template of an expression of the query (`ExprParent`). -/
structure EFound where
  start : SmtTerm
  stmt : SmtTerm
  named : List (SmtTerm × SmtTerm)
  σw : List (native_String × SmtType × SmtTerm)
  σv : List (native_String × SmtType × SmtTerm)
  k : Nat

/-- The expression's template that `E` describes. -/
def EFound.inst (r : TermSteps) (o : Ops) (E : EFound) : ExprParent where
  o := o
  w := substSmt E.σw
  v := substSmt E.σv
  start := E.start
  stmt := E.stmt
  named := E.named
  sts := r.fresh.take E.k

/-- The check of `ExprParent.Ok`. -/
def exprOkB (r : TermSteps) (o : Ops) (E : EFound) : Bool :=
  let P := E.inst r o
  printedB P.w P.v P.clauses P.sts &&
  r.query.any (fun q => decide (E.stmt = E.named.foldl (fun t (a, f) => replaceT a f t) (unprintForalls (__eo_to_smt q)))) &&
  E.named.all (fun x => isForall x.2)

theorem exprOk_of_exprOkB {r : TermSteps} {o : Ops} {E : EFound} (h : exprOkB r o E = true) : (E.inst r o).Ok r := by
  unfold exprOkB at h
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨printedExp_of_printedB h.1.1, h.1.2, h.2⟩

/-- What the search finds of an instance of the template of a quantifier: the type generator, the start (the
blocker of the matcher or of the counterexample), the open conjunct at the values, the values and their types, the
literal, whether the body may fail, the first fresh number, the views as substitutions, how many of the
certificate's steps print it, and its parent: the place of a function's instance, of an expression or of a
quantifier's instance among those of the search, of whose template it is an entry of the quantifiers. -/
structure QFound where
  g : TGen
  start : SmtTerm
  e₀ : SmtTerm
  vars : List (SmtTerm × Typ)
  lit : Option SmtTerm
  failing : Bool
  next : Nat
  σw : List (native_String × SmtType × SmtTerm)
  σv : List (native_String × SmtType × SmtTerm)
  k : Nat
  parent : QParent

instance : Inhabited TGen := ⟨.free⟩
instance : Inhabited QFound :=
  ⟨{ g := .free, start := default, e₀ := default, vars := [], lit := none, failing := false, next := 0, σw := [],
     σv := [], k := 0, parent := .body 0 }⟩

/-- The instance that `Q` describes, with the type operations `t`. -/
def QFound.inst (r : TermSteps) (t : TOps) (Q : QFound) : QuantInstance where
  t := t
  g := Q.g
  w := substSmt Q.σw
  v := substSmt Q.σv
  start := Q.start
  e₀ := Q.e₀
  vars := Q.vars
  inst := Q.lit
  failing := Q.failing
  next := Q.next
  sts := r.fresh.take Q.k

/-- The check of `QuantInstance.Placed`. -/
def placedB (r : TermSteps) (Q : QuantInstance) (w : SmtTerm → SmtTerm) (c : Clauses) : Bool :=
  c.quants.any fun x =>
    decide (Q.inst.isNone = x.2.2.1.isNone) &&
    (match x.2.2.1 with
      | some l => decide (Q.inst = some (w l))
      | none => true) &&
    match instBody (w x.2.2.2) (Q.vars.map (·.1)) with
    | some (d, p) => decide (Q.e₀ = p) || decide (Q.e₀ = .imp d p) || decide (Q.e₀ = foldAll (foldDefs r) p) ||
        decide (Q.e₀ = foldAll (foldDefs r) (.imp d p))
    | none => false

theorem placed_of_placedB {r : TermSteps} {Q : QuantInstance} {w : SmtTerm → SmtTerm} {c : Clauses}
    (h : placedB r Q w c = true) : Q.Placed r w c := by
  unfold placedB at h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨gp, pol, i, fa⟩, hx, ⟨hn, hl⟩, hb⟩ := h
  refine ⟨gp, pol, i, fa, hx, ?_, fun l hi => ?_, ?_⟩
  · revert hn; cases Q.inst <;> cases i <;> simp
  · subst hi; simpa using hl
  · revert hb
    cases hib : instBody (w fa) (Q.vars.map (·.1)) with
    | none => simp
    | some dp =>
      intro hb
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
      exact ⟨_, dp.1, dp.2, hib, rfl, by rcases hb with ((h | h) | h) | h <;> simp [h]⟩

/-- The check of `QuantInstance.PlacedIn`, at the parent that the search gives. -/
def placedInB (r : TermSteps) (t : TOps) (fu : SmtTerm → Nat) (Fs : List Found) (Es : List EFound) (Qs : List QFound)
    (Q : QFound) : Bool :=
  let I := Q.inst r t
  match Q.parent with
  | .body i => match Fs[i]? with
    | some F => let P := F.inst r t.ops fu
      placedB r I P.w (genBody P.o P.start P.call P.e₀ P.failing P.next P.fuel).1
    | none => false
  | .expr i => match Es[i]? with
    | some E => let P := E.inst r t.ops
      exprOkB r t.ops E && placedB r I P.w P.clauses
    | none => false
  | .quant i => match Qs[i]? with
    | some Q' => let P := Q'.inst r t
      placedB r I P.w P.clauses
    | none => false

theorem placedIn_of_placedInB {r : TermSteps} {t : TOps} {fu : SmtTerm → Nat} {Fs : List Found} {Es : List EFound}
    {Qs : List QFound} {Q : QFound} (h : placedInB r t fu Fs Es Qs Q = true) :
    (Q.inst r t).PlacedIn r (Fs.map (Found.inst r t.ops fu)) (Es.map (EFound.inst r t.ops)) (Qs.map (QFound.inst r t)) := by
  unfold placedInB at h
  split at h
  · split at h
    · next F hF =>
      exact .inl ⟨_, List.mem_map_of_mem (List.mem_of_getElem? hF), placed_of_placedB h⟩
    · cases h
  · split at h
    · next E hE =>
      simp only [Bool.and_eq_true] at h
      exact .inr (.inl ⟨_, List.mem_map_of_mem (List.mem_of_getElem? hE), exprOk_of_exprOkB h.1, placed_of_placedB h.2⟩)
    · cases h
  · split at h
    · next Q' hQ' =>
      exact .inr (.inr ⟨_, List.mem_map_of_mem (List.mem_of_getElem? hQ'), placed_of_placedB h⟩)
    · cases h

/-- **The check of `QuantsPlaced`**, at the parents that the search gives. -/
def placedCheckOn (r : TermSteps) (t : TOps) (fu : SmtTerm → Nat) (Fs : List Found) (Es : List EFound)
    (Qs : List QFound) : Bool :=
  Qs.all (placedInB r t fu Fs Es Qs)

theorem quantsPlaced_of_checkOn {r : TermSteps} {t : TOps} {fu : SmtTerm → Nat} {Fs : List Found} {Es : List EFound}
    {Qs : List QFound} (h : placedCheckOn r t fu Fs Es Qs = true) :
    QuantsPlaced r (Fs.map (Found.inst r t.ops fu)) (Es.map (EFound.inst r t.ops)) (Qs.map (QFound.inst r t)) := by
  intro Q hQ
  obtain ⟨Q, hQ', rfl⟩ := List.mem_map.mp hQ
  unfold placedCheckOn at h
  exact placedIn_of_placedInB (List.all_eq_true.mp h Q hQ')

theorem meansOkOn_of_meansB {r : TermSteps} {w v : SmtTerm → SmtTerm} {c : Clauses}
    (h : meansB r w v (mergedMeanings c) = true) : MeansOkOn r w v c := by
  unfold meansB at h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  refine ⟨fun x hx d hd h1 => ((h x hx).1.1.1 d hd).resolve_left (not_not.mpr h1), fun x hx => (h x hx).1.1.2,
    fun x hx => (h x hx).1.2, fun x hx => ?_⟩
  have h2 := (h x hx).2
  revert h2
  cases w x.1 <;> simp

/-- The check of `QuantInstance.Ok` but for `Hyp`: the body is tame at `false` and deep, the rows and the meanings
printed, the start a constant that `v` keeps, and the views agreeing on the body. -/
def quantOkB (r : TermSteps) (t : TOps) (hd : SmtTerm → Bool) (Q : QFound) : Bool :=
  let I := Q.inst r t
  tameAtB t.ops hd false true Q.e₀ && deepB Q.e₀ &&
  printedB I.w I.v I.clauses I.sts &&
  meansB r I.w I.v (mergedMeanings I.clauses) &&
  decide (I.v Q.start = I.w Q.start) &&
  (match I.w Q.start with | .UConst _ _ => true | _ => false) &&
  allSub (fun x => decide (I.w (plainOf x) = I.v (plainOf x))) Q.e₀

theorem quantOk_of_quantOkB {r : TermSteps} {t : TOps} (hO : Hyp t.ops) {hd : SmtTerm → Bool}
    (hhd : ∀ u, hd u = false → Headless t.ops u) {Q : QFound} (h : quantOkB r t hd Q = true) : (Q.inst r t).Ok r := by
  unfold quantOkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ht, hdp⟩, hp⟩, hmb⟩, hvs⟩, hs⟩, hwv⟩ := h
  refine ⟨hO, .inr ⟨tameAt_of_tameAtB hhd false true _ ht, deep_of_deepB hdp⟩, printedExp_of_printedB hp,
    homo_substSmt _, hvs, ?_, meansOkOn_of_meansB hmb, fun x hx => of_decide_eq_true (allSub_sound hwv x hx)⟩
  have key : ∀ u : SmtTerm, (match u with | .UConst _ _ => true | _ => false) = true → ∃ s T, u = .UConst s T := by
    intro u hu; cases u <;> simp_all
  exact key _ hs

/-- The check of a blocker `b` and a candidate `q` of an `Enables` step at the place `i`: that of `siteB`, or `b`
is the image of the blocker of a site of a quantifier's instance printed before the step, and `q` its call. -/
def siteQB (r : TermSteps) (t : TOps) (fu : SmtTerm → Nat) (Fs : List Found) (Qs : List QFound) (cyc : List SmtTerm)
    (pre : List Extend.Step) (i : Nat) (b : Eo.Term) (q : SmtTerm × SmtTerm) : Bool :=
  siteB r t.ops fu Fs cyc pre i b q ||
  Qs.any fun Q =>
    let I := Q.inst r t
    decide (Q.k ≤ i) && I.sites.any fun s => decide (__eo_to_smt b = I.w s.1) && decide (q.2 = I.w s.2)

/-- The check of the `Enables` steps of the targets that mean their calls, with the quantifiers' instances. -/
def enablesQB (r : TermSteps) (t : TOps) (fu : SmtTerm → Nat) (Fs : List Found) (Qs : List QFound) : Bool :=
  let cyc := semTargets r
  (List.range r.fresh.length).all fun i =>
    match r.fresh[i]? with
    | some (.enables c bs) =>
      !isCyc cyc c || bs.all fun b => (startCands r).all fun q =>
        !decide (q.1 = __eo_to_smt c) || siteQB r t fu Fs Qs cyc (r.fresh.take i) i b q
    | _ => true

/-- **The check of `PrintedThroughViewsQ`** on the instances `Fs` of functions and `Qs` of quantifiers, and of the
depth of the conditions of the functions' bodies. -/
def quantCheckOn (r : TermSteps) (t : TOps) (hd : SmtTerm → Bool) (nm : native_String → Bool) (fu : SmtTerm → Nat)
    (Fs : List Found) (Qs : List QFound) : Bool :=
  Fs.all (okB r t.ops hd nm fu) && Fs.all (deepB ·.e₀) &&
  Qs.all (quantOkB r t hd) && enablesQB r t fu Fs Qs

theorem printedThroughViewsQ_of_checkOn {r : TermSteps} {t : TOps} (hO : Hyp t.ops) {hd : SmtTerm → Bool}
    (hhd : ∀ u, hd u = false → Headless t.ops u) {nm : native_String → Bool} {Fs : List Found} {Qs : List QFound}
    {fu : SmtTerm → Nat} (h : quantCheckOn r t hd nm fu Fs Qs = true) (hfu : ∀ F ∈ Fs, FuelOk t.ops F.e₀ (fu F.e₀)) :
    PrintedThroughViewsQ r (Fs.map (Found.inst r t.ops fu)) (Qs.map (QFound.inst r t)) := by
  unfold quantCheckOn at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hok, -⟩, hq⟩, hen⟩ := h
  refine ⟨fun I hI => ?_, fun Q hQ => ?_, fun pre c bs post hfr hc b hb q hq' hqc => ?_⟩
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hI
    exact ok_of_okB hO hhd (hok F hF) (hfu F hF)
  · obtain ⟨Q, hQ', rfl⟩ := List.mem_map.mp hQ
    exact quantOk_of_quantOkB hO hhd (hq Q hQ')
  · have hi : pre.length < r.fresh.length := by rw [hfr]; simp
    have hget : r.fresh[pre.length]? = some (.enables c bs) := by rw [hfr]; simp
    have hpre : r.fresh.take pre.length = pre := by rw [hfr]; simp
    unfold enablesQB at hen
    simp only [List.all_eq_true, List.mem_range] at hen
    have h1 := hen pre.length hi
    rw [hget] at h1
    simp only [hc, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 b hb q hq'
    simp only [hqc, decide_true, Bool.not_true, Bool.false_or] at h2
    rw [hpre] at h2
    unfold siteQB siteB at h2
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    rcases h2 with (h2 | ⟨F, hF, hk, s, hs, hbs, j, hj, ⟨⟨⟨⟨hj1, hh⟩, hpb⟩, hσ⟩, hq2⟩⟩) | ⟨Q, hQ, hk, s, hs, hbs, hq2⟩
    · exact .inl h2
    · refine .inr (.inl ⟨F.inst r t.ops fu, List.mem_map_of_mem hF, s.1, s.2, hs, fun st hst => ?_, hbs, j, hj, hj1,
        hh, hpb, fun x hx => of_decide_eq_true (allSub_sound hσ x hx), hq2⟩)
      rw [← hpre]
      exact List.take_subset_take_left _ hk hst
    · refine .inr (.inr ⟨Q.inst r t, List.mem_map_of_mem hQ, s.1, s.2, hs, fun st hst => ?_, hbs, hq2⟩)
      rw [← hpre]
      exact List.take_subset_take_left _ hk hst

/-! ## The domain's action, on the state that `rec` leaves -/

/-- The check of `DomAt`, on the state `s`: the clauses and failures kept, the domain and the new guarded clauses
and path conditions without calls, and the new blockers fresh, of numbers below the state's after the action. -/
def domAtB (o : Ops) (dom : G SmtTerm) (s : St) : Bool :=
  let (d, s') := dom.run s
  (s.clauses.paths.all fun q => decide (q ∈ s'.clauses.paths)) &&
  (s.clauses.defs.all fun q => decide (q ∈ s'.clauses.defs)) &&
  (s.clauses.meanings.all fun q => decide (q ∈ s'.clauses.meanings)) &&
  (s.clauses.failures.all fun f => decide (f ∈ s'.clauses.failures)) &&
  callFree o d &&
  (s'.clauses.guarded.all fun q => decide (q ∈ s.clauses.guarded) || callFree o q.2.1) &&
  (s'.clauses.paths.all fun q => decide (q ∈ s.clauses.paths) ||
    (callFree o q.2.2.1 && (List.range s'.next).any fun n => decide (q.1 = o.fresh n "b" .Bool)))

theorem domAt_of_domAtB {o : Ops} {dom : G SmtTerm} {s : St} (h : domAtB o dom s = true) : DomAt o dom s := by
  unfold domAtB at h
  generalize hr : dom.run s = r at h
  obtain ⟨d, s'⟩ := r
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hd⟩, hm⟩, hf⟩, hc⟩, hg⟩, hpt⟩ := h
  refine ⟨⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩, fun f hf' => ?_, ?_, fun q hq => ?_, fun q hq => ?_⟩ <;>
    try rw [hr]
  · exact hp q hq
  · exact hd q hq
  · exact hm q hq
  · exact hf f hf'
  · exact noCall_of_callFree hc
  · rw [hr] at hq
    exact (hg q hq).imp id noCall_of_callFree
  · rw [hr] at hq
    rcases hpt q hq with h | ⟨hcf, n, -, hn⟩
    · exact .inl h
    · exact .inr ⟨noCall_of_callFree hcf, n, hn⟩

/-- The check of the parts of `QuantInstance.RunOk` that depend on the instance: a literal without calls, and the
domain that the type generator unrolls adding none (`DomAt`). -/
def quantRunB (r : TermSteps) (t : TOps) (Q : QFound) : Bool :=
  let I := Q.inst r t
  (match I.inst with | some i => callFree t.ops i | none => true) &&
  domAtB t.ops (quantDomain I.t I.g I.start I.vars)
    ((Gen.rec I.o (genFuel I.e₀) I.start [] I.e₀ none).run { next := I.next }).2

theorem runOk_of_quantRunB {r : TermSteps} {t : TOps} {Q : QFound} (h : quantRunB r t Q = true)
    (hR : ArgRunHyp t.ops) (hRp : LetsTame.ReplHyp t.ops) (hfr : FreshBelow t.ops Q.next Q.e₀)
    (hfu : FuelOk t.ops Q.e₀ (genFuel Q.e₀)) : (Q.inst r t).RunOk := by
  unfold quantRunB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨hR, hRp, hfr, hfu, fun i hi => ?_, domAt_of_domAtB h.2⟩
  have h1 := h.1
  simp only [QFound.inst] at hi h1
  rw [hi] at h1
  exact noCall_of_callFree h1

end Sites

end Inox.Rules.Coverage.Gen
