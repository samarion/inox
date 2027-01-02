/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorCheck
public import Inox.Rules.Coverage.GeneratorTypes

@[expose] public section

/-!
# The instances of the templates of quantifiers, printed through views

What `PrintedInstance` is for the template of a function's body, `QuantInstance` is for that of a quantifier
(`genQuantTyped`): one of its instances in a certificate, at the values that the instance gives its variables
(the open conjunct's body `e₀` has them in place), printed through the views `w` and `v`. Its instance is placed:
its quantifier is an entry of the `quants` of a printed template, a function's body, an expression of the query or
another quantifier's (`QuantInstance.Placed`, `QuantsPlaced`).

`PrintedThroughViewsQ` is `PrintedThroughViews` with the sites of these instances next to those of the functions:
a blocker of an `Enables` step of a target may be the image of the guard of a site of a quantifier's instance,
whose start is the blocker of its matcher or of its counterexample, so that no call activates it.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

/-- An instance of the template of a quantifier whose open conjunct is `e₀` at the instance's values, of the values
`vars` in their types, with the domain that the type generator `g` unrolls (`quantDomain`), printed through the
views `w`, which names the blockers, and `v`, which expands them, by the steps `sts`. -/
structure QuantInstance where
  t : TOps
  g : TGen
  w : SmtTerm → SmtTerm
  v : SmtTerm → SmtTerm
  start : SmtTerm
  e₀ : SmtTerm
  vars : List (SmtTerm × Typ)
  inst : Option SmtTerm
  failing : Bool
  next : Nat
  sts : List Extend.Step

/-- The generator's operations of the instance. -/
abbrev QuantInstance.o (Q : QuantInstance) : Ops := Q.t.ops

/-- The clauses of the template of the instance. -/
abbrev QuantInstance.clauses (Q : QuantInstance) : Clauses :=
  (genQuantTyped Q.t Q.g Q.start Q.e₀ Q.vars Q.inst Q.failing Q.next).1

/-- The sites of the template of the instance: those of its guarded clauses and of its paths. The result of the
template is a guarded clause (the `forall` row), so there is no result part (`bodySites` at `true`). -/
abbrev QuantInstance.sites (Q : QuantInstance) : List (SmtTerm × SmtTerm) :=
  bodySites Q.o Q.start (.Boolean true) Q.clauses

/-- The body of the quantifier `fa` at the values `xs` of its variables: that of `asForall`, with the values in
place of the variables, without its domain where it leads with one (`(=> d P)` is `P`). -/
def instBody (fa : SmtTerm) (xs : List SmtTerm) : Option (SmtTerm × SmtTerm) := do
  let (vs, b) ← asForall fa
  if vs.length != xs.length then none
  let b := (vs.zip xs).foldl (fun b ((x, T), k) => substVar x T k b) b
  pure (match b with
    | .imp d p => (d, p)
    | p => (.Boolean true, p))

/-- `t` with the subterm `a` replaced by `b` wherever it occurs. -/
def replaceT (a b : SmtTerm) (t : SmtTerm) : SmtTerm :=
  if t = a then b else withArgsOf t ((argsOf t).attach.map fun x => replaceT a b x.1)
termination_by sizeOf t
decreasing_by exact argsOf_lt x.2

/-- The definitions that the steps fold into their terms: the values of counterexamples that `defineGuarded` steps
name under a guard, and the shared definitions (`sharedBindings`), as pairs of the value and its symbol. -/
def foldDefs (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  (sharedBindings r).map (fun (x, T, u) => (u, .UConst x T)) ++ r.fresh.filterMap fun st => match st with
    | .defineGuarded c _ rhs => some (__eo_to_smt rhs, __eo_to_smt c)
    | _ => none

/-- `t` with the values of `fs` folded into their symbols, in order. -/
def foldAll (fs : List (SmtTerm × SmtTerm)) (t : SmtTerm) : SmtTerm :=
  fs.foldl (fun t (u, c) => replaceT u c t) t

/-- **The instance is of a quantifier of the template `c`**, printed through `w`: an entry `(g, pol, inst, fa)` of
its `quants` whose literal is the instance's through `w` (where the instance has one, it is that of the entry), and
whose body at the instance's values is `e₀`, with or without its domain, as it is or with the definitions of the
steps folded into it (`foldDefs`: the steps name the values of counterexamples by their symbols). -/
def QuantInstance.Placed (r : TermSteps) (Q : QuantInstance) (w : SmtTerm → SmtTerm) (c : Clauses) : Prop :=
  ∃ gp pol i fa, (gp, pol, i, fa) ∈ c.quants ∧ (Q.inst = none ↔ i = none) ∧ (∀ l, i = some l → Q.inst = some (w l)) ∧
    ∃ xs d p, instBody (w fa) xs = some (d, p) ∧ xs = Q.vars.map (·.1) ∧
      (Q.e₀ = p ∨ Q.e₀ = .imp d p ∨ Q.e₀ = foldAll (foldDefs r) p ∨ Q.e₀ = foldAll (foldDefs r) (.imp d p))

/-- The template of an expression of the query (`genClauses` at the start of its `Instance` rule), printed through
`w` and `v` by the steps `sts`: its statement is a query term read back (`unprintForalls`) with the quantifiers
that the certificate names by literals put in place (`named`, pairs of a term and its quantifier). -/
structure ExprParent where
  o : Ops
  w : SmtTerm → SmtTerm
  v : SmtTerm → SmtTerm
  start : SmtTerm
  stmt : SmtTerm
  named : List (SmtTerm × SmtTerm)
  sts : List Extend.Step

/-- The clauses of the template of the expression. -/
abbrev ExprParent.clauses (E : ExprParent) : Clauses := (genClauses E.o E.start E.stmt (some true) 0).1

/-- The expression's template is printed, and its statement is a query term with the named quantifiers in place. -/
structure ExprParent.Ok (r : TermSteps) (E : ExprParent) : Prop where
  printed : PrintedExp E.w E.v E.clauses E.sts
  query : ∃ q ∈ r.query, E.stmt = E.named.foldl (fun t (a, f) => replaceT a f t) (unprintForalls (__eo_to_smt q))
  named : ∀ x ∈ E.named, isForall x.2 = true

/-- The meanings of the template are the certificate's only definitions of their symbols (`PrintedInstance.MeansOk`),
for the clauses `c`. -/
structure MeansOkOn (r : TermSteps) (w v : SmtTerm → SmtTerm) (c : Clauses) : Prop where
  only : ∀ x ∈ mergedMeanings c, ∀ d ∈ doneDefs r.fresh, d.1 = w x.1 → d.2 = v x.2
  sort : ∀ x ∈ mergedMeanings c, valueSortB (v x.2) = true
  head : ∀ x ∈ mergedMeanings c, plainHead (v x.2) = true
  name : ∀ x ∈ mergedMeanings c, ∃ s T, w x.1 = .UConst s T ∧ Unreserved s

/-- **The instance is printed from its template through its views**, as `PrintedInstance.Ok`: the generator's
hypotheses, the premise of the sites of a quantifier's template on its body (its calls are at sites: `NoCall`, or
`TameS` at `false` and `Deep`), the rows printed through `w` and `v`, `v` a homomorphism that keeps the start, a
constant, the meanings, and the two views agreeing on the subterms of the body. -/
structure QuantInstance.Ok (r : TermSteps) (Q : QuantInstance) : Prop where
  hyp : Hyp Q.o
  tame : (NoCall Q.o Q.e₀ ∧ LetsOk Q.o Q.e₀) ∨ (TameS Q.o false Q.e₀ ∧ Deep Q.e₀)
  printed : PrintedExp Q.w Q.v Q.clauses Q.sts
  homo : Homo Q.v
  vstart : Q.v Q.start = Q.w Q.start
  start : ∃ s T, Q.w Q.start = .UConst s T
  means : MeansOkOn r Q.w Q.v Q.clauses
  wv : ∀ x, SubIn Q.e₀ x → Q.w (plainOf x) = Q.v (plainOf x)

/-- The instance is placed among the printed instances `Is` of functions, `Es` of expressions and `Qs` of
quantifiers: its quantifier is an entry of the template of one of them, through that one's view. -/
def QuantInstance.PlacedIn (r : TermSteps) (Is : List PrintedInstance) (Es : List ExprParent)
    (Qs : List QuantInstance) (Q : QuantInstance) : Prop :=
  (∃ I ∈ Is, Q.Placed r I.w (genBody I.o I.start I.call I.e₀ I.failing I.next I.fuel).1) ∨
    (∃ E ∈ Es, E.Ok r ∧ Q.Placed r E.w E.clauses) ∨ ∃ Q' ∈ Qs, Q.Placed r Q'.w Q'.clauses

/-- **Each quantifier's instance is placed**, under a function's body, an expression of the query or another
quantifier's instance. The `Enables` steps don't need it (`enablesSemBP_of_printedQ`): it ties the instances to
the certificate's quantifiers. -/
def QuantsPlaced (r : TermSteps) (Is : List PrintedInstance) (Es : List ExprParent) (Qs : List QuantInstance) : Prop :=
  ∀ Q ∈ Qs, Q.PlacedIn r Is Es Qs

/-- **The certificate is printed from the generator's templates through one view for each instance**, those of
functions (`PrintedThroughViews`) and of quantifiers: each instance is (`Ok`), and for each `Enables` step of a target that means its calls, each blocker `b` and each candidate call `q` of the
target, the literals under `b` clash, or `b` is the image of the blocker of a site of an instance of a function,
as in `PrintedThroughViews`, or of a quantifier's instance printed before the step, with `q` the site's call. -/
def PrintedThroughViewsQ (r : TermSteps) (Is : List PrintedInstance) (Qs : List QuantInstance) : Prop :=
  (∀ I ∈ Is, I.Ok r) ∧ (∀ Q ∈ Qs, Q.Ok r) ∧
  ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
    ∀ b ∈ bs, ∀ q ∈ startCands r, q.1 = __eo_to_smt c →
      let p := pathsSemP (pathsOf r) (semTargets r) pre
      clashK (p.withNorm (p.under (__eo_to_smt b))) = true ∨
        (∃ I ∈ Is, ∃ g fi, (g, fi) ∈ I.sites ∧ (∀ st ∈ I.sts, st ∈ pre) ∧ __eo_to_smt b = I.w g ∧
          ∃ j ∈ candsOf (startCands r) (semTargets r) pre, j.1 = I.w I.start ∧
            smtHead I.lhs = smtHead j.2 ∧ paramsB I.e.params (smtArgs j.2) = true ∧
            (∀ x, SubIn I.e₀ x → substSmt (I.σ j) (plainOf x) = I.v (plainOf x)) ∧
            (q.2 = substSmt (I.σ j) fi ∨ q.2 = I.w fi)) ∨
        ∃ Q ∈ Qs, ∃ g fi, (g, fi) ∈ Q.sites ∧ (∀ st ∈ Q.sts, st ∈ pre) ∧ __eo_to_smt b = Q.w g ∧ q.2 = Q.w fi

/-- Without quantifiers' instances, it is `PrintedThroughViews`. -/
theorem printedThroughViewsQ_nil {r : TermSteps} {Is : List PrintedInstance} :
    PrintedThroughViewsQ r Is [] ↔ PrintedThroughViews r Is := by
  unfold PrintedThroughViewsQ PrintedThroughViews
  simp

/-! ## The domain that the type generator unrolls

`genQuantWith` runs the domain's action after `rec`, on its state. Where that action adds only clauses without
calls, paths of fresh blockers without calls, and keeps the failures, the rows of its template are at merged
sites as those of `genQuant` are (`quantRows_msite_at`). -/

/-- The action `dom`, run on the state `s`, keeps its clauses and failures, makes a domain without calls, and adds
guarded clauses without calls and paths of fresh blockers with conditions without calls. -/
structure DomAt (o : Ops) (dom : G SmtTerm) (s : St) : Prop where
  sub : CSub s.clauses (dom.run s).2.clauses
  failures : ∀ f ∈ s.clauses.failures, f ∈ (dom.run s).2.clauses.failures
  val : NoCall o (dom.run s).1
  guarded : ∀ q ∈ (dom.run s).2.clauses.guarded, q ∈ s.clauses.guarded ∨ NoCall o q.2.1
  paths : ∀ q ∈ (dom.run s).2.clauses.paths, q ∈ s.clauses.paths ∨ (NoCall o q.2.2.1 ∧ Blk o q.1)

/-- What `genQuant` and `genQuantWith` make of the result `p` of `rec`, the domain `d` and the final state `s`. -/
def quantEnd (o : Ops) (start : SmtTerm) (inst : Option SmtTerm) (failing : Bool) (p d : SmtTerm) (s : St) :
    Clauses × Nat :=
  let c := s.clauses
  let fails := o.fresh s.next "fails" .Bool
  let body := SmtTerm.imp d (if failing then orOf [p, fails] else p)
  let (res, tag) : SmtTerm × Tag := match inst with
    | some i => (.eq i body, ("forall", "instance"))
    | none => (body, ("forall", "body"))
  ({ c with guarded := c.guarded ++ [(start, res, tag)],
            defs := if failing then c.defs else
              c.defs ++ c.failures.map fun f => (.not f, ("root", "no-failure")) }, s.next + 1)

theorem genQuant_eq_quantEnd (o : Ops) (start e dom : SmtTerm) (inst : Option SmtTerm) (failing : Bool) (next fuel : Nat) :
    genQuant o start e dom inst failing next fuel =
      quantEnd o start inst failing ((rec o fuel start [] e none).run { next }).1 dom
        ((rec o fuel start [] e none).run { next }).2 := rfl

theorem genQuantWith_eq_quantEnd (o : Ops) (start e : SmtTerm) (dom : G SmtTerm) (inst : Option SmtTerm)
    (failing : Bool) (next fuel : Nat) :
    genQuantWith o start e dom inst failing next fuel =
      quantEnd o start inst failing ((rec o fuel start [] e none).run { next }).1
        (dom.run ((rec o fuel start [] e none).run { next }).2).1
        (dom.run ((rec o fuel start [] e none).run { next }).2).2 := rfl

/-- The result of the template of `quantEnd`: the clause of the body (`(=> d p)`, or with the failure), or its
equation with the literal. -/
theorem quantEnd_guarded (o : Ops) (start : SmtTerm) (inst : Option SmtTerm) (failing : Bool) (p d : SmtTerm) (s : St) :
    ∃ res tag, (quantEnd o start inst failing p d s).1.guarded = s.clauses.guarded ++ [(start, res, tag)] ∧
      hiddenTag tag = false ∧
      (∀ fi, CallIn o p fi → CallIn o res fi) ∧
      (Hyp o → NoCall o d → (∀ i, inst = some i → NoCall o i) → ∀ fi, CallIn o res fi → CallIn o p fi) := by
  have hb : ∀ fi, CallIn o p fi → CallIn o (.imp d (if failing then orOf [p, o.fresh s.next "fails" .Bool] else p)) fi := by
    intro fi h
    refine .arg (a := if failing then orOf [p, o.fresh s.next "fails" .Bool] else p) (by simp [argsOf]) ?_
    split
    · exact .arg (a := p) (by simp [orOf, argsOf]) h
    · exact h
  have hb' : Hyp o → NoCall o d → ∀ fi,
      CallIn o (.imp d (if failing then orOf [p, o.fresh s.next "fails" .Bool] else p)) fi → CallIn o p fi := by
    intro hO hd fi h
    rcases hO.callIn_imp h with h | h
    · exact (hd fi h).elim
    · split at h
      · have ho : orOf [p, o.fresh s.next "fails" .Bool] = .or p (.or (o.fresh s.next "fails" .Bool) (.Boolean false)) :=
          rfl
        rw [ho] at h
        rcases hO.callIn_or h with h | h
        · exact h
        · rcases hO.callIn_or h with h | h
          · exact (hO.callIn_fresh h).elim
          · exact (hO.callIn_bool h).elim
      · exact h
  unfold quantEnd
  cases inst with
  | some i =>
    refine ⟨_, _, rfl, by decide, fun fi h => .arg (a := .imp d _) (by simp [argsOf]) (hb fi h),
      fun hO hd hi fi h => ?_⟩
    rcases hO.callIn_eq h with h | h
    · exact (hi i rfl fi h).elim
    · exact hb' hO hd fi h
  | none => exact ⟨_, _, rfl, by decide, hb, fun hO hd _ => hb' hO hd⟩

/-- More clauses from the domain's action: those of `genQuant` at the domain it makes are among those of
`genQuantWith`, but for the guarded clauses. -/
theorem quantEnd_csub {o : Ops} {start : SmtTerm} {inst : Option SmtTerm} {failing : Bool} {p d d' : SmtTerm} {s s' : St}
    (hc : CSub s.clauses s'.clauses) (hf : ∀ f ∈ s.clauses.failures, f ∈ s'.clauses.failures) :
    CSub (quantEnd o start inst failing p d s).1 (quantEnd o start inst failing p d' s').1 := by
  refine ⟨hc.paths, fun x hx => ?_, hc.meanings⟩
  unfold quantEnd at hx ⊢
  cases failing
  · simp only [Bool.false_eq_true, ite_false, List.mem_append, List.mem_map] at hx ⊢
    rcases hx with hx | ⟨f, hf', rfl⟩
    · exact .inl (hc.defs _ hx)
    · exact .inr ⟨f, hf f hf', rfl⟩
  · simp only [ite_true] at hx ⊢
    exact hc.defs _ hx

theorem quantEnd_paths (o : Ops) (start : SmtTerm) (inst : Option SmtTerm) (failing : Bool) (p d : SmtTerm) (s : St) :
    (quantEnd o start inst failing p d s).1.paths = s.clauses.paths := rfl

/-- **The rows of a quantifier's template with the domain that an action makes are at merged sites**
(`quantRows_msite_at` for `genQuantWith`), where the action, on the state that `rec` leaves, is `DomAt`. -/
theorem quantRowsWith_msite_at {o : Ops} (hO : Hyp o) {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop} (hA : ArgPred o A S)
    (hR : ∀ n, ArgRun o A (fun q a => rec o n q [] a none)) (hRp : LetsTame.ReplHyp o) {start c : SmtTerm}
    {dom : G SmtTerm} {inst : Option SmtTerm} (failing : Bool) (he : (NoCall o c ∧ LetsOk o c) ∨ (TameS o false c ∧ Deep c))
    (hinst : ∀ i, inst = some i → NoCall o i) (next : Nat) (hfr : FreshBelow o next c) (n : Nat) (hn : FuelOk o c n)
    (hdom : DomAt o dom ((rec o n start [] c none).run { next }).2) :
    (∀ q ∈ (genQuantWith o start c dom inst failing next n).1.guarded, hiddenTag q.2.2 = false →
      CallsM o start c (genQuantWith o start c dom inst failing next n).1 q.1 q.2.1) ∧
    (∀ q ∈ (genQuantWith o start c dom inst failing next n).1.paths,
      CallsM o start c (genQuantWith o start c dom inst failing next n).1 q.2.1 q.2.2.1) ∧
    (∀ q ∈ (genQuantWith o start c dom inst failing next n).1.paths, Blk o q.1) := by
  obtain ⟨h1, h2, h3⟩ := quantRows_msite_at hO hA hR hRp failing he hdom.val hinst next hfr n hn
  rw [genQuant_eq_quantEnd] at h1 h2 h3
  rw [genQuantWith_eq_quantEnd]
  generalize ((rec o n start [] c none).run { next }) = r at h1 h2 h3 hdom ⊢
  obtain ⟨p, s⟩ := r
  simp only at h1 h2 h3 hdom ⊢
  obtain ⟨hsub, hfl, hval, hgd, hpt⟩ := hdom
  have hc := quantEnd_csub (o := o) (start := start) (inst := inst) (failing := failing) (p := p)
    (d := (dom.run s).1) (d' := (dom.run s).1) hsub hfl
  obtain ⟨res, tag, hg, htg, hin, _⟩ := quantEnd_guarded o start inst failing p (dom.run s).1 s
  obtain ⟨res', tag', hg', ht', _, hout'⟩ := quantEnd_guarded o start inst failing p (dom.run s).1 (dom.run s).2
  rw [quantEnd_paths] at h2 h3 ⊢
  refine ⟨fun q hq ht => ?_, fun q hq fi hfi => ?_, fun q hq => ?_⟩
  · rw [hg'] at hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases hgd q hq with hq | hq
      · exact fun fi hfi => (h1 q (by rw [hg]; exact List.mem_append_left _ hq) ht fi hfi).mono hc
      · exact fun fi hfi => (hq fi hfi).elim
    · simp only [List.mem_singleton] at hq
      subst hq
      exact fun fi hfi => (h1 (start, res, tag) (by rw [hg]; simp) htg fi (hin fi (hout' hO hval hinst fi hfi))).mono hc
  · rcases hpt q hq with hq | hq
    · exact (h2 q hq fi hfi).mono hc
    · exact (hq.1 fi hfi).elim
  · rcases hpt q hq with hq | hq
    · exact h3 q hq
    · exact hq.2

/-- **The sites of a template without a result part are at merged sites** where the calls of its printed guarded
clauses and of the conditions of its paths are (`CallsM`). -/
theorem bodySites_true_msite {o : Ops} (hO : Hyp o) {start e₀ : SmtTerm} {C : Clauses}
    (h1 : ∀ q ∈ C.guarded, hiddenTag q.2.2 = false → CallsM o start e₀ C q.1 q.2.1)
    (h2 : ∀ q ∈ C.paths, CallsM o start e₀ C q.2.1 q.2.2.1) :
    ∀ q ∈ bodySites o start (.Boolean true) C, MSite o start e₀ C q.1 q.2 := by
  intro q hq
  unfold bodySites at hq
  rw [List.mem_eraseDups] at hq
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hq
  rcases hq with (⟨x, hx, fi, hfi, rfl⟩ | ⟨x, hx, fi, hfi, rfl⟩) | ⟨fi, hfi, rfl⟩
  · rw [List.mem_filter] at hx
    exact h1 x hx.1 (by simpa using hx.2) fi (callIn_of_invocations hfi)
  · exact h2 x hx fi (callIn_of_invocations hfi)
  · exact (hO.callIn_bool (callIn_of_invocations hfi)).elim

/-- **The sites of a quantifier's instance are at merged sites of its template** (`MSite`), where its body is
tame at `false`, its literal and the domain that the type generator unrolls have no calls (`DomAt`), the fresh
numbers start above those of the body, and the fuel is enough; and the blockers of its paths are fresh. -/
theorem QuantInstance.sites_msite {Q : QuantInstance} (hO : Hyp Q.o) {A : SmtTerm → Prop} {S : Nat → SmtTerm → Prop}
    (hA : ArgPred Q.o A S) (hR : ∀ n, ArgRun Q.o A (fun q a => Gen.rec Q.o n q [] a none)) (hRp : LetsTame.ReplHyp Q.o)
    (he : (NoCall Q.o Q.e₀ ∧ LetsOk Q.o Q.e₀) ∨ (TameS Q.o false Q.e₀ ∧ Deep Q.e₀))
    (hinst : ∀ i, Q.inst = some i → NoCall Q.o i) (hfr : FreshBelow Q.o Q.next Q.e₀) (hn : FuelOk Q.o Q.e₀ (genFuel Q.e₀))
    (hdom : DomAt Q.o (quantDomain Q.t Q.g Q.start Q.vars)
      ((Gen.rec Q.o (genFuel Q.e₀) Q.start [] Q.e₀ none).run { next := Q.next }).2) :
    (∀ q ∈ Q.sites, MSite Q.o Q.start Q.e₀ Q.clauses q.1 q.2) ∧ ∀ q ∈ Q.clauses.paths, Blk Q.o q.1 := by
  obtain ⟨h1, h2, h3⟩ := quantRowsWith_msite_at hO hA hR hRp Q.failing he hinst Q.next hfr _ hn hdom
  exact ⟨bodySites_true_msite hO h1 h2, h3⟩

/-! ## The `Enables` steps, with the quantifiers' instances -/

/-- **A template printed through views**, of a function's body or of a quantifier's instance: what the acceptance of
its merged sites reads. `act r pre q fi` says how the call `q` of a candidate is that of the site's call `fi`: for a
body, through the arguments of a call that the steps `pre` activate (`PrintedInstance.template`); for a quantifier's
instance, whose start is the blocker of its matcher or counterexample, through the naming view
(`QuantInstance.template`). -/
structure PrintedTemplate where
  o : Ops
  w : SmtTerm → SmtTerm
  v : SmtTerm → SmtTerm
  start : SmtTerm
  e₀ : SmtTerm
  clauses : Clauses
  sites : List (SmtTerm × SmtTerm)
  sts : List Extend.Step
  act : TermSteps → List Extend.Step → SmtTerm → SmtTerm → Prop

/-- The template of a function's instance, activated by a call of the steps before the target at the arguments of
which the body's conditions are those of the expanding view. -/
def PrintedInstance.template (I : PrintedInstance) : PrintedTemplate where
  o := I.o
  w := I.w
  v := I.v
  start := I.start
  e₀ := I.e₀
  clauses := I.run.2.clauses
  sites := I.sites
  sts := I.sts
  act r pre q fi := ∃ j ∈ candsOf (startCands r) (semTargets r) pre, j.1 = I.w I.start ∧
    smtHead I.lhs = smtHead j.2 ∧ paramsB I.e.params (smtArgs j.2) = true ∧
    (∀ x, SubIn I.e₀ x → substSmt (I.σ j) (plainOf x) = I.v (plainOf x)) ∧
    (q = substSmt (I.σ j) fi ∨ q = I.w fi)

/-- The template of a quantifier's instance: no call activates it, and the candidate is the site's call through the
naming view. -/
def QuantInstance.template (Q : QuantInstance) : PrintedTemplate where
  o := Q.o
  w := Q.w
  v := Q.v
  start := Q.start
  e₀ := Q.e₀
  clauses := Q.clauses
  sites := Q.sites
  sts := Q.sts
  act _ _ q fi := q = Q.w fi

/-- **The merged sites of a printed template are accepted**: for each `Enables` step of a target that means its
calls, each blocker `b`, each candidate call `q` and each site of the template that the blocker and the call print
(through `act`), at the merged site (`MSite`), `reachedBy` finds `q` under any literals that extend those of `b`
without a clash, or the check of merged calls accepts `q` under the literals of `b` (`MergedAt`). It is
`MergedSiteOk` for the functions' instances (`mergedSiteOk_iff`) and `QuantMergedSiteOk` for the quantifiers'. -/
def MergedSiteT (r : TermSteps) (T : PrintedTemplate) : Prop :=
  ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
    ∀ b ∈ bs, ∀ q ∈ startCands r, q.1 = __eo_to_smt c → ∀ g fi, (g, fi) ∈ T.sites →
      (∀ st ∈ T.sts, st ∈ pre) → __eo_to_smt b = T.w g → T.act r pre q.2 fi →
      let p := pathsSemP (pathsOf r) (semTargets r) pre
      MSite T.o T.start T.e₀ T.clauses g fi →
        (∀ K', (∀ l ∈ p.withNorm (p.under (__eo_to_smt b)), l ∈ K') → clashK K' = false →
          reachedBy p.eqs p.base p.alls ((candsOf (startCands r) (semTargets r) pre) ++
            (candsOf (startCands r) (semTargets r) pre).map fun j => (j.1, p.normCall j.2)) K' q.2 = true) ∨
        MergedAt (condSrcOf r) p (candsOf (startCands r) (semTargets r) pre) (p.withNorm (p.under (__eo_to_smt b))) q.2

/-- `MergedSiteOk` is `MergedSiteT` of the function's template. -/
theorem mergedSiteOk_iff {r : TermSteps} {I : PrintedInstance} : MergedSiteOk r I ↔ MergedSiteT r I.template := by
  constructor
  · intro h pre c bs post he hc b hb q hq hqc g fi hs hsts hbg ha _ hms
    obtain ⟨j, hj, hj1, hh, hpb, hσ, hq2⟩ := ha
    exact h pre c bs post he hc b hb q hq hqc g fi hs hsts hbg j hj hj1 hh hpb hσ hq2 hms
  · intro h pre c bs post he hc b hb q hq hqc g fi hs hsts hbg j hj hj1 hh hpb hσ hq2 _ hms
    exact h pre c bs post he hc b hb q hq hqc g fi hs hsts hbg ⟨j, hj, hj1, hh, hpb, hσ, hq2⟩ hms

/-- **The merged sites of a quantifier's instance are accepted**: `MergedSiteT` of its template, with no
activating call. -/
abbrev QuantMergedSiteOk (r : TermSteps) (Q : QuantInstance) : Prop := MergedSiteT r Q.template

/-- What the generator's theorems ask of a quantifier's instance beyond `QuantInstance.Ok`: the hypotheses of the
runs of merged arguments and of the replacements of lets, the fresh numbers above those of the body, enough fuel,
a literal without calls, and a domain that adds no calls (`DomAt`). -/
structure QuantInstance.RunOk (Q : QuantInstance) : Prop where
  argRun : ArgRunHyp Q.o
  repl : LetsTame.ReplHyp Q.o
  fresh : FreshBelow Q.o Q.next Q.e₀
  fuel : FuelOk Q.o Q.e₀ (genFuel Q.e₀)
  inst : ∀ i, Q.inst = some i → NoCall Q.o i
  dom : DomAt Q.o (quantDomain Q.t Q.g Q.start Q.vars)
    ((Gen.rec Q.o (genFuel Q.e₀) Q.start [] Q.e₀ none).run { next := Q.next }).2

/-- **The `Enables` steps of the calls hold of a certificate printed from the generator's templates of functions
and of quantifiers** (`enablesSemBP_of_printed` with the quantifiers' instances), where the merged sites of the
instances are accepted. -/
theorem enablesSemBP_of_printedQ {r : TermSteps} {Is : List PrintedInstance} {Qs : List QuantInstance}
    (hp : PrintedThroughViewsQ r Is Qs) (hm : MergedSitesOk r Is) (hmq : ∀ Q ∈ Qs, QuantMergedSiteOk r Q)
    (hR : ∀ I ∈ Is, ArgRunHyp I.o)
    (hRp : ∀ I ∈ Is, LetsTame.ReplHyp I.o) (hfr : ∀ I ∈ Is, FreshBelow I.o I.next I.e₀)
    (hD : ∀ I ∈ Is, Tame I.o I.e₀ → Deep I.e₀) (hQ : ∀ Q ∈ Qs, Q.RunOk) :
    ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
      enablesSemBP (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) pre c bs = true := by
  intro pre c bs post he hc
  unfold enablesSemBP
  refine enablesSemBQ_of_reached _ _ _ _ c bs fun b hb q hq hqc => ?_
  rcases hp.2.2 pre c bs post he hc b hb q hq hqc with h | ⟨I, hI, g, fi, hs, hsts, hbg, j, hj, hj1, hh, hpb, hσ, hq2⟩ |
      ⟨Q, hQm, g, fi, hs, hsts, hbg, hq2⟩
  · exact .inl h
  · have ok := hp.1 I hI
    have hms : MSite I.o I.start I.e₀ I.run.2.clauses g fi :=
      bodySites_msite_at ok.hyp (hR I hI).choose_spec.choose_spec.1 (hR I hI).choose_spec.choose_spec.2 (hRp I hI)
        (ok.tame.imp id fun h => ⟨h.relax, hD I hI h⟩) I.next (hfr I hI) I.fuel ok.fuelOk _ hs
    rcases hm I hI ok pre c bs post he hc b hb q hq hqc g fi hs hsts hbg j hj hj1 hh hpb hσ hq2 hms with hr | hM
    · by_cases hcl : clashK ((pathsSemP (pathsOf r) (semTargets r) pre).withNorm
          ((pathsSemP (pathsOf r) (semTargets r) pre).under (__eo_to_smt b))) = true
      · exact .inl hcl
      · exact .inr (.inr (hr _ (fun _ h => h) (by simpa using hcl)))
    · exact .inr (.inl hM)
  · have ok := hp.2.1 Q hQm
    have ro := hQ Q hQm
    have hms : MSite Q.o Q.start Q.e₀ Q.clauses g fi :=
      (QuantInstance.sites_msite ok.hyp ro.argRun.choose_spec.choose_spec.1 ro.argRun.choose_spec.choose_spec.2 ro.repl
        ok.tame ro.inst ro.fresh ro.fuel ro.dom).1 _ hs
    rcases hmq Q hQm pre c bs post he hc b hb q hq hqc g fi hs hsts hbg hq2 hms with hr | hM
    · by_cases hcl : clashK ((pathsSemP (pathsOf r) (semTargets r) pre).withNorm
          ((pathsSemP (pathsOf r) (semTargets r) pre).under (__eo_to_smt b))) = true
      · exact .inl hcl
      · exact .inr (.inr (hr _ (fun _ h => h) (by simpa using hcl)))
    · exact .inr (.inl hM)

end Sites

end Inox.Rules.Coverage.Gen
