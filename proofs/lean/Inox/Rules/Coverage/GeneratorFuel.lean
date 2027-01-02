/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Generator
import all Inox.Rules.Coverage.Generator

@[expose] public section

/-!
# The fuel of the generator's model

`rec` walks a term to a depth, its fuel, where the Scala code has none: where the fuel runs out, the term is
recorded in `outside` (`G.floor`). What "the model doesn't depend on its fuel" means is said here of complete
runs: a run is *complete* at the fuel `n` (`GO.Complete`) where it never reaches the floor, which is decidable
for each run. Where the run of `rec` at `n` from a state is complete, the run at every fuel `m ≥ n` gives the same
result and state (`GO.rec_fuel_stable`), and is complete (`GO.Complete.mono`); so do `genClauses`, `genBody`,
`genQuant` and `genQuantWith` where the run of their body is (`GO.genClauses_fuel_stable` and the others). The
proof takes no bound on the fuel: `GO.Fam.at o n` is a copy of the generator in `Option`, which gives `none` at
the fuel 0, and by induction on `n` its runs are those of `rec` at `n` (`GO.at_le_ofG`) and of the copy at `n + 1`
(`GO.at_le_succ`), each step by congruence.

## `Sites.FuelOk` doesn't make a run complete

`Sites.FuelOk` bounds the fuel from below by `3 * termSize e₀` and a budget of the refinements of the calls,
which is enough for what `spec_rec` says of the calls that `rec` emits. It is not enough for a run to be
complete, nor for `rec` to give the same clauses at every fuel above it:

* `termSize` doesn't see into the body of a quantifier (`argsOf` has no operand of a binder), which `recForall`
  walks where a conjunct of the body keeps no variable of the quantifier;
* `Sites.Budget` pays for no walk of a refinement without calls, which `recTruth` walks all the same.

A counterexample to the first, checked in Lean by kernel reduction against the hypotheses of the generator's
theorems of an earlier version: take operations with no calls and no guards, where `exists` and `Apply` are
special, and fresh names injective in their counter and prefix. The term `¬ ∃ x : Bool. ¬⁷ true` (`¬` seven times
around `true` in the body) has `termSize` 2, so `FuelOk` holds of it at every fuel from 7 on. At the fuel 7,
`genClauses`, `genBody` and `genQuant` record `true` in `outside`: `recForall` walks the body, which keeps no
variable of the quantifier, one fuel for each `¬`. At the fuel 8 they record nothing, so their clauses differ.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm

/-! ## Complete runs

A run is complete where it never reaches the floor. `GO.Fam.at o n` is the generator in `Option`, at the fuel `n`:
the same cases as `rec`, `recLets`, `recAnd`, `andChain`, `recOr` and `orChain`, with `none` where these reach
the floor at the fuel 0. -/

/-- The generator's monad where a run may be incomplete. -/
abbrev GO := StateT St Option

namespace GO

/-- A step of the generator, which is complete. -/
def lift {α : Type} (m : G α) : GO α := fun s => some (m s)

/-- Where `m₁` is complete, `m₂` is, with the same result and state. -/
def Le {α : Type} (m₁ m₂ : GO α) : Prop := ∀ s v, m₁ s = some v → m₂ s = some v

/-! ### The cases of the generator, in `Option` -/

def recOp (o : Ops) (r : SmtTerm → GO SmtTerm) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) :
    GO SmtTerm := do
  let res ← mapArgsM r e
  match o.guard e with
  | some g =>
    if !o.partialFns || fs.contains g then pure res else
    match o.guard res with
    | some g' => do lift (G.failure o p g' "guard"); pure res
    | none => pure res
  | none => pure res

def recTruth (o : Ops) (r : SmtTerm → GO SmtTerm) (rq : SmtTerm → Option Bool → GO SmtTerm) (p : SmtTerm)
    (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) : GO SmtTerm := do
  let call ← recOp o r p fs e
  match o.truthOf call with
  | none => pure call
  | some (h, fl) =>
    match pol with
    | some true => do
      let t ← rq h (some true)
      lift (G.guarded p (.imp call t) ("function-invocation", "typing-by-truth"))
      pure call
    | some false => do
      let t ← rq fl (some true)
      lift (G.guarded p (.imp (.not call) t) ("function-invocation", "typing-by-truth"))
      pure call
    | none => do
      let t ← rq h none
      lift (G.guarded p (.imp call t) ("function-invocation", "typing-by-truth"))
      lift (G.guarded p (.imp (.not call) (.not t)) ("function-invocation", "typing-by-truth"))
      pure call

def recCons (o : Ops) (r : SmtTerm → GO SmtTerm) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) :
    GO SmtTerm := do
  let res ← mapArgsM r e
  let cls := o.classOf res
  let v ← lift (G.fresh o (if cls.isSome then "abs" else "adt") (o.sortOf res))
  lift (G.guarded p (.eq v (cls.getD res)) ("adt", "definition"))
  lift (G.meaning v res)
  lift (G.noteBuild cls v res)
  match o.guard e with
  | some g =>
    if !o.partialFns || fs.contains g then pure v else
    match o.invariant res v with
    | some inv => do
      let i ← r inv
      lift (G.failure o p i "adt")
      pure v
    | none => pure v
  | none => pure v

def recTail (o : Ops) (r : SmtTerm → GO SmtTerm) (rq : SmtTerm → Option Bool → GO SmtTerm) (p : SmtTerm)
    (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) : GO SmtTerm :=
  match o.quotArg e with
  | some x => do
    let y ← r x
    let z ← lift (quotRep o p y)
    pure (o.reselect e z)
  | none =>
  if (pol.isSome || o.exactly e) && (o.truthOf e).isSome then recTruth o r rq p fs e pol
  else if (o.classOf e).isSome || (o.partialFns && o.construction e && (o.guard e).isSome) then recCons o r p fs e
  else recOp o r p fs e

def recForall (o : Ops) (r : SmtTerm → SmtTerm → Option Bool → GO SmtTerm) (p : SmtTerm) (e : SmtTerm)
    (pol : Option Bool) : GO SmtTerm := do
  let (asms, q) := o.liftAsm e
  let _ ← asms.mapM fun a => r p a (some true)
  let (vs, b) := forallVars q
  let res ← (forallConjuncts o vs b).mapM fun (c, args) =>
    if args.isEmpty then r p c pol else
    let fa := mkForall args c
    match pol with
    | some true => lift (do G.quant p true none fa; pure (.Boolean true))
    | some false => lift (do
      let inst ← G.fresh o "inst" .Bool
      G.guarded p (.eq inst fa) meantTag
      G.meaning inst fa
      G.quant p false (some inst) fa
      pure inst)
    | none => lift (do
      let inst ← G.fresh o "inst" .Bool
      G.guarded p (.eq inst fa) meantTag
      G.meaning inst fa
      let ni ← G.fresh o "neg-inst" .Bool
      G.defn (.eq ni inst) ("forall", "negated-instance")
      G.quant p false (some inst) fa
      G.quant ni true none fa
      pure inst)
  pure (andC res)

def mergedArg (o : Ops) (r : SmtTerm → SmtTerm → GO SmtTerm) (cond bm ta ea : SmtTerm) : GO SmtTerm := do
  let m := ifC cond ta ea
  let a ← r bm m
  lift (match a with
  | .UConst _ _ => pure a
  | _ =>
    if ta = ea then pure a else do
    let av ← G.fresh o "arg" (o.sortOf m)
    G.guarded bm (.eq av a) ("merge-calls", "definition")
    G.meaning av a
    pure av)

def mergeLoop (o : Ops) (r : SmtTerm → SmtTerm → GO SmtTerm) (cond : SmtTerm) (ms : List (SmtTerm × SmtTerm)) :
    Nat → List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)) → List (List SmtTerm × SmtTerm) →
    List (SmtTerm × SmtTerm × Tag) → List (SmtTerm × SmtTerm × Tag) →
    GO (List (SmtTerm × SmtTerm × Tag) × List (SmtTerm × SmtTerm × Tag))
  | 0, _, _, T, E => pure (T, E)
  | _ + 1, [], _, T, E => pure (T, E)
  | k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E => do
    let st ← lift get
    let ps := st.clauses.paths
    if !coneOk ((T ++ E).filter (!hiddenTag ·.2.2)) ps ms (tc :: ec :: rest.flatMap fun ((a, _), (c, _)) => [a, c])
        ((spineOf tc).2 ++ (spineOf ec).2 ++ tb ++ eb) || eqOfCall ((T ++ E).filter (!hiddenTag ·.2.2)) tc ||
        eqOfCall ((T ++ E).filter (!hiddenTag ·.2.2)) ec || callFn tc != callFn ec then mergeLoop o r cond ms k rest mb T E
    else do
    let v ← lift (G.fresh o "call" (o.sortOf tc))
    let rest' := rest.map fun ((a, ab), (c, cb)) => ((replaceT tc v 1000 a, ab), (replaceT ec v 1000 c, cb))
    let bmb ← lift (G.mergedBlocker o mb (tb ++ eb).eraseDups)
    let args ← ((spineOf tc).2.zip (spineOf ec).2).mapM fun (ta, ea) => mergedArg o r cond bmb.1 ta ea
    let call := args.foldl .Apply (spineOf tc).1
    lift (G.guarded bmb.1 (.eq v call) ("merge-calls", "definition"))
    lift (G.meaning v call)
    mergeLoop o r cond ms k rest' bmb.2 (replaceCall tc v T) (replaceCall ec v E)

def mergeCalls (o : Ops) (r : SmtTerm → SmtTerm → GO SmtTerm) (cond : SmtTerm) (k0 k1 : Nat) : GO Unit := do
  let c ← lift get
  let gs := c.clauses.guarded
  let T := (gs.drop k0).take (k1 - k0)
  let E := gs.drop k1
  let ms := toMerge o T E
  if ms.isEmpty then pure () else do
  lift (G.modifyC fun c => { c with guarded := gs.take k0 })
  let TE ← mergeLoop o r cond c.clauses.meanings ms.length ms [] T E
  lift (G.modifyC fun c => { c with guarded := gs.take k0 ++ TE.1 ++ TE.2 ++ c.guarded.drop k0 })

def own {α : Type} (m : GO α) : GO α := do
  let s ← lift get
  lift (set { s with builds := [], reads := [] } : G Unit)
  let a ← m
  lift (modify fun s' => { s' with builds := s.builds, reads := s.reads } : G Unit)
  pure a

/-- The six functions of the generator at one fuel. -/
structure Fam where
  recF : SmtTerm → List SmtTerm → SmtTerm → Option Bool → GO SmtTerm
  letsF : SmtTerm → List SmtTerm → List SmtTerm → SmtTerm → Option Bool → GO SmtTerm
  andF : SmtTerm → List SmtTerm → List SmtTerm → Option Bool → GO SmtTerm
  andChainF : SmtTerm → SmtTerm → List SmtTerm → List SmtTerm → Option Bool → GO SmtTerm
  orF : SmtTerm → List SmtTerm → List SmtTerm → Option Bool → GO SmtTerm
  orChainF : SmtTerm → SmtTerm → List SmtTerm → List SmtTerm → Option Bool → GO SmtTerm

/-- At the fuel 0, every run is incomplete. -/
def Fam.bot : Fam := ⟨fun _ _ _ _ _ => none, fun _ _ _ _ _ _ => none, fun _ _ _ _ _ => none,
  fun _ _ _ _ _ _ => none, fun _ _ _ _ _ => none, fun _ _ _ _ _ _ => none⟩

/-- The cases of `rec` at the fuel `n + 1`, where `F` is the generator at the fuel `n`. -/
def stepRec (o : Ops) (F : Fam) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) : GO SmtTerm :=
    if o.special e then lift (do G.outside e; pure e) else
    match assumeOf e with
    | some (c, b) =>
      if mentions o.special 1000 c then lift (do G.outside e; pure e) else
      if o.partialFns && quantified c then do
        let f ← lift (G.fresh o "fail" .Bool)
        lift (G.guarded p (.eq f (andC [p, .not (absQ o true c)])) meantTag)
        lift (G.meaning f (andC [p, .not (absQ o true c)]))
        lift (G.noteFailure f)
        lift (G.defn (.imp f p) ("assume", "failure-path"))
        let h ← lift (G.fresh o "b" .Bool)
        lift (G.define p h (.not f) "assume" "assumption-holds")
        let x ← F.recF h fs c (some true)
        lift (G.guarded h x ("assume", "assumption"))
        F.recF p fs b pol
      else if !o.partialFns || !polarized o c then do
        let c' ← F.recF p fs c (if o.partialFns then none else some true)
        lift (G.failure o p c' "assume")
        F.recF p fs b pol
      else do
        let f ← lift (G.fresh o "fail" .Bool)
        lift (G.noteFailure f)
        lift (G.defn (.imp f p) ("assume", "failure-path"))
        let h ← lift (G.fresh o "b" .Bool)
        let fl ← lift (G.fresh o "b" .Bool)
        lift (G.define p h (.not f) "assume" "assumption-holds")
        lift (G.define p fl f "assume" "assumption-fails")
        let x ← F.recF h fs c (some true)
        lift (G.guarded h x ("assume", "assumption"))
        let e' ← F.recF fl fs c (some false)
        lift (G.guarded fl (.not e') ("assume", "failure"))
        lift (G.guarded p (.eq f (andC [p, .not e'])) meantTag)
        lift (G.meaning f (andC [p, .not e']))
        F.recF p fs b pol
    | none =>
    match letOf e with
    | some (marks, b) => F.letsF p fs marks b pol
    | none =>
    match e with
    | .not x =>
      if isForall (.not x) then recForall o (fun p a pol => F.recF p fs a pol) p (.not x) pol
      else do
        let y ← F.recF p fs x (pol.map (!·))
        pure (.not y)
    | .imp l r =>
      if !isSimple o fs e then F.orF p fs [.not l, r] pol
      else do
        let l' ← F.recF p fs l none
        let r' ← F.recF p fs r none
        pure (impliesC 1000 l' r')
    | .and _ _ => F.andF p fs (andParts e) pol
    | .or _ _ => F.orF p fs (orParts e) pol
    | .ite c t el =>
      if isSimple o fs e then pure e else do
      let b1 ← lift (G.fresh o "b" .Bool)
      let b2 ← lift (G.fresh o "b" .Bool)
      let r ← lift (G.fresh o "e" (o.sortOf e))
      let c' ← F.recF p fs c none
      lift (G.define p b1 c' "if-expr" "then-path")
      lift (G.define p b2 (notC c') "if-expr" "else-path")
      let s0 ← lift get
      let k0 := s0.clauses.guarded.length
      let t' ← own (F.recF b1 (fs ++ conjunctsF c) t pol)
      lift (G.guarded b1 (.eq r t') ("if-expr", "then"))
      let s1 ← lift get
      let k1 := s1.clauses.guarded.length
      let el' ← own (F.recF b2 (fs ++ negatedF c) el pol)
      lift (G.guarded b2 (.eq r el') ("if-expr", "else"))
      mergeCalls o (fun q a => F.recF q [] a none) b1 k0 k1
      lift (G.meaning r (.ite c' t' el'))
      pure r
    | e =>
      match e, o.quotEq e with
      | .eq a b, true => do
        let re1 ← F.recF p fs a none
        let re2 ← F.recF p fs b none
        let qe ← lift (G.fresh o "qe" .Bool)
        lift (G.guarded p (.eq qe (.eq re1 re2)) ("equals", "definition"))
        lift (G.meaning qe (.eq re1 re2))
        let r1 ← F.recF p fs (o.repSel re1) none
        let r2 ← F.recF p fs (o.repSel re2) none
        let known := if o.quantEqv e then pol else none
        let d ← F.recF p fs (o.eqvCall e r1 r2) (if o.inlinedEqv e then none else known)
        lift (G.notePolarized o d known)
        lift (G.guarded p (.eq qe d) ("equals", "quotient-equality"))
        lift (G.typing p re1 (.compared re2 known))
        pure qe
      | _, _ => recTail o (fun a => F.recF p fs a none) (fun a q => F.recF p fs a q) p fs e pol

def stepLets (o : Ops) (F : Fam) (p : SmtTerm) (fs ms : List SmtTerm) (b : SmtTerm) (pol : Option Bool) : GO SmtTerm :=
  match ms with
  | [] => F.recF p fs b pol
  | m :: ms =>
    match letVarOf m with
    | none => F.letsF p fs ms b pol
    | some (_, v) => do
      let re ← F.recF p fs v none
      let bound ← lift (letBound o p re)
      F.letsF p fs ms (replaceT m bound 1000 b) pol

def stepAnd (o : Ops) (F : Fam) (p : SmtTerm) (fs ps : List SmtTerm) (pol : Option Bool) : GO SmtTerm :=
  match (simpleGroups o fs ps conjunctsF).map andC with
  | [x] => pure x
  | groups => do
    let r ← lift (G.fresh o "e" .Bool)
    let m ← F.andChainF r p fs groups pol
    lift (G.meaning r m)
    pure r

def stepAndChain (o : Ops) (F : Fam) (r p : SmtTerm) (fs xs : List SmtTerm) (pol : Option Bool) : GO SmtTerm :=
  match xs with
  | [] => lift (do G.guarded p (.eq r (.Boolean true)) ("and", "last"); pure (.Boolean true))
  | [x] => do
    let x' ← F.recF p fs x pol
    lift (G.guarded p (.eq r x') ("and", "last"))
    pure x'
  | x :: xs => do
    let x' ← F.recF p fs x (pol.filter id)
    let b ← lift (G.fresh o "b" .Bool)
    lift (G.define p b x' "and")
    lift (G.guarded p (impliesC 1000 (notC b) (notC r)) ("and", "short-circuit"))
    let rest ← F.andChainF r b (fs ++ conjunctsF x) xs pol
    pure (andOf [x', rest])

def stepOr (o : Ops) (F : Fam) (p : SmtTerm) (fs ps : List SmtTerm) (pol : Option Bool) : GO SmtTerm :=
  match (simpleGroups o fs ps negatedF).map orC with
  | [x] => pure x
  | groups => do
    let r ← lift (G.fresh o "e" .Bool)
    let m ← F.orChainF r p fs groups pol
    lift (G.meaning r m)
    pure r

def stepOrChain (o : Ops) (F : Fam) (r p : SmtTerm) (fs xs : List SmtTerm) (pol : Option Bool) : GO SmtTerm :=
  match xs with
  | [] => lift (do G.guarded p (.eq r (.Boolean false)) ("or", "last"); pure (.Boolean false))
  | [x] => do
    let x' ← F.recF p fs x pol
    lift (G.guarded p (.eq r x') ("or", "last"))
    pure x'
  | x :: xs => do
    let x' ← F.recF p fs x none
    let b ← lift (G.fresh o "b" .Bool)
    lift (G.define p b (notC x') "or")
    lift (G.guarded p (impliesC 1000 (notC b) r) ("or", "short-circuit"))
    let rest ← F.orChainF r b (fs ++ negatedF x) xs pol
    pure (orOf [x', rest])

/-- The generator at the fuel `n + 1`, where `F` is the generator at the fuel `n`. -/
def Fam.step (o : Ops) (F : Fam) : Fam :=
  ⟨stepRec o F, stepLets o F, stepAnd o F, stepAndChain o F, stepOr o F, stepOrChain o F⟩

/-- **The generator in `Option` at the fuel `n`**: `none` where the run of `rec` at the fuel `n` reaches the floor. -/
def Fam.at (o : Ops) : Nat → Fam
  | 0 => Fam.bot
  | n + 1 => (Fam.at o n).step o


/-! ### Runs that are complete at a fuel are so at every larger one -/

theorem le_refl {α : Type} (m : GO α) : Le m m := fun _ _ h => h

theorem le_trans {α : Type} {m₁ m₂ m₃ : GO α} (h₁ : Le m₁ m₂) (h₂ : Le m₂ m₃) : Le m₁ m₃ :=
  fun s v h => h₂ s v (h₁ s v h)

theorem run_bind {α β : Type} (m : GO α) (f : α → GO β) (s : St) :
    (m >>= f) s = (m s).bind fun p => f p.1 p.2 := by
  show (do let (a, s) ← m s; f a s) = _
  cases m s <;> rfl

theorem lift_run {α : Type} (m : G α) (s : St) : lift m s = some (m s) := rfl

theorem le_bind {α β : Type} {m₁ m₂ : GO α} {f₁ f₂ : α → GO β} (hm : Le m₁ m₂) (hf : ∀ a, Le (f₁ a) (f₂ a)) :
    Le (m₁ >>= f₁) (m₂ >>= f₂) := fun s v h => by
  rw [run_bind] at h ⊢
  cases h₁ : m₁ s with
  | none => rw [h₁] at h; cases h
  | some p =>
    rw [h₁] at h
    rw [hm s p h₁]
    exact hf p.1 p.2 v h

theorem le_bot {α : Type} (m : GO α) : Le (fun _ => none : GO α) m := fun _ _ h => nomatch h

theorem lel_bind {α β : Type} {m₁ : GO α} {m₂ : G α} {f₁ : α → GO β} {f₂ : α → G β} (hm : Le m₁ (lift m₂))
    (hf : ∀ a, Le (f₁ a) (lift (f₂ a))) : Le (m₁ >>= f₁) (lift (m₂ >>= f₂)) := fun s v h => by
  rw [run_bind] at h
  cases h₁ : m₁ s with
  | none => rw [h₁] at h; cases h
  | some p =>
    rw [h₁] at h
    have h₂ := hm s p h₁
    rw [lift_run] at h₂
    cases h₂
    exact hf _ _ v h

theorem lel_pure {α : Type} (a : α) : Le (pure a : GO α) (lift (pure a)) := fun _ _ h => h

theorem le_mapM {α : Type} {f₁ f₂ : α → GO SmtTerm} :
    ∀ {l : List α}, (∀ a ∈ l, Le (f₁ a) (f₂ a)) → Le (l.mapM f₁) (l.mapM f₂)
  | [], _ => le_refl _
  | a :: l, h => by
    simp only [List.mapM_cons]
    exact le_bind (h a (by simp)) fun b => le_bind (le_mapM fun x hx => h x (by simp [hx])) fun _ => le_refl _

theorem lel_mapM {α : Type} {f₁ : α → GO SmtTerm} {f₂ : α → G SmtTerm} :
    ∀ {l : List α}, (∀ a ∈ l, Le (f₁ a) (lift (f₂ a))) → Le (l.mapM f₁) (lift (l.mapM f₂))
  | [], _ => lel_pure _
  | a :: l, h => by
    simp only [List.mapM_cons]
    exact lel_bind (h a (by simp)) fun b => lel_bind (lel_mapM fun x hx => h x (by simp [hx])) fun _ => lel_pure _

theorem le_mapArgsM {r₁ r₂ : SmtTerm → GO SmtTerm} (h : ∀ a, Le (r₁ a) (r₂ a)) (e : SmtTerm) :
    Le (mapArgsM r₁ e) (mapArgsM r₂ e) :=
  le_bind (le_mapM fun a _ => h a) fun _ => le_refl _

theorem lel_mapArgsM {r₁ : SmtTerm → GO SmtTerm} {r₂ : SmtTerm → G SmtTerm} (h : ∀ a, Le (r₁ a) (lift (r₂ a)))
    (e : SmtTerm) : Le (mapArgsM r₁ e) (lift (mapArgsM r₂ e)) :=
  lel_bind (lel_mapM fun a _ => h a) fun _ => lel_pure _

theorem le_ite {α : Type} {c : Prop} [Decidable c] {a₁ a₂ b₁ b₂ : GO α} (ha : c → Le a₁ a₂) (hb : ¬ c → Le b₁ b₂) :
    Le (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha hc
  · simp only [hc, ↓reduceIte]; exact hb hc

theorem lel_ite {α : Type} {c : Prop} [Decidable c] {a₁ b₁ : GO α} {a₂ b₂ : G α} (ha : c → Le a₁ (lift a₂))
    (hb : ¬ c → Le b₁ (lift b₂)) : Le (if c then a₁ else b₁) (lift (if c then a₂ else b₂)) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha hc
  · simp only [hc, ↓reduceIte]; exact hb hc

/-! #### The cases, monotone in the runs that they make -/

section
variable {o : Ops}

theorem le_recOp {r₁ r₂ : SmtTerm → GO SmtTerm} (h : ∀ a, Le (r₁ a) (r₂ a)) (p : SmtTerm) (fs : List SmtTerm)
    (e : SmtTerm) : Le (recOp o r₁ p fs e) (recOp o r₂ p fs e) :=
  le_bind (le_mapArgsM h e) fun _ => le_refl _

theorem lel_recOp {r₁ : SmtTerm → GO SmtTerm} {r₂ : SmtTerm → G SmtTerm} (h : ∀ a, Le (r₁ a) (lift (r₂ a)))
    (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) : Le (recOp o r₁ p fs e) (lift (Gen.recOp o r₂ p fs e)) := by
  unfold recOp Gen.recOp
  refine lel_bind (lel_mapArgsM h e) fun res => ?_
  cases o.guard e with
  | none => exact lel_pure _
  | some g =>
    refine lel_ite (fun _ => lel_pure _) fun _ => ?_
    cases o.guard res with
    | none => exact lel_pure _
    | some g' => exact lel_bind (le_refl _) fun _ => lel_pure _

theorem le_recTruth {r₁ r₂ : SmtTerm → GO SmtTerm} {q₁ q₂ : SmtTerm → Option Bool → GO SmtTerm}
    (h : ∀ a, Le (r₁ a) (r₂ a)) (hq : ∀ a pol, Le (q₁ a pol) (q₂ a pol)) (p : SmtTerm) (fs : List SmtTerm)
    (e : SmtTerm) (pol : Option Bool) : Le (recTruth o r₁ q₁ p fs e pol) (recTruth o r₂ q₂ p fs e pol) := by
  unfold recTruth
  refine le_bind (le_recOp h p fs e) fun call => ?_
  cases o.truthOf call with
  | none => exact le_refl _
  | some hf =>
    obtain ⟨h', fl⟩ := hf
    rcases pol with _ | _ | _
    · exact le_bind (hq _ _) fun _ => le_refl _
    · exact le_bind (hq _ _) fun _ => le_refl _
    · exact le_bind (hq _ _) fun _ => le_refl _

theorem lel_recTruth {r₁ : SmtTerm → GO SmtTerm} {r₂ : SmtTerm → G SmtTerm} {q₁ : SmtTerm → Option Bool → GO SmtTerm}
    {q₂ : SmtTerm → Option Bool → G SmtTerm} (h : ∀ a, Le (r₁ a) (lift (r₂ a)))
    (hq : ∀ a pol, Le (q₁ a pol) (lift (q₂ a pol))) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm)
    (pol : Option Bool) : Le (recTruth o r₁ q₁ p fs e pol) (lift (Gen.recTruth o r₂ q₂ p fs e pol)) := by
  unfold recTruth Gen.recTruth
  refine lel_bind (lel_recOp h p fs e) fun call => ?_
  cases o.truthOf call with
  | none => exact lel_pure _
  | some hf =>
    obtain ⟨h', fl⟩ := hf
    rcases pol with _ | _ | _
    · exact lel_bind (hq _ _) fun _ => lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_pure _
    · exact lel_bind (hq _ _) fun _ => lel_bind (le_refl _) fun _ => lel_pure _
    · exact lel_bind (hq _ _) fun _ => lel_bind (le_refl _) fun _ => lel_pure _

theorem le_recCons {r₁ r₂ : SmtTerm → GO SmtTerm} (h : ∀ a, Le (r₁ a) (r₂ a)) (p : SmtTerm) (fs : List SmtTerm)
    (e : SmtTerm) : Le (recCons o r₁ p fs e) (recCons o r₂ p fs e) := by
  unfold recCons
  refine le_bind (le_mapArgsM h e) fun res => ?_
  refine le_bind (le_refl _) fun v => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ =>
    le_bind (le_refl _) fun _ => ?_
  cases o.guard e with
  | none => exact le_refl _
  | some g =>
    refine le_ite (fun _ => le_refl _) fun _ => ?_
    cases o.invariant res v with
    | none => exact le_refl _
    | some i => exact le_bind (h i) fun _ => le_refl _

theorem lel_recCons {r₁ : SmtTerm → GO SmtTerm} {r₂ : SmtTerm → G SmtTerm} (h : ∀ a, Le (r₁ a) (lift (r₂ a)))
    (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) : Le (recCons o r₁ p fs e) (lift (Gen.recCons o r₂ p fs e)) := by
  unfold recCons Gen.recCons
  refine lel_bind (lel_mapArgsM h e) fun res => ?_
  refine lel_bind (le_refl _) fun v => lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ =>
    lel_bind (le_refl _) fun _ => ?_
  cases o.guard e with
  | none => exact lel_pure _
  | some g =>
    refine lel_ite (fun _ => lel_pure _) fun _ => ?_
    cases o.invariant res v with
    | none => exact lel_pure _
    | some i => exact lel_bind (h i) fun _ => lel_bind (le_refl _) fun _ => lel_pure _

theorem le_recTail {r₁ r₂ : SmtTerm → GO SmtTerm} {q₁ q₂ : SmtTerm → Option Bool → GO SmtTerm}
    (h : ∀ a, Le (r₁ a) (r₂ a)) (hq : ∀ a pol, Le (q₁ a pol) (q₂ a pol)) (p : SmtTerm) (fs : List SmtTerm)
    (e : SmtTerm) (pol : Option Bool) : Le (recTail o r₁ q₁ p fs e pol) (recTail o r₂ q₂ p fs e pol) := by
  unfold recTail
  cases o.quotArg e with
  | some x => exact le_bind (h x) fun _ => le_refl _
  | none =>
    exact le_ite (fun _ => le_recTruth h hq p fs e pol) fun _ =>
      le_ite (fun _ => le_recCons h p fs e) fun _ => le_recOp h p fs e

theorem lel_recTail {r₁ : SmtTerm → GO SmtTerm} {r₂ : SmtTerm → G SmtTerm} {q₁ : SmtTerm → Option Bool → GO SmtTerm}
    {q₂ : SmtTerm → Option Bool → G SmtTerm} (h : ∀ a, Le (r₁ a) (lift (r₂ a)))
    (hq : ∀ a pol, Le (q₁ a pol) (lift (q₂ a pol))) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm)
    (pol : Option Bool) : Le (recTail o r₁ q₁ p fs e pol) (lift (Gen.recTail o r₂ q₂ p fs e pol)) := by
  unfold recTail Gen.recTail
  cases o.quotArg e with
  | some x => exact lel_bind (h x) fun _ => lel_bind (le_refl _) fun _ => lel_pure _
  | none =>
    exact lel_ite (fun _ => lel_recTruth h hq p fs e pol) fun _ =>
      lel_ite (fun _ => lel_recCons h p fs e) fun _ => lel_recOp h p fs e

theorem le_recForall {r₁ r₂ : SmtTerm → SmtTerm → Option Bool → GO SmtTerm} (h : ∀ p a pol, Le (r₁ p a pol) (r₂ p a pol))
    (p e : SmtTerm) (pol : Option Bool) : Le (recForall o r₁ p e pol) (recForall o r₂ p e pol) := by
  unfold recForall
  refine le_bind (le_mapM fun a _ => h _ _ _) fun _ => le_bind (le_mapM fun x _ => ?_) fun _ => le_refl _
  obtain ⟨c, args⟩ := x
  exact le_ite (fun _ => h _ _ _) fun _ => le_refl _

theorem lel_recForall {r₁ : SmtTerm → SmtTerm → Option Bool → GO SmtTerm} {r₂ : SmtTerm → SmtTerm → Option Bool → G SmtTerm}
    (h : ∀ p a pol, Le (r₁ p a pol) (lift (r₂ p a pol))) (p e : SmtTerm) (pol : Option Bool) :
    Le (recForall o r₁ p e pol) (lift (Gen.recForall o r₂ p e pol)) := by
  unfold recForall Gen.recForall
  refine lel_bind (lel_mapM fun a _ => h _ _ _) fun _ => lel_bind (lel_mapM fun x _ => ?_) fun _ => lel_pure _
  obtain ⟨c, args⟩ := x
  refine lel_ite (fun _ => h _ _ _) fun _ => ?_
  rcases pol with _ | _ | _ <;> exact le_refl _

theorem le_mergedArg {r₁ r₂ : SmtTerm → SmtTerm → GO SmtTerm} (h : ∀ q a, Le (r₁ q a) (r₂ q a))
    (cond bm ta ea : SmtTerm) : Le (mergedArg o r₁ cond bm ta ea) (mergedArg o r₂ cond bm ta ea) :=
  le_bind (h _ _) fun _ => le_refl _

theorem lel_mergedArg {r₁ : SmtTerm → SmtTerm → GO SmtTerm} {r₂ : SmtTerm → SmtTerm → G SmtTerm}
    (h : ∀ q a, Le (r₁ q a) (lift (r₂ q a))) (cond bm ta ea : SmtTerm) :
    Le (mergedArg o r₁ cond bm ta ea) (lift (G.mergedArg o r₂ cond bm ta ea)) :=
  lel_bind (h _ _) fun _ => le_refl _

theorem le_mergeLoop {r₁ r₂ : SmtTerm → SmtTerm → GO SmtTerm} (h : ∀ q a, Le (r₁ q a) (r₂ q a))
    (cond : SmtTerm) (ms : List (SmtTerm × SmtTerm)) :
    ∀ k ps mb T E, Le (mergeLoop o r₁ cond ms k ps mb T E) (mergeLoop o r₂ cond ms k ps mb T E)
  | 0, _, _, _, _ => le_refl _
  | _ + 1, [], _, _, _ => le_refl _
  | k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E => by
    unfold mergeLoop
    refine le_bind (le_refl _) fun st => le_ite (fun _ => le_mergeLoop h cond ms k _ _ _ _) fun _ => ?_
    refine le_bind (le_refl _) fun v => le_bind (le_refl _) fun bmb => ?_
    refine le_bind (le_mapM fun x _ => ?_) fun args => ?_
    · obtain ⟨ta, ea⟩ := x; exact le_mergedArg h _ _ _ _
    · exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_mergeLoop h cond ms k _ _ _ _

theorem lel_mergeLoop {r₁ : SmtTerm → SmtTerm → GO SmtTerm} {r₂ : SmtTerm → SmtTerm → G SmtTerm}
    (h : ∀ q a, Le (r₁ q a) (lift (r₂ q a))) (cond : SmtTerm) (ms : List (SmtTerm × SmtTerm)) :
    ∀ k ps mb T E, Le (mergeLoop o r₁ cond ms k ps mb T E) (lift (G.mergeLoop o r₂ cond ms k ps mb T E))
  | 0, _, _, _, _ => lel_pure _
  | _ + 1, [], _, _, _ => lel_pure _
  | k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E => by
    unfold mergeLoop G.mergeLoop
    refine lel_bind (le_refl _) fun st => lel_ite (fun _ => lel_mergeLoop h cond ms k _ _ _ _) fun _ => ?_
    refine lel_bind (le_refl _) fun v => lel_bind (le_refl _) fun bmb => ?_
    obtain ⟨bm, mb'⟩ := bmb
    refine lel_bind (lel_mapM fun x _ => ?_) fun args => ?_
    · obtain ⟨ta, ea⟩ := x; exact lel_mergedArg h _ _ _ _
    · exact lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_mergeLoop h cond ms k _ _ _ _

theorem le_mergeCalls {r₁ r₂ : SmtTerm → SmtTerm → GO SmtTerm} (h : ∀ q a, Le (r₁ q a) (r₂ q a))
    (cond : SmtTerm) (k0 k1 : Nat) : Le (mergeCalls o r₁ cond k0 k1) (mergeCalls o r₂ cond k0 k1) := by
  unfold mergeCalls
  refine le_bind (le_refl _) fun c => le_ite (fun _ => le_refl _) fun _ => ?_
  exact le_bind (le_refl _) fun _ => le_bind (le_mergeLoop h _ _ _ _ _ _ _) fun _ => le_refl _

theorem lel_mergeCalls {r₁ : SmtTerm → SmtTerm → GO SmtTerm} {r₂ : SmtTerm → SmtTerm → G SmtTerm}
    (h : ∀ q a, Le (r₁ q a) (lift (r₂ q a))) (cond : SmtTerm) (k0 k1 : Nat) :
    Le (mergeCalls o r₁ cond k0 k1) (lift (G.mergeCalls o r₂ cond k0 k1)) := by
  unfold mergeCalls G.mergeCalls
  refine lel_bind (le_refl _) fun c => lel_ite (fun _ => lel_pure _) fun _ => ?_
  refine lel_bind (le_refl _) fun _ => lel_bind (lel_mergeLoop h _ _ _ _ _ _ _) fun TE => ?_
  obtain ⟨T', E'⟩ := TE
  exact le_refl _

theorem le_own {α : Type} {m₁ m₂ : GO α} (h : Le m₁ m₂) : Le (own m₁) (own m₂) :=
  le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind h fun _ => le_refl _

theorem lel_own {α : Type} {m₁ : GO α} {m₂ : G α} (h : Le m₁ (lift m₂)) : Le (own m₁) (lift (G.own m₂)) :=
  lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_bind h fun _ =>
    lel_bind (le_refl _) fun _ => lel_pure _

/-- Where a run of `F₁` is complete, the same run of `F₂` is, with the same result and state. -/
def Fam.Le (F₁ F₂ : Fam) : Prop :=
  (∀ p fs e pol, GO.Le (F₁.recF p fs e pol) (F₂.recF p fs e pol)) ∧
  (∀ p fs ms b pol, GO.Le (F₁.letsF p fs ms b pol) (F₂.letsF p fs ms b pol)) ∧
  (∀ p fs ps pol, GO.Le (F₁.andF p fs ps pol) (F₂.andF p fs ps pol)) ∧
  (∀ r p fs xs pol, GO.Le (F₁.andChainF r p fs xs pol) (F₂.andChainF r p fs xs pol)) ∧
  (∀ p fs ps pol, GO.Le (F₁.orF p fs ps pol) (F₂.orF p fs ps pol)) ∧
  (∀ r p fs xs pol, GO.Le (F₁.orChainF r p fs xs pol) (F₂.orChainF r p fs xs pol))

theorem le_stepRec {F₁ F₂ : Fam} (hF : F₁.Le F₂) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm)
    (pol : Option Bool) : Le (stepRec o F₁ p fs e pol) (stepRec o F₂ p fs e pol) := by
  obtain ⟨hr, hl, ha, -, ho, -⟩ := hF
  unfold stepRec
  refine le_ite (fun _ => le_refl _) fun _ => ?_
  cases assumeOf e with
  | some cb =>
    obtain ⟨c, b⟩ := cb
    dsimp only
    repeat' (first | with_reducible exact le_refl _ | with_reducible apply hr | with_reducible apply le_ite | with_reducible apply le_bind | intro)
  | none =>
    dsimp only
    cases letOf e with
    | some mb => obtain ⟨ms, b⟩ := mb; exact hl _ _ _ _ _
    | none =>
      dsimp only
      cases e
      all_goals dsimp only
      case eq =>
        split
        · repeat' (first | with_reducible exact le_refl _ | with_reducible apply hr | with_reducible apply le_bind | intro)
        · exact le_recTail (fun _ => hr _ _ _ _) (fun _ _ => hr _ _ _ _) _ _ _ _
      all_goals first
        | exact le_recTail (fun _ => hr _ _ _ _) (fun _ _ => hr _ _ _ _) _ _ _ _
        | repeat' (first | with_reducible exact le_refl _ | with_reducible apply hr | with_reducible apply ha | with_reducible apply ho | with_reducible apply le_ite | with_reducible apply le_own | with_reducible apply le_mergeCalls | with_reducible apply le_recForall | with_reducible apply le_bind | intro)

theorem le_step {F₁ F₂ : Fam} (hF : F₁.Le F₂) : (F₁.step o).Le (F₂.step o) := by
  have hR := le_stepRec (o := o) hF
  obtain ⟨hr, hl, ha, hac, ho, hoc⟩ := hF
  refine ⟨hR, fun p fs ms b pol => ?_, fun p fs ps pol => ?_, fun r p fs xs pol => ?_, fun p fs ps pol => ?_,
    fun r p fs xs pol => ?_⟩
  · show Le (stepLets o F₁ p fs ms b pol) (stepLets o F₂ p fs ms b pol)
    unfold stepLets
    rcases ms with _ | ⟨m, ms⟩
    · exact hr _ _ _ _
    · dsimp only
      cases letVarOf m with
      | none => exact hl _ _ _ _ _
      | some xv => exact le_bind (hr _ _ _ _) fun _ => le_bind (le_refl _) fun _ => hl _ _ _ _ _
  · show Le (stepAnd o F₁ p fs ps pol) (stepAnd o F₂ p fs ps pol)
    unfold stepAnd
    split
    · exact le_refl _
    · exact le_bind (le_refl _) fun _ => le_bind (hac _ _ _ _ _) fun _ => le_refl _
  · show Le (stepAndChain o F₁ r p fs xs pol) (stepAndChain o F₂ r p fs xs pol)
    unfold stepAndChain
    split
    · exact le_refl _
    · exact le_bind (hr _ _ _ _) fun _ => le_refl _
    · exact le_bind (hr _ _ _ _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ =>
        le_bind (le_refl _) fun _ => le_bind (hac _ _ _ _ _) fun _ => le_refl _
  · show Le (stepOr o F₁ p fs ps pol) (stepOr o F₂ p fs ps pol)
    unfold stepOr
    split
    · exact le_refl _
    · exact le_bind (le_refl _) fun _ => le_bind (hoc _ _ _ _ _) fun _ => le_refl _
  · show Le (stepOrChain o F₁ r p fs xs pol) (stepOrChain o F₂ r p fs xs pol)
    unfold stepOrChain
    split
    · exact le_refl _
    · exact le_bind (hr _ _ _ _) fun _ => le_refl _
    · exact le_bind (hr _ _ _ _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ =>
        le_bind (le_refl _) fun _ => le_bind (hoc _ _ _ _ _) fun _ => le_refl _

variable (o) in
/-- The generator at the fuel `n`, whose runs are all complete. -/
def Fam.ofG (n : Nat) : Fam :=
  ⟨fun p fs e pol => GO.lift (Gen.rec o n p fs e pol), fun p fs ms b pol => GO.lift (Gen.recLets o n p fs ms b pol),
    fun p fs ps pol => GO.lift (Gen.recAnd o n p fs ps pol), fun r p fs xs pol => GO.lift (Gen.andChain o n r p fs xs pol),
    fun p fs ps pol => GO.lift (Gen.recOr o n p fs ps pol), fun r p fs xs pol => GO.lift (Gen.orChain o n r p fs xs pol)⟩

theorem lel_stepRec (n : Nat) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm) (pol : Option Bool) :
    Le (stepRec o (Fam.ofG o n) p fs e pol) (lift (Gen.rec o (n + 1) p fs e pol)) := by
  have hr : ∀ p fs e pol, Le ((Fam.ofG o n).recF p fs e pol) (lift (Gen.rec o n p fs e pol)) :=
    fun _ _ _ _ => le_refl _
  have hl : ∀ p fs ms b pol, Le ((Fam.ofG o n).letsF p fs ms b pol) (lift (Gen.recLets o n p fs ms b pol)) :=
    fun _ _ _ _ _ => le_refl _
  have ha : ∀ p fs ps pol, Le ((Fam.ofG o n).andF p fs ps pol) (lift (Gen.recAnd o n p fs ps pol)) :=
    fun _ _ _ _ => le_refl _
  have ho : ∀ p fs ps pol, Le ((Fam.ofG o n).orF p fs ps pol) (lift (Gen.recOr o n p fs ps pol)) :=
    fun _ _ _ _ => le_refl _
  unfold stepRec
  conv => rhs; unfold Gen.rec
  dsimp only
  refine lel_ite (fun _ => le_refl _) fun _ => ?_
  cases assumeOf e with
  | some cb =>
    obtain ⟨c, b⟩ := cb
    dsimp only
    repeat' (first | with_reducible exact le_refl _ | with_reducible apply lel_pure | with_reducible apply hr | with_reducible apply lel_ite | with_reducible apply lel_bind | with_reducible intro)
  | none =>
    dsimp only
    cases letOf e with
    | some mb => obtain ⟨ms, b⟩ := mb; exact hl _ _ _ _ _
    | none =>
      dsimp only
      cases e
      all_goals dsimp only
      case eq a b h =>
        cases o.quotEq (.eq a b)
        · exact lel_recTail (fun _ => hr _ _ _ _) (fun _ _ => hr _ _ _ _) _ _ _ _
        · dsimp only
          repeat' (first | with_reducible exact le_refl _ | with_reducible apply lel_pure | with_reducible apply hr | with_reducible apply lel_bind | with_reducible intro)
      all_goals first
        | exact lel_recTail (fun _ => hr _ _ _ _) (fun _ _ => hr _ _ _ _) _ _ _ _
        | repeat' (first | with_reducible exact le_refl _ | with_reducible apply lel_pure | with_reducible apply hr | with_reducible apply ha | with_reducible apply ho | with_reducible apply lel_ite | with_reducible apply lel_own | with_reducible apply lel_mergeCalls | with_reducible apply lel_recForall | with_reducible apply lel_bind | with_reducible intro)

theorem lel_step (n : Nat) : ((Fam.ofG o n).step o).Le (Fam.ofG o (n + 1)) := by
  refine ⟨lel_stepRec n, fun p fs ms b pol => ?_, fun p fs ps pol => ?_, fun r p fs xs pol => ?_,
    fun p fs ps pol => ?_, fun r p fs xs pol => ?_⟩
  · show Le (stepLets o (Fam.ofG o n) p fs ms b pol) (lift (Gen.recLets o (n + 1) p fs ms b pol))
    unfold stepLets
    conv => rhs; unfold Gen.recLets
    rcases ms with _ | ⟨m, ms⟩
    · exact le_refl _
    · dsimp only
      cases letVarOf m with
      | none => exact le_refl _
      | some xv => exact lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => le_refl _
  · show Le (stepAnd o (Fam.ofG o n) p fs ps pol) (lift (Gen.recAnd o (n + 1) p fs ps pol))
    unfold stepAnd
    conv => rhs; unfold Gen.recAnd
    try dsimp only
    generalize List.map andC (simpleGroups o fs ps conjunctsF) = gs
    rcases gs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_pure _
    · exact lel_pure _
    · exact lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_pure _
  · show Le (stepAndChain o (Fam.ofG o n) r p fs xs pol) (lift (Gen.andChain o (n + 1) r p fs xs pol))
    unfold stepAndChain
    conv => rhs; unfold Gen.andChain
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact le_refl _
    · exact lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_pure _
    · exact lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ =>
        lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_pure _
  · show Le (stepOr o (Fam.ofG o n) p fs ps pol) (lift (Gen.recOr o (n + 1) p fs ps pol))
    unfold stepOr
    conv => rhs; unfold Gen.recOr
    try dsimp only
    generalize List.map orC (simpleGroups o fs ps negatedF) = gs
    rcases gs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_pure _
    · exact lel_pure _
    · exact lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_pure _
  · show Le (stepOrChain o (Fam.ofG o n) r p fs xs pol) (lift (Gen.orChain o (n + 1) r p fs xs pol))
    unfold stepOrChain
    conv => rhs; unfold Gen.orChain
    rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact le_refl _
    · exact lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_pure _
    · exact lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ =>
        lel_bind (le_refl _) fun _ => lel_bind (le_refl _) fun _ => lel_pure _

theorem Fam.Le.trans {F₁ F₂ F₃ : Fam} (h₁ : F₁.Le F₂) (h₂ : F₂.Le F₃) : F₁.Le F₃ :=
  ⟨fun _ _ _ _ => le_trans (h₁.1 _ _ _ _) (h₂.1 _ _ _ _),
    fun _ _ _ _ _ => le_trans (h₁.2.1 _ _ _ _ _) (h₂.2.1 _ _ _ _ _),
    fun _ _ _ _ => le_trans (h₁.2.2.1 _ _ _ _) (h₂.2.2.1 _ _ _ _),
    fun _ _ _ _ _ => le_trans (h₁.2.2.2.1 _ _ _ _ _) (h₂.2.2.2.1 _ _ _ _ _),
    fun _ _ _ _ => le_trans (h₁.2.2.2.2.1 _ _ _ _) (h₂.2.2.2.2.1 _ _ _ _),
    fun _ _ _ _ _ => le_trans (h₁.2.2.2.2.2 _ _ _ _ _) (h₂.2.2.2.2.2 _ _ _ _ _)⟩

theorem Fam.Le.refl (F : Fam) : F.Le F :=
  ⟨fun _ _ _ _ => le_refl _, fun _ _ _ _ _ => le_refl _, fun _ _ _ _ => le_refl _, fun _ _ _ _ _ => le_refl _,
    fun _ _ _ _ => le_refl _, fun _ _ _ _ _ => le_refl _⟩

theorem bot_le (F : Fam) : Fam.bot.Le F :=
  ⟨fun _ _ _ _ => le_bot _, fun _ _ _ _ _ => le_bot _, fun _ _ _ _ => le_bot _, fun _ _ _ _ _ => le_bot _,
    fun _ _ _ _ => le_bot _, fun _ _ _ _ _ => le_bot _⟩

variable (o) in
/-- **A complete run is a run of the generator**: where the run at the fuel `n` is complete, `rec` at `n` gives its
result and state. -/
theorem at_le_ofG : ∀ n, (Fam.at o n).Le (Fam.ofG o n)
  | 0 => bot_le _
  | n + 1 => (le_step (at_le_ofG n)).trans (lel_step n)

variable (o) in
/-- **A run complete at a fuel is complete at the next**, with the same result and state. -/
theorem at_le_succ : ∀ n, (Fam.at o n).Le (Fam.at o (n + 1))
  | 0 => bot_le _
  | n + 1 => le_step (at_le_succ n)

variable (o) in
theorem at_le_of_le {n m : Nat} (h : n ≤ m) : (Fam.at o n).Le (Fam.at o m) := by
  induction h with
  | refl => exact Fam.Le.refl _
  | step _ ih => exact ih.trans (at_le_succ o _)

/-- **A run of `rec` is complete** at the fuel `n`, from the state `s`, when it never reaches the floor
(`G.floor`): its copy in `Option`, which gives `none` at the fuel `0`, gives a result. It is decidable: the copy
is a function. -/
def Complete (o : Ops) (n : Nat) (p : SmtTerm) (fs : List SmtTerm) (e : SmtTerm)
    (pol : Option Bool) (s : St) : Prop :=
  ((Fam.at o n).recF p fs e pol s).isSome = true

instance (o : Ops) (n p fs e pol s) : Decidable (Complete o n p fs e pol s) := by
  unfold Complete; infer_instance

variable (o) in
/-- The copy of a run at the fuel `n` gives the run of `rec` at every fuel `m ≥ n`. -/
theorem rec_of_at {n m : Nat} (h : n ≤ m) {p fs e pol s v} (hv : (Fam.at o n).recF p fs e pol s = some v) :
    Gen.rec o m p fs e pol s = v := by
  have := (at_le_ofG o m).1 p fs e pol s v ((at_le_of_le o h).1 p fs e pol s v hv)
  simpa [Fam.ofG, lift] using this

variable (o) in
/-- The copy of a complete run is the run of `rec`. -/
theorem at_of_complete {n p fs e pol s} (hc : Complete o n p fs e pol s) :
    (Fam.at o n).recF p fs e pol s = some (Gen.rec o n p fs e pol s) := by
  unfold Complete at hc
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
  rw [hv, rec_of_at o (Nat.le_refl n) hv]

variable (o) in
/-- **The generator doesn't depend on its fuel past a complete run**: where the run of `rec` at the fuel
`n` from `s` is complete, the run at every fuel `m ≥ n` gives the same result and state. -/
theorem rec_fuel_stable {n m : Nat} (h : n ≤ m) {p fs e pol s} (hc : Complete o n p fs e pol s) :
    Gen.rec o m p fs e pol s = Gen.rec o n p fs e pol s :=
  rec_of_at o h (at_of_complete o hc)

variable (o) in
/-- A run complete at a fuel is complete at every larger fuel. -/
theorem Complete.mono {n m : Nat} (h : n ≤ m) {p fs e pol s} (hc : Complete o n p fs e pol s) :
    Complete o m p fs e pol s := by
  unfold Complete
  rw [(at_le_of_le o h).1 p fs e pol s _ (at_of_complete o hc)]
  rfl

variable (o) in
/-- Two fuels at which a run is complete give the same run. -/
theorem rec_fuel_eq {n m : Nat} {p fs e pol s} (hn : Complete o n p fs e pol s) (hm : Complete o m p fs e pol s) :
    Gen.rec o n p fs e pol s = Gen.rec o m p fs e pol s := by
  rcases Nat.le_total n m with h | h
  · exact (rec_fuel_stable o h hn).symm
  · exact rec_fuel_stable o h hm

theorem genClauses_fuel_stable (o : Ops) (start e : SmtTerm) (pol : Option Bool) (next : Nat) {n m : Nat}
    (h : n ≤ m) (hc : Complete o n start [] e pol { next }) :
    genClauses o start e pol next m = genClauses o start e pol next n := by
  unfold genClauses; simp only [StateT.run]; rw [rec_fuel_stable o h hc]

theorem genBody_fuel_stable (o : Ops) (start call e : SmtTerm) (failing : Bool) (next : Nat) {n m : Nat}
    (h : n ≤ m) (hc : Complete o n start [] e none { next }) :
    genBody o start call e failing next m = genBody o start call e failing next n := by
  unfold genBody; simp only [StateT.run]; rw [rec_fuel_stable o h hc]

theorem genQuant_fuel_stable (o : Ops) (start e dom : SmtTerm) (inst : Option SmtTerm) (failing : Bool)
    (next : Nat) {n m : Nat} (h : n ≤ m) (hc : Complete o n start [] e none { next }) :
    genQuant o start e dom inst failing next m = genQuant o start e dom inst failing next n := by
  unfold genQuant; simp only [StateT.run]; rw [rec_fuel_stable o h hc]

theorem genQuantWith_fuel_stable (o : Ops) (start e : SmtTerm) (dom : G SmtTerm) (inst : Option SmtTerm)
    (failing : Bool) (next : Nat) {n m : Nat} (h : n ≤ m) (hc : Complete o n start [] e none { next }) :
    genQuantWith o start e dom inst failing next m = genQuantWith o start e dom inst failing next n := by
  unfold genQuantWith; simp only [StateT.run, bind, StateT.bind]; rw [rec_fuel_stable o h hc]

end
end GO
end Inox.Rules.Coverage.Gen
