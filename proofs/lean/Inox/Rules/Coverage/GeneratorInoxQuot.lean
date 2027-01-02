/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorInoxOps

@[expose] public section

/-!
# The operations of Inox's encoding, with quotient sorts

`inoxOpsQ heads refs quots` is `inoxOps heads refs` where the datatypes that `quots` names are quotient sorts, as
the certificate declares them: for the name of the datatype, the selector of its representative, the function of
its equivalence, and whether the equivalence quantifies (`quantifyingEquivalence`) or is inlined
(`inlinedEquality`). Inox's generator then encodes, as `rec` models it:

- an equality of two values of a quotient sort (`quotEq`) by the equivalence of their representatives
  (`qe`, the `equals quotient-equality` clause);
- a read of the representative of a value of a quotient sort (`quotArg`, `reselect`), by a representative read once
  on its path (`rep`, `q`), or the representation that the value was built of;
- a construction of a quotient sort (`classOf`), by a symbol of its class (`abs`);
- a call typed by truth (`truthOf`) whether or not its function is unfolded: the equivalence of a quotient is typed
  by truth where its result type is refined, but it has no definition among `heads`.

`inoxOpsQ_hyp` proves what of `Sites.Hyp` holds in general. Four fields don't hold for real quotients, and are its
premises:

- `noQuotArg` and `noClass`: the source reads representatives and builds values of quotient sorts. These are the
  cases of `rec` that the reach proofs leave out (a gap).
- `truthCall`: an equivalence that is typed by truth is no call that the generator unfolds.
- `truthPlain`: the refinement of an equivalence calls functions (`∀ x. treeGet x b1 = treeGet x b2` in MergeSort2).

And `inoxOpsQ_replHyp` needs that replacing the mark of a let by its symbol keeps the sorts of equations.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge Sites InoxOps Sites.LetsTame

/-- `Chain` depends only on which applications are special. -/
theorem Chain.congr {o o' : Ops} (hs : ∀ t, o'.special t = o.special t) {f : SmtTerm} :
    Chain o f → Chain o' f
  | .leaf h1 h2 => .leaf h1 h2
  | .app h hg => .app ((hs _).trans h) (hg.congr hs)

/-- `CallIn` depends only on which terms are calls. -/
theorem CallIn.congr {o o' : Ops} (hc : ∀ t, o'.call t = o.call t) {t s : SmtTerm} :
    CallIn o t s → CallIn o' t s
  | .here h => .here ((hc _).trans h)
  | .arg ha h => .arg ha (h.congr hc)
  | .body hb h => .body hb (h.congr hc)

/-- A quotient sort of the certificate: its sort (a datatype), the selector of the representative, the function of the
equivalence, the function of the class of a construction (`quotient-class`), and whether the equivalence quantifies
and whether it is inlined. -/
structure QuotSort where
  sort : SmtType
  sel : SmtTerm
  eqv : SmtTerm
  abs : SmtTerm
  quant : Bool := false
  inlined : Bool := false

/-- The quotient sorts of a certificate. -/
abbrev Quots := List QuotSort

namespace InoxQuot

/-- The quotient sort of a sort, if it is one. -/
def quotOf (quots : Quots) (T : SmtType) : Option QuotSort :=
  quots.find? (·.sort == T)

/-- The quotient sort of the left operand of an equation. -/
def eqQuot (quots : Quots) : SmtTerm → Option QuotSort
  | .eq a _ => quotOf quots (__smtx_typeof a)
  | _ => none

/-- The selector of the representative of the quotient sort of `re`, or a term without operands where it has none. -/
def selOf (quots : Quots) (re : SmtTerm) : SmtTerm :=
  ((quotOf quots (__smtx_typeof re)).map (·.sel)).getD (.Boolean false)

/-- The function of the equivalence of the equation `e`, or a term without operands where it is of no quotient. -/
def eqvOf (quots : Quots) (e : SmtTerm) : SmtTerm :=
  ((eqQuot quots e).map (·.eqv)).getD (.Boolean false)

/-- The value whose representative `t` reads: `t` applies the selector of the quotient sort of the value. -/
def quotArgOf (quots : Quots) : SmtTerm → Option SmtTerm
  | .Apply f x => match quotOf quots (__smtx_typeof x) with
    | some q => if f = q.sel then some x else none
    | none => none
  | _ => none

/-- The read of the representative at the representation `r`: the field of a construction of one field, else the
selector of the read applied to `r`. -/
def reselectOf (e r : SmtTerm) : SmtTerm :=
  match e, r with
  | .Apply _ _, .Apply (.DtCons _ _ _) x => x
  | .Apply f _, r => .Apply f r
  | e, _ => e

/-- A construction of a quotient sort is of its class, by the function of the class (`absBag(Bag(t))`). -/
def classOfQ (quots : Quots) (t : SmtTerm) : Option SmtTerm :=
  match t with
  | .Apply _ _ => match InoxOps.spineHead t with
    | .DtCons _ _ _ => (quotOf quots (__smtx_typeof t)).map fun q => .Apply q.abs t
    | _ => none
  | _ => none

/-- An application of the function of the equivalence of a quotient sort to two representations. -/
def eqvAppB (quots : Quots) : SmtTerm → Bool
  | .Apply (.Apply f _) _ => quots.any fun q => ((quotOf quots q.sort).map (·.eqv)) == some f
  | _ => false

/-- The refinement of the result of a call at its arguments (`typingByTruth(fi.tfd, fi.args)`). -/
def refsAt (refs : Refs) (t : SmtTerm) : Option (SmtTerm × SmtTerm) :=
  match t with
  | .Apply f _ => match spine f with
    | (.UConst s _, _) => (refs s).map fun r =>
        let σ := (r.1.zip (spineOf t).2).map fun q => (q.1.1, q.1.2, q.2)
        (substSmt σ r.2.1, substSmt σ r.2.2)
    | _ => none
  | _ => none

end InoxQuot

open InoxQuot in
/-- **The operations of Inox's encoding with the quotient sorts `quots`**: `inoxOps heads refs`, where equalities,
representative reads and constructions of quotient sorts are encoded as Inox does, and calls of refined functions are
typed by truth where they are unfolded or are equivalences of quotient sorts. -/
def inoxOpsQ (heads : List (native_String × Nat)) (refs : Refs) (quots : Quots) : Ops :=
  { inoxOps heads refs with
    quotEq := fun t => (eqQuot quots t).isSome
    repSel := fun re => .Apply (selOf quots re) re
    eqvCall := fun e r1 r2 => .Apply (.Apply (eqvOf quots e) r1) r2
    quantEqv := fun e => ((eqQuot quots e).map (·.quant)).getD false
    inlinedEqv := fun e => ((eqQuot quots e).map (·.inlined)).getD false
    quotArg := quotArgOf quots
    reselect := reselectOf
    classOf := classOfQ quots
    truthOf := fun t => if (inoxOps heads refs).call t || eqvAppB quots t then refsAt refs t else none }

namespace InoxQuot

variable {heads : List (native_String × Nat)} {refs : Refs} {quots : Quots}

theorem eqQuot_eq {t : SmtTerm} (h : (eqQuot quots t).isSome = true) : ∃ a b, t = .eq a b := by
  cases t <;> simp_all [eqQuot]

theorem quotOf_mem {T : SmtType} {q : QuotSort} (h : quotOf quots T = some q) : q ∈ quots :=
  List.mem_of_find?_eq_some h

theorem eqQuot_mem {e : SmtTerm} {q : QuotSort} (h : eqQuot quots e = some q) : q ∈ quots := by
  cases e <;> simp only [eqQuot, reduceCtorEq] at h
  exact quotOf_mem h

/-- The selector that `repSel` applies is that of a quotient sort, or a term without operands. -/
theorem selOf_cases (re : SmtTerm) : selOf quots re = .Boolean false ∨ ∃ q ∈ quots, selOf quots re = q.sel := by
  unfold selOf
  cases h : quotOf quots (__smtx_typeof re) with
  | none => exact .inl rfl
  | some q => exact .inr ⟨q, quotOf_mem h, rfl⟩

/-- The function that `eqvCall` applies at an equation of a quotient sort is its equivalence. -/
theorem eqvOf_mem {e : SmtTerm} (h : (eqQuot quots e).isSome = true) : ∃ q ∈ quots, eqvOf quots e = q.eqv := by
  unfold eqvOf
  cases h' : eqQuot quots e with
  | none => rw [h'] at h; cases h
  | some q => exact ⟨q, eqQuot_mem h', rfl⟩

theorem refsAt_app {t : SmtTerm} (h : (refsAt refs t).isSome = true) : ∃ f a, t = .Apply f a := by
  cases t <;> simp_all [refsAt]

end InoxQuot

open InoxQuot in
/-- **What `Sites.Hyp` needs of Inox's operations with quotient sorts.** Where the selectors of representatives and the
functions of equivalences are terms without operands that are no calls that the generator unfolds (`hsel`, `heqv`), and
each quotient sort has a term (`hwit`), every field holds but three, which are premises:

- `hnoArg`, `hnoCls`: the source reads no representative and builds no value of a quotient sort. These are the cases of
  `rec` that the reach proofs leave out;
- `hplain`: the refinements of the calls typed by truth have no calls and no lets. It fails where a refinement calls a
  function, as an equivalence that compares the values of a function does (`∀ x. treeGet x b1 = treeGet x b2`).

`truthCall` holds: what is typed by truth is a call or an equivalence of a quotient sort. -/
theorem inoxOpsQ_hyp (heads : List (native_String × Nat)) (refs : Refs) (quots : Quots)
    (hsel : ∀ q ∈ quots, argsOf q.sel = [] ∧ bodiesOf q.sel = [] ∧
      ∀ x, (inoxOps heads refs).call (.Apply q.sel x) = false)
    (heqv : ∀ q ∈ quots, argsOf q.eqv = [] ∧ bodiesOf q.eqv = [] ∧ ∀ x y,
      (inoxOps heads refs).call (.Apply q.eqv x) = false ∧ (inoxOps heads refs).call (.Apply (.Apply q.eqv x) y) = false)
    (hwit : ∀ q ∈ quots, ∃ a, __smtx_typeof a = q.sort)
    (hnoArg : ∀ t, quotArgOf quots t = none) (hnoCls : ∀ t, classOfQ quots t = none)
    (hplain : ∀ t h f, (inoxOpsQ heads refs quots).truthOf t = some (h, f) →
      Free (fun s => (inoxOps heads refs).call s = true ∨ (letVarOf s).isSome) h ∧
      Free (fun s => (inoxOps heads refs).call s = true ∨ (letVarOf s).isSome) f) :
    Hyp (inoxOpsQ heads refs quots) :=
  have h := inoxOps_hyp heads (fun _ => none) (fun _ _ _ hn => by
    simp only [inoxOps] at hn; split at hn <;> (try split at hn) <;> (try split at hn) <;> simp_all)
  { callApp := h.callApp
    callHead := h.callHead
    chain := fun f a hs => Chain.congr (o := inoxOps heads) (o' := inoxOpsQ heads refs quots) (fun _ => rfl) (h.chain f a hs)
    freshLeaf := h.freshLeaf
    freshCall := h.freshCall
    freshHead := h.freshHead
    guardCalls := fun t g hg s hs => CallIn.congr (o := inoxOps heads) (o' := inoxOpsQ heads refs quots) (fun _ => rfl)
      (h.guardCalls t g hg s (CallIn.congr (o := inoxOpsQ heads refs quots) (o' := inoxOps heads) (fun _ => rfl) hs))
    guardAtom := h.guardAtom
    specialNot := h.specialNot
    specialExists := h.specialExists
    specialAnd := h.specialAnd
    specialOr := h.specialOr
    specialBool := h.specialBool
    quotEqEq := fun t ht => eqQuot_eq ht
    repSelApp := fun a b _ re => by
      refine ⟨selOf quots re, rfl, ?_⟩
      show argsOf (selOf quots re) = [] ∧ bodiesOf (selOf quots re) = [] ∧
        (inoxOps heads refs).call (.Apply (selOf quots re) re) = false
      rcases selOf_cases (quots := quots) re with hs | ⟨q, hq, hs⟩ <;> rw [hs]
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨(hsel q hq).1, (hsel q hq).2.1, (hsel q hq).2.2 re⟩
    eqvApp := fun a b hq r1 r2 => by
      obtain ⟨q, hm, he⟩ := eqvOf_mem (quots := quots) hq
      refine ⟨eqvOf quots (.eq a b), rfl, ?_⟩
      show argsOf (eqvOf quots (.eq a b)) = [] ∧ bodiesOf (eqvOf quots (.eq a b)) = [] ∧
        (inoxOps heads refs).call (.Apply (eqvOf quots (.eq a b)) r1) = false ∧
        (inoxOps heads refs).call (.Apply (.Apply (eqvOf quots (.eq a b)) r1) r2) = false
      rw [he]
      exact ⟨(heqv q hm).1, (heqv q hm).2.1, ((heqv q hm).2.2 r1 r2).1, ((heqv q hm).2.2 r1 r2).2⟩
    truthApp := fun t ht => by
      simp only [inoxOpsQ] at ht
      split at ht
      · exact refsAt_app ht
      · cases ht
    truthPlain := hplain
    truthCall := fun t ht => by
      simp only [inoxOpsQ] at ht
      split at ht
      · rename_i hc
        rcases Bool.or_eq_true _ _ ▸ hc with hc | hc
        · exact .inl hc
        · right
          match t, hc with
          | .Apply (.Apply f r1) r2, hc =>
            simp only [eqvAppB, List.any_eq_true] at hc
            obtain ⟨q, hq, hf⟩ := hc
            obtain ⟨a, ha⟩ := hwit q hq
            refine ⟨.eq a a, r1, r2, ?_, ?_⟩
            · show (quotOf quots (__smtx_typeof a)).isSome = true
              rw [ha]
              cases h' : quotOf quots q.sort <;> simp_all
            · show _ = SmtTerm.Apply (.Apply (((quotOf quots (__smtx_typeof a)).map (·.eqv)).getD _) r1) r2
              rw [ha]
              cases h' : quotOf quots q.sort <;> simp_all
      · cases ht
    noQuotArg := hnoArg
    noClass := hnoCls
    noInv := h.noInv
    noLift := h.noLift
    freshSort := h.freshSort
    freshName := h.freshName }

open InoxQuot in
/-- **Inox's operations with quotient sorts keep the terms that aren't special** under the replacement of a let
variable by a symbol, where the replacement makes no equation of a quotient sort (`hq`: it keeps the sort of the
equation's left operand where the symbol is of the sort of the mark) and no call typed by truth (`htr`). -/
theorem inoxOpsQ_replHyp (heads : List (native_String × Nat)) (refs : Refs) (quots : Quots)
    (hq : ∀ (m bd : SmtTerm) (n : Nat) (t : SmtTerm), (letVarOf m).isSome = true → (∃ s U, bd = .UConst s U) →
      (eqQuot quots t).isSome = false → (eqQuot quots (replaceT m bd n t)).isSome = false)
    (htr : ∀ (m bd : SmtTerm) (n : Nat) (t : SmtTerm), (letVarOf m).isSome = true → (∃ s U, bd = .UConst s U) →
      ((inoxOpsQ heads refs quots).truthOf t).isSome = false →
      ((inoxOpsQ heads refs quots).truthOf (replaceT m bd n t)).isSome = false) :
    ReplHyp (inoxOpsQ heads refs quots) :=
  have h := inoxOps_replHyp heads (fun _ => none) fun m bd n t _ _ _ => by
    simp only [inoxOps]; split <;> (try split) <;> (try split) <;> simp
  { specialRepl := h.specialRepl
    quotRepl := hq
    truthRepl := htr }

end Inox.Rules.Coverage.Gen
