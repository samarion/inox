/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.RulesOnce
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
# The recognizers of `Dispatched`, `SameLambda` and `Witness`, with the steps in tables

The recognizers search all steps of the certificate for those about a term, at each term that they come
to (`dTrueC`, `dFalseC`, `sameC`). The functions here look these steps up in a table (`StepTab`).
Each is the function it replaces, by induction on the fuel (`dispatchedBM_eq`, `sameLambdaBM_eq`,
`witnessBM_eq`). The check makes the table once for all facts.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics

/-- The terms that the step is about: its constant, and what it defines this as. -/
def CStep.keys : CStep → List SmtTerm
  | .define c rhs | .defineGuarded c _ rhs | .defineGuardedR c _ rhs => [c, rhs]
  | .root c | .enables c _ => [c]
  | .other => []

/-- The clauses `B`, also in a table, and the steps by the terms that they are about. -/
structure StepTab where
  B : List SmtTerm
  clauses : LitMap
  steps : @Std.HashMap SmtTerm (List CStep) smtBEq _

/-- `u` is one of the clauses. -/
def StepTab.has (T : StepTab) (u : SmtTerm) : Bool := T.clauses[u]?.isSome

/-- The steps about `u`. -/
def StepTab.at (T : StepTab) (u : SmtTerm) : List CStep := T.steps[u]?.getD []

/-- The table of the steps `F`, by the terms that they are about. -/
def stepsBy (F : List CStep) : @Std.HashMap SmtTerm (List CStep) smtBEq _ :=
  (F.flatMap fun st => st.keys.map (·, st)).foldl
    (fun m p => m.insert p.1 (p.2 :: m[p.1]?.getD [])) ∅

/-- The tables of the clauses `B` and of the steps `F`. -/
def stepTab (B : List SmtTerm) (F : List CStep) : StepTab :=
  { B, clauses := B.foldl (fun m b => m.insert b true) ∅, steps := stepsBy F }

/-- `T` has the clauses `B` and the steps `F`. -/
structure StepTab.Ok (T : StepTab) (B : List SmtTerm) (F : List CStep) : Prop where
  base : T.B = B
  has : ∀ u, T.has u = B.any (fun b => decide (b = u))
  steps : ∀ u st, st ∈ T.at u ↔ st ∈ F ∧ u ∈ st.keys

theorem smtBEq_eq (a b : SmtTerm) : (@BEq.beq _ smtBEq a b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, smtBEq_iff, decide_eq_true_iff]

theorem stepTab_ok (B : List SmtTerm) (F : List CStep) : (stepTab B F).Ok B F := by
  refine ⟨rfl, fun u => ?_, fun u st => ?_⟩
  · have h : ∀ (B : List SmtTerm) (m : LitMap), (B.foldl (fun m b => m.insert b true) m)[u]?.isSome =
        (m[u]?.isSome || B.any (fun b => decide (b = u))) := by
      intro B
      induction B with
      | nil => simp
      | cons b B ih =>
        intro m
        rw [List.foldl_cons, ih, @Std.HashMap.getElem?_insert _ _ smtBEq _ _, smtBEq_eq, List.any_cons]
        by_cases hb : b = u <;> simp [hb]
    simpa [StepTab.has, stepTab] using h B ∅
  · have h : ∀ (ps : List (SmtTerm × CStep)) (m : @Std.HashMap SmtTerm (List CStep) smtBEq _),
        st ∈ ((ps.foldl (fun m p => m.insert p.1 (p.2 :: m[p.1]?.getD [])) m)[u]?.getD []) ↔
          st ∈ m[u]?.getD [] ∨ (u, st) ∈ ps := by
      intro ps
      induction ps with
      | nil => simp
      | cons p ps ih =>
        intro m
        obtain ⟨k, s⟩ := p
        rw [List.foldl_cons, ih, @Std.HashMap.getElem?_insert _ _ smtBEq _ _, smtBEq_eq, List.mem_cons]
        by_cases hk : k = u
        · subst hk; simp [or_assoc, or_left_comm]
        · have hk' : ¬ u = k := fun e => hk e.symm
          simp [hk, hk']
    have := h (F.flatMap fun st => st.keys.map (·, st)) ∅
    simp only [StepTab.at, stepTab, stepsBy, this]
    simp [List.mem_flatMap, and_comm]

/-- Whether one of the steps is of `f`, which only holds of steps about `u`. -/
theorem StepTab.Ok.any_at {T : StepTab} {B : List SmtTerm} {F : List CStep} (h : T.Ok B F)
    {u : SmtTerm} {f : CStep → Bool} (hf : ∀ st, f st = true → u ∈ st.keys) :
    (T.at u).any f = F.any f := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨st, hs, he⟩ => ⟨st, ((h.steps u st).mp hs).1, he⟩,
    fun ⟨st, hs, he⟩ => ⟨st, (h.steps u st).mpr ⟨hs, hf st he⟩, he⟩⟩

/-- Whether one of the steps is of `f`, which only holds of steps about `a` or `b`. -/
theorem StepTab.Ok.any_at₂ {T : StepTab} {B : List SmtTerm} {F : List CStep} (h : T.Ok B F)
    {a b : SmtTerm} {f : CStep → Bool} (hf : ∀ st, f st = true → a ∈ st.keys ∨ b ∈ st.keys) :
    (T.at a ++ T.at b).any f = F.any f := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨st, hs, he⟩
    rcases List.mem_append.mp hs with hs | hs <;> exact ⟨st, ((h.steps _ st).mp hs).1, he⟩
  · rintro ⟨st, hs, he⟩
    refine ⟨st, List.mem_append.mpr ((hf st he).imp (fun hk => ?_) fun hk => ?_), he⟩ <;>
      exact (h.steps _ st).mpr ⟨hs, hk⟩

/-- Whether one of the clauses says that `a` and `b` are equal. -/
theorem StepTab.Ok.hasEq {T : StepTab} {B : List SmtTerm} {F : List CStep} (h : T.Ok B F)
    (a b : SmtTerm) : (T.has (.eq a b) || T.has (.eq b a)) =
      B.any (fun t => match t with
        | .eq x y => decide ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
        | _ => false) := by
  rw [h.has, h.has, Bool.eq_iff_iff, Bool.or_eq_true, List.any_eq_true, List.any_eq_true,
    List.any_eq_true]
  constructor
  · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩) <;> obtain rfl := of_decide_eq_true he <;>
      exact ⟨_, ht, by simp⟩
  · rintro ⟨t, ht, he⟩
    split at he
    · next x y =>
      rcases of_decide_eq_true he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨_, ht, by simp⟩
      · exact .inr ⟨_, ht, by simp⟩
    · cases he

mutual
/-- `dTrueC`, with the clauses and the steps in tables. -/
def dTrueM (T : StepTab) (K : List (SmtTerm × Bool)) (prem : SmtTerm) :
    Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, u =>
    decide (__smtx_typeof u = SmtType.Bool) &&
    (termTrueIn K prem u ||
      T.has u ||
      (match u with
       | .not a => dFalseM T K prem n a
       | .or a b => dTrueM T K prem n a || dTrueM T K prem n b
       | .and a b => dTrueM T K prem n a && dTrueM T K prem n b
       | .imp a b => dFalseM T K prem n a || dTrueM T K prem n b
       | .eq a b => sameM T K prem [] [] n a b
       | _ => false) ||
      (T.at u).any fun st =>
        match st with
        | .root c => decide (c = u)
        | .define c rhs =>
          decide (c = u) && dTrueM T K prem n (rhs)
        | .defineGuarded c g rhs =>
          let g' := g
          let rhs' := rhs
          decide (c = u) &&
            decide (__smtx_typeof g' = SmtType.Bool) &&
            (dFalseM T K prem n g' ||
              dTrueM T K prem n rhs' ||
              dTrueM T ((g', true) :: K) prem n rhs')
        | .defineGuardedR c g rhs =>
          decide (c = u) &&
            dTrueM T K prem n (g) &&
            dTrueM T K prem n (rhs)
        | .enables c bs =>
          decide (c = u) &&
            bs.any fun b => dTrueM T K prem n (b)
        | _ => false)

/-- `dFalseC`, with the clauses and the steps in tables. -/
def dFalseM (T : StepTab) (K : List (SmtTerm × Bool)) (prem : SmtTerm) :
    Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, u =>
    decide (__smtx_typeof u = SmtType.Bool) &&
    (decide (u = .Boolean false) ||
      K.contains (u, false) ||
      termTrueIn K prem (.not u) ||
      (match u with
       | .not a => dTrueM T K prem n a
       | .and a b => dFalseM T K prem n a || dFalseM T K prem n b
       | .or a b => dFalseM T K prem n a && dFalseM T K prem n b
       | .imp a b => dTrueM T K prem n a && dFalseM T K prem n b
       | _ => false) ||
      (T.at u).any fun st =>
        match st with
        | .define c rhs =>
          decide (c = u) && dFalseM T K prem n (rhs)
        | .defineGuarded c g rhs =>
          decide (c = u) &&
            dTrueM T K prem n (g) &&
            dFalseM T K prem n (rhs)
        | .defineGuardedR c g rhs =>
          decide (c = u) &&
            dTrueM T K prem n (g) &&
            dFalseM T K prem n (rhs)
        | _ => false)

/-- `sameC`, with the clauses and the steps in tables. -/
def sameM (T : StepTab) (K : List (SmtTerm × Bool)) (prem : SmtTerm)
    (sa sb : List SmtTerm) : Nat → SmtTerm → SmtTerm → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    nonRegTerm a && nonRegTerm b && decide (__smtx_typeof a = __smtx_typeof b) &&
    (termEqIn K a b ||
      (T.has (.eq a b) || T.has (.eq b a)) ||
      (T.at a ++ T.at b).any fun st =>
        match st with
        | .define c rhs =>
          let c' := c
          let rhs' := rhs
          (decide (c' = a) || decide (rhs' = a) || decide (c' = b) || decide (rhs' = b)) &&
          nonRegTerm c' && nonRegTerm rhs' &&
          ((decide (c' = a) && (sb.isEmpty && !sa.contains rhs') && sameM T K prem (a :: sa) sb n rhs' b) ||
           (decide (rhs' = a) && (sb.isEmpty && !sa.contains c') && sameM T K prem (a :: sa) sb n c' b) ||
           (decide (c' = b) && ((!sb.isEmpty || inEqC T.B K a) && !sb.contains rhs') && sameM T K prem sa (b :: sb) n a rhs') ||
           (decide (rhs' = b) && ((!sb.isEmpty || inEqC T.B K a) && !sb.contains c') && sameM T K prem sa (b :: sb) n a c'))
        | .defineGuarded c g rhs =>
          let c' := c
          let rhs' := rhs
          (decide (c' = a) || decide (rhs' = a) || decide (c' = b) || decide (rhs' = b)) &&
          nonRegTerm c' && nonRegTerm rhs' &&
          dTrueM T K prem n (g) &&
          ((decide (c' = a) && (sb.isEmpty && !sa.contains rhs') && sameM T K prem (a :: sa) sb n rhs' b) ||
           (decide (rhs' = a) && (sb.isEmpty && !sa.contains c') && sameM T K prem (a :: sa) sb n c' b) ||
           (decide (c' = b) && ((!sb.isEmpty || inEqC T.B K a) && !sb.contains rhs') && sameM T K prem sa (b :: sb) n a rhs') ||
           (decide (rhs' = b) && ((!sb.isEmpty || inEqC T.B K a) && !sb.contains c') && sameM T K prem sa (b :: sb) n a c'))
        | .defineGuardedR c g rhs =>
          let c' := c
          let rhs' := rhs
          (decide (c' = a) || decide (rhs' = a) || decide (c' = b) || decide (rhs' = b)) &&
          nonRegTerm c' && nonRegTerm rhs' &&
          dTrueM T K prem n (g) &&
          ((decide (c' = a) && (sb.isEmpty && !sa.contains rhs') && sameM T K prem (a :: sa) sb n rhs' b) ||
           (decide (rhs' = a) && (sb.isEmpty && !sa.contains c') && sameM T K prem (a :: sa) sb n c' b) ||
           (decide (c' = b) && ((!sb.isEmpty || inEqC T.B K a) && !sb.contains rhs') && sameM T K prem sa (b :: sb) n a rhs') ||
           (decide (rhs' = b) && ((!sb.isEmpty || inEqC T.B K a) && !sb.contains c') && sameM T K prem sa (b :: sb) n a c'))
        | _ => false)

end

/-- `sameTermC`, with the clauses and the steps in tables. -/
def sameTermM (T : StepTab) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (n : Nat)
    (a b : SmtTerm) : Bool :=
  sameM T K prem [] [] n a b

/-- `contraC`, with the clauses and the steps in tables. -/
def contraM (T : StepTab) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat) : Bool :=
  termTrueIn K prem (.Boolean false) ||
  dFalseM T K prem fuel prem ||
  K.any (fun p =>
    (p.2 && dFalseM T K prem fuel p.1) ||
    (!p.2 && dTrueM T K prem fuel p.1) ||
    match asNeqLit? p with
    | some (x, y) => sameTermM T K prem fuel x y
    | none => false) ||
  T.B.any (fun b => dFalseM T K prem fuel (b))

/-- `sameNeqC`, with the clauses and the steps in tables. -/
def sameNeqM (T : StepTab) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat)
    (x y : SmtTerm) : Bool :=
  dTrueM T K prem fuel (.not (.eq x y)) ||
  dTrueM T K prem fuel (.not (.eq y x)) ||
  (K.any (fun p => match asNeqLit? p with
    | some (a, b) =>
      (sameTermM T K prem fuel x a && sameTermM T K prem fuel y b) ||
      (sameTermM T K prem fuel x b && sameTermM T K prem fuel y a)
    | none => false)) ||
  (conjuncts prem).any fun q => match asNeqLit? (q, true) with
    | some (a, b) =>
      (sameTermM T K prem fuel x a && sameTermM T K prem fuel y b) ||
      (sameTermM T K prem fuel x b && sameTermM T K prem fuel y a)
    | none => false

/-- `boolFromTermC`, with the clauses and the steps in tables. -/
def boolFromTermM (T : StepTab) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat)
    (q : SmtTerm) : Bool :=
  dTrueM T K prem fuel q ||
  (match asEq q with
   | some (x, y) => sameTermM T K prem fuel x y
   | none => false) ||
  (match asNeqLit? (q, true) with
   | some (x, y) => decide (__smtx_typeof q = SmtType.Bool) && sameNeqM T K prem fuel x y
   | none => false)

/-- `witConcC`, with the clauses and the steps in tables. -/
def witConcM (T : StepTab) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat)
    (wcConc concl : SmtTerm) : Bool :=
  decide (__smtx_typeof concl = SmtType.Bool) &&
  (disjuncts wcConc).all fun d1 =>
    let Kd := (conjuncts d1).map (·, true) ++ K
    dTrueM T Kd prem fuel concl ||
    contraM T Kd prem fuel ||
    (disjuncts concl).any fun d2 =>
      (conjuncts d2).all fun c2 => boolFromTermM T Kd prem fuel c2

theorem and_left {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true_iff.mp h).1

theorem mem_keys {c d a b : SmtTerm}
    (h : (decide (c = a) || decide (d = a) || decide (c = b) || decide (d = b)) = true) :
    a ∈ [c, d] ∨ b ∈ [c, d] := by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> simp

theorem dM_eq {T : StepTab} {B : List SmtTerm} {F : List CStep} (h : T.Ok B F) (prem : SmtTerm) : ∀ n,
    (∀ K u, dTrueM T K prem n u = dTrueC B F K prem n u) ∧
    (∀ K u, dFalseM T K prem n u = dFalseC B F K prem n u) ∧
    (∀ K sa sb a b, sameM T K prem sa sb n a b = sameC B F K prem sa sb n a b)
  | 0 => ⟨fun _ _ => by simp [dTrueM, dTrueC], fun _ _ => by simp [dFalseM, dFalseC],
      fun _ _ _ _ _ => by simp [sameM, sameC]⟩
  | n + 1 => by
    obtain ⟨ihT, ihF, ihS⟩ := dM_eq h prem n
    have hk : ∀ {c u : SmtTerm} (l : List SmtTerm), decide (c = u) = true → u ∈ c :: l := fun l e =>
      of_decide_eq_true e ▸ List.mem_cons_self
    refine ⟨fun K u => ?_, fun K u => ?_, fun K sa sb a b => ?_⟩
    · simp only [dTrueM, dTrueC, ihT, ihF, ihS, h.has]
      rw [h.any_at]
      · rfl
      · intro st hs
        cases st with
        | define c d => exact hk _ (and_left hs)
        | defineGuarded c g d => exact hk _ (and_left (and_left hs))
        | defineGuardedR c g d => exact hk _ (and_left (and_left hs))
        | root c => exact hk _ hs
        | enables c bs => exact hk _ (and_left hs)
        | other => cases hs
    · simp only [dFalseM, dFalseC, ihT, ihF]
      rw [h.any_at]
      · rfl
      · intro st hs
        cases st with
        | define c d => exact hk _ (and_left hs)
        | defineGuarded c g d => exact hk _ (and_left (and_left hs))
        | defineGuardedR c g d => exact hk _ (and_left (and_left hs))
        | root c => cases hs
        | enables c bs => cases hs
        | other => cases hs
    · simp only [sameM, sameC, ihT, ihS, h.hasEq, h.base]
      rw [h.any_at₂]
      · rfl
      · intro st hs
        cases st with
        | define c d => exact mem_keys (and_left (and_left (and_left hs)))
        | defineGuarded c g d => exact mem_keys (and_left (and_left (and_left (and_left hs))))
        | defineGuardedR c g d => exact mem_keys (and_left (and_left (and_left (and_left hs))))
        | root c => cases hs
        | enables c bs => cases hs
        | other => cases hs

section
variable {T : StepTab} {B : List SmtTerm} {F : List CStep} (h : T.Ok B F) (K : List (SmtTerm × Bool))
  (prem : SmtTerm) (n : Nat)
include h

theorem dTrueM_eq (u : SmtTerm) : dTrueM T K prem n u = dTrueC B F K prem n u :=
  (dM_eq h prem n).1 K u

theorem dFalseM_eq (u : SmtTerm) : dFalseM T K prem n u = dFalseC B F K prem n u :=
  (dM_eq h prem n).2.1 K u

theorem sameTermM_eq (a b : SmtTerm) : sameTermM T K prem n a b = sameTermC B F K prem n a b :=
  (dM_eq h prem n).2.2 K [] [] a b

theorem contraM_eq : contraM T K prem n = contraC B F K prem n := by
  simp only [contraM, contraC, dTrueM_eq h, dFalseM_eq h, sameTermM_eq h, h.base]
  rfl

theorem sameNeqM_eq (x y : SmtTerm) : sameNeqM T K prem n x y = sameNeqC B F K prem n x y := by
  simp only [sameNeqM, sameNeqC, dTrueM_eq h, sameTermM_eq h]
  rfl

theorem boolFromTermM_eq : boolFromTermM T K prem n = boolFromTermC B F K prem n := by
  funext q
  simp only [boolFromTermM, boolFromTermC, dTrueM_eq h, sameTermM_eq h, sameNeqM_eq h]
  rfl

theorem witConcM_eq (w c : SmtTerm) : witConcM T K prem n w c = witConcC B F K prem n w c := by
  simp only [witConcM, witConcC, dTrueM_eq h, contraM_eq h, boolFromTermM_eq h]

end

/-- `dispatchedBP`, with the clauses and the steps in tables. -/
def dispatchedBM (T : StepTab) (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asNot prem, asNot conc with
    | some rest, some b =>
      let K := c.p.under prem
      let fuel := r.fresh.length + 4
      dTrueM T K prem fuel rest ||
      dFalseM T K prem fuel b ||
      contraM T K prem fuel
    | _, _ => false
  | none => false

/-- `sameLambdaBP`, with the clauses and the steps in tables. -/
def sameLambdaBM (T : StepTab) (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asEq conc with
    | some (lhs, rhs) =>
      let K := c.p.under prem
      let fuel := r.fresh.length + 4
      contraM T K prem fuel || sameTermM T K prem fuel lhs rhs
    | none => false
  | none =>
    match asEq φ with
    | some (lhs, rhs) =>
      let prem := SmtTerm.Boolean true
      let K := c.p.under prem
      let fuel := r.fresh.length + 4
      contraM T K prem fuel || sameTermM T K prem fuel lhs rhs
    | none => false

/-- `witnessBP`, with the clauses and the steps in tables. -/
def witnessBM (T : StepTab) (c : RuleCtx) (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  let (prem, concl) := match asImp φ with
    | some pc => pc
    | none => (SmtTerm.Boolean true, φ)
  let K := c.p.under prem
  let fuel := r.fresh.length + 4
  contraM T K prem fuel ||
  dTrueM T K prem fuel concl ||
  c.X.any fun wc =>
    match asImp wc with
    | some (wcPrem, wcConc) =>
      decide (__smtx_typeof wcPrem = SmtType.Bool) &&
      (conjuncts wcPrem).all (boolFromTermM T K prem fuel) &&
      witConcM T K prem fuel wcConc concl
    | none => witConcM T K prem fuel wc concl

theorem dispatchedBM_eq (c : RuleCtx) (r : TermSteps) (t : Term) :
    dispatchedBM (stepTab c.B c.F) c r t = dispatchedBP c r t := by
  have h := stepTab_ok c.B c.F
  simp only [dispatchedBP, dispatchedBM, dTrueM_eq h, dFalseM_eq h, contraM_eq h]
  rfl

theorem sameLambdaBM_eq (c : RuleCtx) (r : TermSteps) (t : Term) :
    sameLambdaBM (stepTab c.B c.F) c r t = sameLambdaBP c r t := by
  have h := stepTab_ok c.B c.F
  simp only [sameLambdaBP, sameLambdaBM, contraM_eq h, sameTermM_eq h]
  rfl

theorem witnessBM_eq (c : RuleCtx) (r : TermSteps) (t : Term) :
    witnessBM (stepTab c.B c.F) c r t = witnessBP c r t := by
  have h := stepTab_ok c.B c.F
  simp only [witnessBP, witnessBM, dTrueM_eq h, contraM_eq h, boolFromTermM_eq h, witConcM_eq h]
  rfl

end Inox.Rules
