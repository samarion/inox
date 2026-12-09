/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Check
import Inox.Bridge.Props
import Inox.PropRead
import Inox.FnEq

/-!
# The lowering of the propositions of the input

Where the input compares functions by their values, its constraints are propositions
(`Inox.PropRead`): extensional equalities of function values (`ExtEquals`) under the
propositional connectives, over Boolean expressions. The query compares the function values by
the integers of the model (`QH`, `Inox/Bridge/Props.lean`). `plowP` checks that a proposition is
lowered to an expression of the query that holds in that reading where the proposition holds,
and `plowN` that it is lowered to one that doesn't hold where the proposition doesn't: an
extensional equality of two variables of kinds of function values is lowered to the equality of
the expressions that the variables are lowered to, the connectives to the Boolean connectives,
and the Boolean expressions as `lowersCheck` lowers them. `plow_sound` shows it, given that the
lowering of Boolean expressions is sound (`LowOk`) and that the integers of the lowered function
values are equal exactly where the function values are extensionally equal (`ExtOk`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge
open Inox.PropRead (isPropE)

set_option linter.unusedSectionVars false

/-- The kinds of function values. -/
def fnKind : LK → Bool
  | .fn _ _ => true
  | .code _ => true
  | _ => false

/-- The kind of function values that `a` is lowered to as `a'`: that of the variable `a`, or of
the closures of the lambda `a` that the query names by the constant `a'`. -/
def fnKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Expr → Option LK
  | .Variable x, _ => (Γ x).map Prod.snd
  | .Lambda _ _, .FunctionInvocation c _ [] => (S.lams c).map fun (_, _, h, m, _) => .fn h m
  | _, _ => none

/-- Whether the extensional equality of `a` and `b` is lowered to the equality of `a'` and `b'`:
both are lowered at the same kind of function values. -/
def extLow (S : LSig) (Γ : Id → Option (Expr × LK)) (Fk : LK → Bool) (a b a' b' : Expr) : Bool :=
  match fnKindOf S Γ a a', fnKindOf S Γ b b' with
  | some k, some k' =>
    Fk k && LK.eqB k k' && lowersCheck S 1000 Γ a a' k && lowersCheck S 1000 Γ b b' k
  | _, _ => false

/-- Kinds of function values whose integers can be compared: closures of distinct functions, or
codes of the same dispatcher. -/
def extCompat : LK → LK → Bool
  | .fn _ _, .fn _ _ => true
  | k, k' => LK.eqB k k'

/-- Whether the extensional equality of `a` and `b`, where it doesn't hold, is lowered to the
equality of `a'` and `b'`: each is lowered at a kind of function values of its own. Function values
of distinct kinds call distinct functions, so their integers differ. -/
def extLowN (S : LSig) (Γ : Id → Option (Expr × LK)) (Fk : LK → Bool) (a b a' b' : Expr) :
    Bool :=
  match fnKindOf S Γ a a', fnKindOf S Γ b b' with
  | some k, some k' =>
    Fk k && Fk k' && extCompat k k' && lowersCheck S 1000 Γ a a' k && lowersCheck S 1000 Γ b b' k'
  | _, _ => false

/-- The expressions of the query that a proposition is lowered to whose values follow from the
reading `QH` where they have no equality of function values: negations, conjunctions where they
are positive, and the other expressions. -/
def evalShape : Bool → Expr → Bool
  | pos, .Not a => evalShape (!pos) a
  | pos, .And es => pos && es.attach.all fun ⟨e, _⟩ => evalShape pos e
  | _, .Implies _ _ => false
  | _, _ => true

mutual
/-- Whether the proposition `p` is lowered to `p'`, which holds where `p` holds. -/
def plowP (S : LSig) (Γ : Id → Option (Expr × LK)) (H : Expr → Expr → Bool) (Fk : LK → Bool) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, .ExtEquals a b, .Equals a' b' => extLow S Γ Fk a b a' b'
  | n + 1, .PropNot p, .Not p' => plowN S Γ H Fk n p p'
  | n + 1, .PropAnd ps, .And ps' => plowPs S Γ H Fk n ps ps'
  | n + 1, .PropImplies l r, .Implies l' r' => plowN S Γ H Fk n l l' && plowP S Γ H Fk n r r'
  | _ + 1, e, e' => !isPropE e && (H e e' || lowersCheck S 1000 Γ e e' .any)
/-- `plowP` of each proposition. -/
def plowPs (S : LSig) (Γ : Id → Option (Expr × LK)) (H : Expr → Expr → Bool) (Fk : LK → Bool) : Nat → List Expr → List Expr → Bool
  | n, p :: ps, p' :: ps' => plowP S Γ H Fk n p p' && plowPs S Γ H Fk n ps ps'
  | _, [], [] => true
  | _, _, _ => false
/-- Whether the proposition `p` is lowered to `p'`, which doesn't hold where `p` doesn't. -/
def plowN (S : LSig) (Γ : Id → Option (Expr × LK)) (H : Expr → Expr → Bool) (Fk : LK → Bool) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, .ExtEquals a b, .Equals a' b' => extLowN S Γ Fk a b a' b'
  | n + 1, .PropNot p, .Not p' => plowP S Γ H Fk n p p'
  | n + 1, .PropAnd ps, .And ps' => plowNs S Γ H Fk n ps ps'
  | _, _, _ => false
/-- `plowN` of each proposition. -/
def plowNs (S : LSig) (Γ : Id → Option (Expr × LK)) (H : Expr → Expr → Bool) (Fk : LK → Bool) : Nat → List Expr → List Expr → Bool
  | n, p :: ps, p' :: ps' => plowN S Γ H Fk n p p' && plowNs S Γ H Fk n ps ps'
  | _, [], [] => true
  | _, _, _ => false
end



section Sound
open Inox.Bridge (QH QF arrowTyB)

variable [FunTyping] [FunCodes]

theorem eval_propV {O : Oracle} {P : Program} {n : Int} {env : Env} {e : Expr}
    (he : match e with
      | .PropNot _ | .PropAnd _ | .PropImplies _ _ | .ExtEquals _ _ => True
      | _ => False) :
    eval O P n env e = .Ok (.PropV e env) := by
  cases e <;> simp only at he <;> rw [eval]

/-- A proposition of the connectives that `plowP` reads holds where its reading holds. -/
theorem holds_propV {O : Oracle} {P : Program} (hO : O.Sound) {env : Env} {e : Expr}
    (he : match e with
      | .PropNot _ | .PropAnd _ | .PropImplies _ _ | .ExtEquals _ _ => True
      | _ => False) :
    O.holds P env e = O.prop_holds P env e := by
  rw [hO.holds]
  by_cases h : O.prop_holds P env e = true
  · simp only [h, decide_eq_true_eq]
    exact ⟨0, .PropV e env, by simp [eval_propV he, value_holds, h]⟩
  · simp only [Bool.not_eq_true] at h
    simp only [h, decide_eq_false_iff_not, not_exists]
    intro n v
    simp [eval_propV he]
    intro hv; subst hv; simp [value_holds, h]

end Sound
/-- The cases of `plowP` at positive fuel. -/
theorem plowP_succ {S : LSig} {Γ : Id → Option (Expr × LK)} {H : Expr → Expr → Bool} {Fk : LK → Bool} {n : Nat}
    {p p' : Expr} (h : plowP S Γ H Fk (n + 1) p p' = true) :
    (∃ a b a' b', p = .ExtEquals a b ∧ p' = .Equals a' b' ∧ extLow S Γ Fk a b a' b' = true) ∨
    (∃ a a', p = .PropNot a ∧ p' = .Not a' ∧ plowN S Γ H Fk n a a' = true) ∨
    (∃ ps ps', p = .PropAnd ps ∧ p' = .And ps' ∧ plowPs S Γ H Fk n ps ps' = true) ∨
    (∃ l r l' r', p = .PropImplies l r ∧ p' = .Implies l' r' ∧ plowN S Γ H Fk n l l' = true ∧
      plowP S Γ H Fk n r r' = true) ∨
    (isPropE p = false ∧ (H p p' || lowersCheck S 1000 Γ p p' .any) = true) := by
  unfold plowP at h
  split at h <;> simp_all

/-- The cases of `plowN` at positive fuel. -/
theorem plowN_succ {S : LSig} {Γ : Id → Option (Expr × LK)} {H : Expr → Expr → Bool} {Fk : LK → Bool} {n : Nat}
    {p p' : Expr} (h : plowN S Γ H Fk (n + 1) p p' = true) :
    (∃ a b a' b', p = .ExtEquals a b ∧ p' = .Equals a' b' ∧ extLowN S Γ Fk a b a' b' = true) ∨
    (∃ a a', p = .PropNot a ∧ p' = .Not a' ∧ plowP S Γ H Fk n a a' = true) ∨
    (∃ ps ps', p = .PropAnd ps ∧ p' = .And ps' ∧ plowNs S Γ H Fk n ps ps' = true) := by
  unfold plowN at h
  split at h <;> simp_all

section Plow
open Inox.Bridge (QH QF arrowTyB hasFnEq)
variable [FunTyping] [FunCodes]

theorem hasFnEq_and {D : List Data} {Sq : List Sig} {Γq : List (Id × Ty)} {es : List Expr}
    (h : hasFnEq D Sq Γq (.And es) = false) : ∀ e ∈ es, hasFnEq D Sq Γq e = false := by
  intro e he
  simp only [hasFnEq, List.any_eq_false] at h
  exact Bool.eq_false_iff.mpr (h ⟨e, he⟩ (List.mem_attach _ _))

theorem evalShape_and {es : List Expr} (h : evalShape true (.And es) = true) :
    ∀ e ∈ es, evalShape true e = true := by
  intro e he
  simp only [evalShape, Bool.true_and, List.all_eq_true] at h
  exact h ⟨e, he⟩ (List.mem_attach _ _)

theorem feval_not_ok {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} {a : Expr}
    {b : Bool} (h : feval G O P m env a = .Ok (.BoolV b)) :
    feval G O P m env (.Not a) = .Ok (.BoolV (!b)) := by
  rw [feval]; simp only [feval_bool, h]

theorem feval_and_all {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval G O P fuel env e = .Ok (.BoolV true)) →
      feval_and G O P fuel env es = .Ok (.BoolV true)
  | [], _ => by rw [feval_and]
  | e :: es, h => by
    rw [feval_and]
    simp only [feval_bool, h e List.mem_cons_self, dite_true]
    exact feval_and_all fun e' he => h e' (List.mem_cons_of_mem _ he)

variable {O : Oracle} {P : Program} {env : Env} {G : Graph} {Pq : Program} {D : List Data}
  {Sq : List Sig} {Γq : List (Id × Ty)} {env' : Env}
  {S : LSig} {Γ : Id → Option (Expr × LK)} {H : Expr → Expr → Bool} {Fk : LK → Bool}
  {Rel : LK → Value → Value → Prop}

variable (G O Pq D Sq Γq env') in
/-- The expression `p'` of the query holds at the fuel `m`, and is true where it has no equality
of function values and its value follows from the reading. -/
def PH (m : Int) (p' : Expr) : Prop :=
  QH G O Pq D Sq m Γq env' p' ∧ (hasFnEq D Sq Γq p' = false → evalShape true p' = true →
    feval G O Pq m env' p' = .Ok (.BoolV true))

variable (G O Pq D Sq Γq env') in
/-- The expression `p'` of the query doesn't hold, as `PH`. -/
def NF (m : Int) (p' : Expr) : Prop :=
  QF G O Pq D Sq m Γq env' p' ∧ (hasFnEq D Sq Γq p' = false → evalShape false p' = true →
    feval G O Pq m env' p' = .Ok (.BoolV false))

variable (hO : O.Sound)
  -- the lowering of function values relates their values
  (hL : ∀ e e' k, Fk k = true → lowersCheck S 1000 Γ e e' k = true → ∀ n v,
    eval O P n env e = .Ok v →
      ∃ v', Rel k v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
  -- Boolean expressions that hold are lowered to expressions that are true
  (hB : ∀ e e', (H e e' || lowersCheck S 1000 Γ e e' .any) = true → isPropE e = false →
    O.holds P env e = true →
      ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok (.BoolV true))
  -- the operands of extensional equalities evaluate
  (hEv : ∀ a a' k, fnKindOf S Γ a a' = some k → ∃ n v, eval O P n env a = .Ok v)
  -- function values of one kind that are extensionally equal are lowered to an equality that
  -- holds
  (hEqP : ∀ k v w v' w' a' b' m, Fk k = true → Rel k v v' → Rel k w w' →
    O.ext_equal P v w = true → feval G O Pq m env' a' = .Ok v' →
    feval G O Pq m env' b' = .Ok w' → PH O G Pq D Sq Γq env' m (.Equals a' b'))
  -- function values that are not are lowered to one that doesn't
  (hEqN : ∀ k k' v w v' w' a' b' m, Fk k = true → Fk k' = true → extCompat k k' = true →
    Rel k v v' → Rel k' w w' → O.ext_equal P v w = false → feval G O Pq m env' a' = .Ok v' →
    feval G O Pq m env' b' = .Ok w' → NF O G Pq D Sq Γq env' m (.Equals a' b'))
include hO hL hB hEv hEqP hEqN

theorem plow_sound : ∀ n,
    (∀ p p', plowP S Γ H Fk n p p' = true → O.holds P env p = true →
      ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m p') ∧
    (∀ p p', plowN S Γ H Fk n p p' = true → O.holds P env p = false →
      ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m p') ∧
    (∀ ps ps', plowPs S Γ H Fk n ps ps' = true → all_hold O P env ps = true →
      ∃ N, ∀ m, N ≤ m → ∀ e ∈ ps', PH O G Pq D Sq Γq env' m e) ∧
    (∀ ps ps', plowNs S Γ H Fk n ps ps' = true → all_hold O P env ps = false →
      ∃ N, ∀ m, N ≤ m → ∃ e ∈ ps', NF O G Pq D Sq Γq env' m e) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun p p' h => by simp [plowP] at h, fun p p' h => by simp [plowN] at h,
      fun ps ps' h hh => ?_, fun ps ps' h hh => ?_⟩
    · induction ps generalizing ps' with
      | nil => cases ps' <;> simp [plowPs] at h ⊢
      | cons p ps _ => cases ps' <;> simp [plowPs, plowP] at h
    · induction ps generalizing ps' with
      | nil => cases ps' <;> simp [plowNs, all_hold] at h hh
      | cons p ps _ => cases ps' <;> simp [plowNs, plowN] at h
  | succ n ih =>
    obtain ⟨ihP, ihN, ihPs, ihNs⟩ := ih
    have hPs : (∀ p p', plowP S Γ H Fk (n + 1) p p' = true → O.holds P env p = true →
        ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m p') →
        ∀ ps ps', plowPs S Γ H Fk (n + 1) ps ps' = true → all_hold O P env ps = true →
          ∃ N, ∀ m, N ≤ m → ∀ e ∈ ps', PH O G Pq D Sq Γq env' m e := by
      intro hp ps
      induction ps with
      | nil => intro ps' h _; cases ps' <;> simp [plowPs] at h ⊢
      | cons p ps ihl =>
        intro ps' h hh
        cases ps' with
        | nil => simp [plowPs] at h
        | cons p' ps' =>
          simp only [plowPs, Bool.and_eq_true] at h
          simp only [all_hold, Bool.and_eq_true] at hh
          obtain ⟨N1, h1⟩ := hp p p' h.1 hh.1
          obtain ⟨N2, h2⟩ := ihl ps' h.2 hh.2
          refine ⟨max N1 N2, fun m hm e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | he
          · exact h1 m (le_trans (le_max_left _ _) hm)
          · exact h2 m (le_trans (le_max_right _ _) hm) e he
    have hNs : (∀ p p', plowN S Γ H Fk (n + 1) p p' = true → O.holds P env p = false →
        ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m p') →
        ∀ ps ps', plowNs S Γ H Fk (n + 1) ps ps' = true → all_hold O P env ps = false →
          ∃ N, ∀ m, N ≤ m → ∃ e ∈ ps', NF O G Pq D Sq Γq env' m e := by
      intro hp ps
      induction ps with
      | nil => intro ps' h hh; simp [all_hold] at hh
      | cons p ps ihl =>
        intro ps' h hh
        cases ps' with
        | nil => simp [plowNs] at h
        | cons p' ps' =>
          simp only [plowNs, Bool.and_eq_true] at h
          simp only [all_hold, Bool.and_eq_false_iff] at hh
          rcases hh with hh | hh
          · obtain ⟨N1, h1⟩ := hp p p' h.1 hh
            exact ⟨N1, fun m hm => ⟨p', List.mem_cons_self, h1 m hm⟩⟩
          · obtain ⟨N2, h2⟩ := ihl ps' h.2 hh
            exact ⟨N2, fun m hm => by
              obtain ⟨e, he, h3⟩ := h2 m hm
              exact ⟨e, List.mem_cons_of_mem _ he, h3⟩⟩
    have hP : ∀ p p', plowP S Γ H Fk (n + 1) p p' = true → O.holds P env p = true →
        ∃ N, ∀ m, N ≤ m → PH O G Pq D Sq Γq env' m p' := by
      intro p p' h hh
      rcases plowP_succ h with ⟨a, b, a', b', rfl, rfl, hq⟩ | ⟨a, a', rfl, rfl, hq⟩ |
        ⟨ps, ps', rfl, rfl, hq⟩ | ⟨l, r, l', r', rfl, rfl, hl, hr⟩ | ⟨hp, hq⟩
      · -- an extensional equality
        rw [holds_propV hO trivial, hO.prop_holds] at hh
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        obtain ⟨fuel, x, y, ⟨⟨hx, hy⟩, hxy⟩⟩ := hh
        unfold extLow at hq
        split at hq
        · next k k' hk hk' =>
          simp only [Bool.and_eq_true] at hq
          obtain ⟨⟨⟨hf, hkk⟩, ha⟩, hb⟩ := hq
          obtain ⟨x', hx', N1, h1⟩ := hL a a' k hf ha fuel x hx
          obtain ⟨y', hy', N2, h2⟩ := hL b b' k hf hb fuel y hy
          exact ⟨max N1 N2, fun m hm => hEqP k x y x' y' a' b' m hf hx' hy' hxy
            (h1 m (le_trans (le_max_left _ _) hm)) (h2 m (le_trans (le_max_right _ _) hm))⟩
        · cases hq
      · -- a negation
        rw [holds_propV hO trivial, hO.prop_holds] at hh
        simp only [Bool.not_eq_true'] at hh
        obtain ⟨N, hN⟩ := ihN a a' hq hh
        refine ⟨N, fun m hm => ⟨.not (hN m hm).1, fun h1 h2 => ?_⟩⟩
        simp only [hasFnEq] at h1
        simp only [evalShape, Bool.not_true] at h2
        simpa using feval_not_ok ((hN m hm).2 h1 h2)
      · -- a conjunction
        rw [holds_propV hO trivial, hO.prop_holds] at hh
        obtain ⟨N, hN⟩ := ihPs ps ps' hq hh
        refine ⟨N, fun m hm => ⟨.and fun e he => (hN m hm e he).1, fun h1 h2 => ?_⟩⟩
        rw [feval]
        exact feval_and_all fun e he =>
          (hN m hm e he).2 (hasFnEq_and h1 e he) (evalShape_and h2 e he)
      · -- an implication
        rw [holds_propV hO trivial, hO.prop_holds] at hh
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hh
        rcases hh with hh | hh
        · obtain ⟨N, hN⟩ := ihN l l' hl hh
          exact ⟨N, fun m hm => ⟨.impL (hN m hm).1, fun _ h2 => by simp [evalShape] at h2⟩⟩
        · obtain ⟨N, hN⟩ := ihP r r' hr hh
          exact ⟨N, fun m hm => ⟨.impR (hN m hm).1, fun _ h2 => by simp [evalShape] at h2⟩⟩
      · -- a Boolean expression
        obtain ⟨N, hN⟩ := hB _ _ hq hp hh
        exact ⟨N, fun m hm => ⟨.bool (hN m hm), fun _ _ => hN m hm⟩⟩
    have hN : ∀ p p', plowN S Γ H Fk (n + 1) p p' = true → O.holds P env p = false →
        ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m p' := by
      intro p p' h hh
      rcases plowN_succ h with ⟨a, b, a', b', rfl, rfl, hq⟩ | ⟨a, a', rfl, rfl, hq⟩ |
        ⟨ps, ps', rfl, rfl, hq⟩
      · -- an extensional equality that doesn't hold
        unfold extLowN at hq
        split at hq
        · next k k' hk hk' =>
          simp only [Bool.and_eq_true] at hq
          obtain ⟨⟨⟨⟨hf, hf'⟩, hc⟩, ha⟩, hb⟩ := hq
          obtain ⟨n1, x, hx⟩ := hEv a a' k hk
          obtain ⟨n2, y, hy⟩ := hEv b b' k' hk'
          have hx2 := (Inox.Bridge.eval_mono_all hO (le_max_left n1 n2) a env).ok hx
          have hy2 := (Inox.Bridge.eval_mono_all hO (le_max_right n1 n2) b env).ok hy
          have hxy : O.ext_equal P x y = false := by
            rw [holds_propV hO trivial, hO.prop_holds] at hh
            simp only [decide_eq_false_iff_not, not_exists, Bool.and_eq_true,
              decide_eq_true_eq] at hh
            cases hxy : O.ext_equal P x y with
            | false => rfl
            | true => exact absurd ⟨⟨hx2, hy2⟩, hxy⟩ (hh (max n1 n2) x y)
          obtain ⟨x', hx', N1, h1⟩ := hL a a' k hf ha _ x hx
          obtain ⟨y', hy', N2, h2⟩ := hL b b' k' hf' hb _ y hy
          exact ⟨max N1 N2, fun m hm => hEqN k k' x y x' y' a' b' m hf hf' hc hx' hy' hxy
            (h1 m (le_trans (le_max_left _ _) hm)) (h2 m (le_trans (le_max_right _ _) hm))⟩
        · cases hq
      · -- a negation
        rw [holds_propV hO trivial, hO.prop_holds] at hh
        simp only [Bool.not_eq_false'] at hh
        obtain ⟨N, hN⟩ := ihP a a' hq hh
        refine ⟨N, fun m hm => ⟨.not (hN m hm).1, fun h1 h2 => ?_⟩⟩
        simp only [hasFnEq] at h1
        simp only [evalShape, Bool.not_false] at h2
        simpa using feval_not_ok ((hN m hm).2 h1 h2)
      · -- a conjunction
        rw [holds_propV hO trivial, hO.prop_holds] at hh
        obtain ⟨N, hN⟩ := ihNs ps ps' hq hh
        exact ⟨N, fun m hm => by
          obtain ⟨e, he, h3⟩ := hN m hm
          exact ⟨.and he h3.1, fun _ h2 => by simp [evalShape] at h2⟩⟩
    exact ⟨hP, hN, hPs hP, hNs hN⟩

end Plow

end Inox.Joined
