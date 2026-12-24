/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.LamBodies
public import Inox.Joined.LamBeta
public import Inox.Joined.LamTR
public import Inox.Joined.Names
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The bodies of lambdas that Inox simplified

Inox simplifies the bodies of the functions and the constraints of the input before it unfolds them,
with the steps that the certificate gives. A lambda of the query is then the simplified one, whose
body is not that of the input: `m + a + a` is `(+ m a a)`. `simpBodies` are the bodies that the
steps make of that of a lambda of the input, each step where it holds.

The lambdas with the two bodies are different closures. Wherever the application of the first has a
value, that of the second has it too (`runTo_of_simpBodies`), up to the bodies of the function
values in it, which a value of a type of `stepResTy` doesn't have (`ext_stepResTy`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Closures Inox.Lowered

/-! ## The steps in the body of a lambda -/

/-- The operand of `e` at the position `i`, also those that `subAt` doesn't give. -/
def operandAt (i : Nat) (e : Expr) : Option Expr :=
  (subAt [i] e).orElse fun _ => match i, e with
    | i + 1, .FunctionInvocation _ _ es | i + 2, .Application _ es | i + 1, .Tuple es
    | i + 1, .PropAnd es | i + 1, .PropOr es => es[i]?
    | 1, .PropNot a | 1, .TupleSelect a _ | 1, .PropImplies a _ | 1, .PropEquals a _
    | 1, .ExtEquals a _ | 1, .PropAssume a _ | 1, .PropIf a _ _ => some a
    | 2, .PropImplies _ a | 2, .PropEquals _ a | 2, .ExtEquals _ a | 2, .PropAssume _ a
    | 2, .PropIf _ a _ | 3, .PropIf _ _ a => some a
    | _, _ => none

/-- The position in `letsE ds b` that the position `p` of `e` is, if it is in the body `b` of a
lambda of the parameters `ps` or in the value of a variable of `ds`: `ks` are the variables of `ds`,
and `acc` is the position so far. -/
def relPos (ks ps : List Id) : List Nat → Expr → Option (List Nat) → Option (List Nat)
  | [], _, acc => acc
  | i :: p, e, acc =>
    match e with
    | .Lambda ps' b =>
      if i != 2 then acc
      else if param_ids ps' == ps then some (List.replicate ks.length 2 ++ p)
      else relPos ks ps p b acc
    | .Let x v b => match i, p with
      | 2, p => relPos ks ps p b acc
      | 1, 0 :: 1 :: p' => relPos ks ps p' v (match ks.idxOf? x with
        | some n => some (List.replicate n 2 ++ 1 :: 0 :: 1 :: p')
        | none => acc)
      | _, _ => acc
    | e => match operandAt i e with
      | some e' => relPos ks ps p e' acc
      | none => acc
termination_by p => p.length

/-- `e` after the step `s`, if it holds, with the same value (`rewriteAt`), or, where `x`, with one
that is the same up to the bodies of the function values in it. -/
def lamBodyStep (R : InputRead) (x : Bool) (e : Expr) (s : Step) : Expr :=
  ((if x then stepV R.ctors R.sorts R.funs R.extEq s [] s.pos e
    else rewriteAt (fun Fs t => if ruleCheck R.ctors R.sorts s.rule Fs t s.result ||
        Inox.Steps.stepCheck s.rule Fs t s.result then some s.result else none)
      (fun Fs t t' => revCheck R.ctors R.sorts s.rule Fs t t') [] s.pos e)).getD e

/-- `e` after the step `s`, if it holds and also fails exactly where `e` does (`revCheck`). -/
def lamBodyStepRev (R : InputRead) (e : Expr) (s : Step) : Expr :=
  (rewriteAt (fun Fs t => if (ruleCheck R.ctors R.sorts s.rule Fs t s.result ||
        Inox.Steps.stepCheck s.rule Fs t s.result) &&
        revCheck R.ctors R.sorts s.rule Fs t s.result then some s.result else none)
    (fun Fs t t' => revCheck R.ctors R.sorts s.rule Fs t t') [] s.pos e).getD e

/-- The body `b`, under the lets of the variables `ks`, of a lambda of the parameters `ps` in `e`
after the steps `ss` of the simplification of `e`, each of which `step` takes. -/
def lamBodySteps (R : InputRead) (step : Expr → Step → Expr) (ks ps : List Id) :
    List Step → Expr → Expr → Expr
  | [], _, b => b
  | s0 :: ss, e, b =>
    let s := renameStep e s0
    lamBodySteps R step ks ps ss
      ((stepXC R.ctors R.sorts R.funs R.extEq R.total R.ctx [] e s0).getD e)
      (match relPos ks ps s.pos e none with
        | some p => step b { s with pos := p }
        | none => b)

/-- The types whose values, where they are the same up to the bodies of function values, are the
same. -/
def stepResTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ => true
  | _ => false

/-- The bodies that the steps of the simplifications of the input, each of which `step` takes, make
of the body `b`, under the lets of the variables `ks`, of a lambda of the parameters `ps`. -/
def simpBodies (R : InputRead) (step : Expr → Step → Expr) (ks : List Id) (ps : List Param)
    (b : Expr) : List Expr :=
  (R.simps.filter fun (e, _) =>
    (param_ids ps).all fun x => (binders 1000 e).any (·.1 == x)).map fun (e, ss) =>
      lamBodySteps R step ks (param_ids ps) ss e b

/-- The functions that `e` calls, to the depth `n`. -/
def calleesIn : Nat → Expr → List Id
  | 0, _ => []
  | n + 1, e =>
    let all (es : List Expr) : List Id := es.flatMap (calleesIn n)
    match e with
    | .FunctionInvocation f _ es => f :: all es
    | .Let _ a b => all [a, b]
    | .Application f es => all (f :: es)
    | .ADT _ _ es => all es
    | .IsConstructor a _ | .ADTSelector a _ => calleesIn n a
    | e => match collKids e with
      | some (_, es) => all es
      | none => []

/-- The lambdas that are operations, which the body `q` of the query applies: those that `L` has of
the functions that `q` calls. -/
def opLams (L : Link) (q : Expr) : List (Expr → Option Expr) :=
  if L.lf.isEmpty then [] else (calleesIn 1000 q).eraseDups.filterMap fun c =>
    (L.lf.lookup c).bind fun (ps, a, _) => if (opArgs a).isSome then some (asApplied ps a) else none

/-- The bodies `bs`, and those with the operations that the body `q` of the query applies as lambdas
as such applications (`applyOps`). -/
def opBodies (L : Link) (q : Expr) (bs : List Expr) : List Expr :=
  let ms := opLams L q
  if ms.isEmpty then bs else bs ++ bs.map (applyOps ms 100)

/-! The steps don't read the interpretations of the uninterpreted functions. -/

theorem lamBodySteps_interps (R : InputRead) (is : List Interpretation) {step : Expr → Step → Expr}
    {ks ps : List Id} : ∀ (ss : List Step) (e b : Expr),
      lamBodySteps { R with interps := is } step ks ps ss e b = lamBodySteps R step ks ps ss e b
  | [], _, _ => rfl
  | _ :: ss, _, _ => lamBodySteps_interps R is ss _ _

theorem simpBodies_interps (R : InputRead) (is : List Interpretation) (x : Bool) :
    simpBodies { R with interps := is } (lamBodyStep { R with interps := is } x) =
      simpBodies R (lamBodyStep R x) := by
  funext ks ps b
  simp only [simpBodies, lamBodySteps_interps]
  rfl

theorem simpBodiesRev_interps (R : InputRead) (is : List Interpretation) :
    simpBodies { R with interps := is } (lamBodyStepRev { R with interps := is }) =
      simpBodies R (lamBodyStepRev R) := by
  funext ks ps b
  simp only [simpBodies, lamBodySteps_interps]
  rfl

/-! ## The values of the simplified body -/

/-- Wherever `b` has a value, `b'` has it too, or, where `x`, one that is the same up to the bodies
of function values. -/
def RunTo (O : Oracle) (P : Program) (x : Bool) (b b' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (v : Value), feval noGraph O P fuel env b = .Ok v →
    ∃ m v', feval noGraph O P m env b' = .Ok v' ∧ (v' = v ∨ x = true ∧ Ext O P false v v')

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program}

theorem runTo_refl {x : Bool} {b : Expr} : RunTo O P x b b :=
  fun n _ v h => ⟨n, v, h, .inl rfl⟩

theorem runTo_trans {x : Bool} {a b c : Expr} (h1 : RunTo O P x a b) (h2 : RunTo O P x b c) :
    RunTo O P x a c := by
  intro fuel env v h
  obtain ⟨m, v1, hv1, e1⟩ := h1 fuel env v h
  obtain ⟨k, v2, hv2, e2⟩ := h2 m env v1 hv1
  refine ⟨k, v2, hv2, ?_⟩
  rcases e1 with rfl | ⟨hx, e1⟩
  · exact e2
  · rcases e2 with rfl | ⟨-, e2⟩
    · exact .inr ⟨hx, e1⟩
    · exact .inr ⟨hx, ext_trans e1 e2⟩

theorem lamBodyStep_runTo (hO : O.Sound) {R : InputRead} (hTW : O.Answered)
    (x : Bool) (e : Expr) (s : Step) : RunTo O R.program x e (lamBodyStep R x e s) := by
  unfold lamBodyStep
  split
  · cases h : stepV R.ctors R.sorts R.funs R.extEq s [] s.pos e with
    | none => exact runTo_refl
    | some e1 =>
      intro fuel env v hv
      obtain ⟨v', hv', hx⟩ := stepV_refines (P := R.program) hO hTW rfl
        (by intro h; simp [funEq, InputRead.program, h]) s [] s.pos e e1 h fuel env v (by simp) hv
      exact ⟨fuel, v', hv', .inr ⟨by assumption, hx⟩⟩
  · generalize h : rewriteAt _ _ _ _ _ = o
    cases o with
    | none => exact runTo_refl
    | some e1 =>
      intro fuel env v hv
      refine ⟨fuel, v, rewriteAt_refines (P := R.program) hO Inox.FLocal.asmC_local ?_ ?_ [] s.pos e e1 h fuel env v (by simp)
        hv, .inl rfl⟩
      · intro Fs t t' ht
        split at ht
        · next hc =>
          cases ht
          rcases Bool.or_eq_true_iff.mp hc with hc | hc
          · exact ruleCheck_refines hO ⟨_, _, _, _, rfl⟩ hc
          · exact Inox.Steps.stepCheck_refines hO Inox.FLocal.asmC_local hc
        · cases ht
      · intro Fs t t' ht hq
        split at ht
        · next hc =>
          cases ht
          refine revCheck_equiv (P := R.program) rfl ?_ hq
          rcases Bool.or_eq_true_iff.mp hc with hc | hc
          · exact ruleCheck_refines hO ⟨_, _, _, _, rfl⟩ hc
          · exact Inox.Steps.stepCheck_refines hO Inox.FLocal.asmC_local hc
        · cases ht

theorem lamBodyStepRev_runTo (hO : O.Sound) {R : InputRead} (e : Expr) (s : Step) :
    RunTo O R.program false (lamBodyStepRev R e s) e := by
  unfold lamBodyStepRev
  generalize h : rewriteAt _ _ _ _ _ = o
  cases o with
  | none => exact runTo_refl
  | some e1 =>
    intro fuel env v hv
    refine ⟨fuel, v, ?_, .inl rfl⟩
    refine (rewriteAt_equiv (P := R.program) hO Inox.FLocal.asmC_local ?_ [] s.pos e e1 h fuel env (by simp)).trans hv
    intro Fs t t' ht
    split at ht
    · next hc =>
      cases ht
      rw [Bool.and_eq_true] at hc
      refine revCheck_equiv (P := R.program) rfl ?_ hc.2
      rcases Bool.or_eq_true_iff.mp hc.1 with hc | hc
      · exact ruleCheck_refines hO ⟨_, _, _, _, rfl⟩ hc
      · exact Inox.Steps.stepCheck_refines hO Inox.FLocal.asmC_local hc
    · cases ht

/-- What each step keeps, the steps of the simplification keep. -/
theorem lamBodySteps_ind {R : InputRead} {step : Expr → Step → Expr} {Q : Expr → Expr → Prop}
    (h0 : ∀ e, Q e e) (ht : ∀ {a b c}, Q a b → Q b c → Q a c) (hs : ∀ e s, Q e (step e s))
    {ks ps : List Id} : ∀ (ss : List Step) (e b : Expr), Q b (lamBodySteps R step ks ps ss e b)
  | [], _, _ => h0 _
  | s0 :: ss, e, b => by
    refine ht ?_ (lamBodySteps_ind h0 ht hs ss _ _)
    split
    · exact hs b _
    · exact h0 _

/-- **The steps of the simplification keep the values of the body of a lambda.** -/
theorem runTo_of_simpBodies (hO : O.Sound) {R : InputRead} (hTW : O.Answered)
    {x : Bool} {ks : List Id} {ps : List Param} {b b' : Expr}
    (h : b' ∈ simpBodies R (lamBodyStep R x) ks ps b) : RunTo O R.program x b b' := by
  obtain ⟨⟨e, ss⟩, -, rfl⟩ := List.mem_map.mp h
  exact lamBodySteps_ind (fun _ => runTo_refl) runTo_trans (lamBodyStep_runTo hO hTW x) ss e b

/-- The body has the values of what the steps that also fail where it does make of it. -/
theorem runTo_of_simpBodiesRev (hO : O.Sound) {R : InputRead} {ks : List Id} {ps : List Param}
    {b b' : Expr} (h : b' ∈ simpBodies R (lamBodyStepRev R) ks ps b) :
    RunTo O R.program false b' b := by
  obtain ⟨⟨e, ss⟩, -, rfl⟩ := List.mem_map.mp h
  exact lamBodySteps_ind (Q := fun a b => RunTo O R.program false b a) (fun _ => runTo_refl)
    (fun h1 h2 => runTo_trans h2 h1) (lamBodyStepRev_runTo hO) ss e b

theorem runTo_weaken {x : Bool} {b b' : Expr} (h : RunTo O P false b b') : RunTo O P x b b' := by
  intro n env v hv
  obtain ⟨m, v', hv', h⟩ := h n env v hv
  exact ⟨m, v', hv', .inl (h.resolve_right (by simp))⟩

/-- The operations as applications of lambdas keep the values of the body, and the reverse. -/
theorem runTo_of_opBodies (hO : O.Sound) {L : Link} {q : Expr} {bs : List Expr} {b' : Expr}
    (h : b' ∈ opBodies L q bs) : ∃ b ∈ bs, RunTo O P false b b' ∧ RunTo O P false b' b := by
  unfold opBodies at h
  simp only at h
  split at h
  · exact ⟨b', h, runTo_refl, runTo_refl⟩
  · rcases List.mem_append.mp h with h | h
    · exact ⟨b', h, runTo_refl, runTo_refl⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      refine ⟨b, hb, fun n env v h => ?_, fun n env v h => ?_⟩
      · obtain ⟨m, hm⟩ := (applyOps_vals hO _ _).1 h
        exact ⟨m, v, hm, .inl rfl⟩
      · obtain ⟨m, hm⟩ := (applyOps_vals hO _ _).2 h
        exact ⟨m, v, hm, .inl rfl⟩

/-- Wherever an application of `w` has a value, that of `w'` has it too, or, where `x`, one that is
the same up to the bodies of function values. -/
def AppsTo (O : Oracle) (P : Program) (x : Bool) (w w' : Value) : Prop :=
  ∀ {n : Int} {as : List Value} {r : Value}, fapply noGraph O P n w as = .Ok r →
    ∃ m r', fapply noGraph O P m w' as = .Ok r' ∧ (r' = r ∨ x = true ∧ Ext O P false r r')

theorem appsTo_refl {x : Bool} {w : Value} : AppsTo O P x w w := fun h => ⟨_, _, h, .inl rfl⟩

/-- The applications of the closure of the simplified body have the values of those of the
closure of the body. -/
theorem appsTo_of_runTo (hO : O.Sound) {x : Bool} {b b' : Expr} (h : RunTo O P x b b') {ps : List Param}
    {env : Env} {w : Value} (hw : ∀ {n as r}, fapply noGraph O P n w as = .Ok r →
      ∃ m, fapply noGraph O P m (.ClosureV ps b env) as = .Ok r) :
    AppsTo O P x w (.ClosureV ps b' env) := by
  intro n as r hr
  obtain ⟨m, hr⟩ := hw hr
  obtain ⟨tys, vs⟩ := env
  rw [fapplyA] at hr
  split at hr
  · cases hr
  cases hb : bind_all (param_ids ps) as with
  | Ok bs =>
    rw [hb] at hr
    obtain ⟨k, r', hr', he⟩ := h _ _ _ hr
    refine ⟨max k 0 + 1, r', ?_, he⟩
    rw [fapplyA, dite_eq_right (by omega)]
    simp only [hb, Int.add_sub_cancel]
    exact (Inox.FMono.feval_mono_all hO (show k ≤ max k 0 by omega) _ _).ok hr'
  | _ => rw [hb] at hr; cases hr

/-- A value of a type of `stepResTy` holds no function values that a step may have changed. -/
theorem ext_stepResTy {U : Ty} (hU : stepResTy U = true) {r r' : Value} (hr : TR Ws P U r r)
    (h : Ext O P false r r') : r' = r := by
  have hb := tr_valTy_r hr
  cases h with
  | refl => rfl
  | _ => cases U <;> simp_all [stepResTy, valTy, baseV]

end

end Inox.Joined
