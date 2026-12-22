/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Steps.Table
import Inox.Lowered.Relation

/-!
# The steps of the simplifications of the definitions

Inox simplifies the body of a definition of the input before it lowers it, and the certificate
records the steps as it does those of the constraints. The program of the input keeps the
definition, and so do the theorems about it: where the definition is compared with the equation
of the query that it is lowered to, the equation is that of the body after its steps
(`bodySimp`), which stands for the body (`BodyTo`, `bodySimp_to`). At every call, the simplified
body has then the value of the definition, with the same fuel, and whatever the values of the
other functions and the truth of the quantifiers that the program decides. In a program with
partial functions it is stuck where the definition is: a step is taken there where it keeps the
result both ways (`revCheck`).

A call evaluates the body at arguments of the kinds of the parameters, so that the parameters of
primitive kinds have primitive values (`kindFacts`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- The values of the kind are primitive ones, which the equality of the semantics compares by
identity. -/
def primParam : LK → Bool
  | .int | .bool | .bv _ _ | .char | .unit | .real | .str | .sbv _ => true
  | _ => false

theorem primParam_value {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {k : LK}
    {v : Value} (hk : primParam k = true) (h : Has T Cd k v) : primValue v = true := by
  cases h <;> simp_all [primParam, primValue]

/-- The facts that the kinds `ks` of the parameters `params` give in the body of a function. -/
def kindFacts (params : List Id) (ks : List LK) : List Fact :=
  params.filterMap fun x => match (params.zip ks).lookup x with
    | some k => if primParam k then some (.prim x) else none
    | none => none

theorem bind_kind {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} :
    ∀ {params : List Id} {ks : List LK} {vs : List Value} {bs : List Binding},
      Has T Cd (.tuple ks) (.TupleV vs) → bind_all params vs = .Ok bs → ∀ {x k},
        (params.zip ks).lookup x = some k → ∃ v, lookup_var bs x = .Ok v ∧ Has T Cd k v
  | [], _, _, _, _, _, _, _, hx => by simp at hx
  | _ :: _, [], _, _, _, _, _, _, hx => by simp at hx
  | p :: ps, k :: ks, [], _, h, _, _, _, _ => by cases h
  | p :: ps, k :: ks, v :: vs, bs, h, hb, x, k2, hx => by
    cases h with
    | tupleCons hv hr =>
      rw [bind_all] at hb
      split at hb
      · next bs1 hbs1 =>
        cases hb
        by_cases hxp : x = p
        · subst hxp
          simp only [List.zip_cons_cons, List.lookup, beq_self_eq_true, Option.some.injEq] at hx
          subst hx
          exact ⟨v, by simp [lookup_var], hv⟩
        · have hne : (x == p) = false := by simpa using hxp
          obtain ⟨u, h1, h2⟩ := bind_kind hr hbs1 (x := x) (k := k2)
            (by simpa only [List.zip_cons_cons, List.lookup, hne] using hx)
          exact ⟨u, by simp [lookup_var, hxp, h1], h2⟩
      · cases hb
      · cases hb

theorem kindFacts_hold {As : Asm} {O : Oracle} {P : Program}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {params : List Id}
    {ks : List LK} {vs : List Value} {bs : List Binding} {tys : List TypeBinding}
    (h : Has T Cd (.tuple ks) (.TupleV vs)) (hb : bind_all params vs = .Ok bs) (fuel : Int) :
    ∀ f ∈ kindFacts params ks, f.Holds (A := As) O P fuel (.Env tys bs) := by
  intro f hf
  obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp hf
  split at hx
  · next k hk =>
    split at hx
    · next hp =>
      cases hx
      obtain ⟨v, hv, hkv⟩ := bind_kind h hb hk
      exact ⟨v, hv, primParam_value hp hkv⟩
    · cases hx
  · cases hx

/-- `e` after the step `s`, if it holds where the facts `Fs` do. Where `part`, the step must keep
the result both ways. -/
def bodyStep (cs : List Constructor) (ss : List ADTSort) (part : Bool) (Fs : List Fact)
    (s : Step) (e : Expr) : Option Expr :=
  let rev := fun Fs t t' => revCheck cs ss s.rule Fs t t'
  rewriteAt (fun Fs t => if (ruleCheck cs ss s.rule Fs t s.result ||
      Inox.Steps.stepCheck s.rule Fs t s.result) && (!part || rev Fs t s.result)
    then some s.result else none) rev Fs s.pos e

/-- `e` after those of its steps that hold, each where those before it that hold have been taken: a
step in the body of a lambda or of a quantifier is left out, and the ones around it are taken. -/
def bodySteps (cs : List Constructor) (ss : List ADTSort) (part : Bool) (Fs : List Fact) :
    List Step → Expr → Expr
  | [], e => e
  | s :: steps, e => bodySteps cs ss part Fs steps ((bodyStep cs ss part Fs s e).getD e)

/-- The steps of the simplification among `simps` that starts at `b`, at the positions of `b`. A
definition that assumes a contract of its result, `(let r e (assume p r))`, or its precondition,
is simplified without them: the steps of `e` are then those of the value of the `let`, and those of
the body of an assumption are at its second operand. -/
def findSteps (simps : List (Expr × List Step)) (b : Expr) : Option (List Step) :=
  match simps.find? (fun p => exprEq 1000 p.1 b) with
  | some (_, steps) => some steps
  | none =>
    let under := fun (pre : List Nat) (steps : List Step) =>
      steps.map fun s => { s with pos := pre ++ s.pos }
    match b with
    | .Let _ v _ => (findSteps simps v).map (under [1, 0, 1])
    | .Assume _ a => (findSteps simps a).map (under [2])
    | _ => none

/-- The body `b` of a function of the parameters `params` of the kinds `ks`, after the steps of
its simplification among `simps`. -/
def bodySimp (cs : List Constructor) (ss : List ADTSort) (part : Bool)
    (simps : List (Expr × List Step)) (params : List Id) (ks : List LK) (b : Expr) : Expr :=
  match findSteps simps b with
  | some steps => bodySteps cs ss part (kindFacts params ks) steps b
  | none => b

section
variable {As : Asm} {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}

/-- `b1` has the value of `b` where the facts hold, and is stuck where `b` is if `part`. -/
def Keeps (As : Asm) (O : Oracle) (P : Program) (part : Bool) (Fs : List Fact) (b b1 : Expr) :
    Prop :=
  Refines (A := As) O P Fs b b1 ∧ (part = true → Equiv (A := As) O P Fs b b1)

theorem bodyStep_keeps (hO : O.Sound) (hA : Inox.FLocal.ALocal As)
    (hP : ∃ fs is eqm ft, P = .Program fs cs ss is eqm ft) {part : Bool} {Fs : List Fact}
    {s : Step} {e e' : Expr} (h : bodyStep cs ss part Fs s e = some e') : Keeps As O P part Fs e e' := by
  have key : ∀ Fs t t', (if (ruleCheck cs ss s.rule Fs t s.result ||
      Inox.Steps.stepCheck s.rule Fs t s.result) && (!part || revCheck cs ss s.rule Fs t s.result)
      then some s.result else none) = some t' →
      Refines (A := As) O P Fs t t' ∧
        (revCheck cs ss s.rule Fs t t' = true → Equiv (A := As) O P Fs t t') ∧
        (part = true → Equiv (A := As) O P Fs t t') := by
    intro Fs t t' ht
    split at ht
    · next hc =>
      cases ht
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
      have hr := hc.1.elim (ruleCheck_refines (As := As) hO hP)
        (Inox.Steps.stepCheck_refines hO hA)
      have hP0 := hP
      obtain ⟨fns, is, eqm, ft, hP'⟩ := hP0
      refine ⟨hr, revCheck_equiv hP' hr, fun hp => ?_⟩
      rcases hc.2 with h | h
      · rw [hp] at h; cases h
      · exact revCheck_equiv hP' hr h
    · cases ht
  exact ⟨rewriteAt_refines hO (fun Fs t t' ht => (key Fs t t' ht).1)
      (fun Fs t t' ht hq => (key Fs t t' ht).2.1 hq) _ _ _ _ h,
    fun hp => rewriteAt_equiv hO (fun Fs t t' ht => (key Fs t t' ht).2.2 hp) _ _ _ _ h⟩

theorem bodySteps_keeps (hO : O.Sound) (hA : Inox.FLocal.ALocal As)
    (hP : ∃ fs is eqm ft, P = .Program fs cs ss is eqm ft) {part : Bool} {Fs : List Fact} :
    ∀ (steps : List Step) (e : Expr), Keeps As O P part Fs e (bodySteps cs ss part Fs steps e)
  | [], _ => ⟨refines_refl, fun _ _ _ _ => rfl⟩
  | s :: steps, e => by
    unfold bodySteps
    have h1 : Keeps As O P part Fs e ((bodyStep cs ss part Fs s e).getD e) := by
      cases h : bodyStep cs ss part Fs s e with
      | some e' => exact bodyStep_keeps hO hA hP h
      | none => exact ⟨refines_refl, fun _ _ _ _ => rfl⟩
    have h2 := bodySteps_keeps (part := part) (Fs := Fs) hO hA hP steps
      ((bodyStep cs ss part Fs s e).getD e)
    exact ⟨refines_trans h1.1 h2.1,
      fun hp fuel env hF => (h1.2 hp fuel env hF).trans (h2.2 hp fuel env hF)⟩

end

/-- The body of a definition after its steps stands for the body. -/
theorem bodySimp_to {O : Oracle} {P : Program} {cs : List Constructor} {ss : List ADTSort}
    (hO : O.Sound) (hP : ∃ fs is eqm ft, P = .Program fs cs ss is eqm ft) (S : LSig)
    (simps : List (Expr × List Step)) (params : List Id) (ks : List LK) (k : LK) (b : Expr) :
    BodyTo O P S params ks k b (bodySimp cs ss S.isPartial simps params ks b) := by
  unfold bodySimp
  split
  · next steps _ =>
    intro A _ hA Cd tys vs bs hHas hbs fuel
    have hF := kindFacts_hold (As := A) (O := O) (P := P) (tys := tys) hHas hbs fuel
    obtain ⟨h1, h2⟩ := bodySteps_keeps (As := A) hO hA hP (part := S.isPartial)
      (Fs := kindFacts params ks) steps b
    exact ⟨fun v hv => ⟨v, h1 fuel _ v hF hv, .inl rfl⟩,
      fun hp hs => (h2 hp fuel _ hF).symm.trans hs⟩
  · exact BodyTo.refl

end Inox.Joined
