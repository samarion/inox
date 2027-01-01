/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorPaths
public import Inox.Rules.Coverage.GeneratorTypes

@[expose] public section

/-!
# The typing clauses keep their paths apart

What `GeneratorPaths` proves of `rec` (`ok_gen`), for the model of `mkTypeClauses`
(`GeneratorTypes`): the paths that the typing clauses define are of blockers, on paths of blockers,
under conditions that mention no blocker (`typeClauses_paths`).

This needs that no predicate of the types may falsify its path (`TGood.noFalsify`). Where one may,
`guardedBy` defines a blocker whose condition is the result of the check of the base type (of a
refinement) or of the earlier components (of a sigma type), and that result can mention blockers:
the result of the check of a function at a fresh argument is `(=> w r)` for the blocker `w` of
`membershipGuard`, and so is that of the elements of a set in a quantifier's domain
(`elementGuard`), and of an assumed refinement. So for `{f: A => {y: B | p(y)} | q(f)}`, checked in
a quantifier's domain with a `q` that may falsify its path, the path of the clauses of `q` is
`(and p (=> w r))`, with the blocker `w`. Inox prints such paths; the checker reads their
conditions as terms, which mention the blocker as any other symbol.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

variable {isB : SmtTerm → Prop}

/-! ## The predicates of a type -/

mutual
/-- Every predicate of the type is one that `P` says. -/
def Typ.Preds (P : SmtTerm → Prop) : Typ → Prop
  | .other _ | .param _ _ => True
  | .fn ds t _ => Typ.PredsL P ds ∧ t.Preds P
  | .pi ps t _ => Typ.PredsP P ps ∧ t.Preds P
  | .refine _ base p => P p ∧ base.Preds P
  | .sigma ps t _ => Typ.PredsP P ps ∧ t.Preds P
  | .adt _ as _ => Typ.PredsL P as
  | .tuple ts _ => Typ.PredsL P ts
  | .map d t _ => d.Preds P ∧ t.Preds P
  | .set t _ | .bag t _ => t.Preds P
def Typ.PredsL (P : SmtTerm → Prop) : List Typ → Prop
  | [] => True
  | t :: ts => t.Preds P ∧ Typ.PredsL P ts
def Typ.PredsP (P : SmtTerm → Prop) : List (SmtTerm × Typ) → Prop
  | [] => True
  | (_, t) :: ps => t.Preds P ∧ Typ.PredsP P ps
end

theorem Typ.PredsL.mem {P : SmtTerm → Prop} : ∀ {ts : List Typ}, Typ.PredsL P ts → ∀ t ∈ ts, t.Preds P
  | [], _, _, h => by simp at h
  | _ :: _, ⟨h1, h2⟩, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact h1
    · exact Typ.PredsL.mem h2 _ h

theorem Typ.PredsP.mem {P : SmtTerm → Prop} : ∀ {ps : List (SmtTerm × Typ)}, Typ.PredsP P ps →
    ∀ q ∈ ps, q.2.Preds P
  | [], _, _, h => by simp at h
  | _ :: _, ⟨h1, h2⟩, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact h1
    · exact Typ.PredsP.mem h2 _ h

theorem Typ.predsP_of_predsL {P : SmtTerm → Prop} (v : SmtTerm) :
    ∀ {ts : List Typ}, Typ.PredsL P ts → Typ.PredsP P (ts.map fun d => (v, d))
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨h1, Typ.predsP_of_predsL v h2⟩

mutual
theorem Typ.preds_replace {P : SmtTerm → Prop} {a b : SmtTerm}
    (hP : ∀ p, P p → P (replaceT a b 1000 p)) : ∀ (t : Typ), t.Preds P → (t.replace a b).Preds P
  | .other _, _ | .param _ _, _ => trivial
  | .fn ds t _, ⟨h1, h2⟩ => ⟨Typ.predsL_replace hP ds h1, Typ.preds_replace hP t h2⟩
  | .pi ps t _, ⟨h1, h2⟩ => ⟨Typ.predsP_replace hP ps h1, Typ.preds_replace hP t h2⟩
  | .refine x base p, ⟨h1, h2⟩ => by
    refine ⟨?_, Typ.preds_replace hP base h2⟩
    split
    · exact h1
    · exact hP p h1
  | .sigma ps t _, ⟨h1, h2⟩ => ⟨Typ.predsP_replace hP ps h1, Typ.preds_replace hP t h2⟩
  | .adt _ as _, h => Typ.predsL_replace hP as h
  | .tuple ts _, h => Typ.predsL_replace hP ts h
  | .map d t _, ⟨h1, h2⟩ => ⟨Typ.preds_replace hP d h1, Typ.preds_replace hP t h2⟩
  | .set t _, h => Typ.preds_replace hP t h
  | .bag t _, h => Typ.preds_replace hP t h
theorem Typ.predsL_replace {P : SmtTerm → Prop} {a b : SmtTerm}
    (hP : ∀ p, P p → P (replaceT a b 1000 p)) : ∀ (ts : List Typ), Typ.PredsL P ts →
    Typ.PredsL P (Typ.replaceL a b ts)
  | [], _ => trivial
  | t :: ts, ⟨h1, h2⟩ => ⟨Typ.preds_replace hP t h1, Typ.predsL_replace hP ts h2⟩
theorem Typ.predsP_replace {P : SmtTerm → Prop} {a b : SmtTerm}
    (hP : ∀ p, P p → P (replaceT a b 1000 p)) : ∀ (ps : List (SmtTerm × Typ)), Typ.PredsP P ps →
    Typ.PredsP P (Typ.replaceP a b ps)
  | [], _ => trivial
  | (_, t) :: ps, ⟨h1, h2⟩ => ⟨Typ.preds_replace hP t h1, Typ.predsP_replace hP ps h2⟩
end

mutual
theorem Typ.anyPred_false : ∀ (t : Typ), t.anyPred (fun _ => false) = false
  | .other _ | .param _ _ => rfl
  | .fn ds t _ => by simp [Typ.anyPred, Typ.anyPredL_false ds, Typ.anyPred_false t]
  | .pi ps t _ => by simp [Typ.anyPred, Typ.anyPredP_false ps, Typ.anyPred_false t]
  | .refine _ base _ => by simp [Typ.anyPred, Typ.anyPred_false base]
  | .sigma ps t _ => by simp [Typ.anyPred, Typ.anyPredP_false ps, Typ.anyPred_false t]
  | .adt _ as _ => by simp [Typ.anyPred, Typ.anyPredL_false as]
  | .tuple ts _ => by simp [Typ.anyPred, Typ.anyPredL_false ts]
  | .map d t _ => by simp [Typ.anyPred, Typ.anyPred_false d, Typ.anyPred_false t]
  | .set t _ => by simp [Typ.anyPred, Typ.anyPred_false t]
  | .bag t _ => by simp [Typ.anyPred, Typ.anyPred_false t]
theorem Typ.anyPredL_false : ∀ (ts : List Typ), Typ.anyPredL (fun _ => false) ts = false
  | [] => rfl
  | t :: ts => by simp [Typ.anyPredL, Typ.anyPred_false t, Typ.anyPredL_false ts]
theorem Typ.anyPredP_false : ∀ (ps : List (SmtTerm × Typ)), Typ.anyPredP (fun _ => false) ps = false
  | [] => rfl
  | (_, t) :: ps => by simp [Typ.anyPredP, Typ.anyPred_false t, Typ.anyPredP_false ps]
end

section
variable (hB : Leafy isB)
include hB

theorem Typ.preds_subst : ∀ (σ : List (SmtTerm × SmtTerm)), (∀ q ∈ σ, Free isB q.2) →
    ∀ {t : Typ}, t.Preds (Free isB) → (t.subst σ).Preds (Free isB)
  | [], _, _, h => h
  | (a, b) :: σ, hσ, t, h => by
    have hb : Free isB b := hσ (a, b) (by simp)
    exact Typ.preds_subst σ (fun q hq => hσ q (by simp [hq]))
      (Typ.preds_replace (fun p hp => free_replaceT hB hb 1000 hp) t h)

end

/-! ## What the model needs of its operations -/

/-- What the type generator needs of its operations, beside what `Good` asks of the expression
generator: no predicate may falsify its path, and the operations that make the values checked, and
the tests of their constructors, mention only what their operands do. -/
structure TGood (t : TOps) (isB : SmtTerm → Prop) : Prop where
  good : Good t.ops isB
  noFalsify : ∀ e, t.falsifies e = false
  tupleSel : ∀ S i, Free isB (t.tupleSel S i)
  apply : ∀ T f as, Free isB f → (∀ a ∈ as, Free isB a) → Free isB (t.apply T f as)
  mapApply : ∀ T m k, Free isB m → Free isB k → Free isB (t.mapApply T m k)
  member : ∀ T e s, Free isB e → Free isB s → Free isB (t.member T e s)
  multiplicity : ∀ T e s, Free isB e → Free isB s → Free isB (t.multiplicity T e s)
  /-- the testers and selectors of the constructors mention no blocker, and the predicates of
  the types of their fields mention none -/
  cons : ∀ s as T d, t.sortDef s as T = some d → ∀ c ∈ d.cons, Free isB c.tester ∧
    ∀ f ∈ c.fields, Free isB f.2.1 ∧ f.2.2.Preds (Free isB)

theorem free_nonconst (hL : ∀ t, isB t → ∃ s T, t = SmtTerm.UConst s T) {t : SmtTerm}
    (hn : ∀ s T, t ≠ .UConst s T) (h : ∀ a ∈ argsOf t, Free isB a) : Free isB t :=
  ⟨fun hb => by obtain ⟨s, T, rfl⟩ := hL _ hb; exact hn s T rfl, h⟩

theorem free_apply (hL : ∀ t, isB t → ∃ s T, t = SmtTerm.UConst s T) {f x : SmtTerm}
    (hf : Free isB f) (hx : Free isB x) : Free isB (.Apply f x) :=
  free_nonconst hL (fun _ _ h => by cases h) (by simp [argsOf]; exact ⟨hf, hx⟩)

theorem TOps.mayFalsify_of_good {t : TOps} (hT : TGood t isB) (tp : Typ) : t.mayFalsify tp = false := by
  have : t.falsifies = fun _ => false := funext hT.noFalsify
  simp only [TOps.mayFalsify, this, Typ.anyPred_false]

/-! ## The helpers -/

theorem ok_definition (g symbol value meaning : SmtTerm) (cs : String) :
    Ok isB (G.definition g symbol value meaning cs) (fun _ => True) :=
  ok_bind (ok_guarded _ _ _) fun _ _ => ok_meaning _ _

theorem ok_defineBlocker (value b : SmtTerm) (cs : String) :
    Ok isB (G.defineBlocker value b cs) (fun _ => True) :=
  ok_bind (ok_defn _ _) fun _ _ => ok_meaning _ _

theorem guardedBy_unneeded (o : Ops) (p cond : SmtTerm) (cs : String) :
    guardedBy o p cond false cs = pure p := by
  unfold guardedBy; split <;> rfl

theorem ok_guardedResult (o : Ops) (p guard cond res : SmtTerm) (pfx cs : String) :
    Ok isB (guardedResult o p guard cond res pfx cs) (fun _ => True) := by
  unfold guardedResult
  split
  · exact ok_pure trivial
  · split
    · exact ok_pure trivial
    · exact ok_bind (ok_fresh o _ _) fun _ _ => ok_bind (ok_definition _ _ _ _ _) fun _ _ => ok_pure trivial

theorem ok_membershipGuard {o : Ops} (hG : Good o isB) (p : SmtTerm) (cs : String) :
    Ok isB (membershipGuard o p cs) (fun r => isB r.1) :=
  ok_bind (ok_fresh o _ _) fun _ _ => ok_bind (ok_fresh_b hG) fun _ hw =>
    ok_bind (ok_defineBlocker _ _ _) fun _ _ => ok_pure hw

theorem ok_elementGuard {o : Ops} (hG : Good o isB) {p member : SmtTerm} (cs : String)
    {body : SmtTerm → G Check} (hp : isB p) (hm : Free isB member)
    (hb : ∀ w, isB w → Ok isB (body w) (fun _ => True)) :
    Ok isB (elementGuard o p member cs body) (fun _ => True) :=
  ok_bind (ok_fresh_b hG) fun w hw => ok_bind (ok_define _ _ hp hw hm) fun _ _ =>
    ok_bind (hb w hw) fun _ _ => ok_pure trivial

theorem ok_storeType (t : TOps) (g : TGen) (tp : Typ) (x : SmtTerm) (inDomain ground : Bool) :
    Ok isB (storeType t g tp x inDomain ground) (fun _ => True) := by
  unfold storeType
  split
  · exact ok_pure trivial
  · exact ok_bind (ok_fresh _ _ _) fun _ _ => ok_bind (ok_meaning _ _) fun _ _ => ok_pure trivial
  · exact ok_bind (ok_fresh _ _ _) fun _ _ => ok_bind (ok_meaning _ _) fun _ _ => ok_pure trivial

theorem ok_storeReads (t : TOps) (g : TGen) (tp elem : Typ) (x : SmtTerm) (inDomain : Bool) :
    Ok isB (storeReads t g tp elem x inDomain) (fun _ => True) := by
  unfold storeReads
  split
  · exact ok_pure trivial
  · exact ok_bind (ok_fresh _ _ _) fun _ _ => ok_bind (ok_meaning _ _) fun _ _ => ok_pure trivial

theorem TGood.leafy {t : TOps} (hT : TGood t isB) : Leafy isB := Leafy.of_uconst hT.good.leaf

/-! ## The generator -/

/-- The checks at the depth `n` keep the paths apart: on a path of a blocker, of a value that
mentions no blocker, in a type whose predicates mention none. -/
def TrecOk (t : TOps) (isB : SmtTerm → Prop) (n : Nat) : Prop :=
  ∀ g inDomain ground p tp x st, isB p → Free isB x → tp.Preds (Free isB) →
    Ok isB (trec t g inDomain ground n p tp x st) (fun _ => True)

section
variable {t : TOps} (hT : TGood t isB) {n : Nat} (ih : TrecOk t isB n)
include hT ih

omit hT in
theorem ok_typeCheck (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (tp : Typ) {x : SmtTerm}
    (hp : isB p) (hx : Free isB x) (htp : tp.Preds (Free isB)) :
    Ok isB (typeCheck t g inDomain ground n p tp x) (fun _ => True) := by
  unfold typeCheck
  exact ok_bind (ih g inDomain ground p tp x {} hp hx htp) fun _ _ =>
    ok_bind (ok_meaning _ _) fun _ _ => ok_pure trivial

theorem ok_trecParams {w : SmtTerm} (hw : isB w) : ∀ (ps : List (SmtTerm × Typ)) (dep : Bool)
    (args : List SmtTerm) (σ : List (SmtTerm × SmtTerm)) (doms : List SmtTerm) (cs : String),
    Typ.PredsP (Free isB) ps → (∀ a ∈ args, Free isB a) → (∀ q ∈ σ, Free isB q.2) →
    Ok isB (trecParams t n w ps dep args σ doms cs)
      (fun r => (∀ a ∈ r.1, Free isB a) ∧ ∀ q ∈ r.2.1, Free isB q.2)
  | [], _, _, _, _, _, _, ha, hσ => by
    unfold trecParams; exact ok_pure ⟨ha, hσ⟩
  | (v, T) :: ps, dep, args, σ, doms, cs, ⟨hT1, hps⟩, ha, hσ => by
    unfold trecParams
    refine ok_bind (ok_fresh_free hT.good (by decide) _) fun a haF => ?_
    refine ok_bind (ok_typeCheck ih _ _ _ _ hw haF (Typ.preds_subst hT.leafy σ hσ hT1)) fun _ _ => ?_
    refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
    refine ok_trecParams hw ps dep _ _ _ cs hps ?_ ?_
    · intro a' h
      rcases List.mem_append.mp h with h | h
      · exact ha _ h
      · simp only [List.mem_singleton] at h; subst h; exact haF
    · intro q hq
      split at hq
      · rcases List.mem_append.mp hq with h | h
        · exact hσ _ h
        · simp only [List.mem_singleton] at h; subst h; exact haF
      · exact hσ _ hq

theorem ok_trecFn (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (ps : List (SmtTerm × Typ))
    (dep : Bool) (cod : Typ) (T : SmtType) {x : SmtTerm} (st : RState) (cs : String)
    (hx : Free isB x) (hps : Typ.PredsP (Free isB) ps) (hcod : cod.Preds (Free isB)) :
    Ok isB (trecFn t g inDomain ground n p ps dep cod T x st cs) (fun _ => True) := by
  unfold trecFn
  refine ok_bind (ok_membershipGuard hT.good p cs) fun r hr => ?_
  obtain ⟨w, c⟩ := r
  refine ok_bind (ok_trecParams hT ih hr ps dep [] [] [] cs hps (by simp) (by simp)) fun r2 hr2 => ?_
  obtain ⟨args, σ, doms⟩ := r2
  exact ok_bind (ih g inDomain ground w _ _ st hr (hT.apply _ _ _ hx hr2.1)
    (Typ.preds_subst hT.leafy σ hr2.2 hcod)) fun _ _ => ok_pure trivial

theorem ok_trecSigma (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (hp : isB p) :
    ∀ (ps : List (SmtTerm × Typ)) (i : Nat) (S : SmtType) (x : SmtTerm) (st : RState)
      (σ : List (SmtTerm × SmtTerm)) (ks : List Check) (cs : String),
    Free isB x → Typ.PredsP (Free isB) ps → (∀ q ∈ σ, Free isB q.2) →
    Ok isB (trecSigma t g inDomain ground n p ps i S x st σ ks cs) (fun r => ∀ q ∈ r.1, Free isB q.2)
  | [], _, _, _, _, _, _, _, _, _, hσ => by
    unfold trecSigma; exact ok_pure hσ
  | (v, T) :: ps, i, S, x, st, σ, ks, cs, hx, ⟨hT1, hps⟩, hσ => by
    unfold trecSigma
    have hsel : Free isB (.Apply (t.tupleSel S i) x) := free_apply hT.good.leaf (hT.tupleSel _ _) hx
    refine ok_bind (ok_fresh_free hT.good (by decide) _) fun lt hlt => ?_
    refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
    refine ok_bind (ok_meaning _ _) fun _ _ => ?_
    have hσ' : ∀ q ∈ σ ++ [(v, lt)], Free isB q.2 := by
      intro q hq
      rcases List.mem_append.mp hq with h | h
      · exact hσ _ h
      · simp only [List.mem_singleton] at h; subst h; exact hlt
    dsimp only
    split
    · exact ok_bind (ih g inDomain ground p T _ st hp hsel hT1) fun _ _ =>
        ok_trecSigma g inDomain ground hp ps _ S x st _ _ cs hx hps hσ'
    · rw [TOps.mayFalsify_of_good hT, guardedBy_unneeded]
      refine ok_bind (ok_pure (Q := isB) hp) fun pv hpv => ?_
      refine ok_bind (ih g inDomain ground pv _ _ st hpv hsel (Typ.preds_subst hT.leafy σ hσ hT1)) fun _ _ => ?_
      refine ok_bind (ok_guardedResult _ _ _ _ _ _ _) fun _ _ => ?_
      exact ok_bind (ok_pure (Q := fun _ => True) trivial) fun _ _ => ok_trecSigma g inDomain ground hp ps _ S x st _ _ cs hx hps hσ'

theorem ok_trecFields (g : TGen) (inDomain ground : Bool) {b x : SmtTerm} (σ : List (SmtTerm × SmtTerm))
    (st : RState) (hb : isB b) (hx : Free isB x) (hσ : ∀ q ∈ σ, Free isB q.2) :
    ∀ (fs : List (SmtTerm × SmtTerm × Typ)), (∀ f ∈ fs, Free isB f.2.1 ∧ f.2.2.Preds (Free isB)) →
    Ok isB (trecFields t g inDomain ground n b x σ st fs) (fun _ => True)
  | [], _ => by unfold trecFields; exact ok_pure trivial
  | (v, sel, T) :: fs, hfs => by
    unfold trecFields
    have h1 := hfs (v, sel, T) (by simp)
    refine ok_bind (ih g inDomain ground b _ _ st hb (free_apply hT.good.leaf h1.1 hx)
      (Typ.preds_subst hT.leafy σ hσ h1.2)) fun _ _ => ?_
    exact ok_bind (ok_trecFields g inDomain ground σ st hb hx hσ fs fun f hf => hfs f (by simp [hf]))
      fun _ _ => ok_pure trivial

omit ih in
theorem free_test {c : ConsDef} (one : Bool) {x : SmtTerm} (hc : Free isB c.tester) (hx : Free isB x) :
    Free isB (c.test one x) := by
  unfold ConsDef.test
  split
  · exact free_bool hT.leafy _
  · exact free_apply hT.good.leaf hc hx

theorem ok_trecCons (g : TGen) (inDomain ground : Bool) {p x : SmtTerm} (e : SmtTerm) (st : RState)
    (one : Bool) (hp : isB p) (hx : Free isB x) :
    ∀ (cons : List ConsDef) (cs : String),
    (∀ c ∈ cons, Free isB c.tester ∧ ∀ f ∈ c.fields, Free isB f.2.1 ∧ f.2.2.Preds (Free isB)) →
    Ok isB (trecCons t g inDomain ground n p x e st one cons cs) (fun _ => True)
  | [], _, _ => by unfold trecCons; exact ok_pure trivial
  | c :: cons, cs, hcs => by
    unfold trecCons
    have hc := hcs c (by simp)
    have hrest : ∀ c ∈ cons, _ := fun c' h => hcs c' (by simp [h])
    split
    · refine ok_bind (ok_fresh_b hT.good) fun b hb => ?_
      refine ok_bind (ok_trecFields hT ih g inDomain ground _ st hb hx ?_ c.fields hc.2) fun _ _ => ?_
      · intro q hq
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
        exact free_apply hT.good.leaf (hc.2 f hf).1 hx
      refine ok_bind (ok_define _ _ hp hb (free_test hT one hc.1 hx)) fun _ _ => ?_
      refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
      exact ok_bind (ok_trecCons g inDomain ground e st one hp hx cons cs hrest) fun _ _ => ok_pure trivial
    · dsimp only
      split
      · exact ok_bind (ok_guarded _ _ _) fun _ _ => ok_trecCons g inDomain ground e st one hp hx cons cs hrest
      · exact ok_trecCons g inDomain ground e st one hp hx cons cs hrest

theorem ok_trecTuple (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (hp : isB p) :
    ∀ (ts : List Typ) (S : SmtType) (i : Nat) (x : SmtTerm) (st : RState), Free isB x →
    Typ.PredsL (Free isB) ts → Ok isB (trecTuple t g inDomain ground n p ts S i x st) (fun _ => True)
  | [], _, _, _, _, _, _ => by unfold trecTuple; exact ok_pure trivial
  | T :: ts, S, i, x, st, hx, ⟨h1, h2⟩ => by
    unfold trecTuple
    refine ok_bind (ih g inDomain ground p T _ st hp (free_apply hT.good.leaf (hT.tupleSel _ _) hx) h1)
      fun _ _ => ?_
    exact ok_bind (ok_trecTuple g inDomain ground hp ts S (i + 1) x st hx h2) fun _ _ => ok_pure trivial

theorem ok_trecMap (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (tp d cod : Typ) (T : SmtType)
    (x : SmtTerm) (st : RState) (cs : String) (hp : isB p) (htp : tp.Preds (Free isB))
    (hd : d.Preds (Free isB)) (hcod : cod.Preds (Free isB)) :
    Ok isB (trecMap t g inDomain ground n p tp d cod T x st cs) (fun _ => True) := by
  unfold trecMap
  refine ok_bind (ok_fresh_b hT.good) fun b1 _ => ?_
  refine ok_bind (ok_fresh_b hT.good) fun b2 hb2 => ?_
  refine ok_bind (ok_fresh _ _ _) fun _ _ => ?_
  refine ok_bind (ok_fresh _ _ _) fun _ _ => ?_
  refine ok_bind (ok_fresh_free hT.good (by decide) _) fun key hkey => ?_
  refine ok_bind (ok_fresh_free hT.good (by decide) _) fun value hvalue => ?_
  refine ok_bind (ok_fresh_free hT.good (by decide) _) fun dflt hdflt => ?_
  refine ok_bind (ok_fresh_free hT.good (by decide) _) fun rest hrest => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ok_meaning _ _) fun _ _ => ?_
  refine ok_bind (ok_defineBlocker _ _ _) fun _ _ => ?_
  refine ok_bind (ok_defineBlocker _ _ _) fun _ _ => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 tp rest _ hb2 hrest htp) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 d key st hb2 hkey hd) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 cod value st hb2 hvalue hcod) fun _ _ => ?_
  refine ok_bind (ok_definition _ _ _ _ _) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground p cod dflt st hp hdflt hcod) fun _ _ => ?_
  exact ok_bind (ok_storeReads _ _ _ _ _ _) fun _ _ => ok_pure trivial

theorem ok_trecSet (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (tp b : Typ) (T : SmtType)
    (x : SmtTerm) (st : RState) (cs : String) (htp : tp.Preds (Free isB))
    (hb : b.Preds (Free isB)) :
    Ok isB (trecSet t g inDomain ground n p tp b T x st cs) (fun _ => True) := by
  unfold trecSet
  refine ok_bind (ok_fresh_b hT.good) fun b1 _ => ?_
  refine ok_bind (ok_fresh_b hT.good) fun b2 hb2 => ?_
  refine ok_bind (ok_fresh _ _ _) fun _ _ => ?_
  refine ok_bind (ok_fresh _ _ _) fun _ _ => ?_
  refine ok_bind (ok_fresh_free hT.good (by decide) _) fun elem helem => ?_
  refine ok_bind (ok_fresh_free hT.good (by decide) _) fun rest hrest => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ok_meaning _ _) fun _ _ => ?_
  refine ok_bind (ok_defineBlocker _ _ _) fun _ _ => ?_
  refine ok_bind (ok_defineBlocker _ _ _) fun _ _ => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 tp rest _ hb2 hrest htp) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 b elem st hb2 helem hb) fun _ _ => ?_
  refine ok_bind (ok_definition _ _ _ _ _) fun _ _ => ?_
  exact ok_bind (ok_storeReads _ _ _ _ _ _) fun _ _ => ok_pure trivial

theorem ok_trecBag (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (tp b : Typ) (T : SmtType)
    (x : SmtTerm) (st : RState) (cs : String) (htp : tp.Preds (Free isB))
    (hb : b.Preds (Free isB)) :
    Ok isB (trecBag t g inDomain ground n p tp b T x st cs) (fun _ => True) := by
  unfold trecBag
  refine ok_bind (ok_fresh_b hT.good) fun b1 _ => ?_
  refine ok_bind (ok_fresh_b hT.good) fun b2 hb2 => ?_
  refine ok_bind (ok_fresh _ _ _) fun _ _ => ?_
  refine ok_bind (ok_fresh _ _ _) fun _ _ => ?_
  refine ok_bind (ok_fresh_free hT.good (by decide) _) fun elem helem => ?_
  refine ok_bind (ok_fresh_free hT.good (by decide) _) fun mult hmult => ?_
  refine ok_bind (ok_fresh_free hT.good (by decide) _) fun rest hrest => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ok_meaning _ _) fun _ _ => ?_
  refine ok_bind (ok_defineBlocker _ _ _) fun _ _ => ?_
  refine ok_bind (ok_defineBlocker _ _ _) fun _ _ => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 tp rest _ hb2 hrest htp) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 b elem st hb2 helem hb) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 (.other .Int) mult st hb2 hmult trivial) fun _ _ => ?_
  refine ok_bind (ok_definition _ _ _ _ _) fun _ _ => ?_
  exact ok_bind (ok_storeReads _ _ _ _ _ _) fun _ _ => ok_pure trivial

end

theorem trecOk_zero (t : TOps) : TrecOk t isB 0 := by
  intro g inDomain ground p tp x st _ _ _
  unfold trec
  exact ok_bind (ok_outside _) fun _ _ => ok_pure trivial

theorem trecOk_succ {t : TOps} (hT : TGood t isB) {n : Nat} (ih : TrecOk t isB n) :
    TrecOk t isB (n + 1) := by
  intro g inDomain ground p tp x st hp hx htp
  cases tp with
  | other _ =>
    rw [trec]
    split
    · exact ok_pure trivial
    split
    · exact ok_storeType _ _ _ _ _ _
    exact ok_bind (ok_outside _) fun _ _ => ok_pure trivial
  | param i _ =>
    rw [trec]
    split
    · exact ok_pure trivial
    split
    · exact ok_storeType _ _ _ _ _ _
    split
    · exact ok_bind (ok_meaning _ _) fun _ _ => ok_pure trivial
    · exact ok_bind (ok_outside _) fun _ _ => ok_pure trivial
  | fn ds cod T =>
    rw [trec]
    split
    · exact ok_pure trivial
    split
    · exact ok_storeType _ _ _ _ _ _
    split
    · exact ok_trecFn hT ih _ _ _ _ _ _ _ _ _ hx (Typ.predsP_of_predsL _ htp.1) htp.2
    · exact ok_storeType _ _ _ _ _ _
  | pi ps cod T =>
    rw [trec]
    split
    · exact ok_pure trivial
    split
    · exact ok_storeType _ _ _ _ _ _
    split
    · exact ok_trecFn hT ih _ _ _ _ _ _ _ _ _ hx htp.1 htp.2
    · exact ok_storeType _ _ _ _ _ _
  | map d cod T =>
    rw [trec]
    split
    · exact ok_pure trivial
    split
    · exact ok_storeType _ _ _ _ _ _
    split
    · refine ok_bind (ok_membershipGuard hT.good p _) fun r hr => ?_
      obtain ⟨w, c⟩ := r
      refine ok_bind (ok_fresh_free hT.good (by decide) _) fun key hkey => ?_
      exact ok_bind (ih _ _ _ w cod _ st hr (hT.mapApply _ _ _ hx hkey) htp.2) fun _ _ => ok_pure trivial
    · split
      · exact ok_storeType _ _ _ _ _ _
      · exact ok_trecMap hT ih _ _ _ _ _ _ _ _ _ _ hp htp htp.1 htp.2
  | set b T =>
    rw [trec]
    split
    · exact ok_pure trivial
    split
    · exact ok_storeType _ _ _ _ _ _
    split
    · refine ok_bind (ok_fresh_free hT.good (by decide) _) fun e he => ?_
      exact ok_elementGuard hT.good _ hp (hT.member _ _ _ he hx) fun w hw => ih _ _ _ w b e st hw he htp
    · split
      · exact ok_storeType _ _ _ _ _ _
      · exact ok_trecSet hT ih _ _ _ _ _ _ _ _ _ htp htp
  | bag b T =>
    rw [trec]
    split
    · exact ok_pure trivial
    split
    · exact ok_storeType _ _ _ _ _ _
    split
    · refine ok_bind (ok_fresh_free hT.good (by decide) _) fun e he => ?_
      have h0 : Free isB (.Numeral 0) := free_nonconst hT.good.leaf (fun _ _ h => by cases h) (by simp [argsOf])
      have hm : Free isB (.gt (t.multiplicity T e x) (.Numeral 0)) :=
        free_nonconst hT.good.leaf (fun _ _ h => by cases h)
          (by simp [argsOf]; exact ⟨hT.multiplicity _ _ _ he hx, h0⟩)
      exact ok_elementGuard hT.good _ hp hm fun w hw => ih _ _ _ w b e st hw he htp
    · split
      · exact ok_storeType _ _ _ _ _ _
      · exact ok_trecBag hT ih _ _ _ _ _ _ _ _ _ htp htp
  | refine v base pred =>
    rw [trec]
    split
    · exact ok_pure trivial
    split
    · exact ok_storeType _ _ _ _ _ _
    obtain ⟨hpred, hbase⟩ := htp
    refine ok_bind (ok_fresh_free hT.good (by decide) _) fun lt hlt => ?_
    refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
    refine ok_bind (ok_meaning _ _) fun _ _ => ?_
    refine ok_bind (ih _ _ _ p base x st hp hx hbase) fun kb _ => ?_
    rw [hT.noFalsify, guardedBy_unneeded]
    refine ok_bind (ok_pure (Q := isB) hp) fun pv hpv => ?_
    have hV : Free isB (replaceT v lt 1000 pred) := free_replaceT hT.leafy hlt 1000 hpred
    dsimp only
    split
    · refine ok_bind (ok_membershipGuard hT.good pv _) fun r hr => ?_
      obtain ⟨w, c⟩ := r
      refine ok_bind ((ok_gen hT.good _).1 w [] _ _ hr hV) fun _ _ => ?_
      exact ok_bind (ok_guarded _ _ _) fun _ _ => ok_pure trivial
    · refine ok_bind ((ok_gen hT.good _).1 pv [] _ _ hpv hV) fun _ _ => ?_
      exact ok_bind (ok_guardedResult _ _ _ _ _ _ _) fun _ _ => ok_pure trivial
  | sigma ps cod T =>
    rw [trec]
    split
    · exact ok_pure trivial
    split
    · exact ok_storeType _ _ _ _ _ _
    refine ok_bind (ok_trecSigma hT ih g inDomain ground hp ps 1 T x st [] [] _ hx htp.1 (by simp))
      fun r hr => ?_
    obtain ⟨σ, ks⟩ := r
    dsimp only
    rw [TOps.mayFalsify_of_good hT, guardedBy_unneeded]
    refine ok_bind (ok_pure (Q := isB) hp) fun tv htv => ?_
    refine ok_bind (ih _ _ _ tv _ _ st htv (free_apply hT.good.leaf (hT.tupleSel _ _) hx)
      (Typ.preds_subst hT.leafy σ hr htp.2)) fun _ _ => ?_
    exact ok_bind (ok_guardedResult _ _ _ _ _ _ _) fun _ _ => ok_pure trivial
  | adt s as T =>
    rw [trec]
    split
    · exact ok_pure trivial
    split
    · exact ok_storeType _ _ _ _ _ _
    split
    · exact ok_bind (ok_outside _) fun _ _ => ok_pure trivial
    · rename_i d hd
      dsimp only
      split
      all_goals
        first
        | refine ok_bind (ok_fresh _ _ _) fun _ _ => ok_bind (ok_definition _ _ _ _ _) fun _ _ => ?_
        | skip
      all_goals
        refine ok_bind (ok_pure (Q := fun _ => True) trivial) fun _ _ => ?_
        try dsimp only
        split
        · exact ok_pure trivial
        split
        · exact ok_bind (ok_storeType _ _ _ _ _ _) fun _ _ => ok_pure trivial
        refine ok_bind (ok_fresh _ _ _) fun e _ => ?_
        try dsimp only
        split
        all_goals
          first
          | refine ok_bind (ok_fresh_free hT.good (by decide) _) fun rep hrep => ok_bind (ok_meaning _ _) fun _ _ => ?_
          | skip
      all_goals
        refine ok_bind (ok_pure (Q := Free isB) (by assumption)) fun value hvalue => ?_
        try dsimp only
        refine ok_bind (ok_trecCons hT ih _ _ _ _ _ _ hp hvalue d.cons _ (hT.cons _ _ _ d hd))
          fun _ _ => ?_
        refine ok_bind (ok_meaning _ _) fun _ _ => ?_
        split
        · exact ok_pure trivial
        · exact ok_pure trivial
  | tuple ts T =>
    rw [trec]
    split
    · exact ok_pure trivial
    split
    · exact ok_storeType _ _ _ _ _ _
    exact ok_bind (ok_trecTuple hT ih _ _ _ hp ts T 1 x st hx htp) fun _ _ => ok_pure trivial

theorem trecOk {t : TOps} (hT : TGood t isB) : ∀ n, TrecOk t isB n
  | 0 => trecOk_zero t
  | n + 1 => trecOk_succ hT (trecOk hT n)

/-- **The typing clauses keep their paths apart**: checking that a value that mentions no blocker
lies in a type whose predicates mention none, from a blocker `start`, every path definition
`(id, g, c)` defines a blocker `id` on a path `g` of a blocker, under a condition `c` that mentions
no blocker, where no predicate may falsify its path. -/
theorem typeClauses_paths {t : TOps} (hT : TGood t isB) (g : TGen) {start x : SmtTerm} {tp : Typ}
    (hs : isB start) (hx : Free isB x) (htp : tp.Preds (Free isB)) (next : Nat) :
    ∀ q ∈ (typeClauses t g start tp x next).1.paths, isB q.1 ∧ isB q.2.1 ∧ Free isB q.2.2.1 := by
  have h := (ok_typeCheck (trecOk hT typeFuel) g false false tp hs hx htp) { next }
    ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  simp only [typeClauses]
  exact h.2.paths

/-- The same of the template of a typing (`constraintClauses`). -/
theorem constraintClauses_paths {t : TOps} (hT : TGood t isB) (g : TGen) (inDomain ground : Bool)
    {start result x : SmtTerm} {tp : Typ} (hs : isB start) (hx : Free isB x)
    (htp : tp.Preds (Free isB)) (next : Nat) :
    ∀ q ∈ (constraintClauses t g inDomain ground start result tp x next).1.paths,
      isB q.1 ∧ isB q.2.1 ∧ Free isB q.2.2.1 := by
  have h := (ok_typeCheck (trecOk hT typeFuel) g inDomain ground tp hs hx htp) { next }
    ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  simp only [constraintClauses]
  exact h.2.paths

end Inox.Rules.Coverage.Gen
