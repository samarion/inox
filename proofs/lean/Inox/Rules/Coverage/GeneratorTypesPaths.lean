/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorPaths
public import Inox.Rules.Coverage.GeneratorTypes

@[expose] public section

/-!
# The typing clauses keep their paths apart

What `GeneratorPaths` proves of `rec` (`ok_gen`), for the model of `mkTypeClauses`
(`GeneratorTypes`): the paths that the typing clauses define are of blockers, on paths of blockers,
under conditions that mention only the blockers that the check makes and its start
(`typeClauses_paths`, `constraintClauses_paths`): none of those that `isC` says.

Unlike those of the expressions, the conditions of the typings may mention blockers. Where a
predicate may falsify its path, `guardedBy` defines a blocker whose condition is the result of the
check of the base type (of a refinement) or of the earlier components (of a sigma type), and that
result can mention blockers: the result of the check of a function at a fresh argument is
`(=> w r)` for the blocker `w` of `membershipGuard`, and so is that of the elements of a set in a
quantifier's domain (`elementGuard`), and that of an assumed refinement is `(=> p w)`, of its path
`p`. So for `{f: Int => {y: Int | y > 0} | pre(f(1))}`, where `pre` has an assumption, checked in a
quantifier's domain, Inox prints the path `(= rp (and bs (=> w (> lt 0))))`, and the checker accepts
the certificate: it reads the path as a `Define` step, which only asks that `rp` is fresh. That the
blockers that a condition mentions come before its own is what the levels of the steps say
(`GeneratorLevels`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

variable {isB isC : SmtTerm → Prop}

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

/-- What the type generator needs of its operations and of the blockers, beside what `Good` asks
of the expression generator. The conditions of the paths may mention blockers, which `isC` says
they don't: its blockers are blockers, and none is fresh. The operations that make the values
checked, and the tests of their constructors, mention only what their operands do. -/
structure TGood (t : TOps) (isB isC : SmtTerm → Prop) : Prop where
  good : Good t.ops isB
  blockC : ∀ u, isC u → isB u
  freshB : ∀ n, ¬ isC (t.ops.fresh n "b" .Bool)
  tupleSel : ∀ S i, Free isB (t.tupleSel S i)
  apply : ∀ T f as, Free isB f → (∀ a ∈ as, Free isB a) → Free isB (t.apply T f as)
  mapApply : ∀ T m k, Free isB m → Free isB k → Free isB (t.mapApply T m k)
  member : ∀ T e s, Free isB e → Free isB s → Free isB (t.member T e s)
  multiplicity : ∀ T e s, Free isB e → Free isB s → Free isB (t.multiplicity T e s)
  /-- the inhabitedness of a type parameter, a result, mentions none of what `isC` says -/
  typeParam : ∀ i, Free isC (t.typeParam i)
  /-- the testers and selectors of the constructors and the invariant of the sort mention no
  blocker, and the predicates of the types of their fields mention none -/
  cons : ∀ s as T d, t.sortDef s as T = some d → (∀ f, d.invariant = some f → Free isB f) ∧
    ∀ c ∈ d.cons, Free isB c.tester ∧ ∀ f ∈ c.fields, Free isB f.2.1 ∧ f.2.2.Preds (Free isB)

theorem free_nonconst (hL : ∀ t, isB t → ∃ s T, t = SmtTerm.UConst s T) {t : SmtTerm}
    (hn : ∀ s T, t ≠ .UConst s T) (h : ∀ a ∈ argsOf t, Free isB a) (hq : bodiesOf t = []) :
    Free isB t :=
  ⟨fun hb => by obtain ⟨s, T, rfl⟩ := hL _ hb; exact hn s T rfl, h, by simp [hq]⟩

theorem free_apply (hL : ∀ t, isB t → ∃ s T, t = SmtTerm.UConst s T) {f x : SmtTerm}
    (hf : Free isB f) (hx : Free isB x) : Free isB (.Apply f x) :=
  free_nonconst hL (fun _ _ h => by cases h) (by simp [argsOf]; exact ⟨hf, hx⟩) rfl

section
variable {t : TOps} (hT : TGood t isB isC)
include hT

theorem TGood.leafy : Leafy isB := Leafy.of_uconst hT.good.leaf

theorem TGood.leafyC : Leafy isC := Leafy.of_uconst fun u h => hT.good.leaf u (hT.blockC u h)

/-- A blocker that `isC` doesn't say is a term that mentions none of what it says. -/
theorem TGood.freeC_blocker {u : SmtTerm} (hu : isB u) (hn : ¬ isC u) : Free isC u := by
  obtain ⟨s, T, rfl⟩ := hT.good.leaf _ hu
  exact .mk hn (by simp [argsOf]) (by simp [bodiesOf])

theorem TGood.freeC {u : SmtTerm} (h : Free isB u) : Free isC u := h.weaken hT.blockC

theorem TGood.freeC_all {ks : List Check} (h : ∀ k ∈ ks, Free isC k.result) :
    Free isC (Check.all ks).result :=
  free_andC hT.leafyC (by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact h k hk)

theorem TGood.freeC_and2 {a b : Check} (ha : Free isC a.result) (hb : Free isC b.result) :
    Free isC (a.and2 b).result :=
  hT.freeC_all (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                   rcases hk with rfl | rfl <;> assumption)

theorem TGood.freeC_imp {a b : SmtTerm} (ha : Free isC a) (hb : Free isC b) :
    Free isC (impliesC 1000 a b) :=
  free_impliesC hT.leafyC 1000 ha hb

/-! ## The helpers -/

omit hT in
theorem ok_definition (g symbol value meaning : SmtTerm) (cs : String) :
    Ok isB isC (G.definition g symbol value meaning cs) (fun _ => True) :=
  ok_bind (ok_guarded _ _ _) fun _ _ => ok_meaning _ _

omit hT in
theorem ok_defineBlocker (value b : SmtTerm) (cs : String) :
    Ok isB isC (G.defineBlocker value b cs) (fun _ => True) :=
  ok_bind (ok_defn _ _) fun _ _ => ok_meaning _ _

theorem ok_fresh_bC : Ok isB isC (G.fresh t.ops "b" .Bool) (fun r => isB r ∧ ¬ isC r) :=
  ok_mono (ok_fresh t.ops "b" .Bool) fun _ ⟨n, h⟩ => h ▸ ⟨hT.good.freshB n, hT.freshB n⟩

theorem ok_fresh_freeC {pfx : String} (hp : pfx ≠ "b") (T : SmtType) :
    Ok isB isC (G.fresh t.ops pfx T) (fun r => Free isB r ∧ Free isC r) :=
  ok_mono (ok_fresh_free hT.good hp T) fun _ h => ⟨h, hT.freeC h⟩

/-- `guardedBy` gives a blocker that `isC` doesn't say, where it defines one under a condition
that mentions none of what `isC` says. -/
theorem ok_guardedBy {p cond : SmtTerm} (needed : Bool) (cs : String) (hp : isB p) (hpC : ¬ isC p)
    (hc : Free isC cond) : Ok isB isC (guardedBy t.ops p cond needed cs) (fun r => isB r ∧ ¬ isC r) := by
  unfold guardedBy
  split
  · exact ok_pure ⟨hp, hpC⟩
  · split
    · exact ok_pure ⟨hp, hpC⟩
    · exact ok_bind (ok_fresh_bC hT) fun g hg => ok_bind (ok_define _ _ hp hg.1 hc) fun _ _ => ok_pure hg

theorem ok_guardedResult (p guard cond : SmtTerm) {res : SmtTerm} (pfx cs : String)
    (hpfx : pfx ≠ "b") (hr : Free isC res) :
    Ok isB isC (guardedResult t.ops p guard cond res pfx cs) (Free isC) := by
  unfold guardedResult
  split
  · exact ok_pure hr
  · split
    · exact ok_pure hr
    · exact ok_bind (ok_fresh_freeC hT hpfx _) fun _ he => ok_bind (ok_definition _ _ _ _ _) fun _ _ =>
        ok_pure he.2

theorem ok_membershipGuard (p : SmtTerm) (cs : String) :
    Ok isB isC (membershipGuard t.ops p cs) (fun r => isB r.1 ∧ ¬ isC r.1 ∧ Free isC r.2) :=
  ok_bind (ok_fresh_freeC hT (by decide) _) fun _ hc => ok_bind (ok_fresh_bC hT) fun _ hw =>
    ok_bind (ok_defineBlocker _ _ _) fun _ _ => ok_pure ⟨hw.1, hw.2, hc.2⟩

theorem ok_elementGuard {p member : SmtTerm} (cs : String)
    {body : SmtTerm → G Check} (hp : isB p) (hm : Free isB member)
    (hb : ∀ w, isB w → ¬ isC w → Ok isB isC (body w) (fun k => Free isC k.result)) :
    Ok isB isC (elementGuard t.ops p member cs body) (fun k => Free isC k.result) :=
  ok_bind (ok_fresh_bC hT) fun w hw => ok_bind (ok_define _ _ hp hw.1 (hT.freeC hm)) fun _ _ =>
    ok_bind (hb w hw.1 hw.2) fun _ hk => ok_pure (hT.freeC_imp (hT.freeC_blocker hw.1 hw.2) hk)

theorem ok_storeType (g : TGen) (tp : Typ) (x : SmtTerm) (inDomain ground : Bool) :
    Ok isB isC (storeType t g tp x inDomain ground) (fun k => Free isC k.result) := by
  unfold storeType
  split
  · exact ok_pure (free_bool hT.leafyC _)
  · exact ok_bind (ok_fresh_freeC hT (by decide) _) fun _ hr => ok_bind (ok_meaning _ _) fun _ _ => ok_pure hr.2
  · exact ok_bind (ok_fresh_freeC hT (by decide) _) fun _ hr => ok_bind (ok_meaning _ _) fun _ _ => ok_pure hr.2

theorem ok_storeReads (g : TGen) (tp elem : Typ) (x : SmtTerm) (inDomain : Bool) :
    Ok isB isC (storeReads t g tp elem x inDomain) (fun k => Free isC k.result) := by
  unfold storeReads
  split
  · exact ok_pure (free_bool hT.leafyC _)
  · exact ok_bind (ok_fresh_freeC hT (by decide) _) fun _ hr => ok_bind (ok_meaning _ _) fun _ _ => ok_pure hr.2

end

theorem Check.assumings_result (k : Check) : ∀ (doms : List SmtTerm),
    (doms.foldr (fun d k => k.assuming d) k).result = k.result
  | [] => rfl
  | _ :: ds => Check.assumings_result k ds

/-! ## The generator -/

/-- The checks at the depth `n` keep the paths apart: on a path of a blocker that `isC` doesn't
say, of a value that mentions no blocker, in a type whose predicates mention none, the result of the
check mentions none of what `isC` says. -/
def TrecOk (t : TOps) (isB isC : SmtTerm → Prop) (n : Nat) : Prop :=
  ∀ g inDomain ground p tp x st, isB p → ¬ isC p → Free isB x → tp.Preds (Free isB) →
    Ok isB isC (trec t g inDomain ground n p tp x st) (fun k => Free isC k.result)

section
variable {t : TOps} (hT : TGood t isB isC) {n : Nat} (ih : TrecOk t isB isC n)
include hT ih

omit hT in
theorem ok_typeCheck (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (tp : Typ) {x : SmtTerm}
    (hp : isB p) (hpC : ¬ isC p) (hx : Free isB x) (htp : tp.Preds (Free isB)) :
    Ok isB isC (typeCheck t g inDomain ground n p tp x) (Free isC) := by
  unfold typeCheck
  exact ok_bind (ih g inDomain ground p tp x {} hp hpC hx htp) fun _ hk =>
    ok_bind (ok_meaning _ _) fun _ _ => ok_pure hk

theorem ok_trecParams {w : SmtTerm} (hw : isB w) (hwC : ¬ isC w) : ∀ (ps : List (SmtTerm × Typ)) (dep : Bool)
    (args : List SmtTerm) (σ : List (SmtTerm × SmtTerm)) (doms : List SmtTerm) (cs : String),
    Typ.PredsP (Free isB) ps → (∀ a ∈ args, Free isB a) → (∀ q ∈ σ, Free isB q.2) →
    Ok isB isC (trecParams t n w ps dep args σ doms cs)
      (fun r => (∀ a ∈ r.1, Free isB a) ∧ ∀ q ∈ r.2.1, Free isB q.2)
  | [], _, _, _, _, _, _, ha, hσ => by
    unfold trecParams; exact ok_pure ⟨ha, hσ⟩
  | (v, T) :: ps, dep, args, σ, doms, cs, ⟨hT1, hps⟩, ha, hσ => by
    unfold trecParams
    refine ok_bind (ok_fresh_free hT.good (by decide) _) fun a haF => ?_
    refine ok_bind (ok_typeCheck ih _ _ _ _ hw hwC haF (Typ.preds_subst hT.leafy σ hσ hT1)) fun _ _ => ?_
    refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
    refine ok_trecParams hw hwC ps dep _ _ _ cs hps ?_ ?_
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

theorem ok_trecFn (g : TGen) (inDomain ground : Bool) (p : SmtTerm) (ps : List (SmtTerm × Typ))
    (dep : Bool) (cod : Typ) (T : SmtType) {x : SmtTerm} (st : RState) (cs : String)
    (hx : Free isB x) (hps : Typ.PredsP (Free isB) ps) (hcod : cod.Preds (Free isB)) :
    Ok isB isC (trecFn t g inDomain ground n p ps dep cod T x st cs) (fun k => Free isC k.result) := by
  unfold trecFn
  refine ok_bind (ok_membershipGuard hT p cs) fun r hr => ?_
  obtain ⟨w, c⟩ := r
  refine ok_bind (ok_trecParams hT ih hr.1 hr.2.1 ps dep [] [] [] cs hps (by simp) (by simp)) fun r2 hr2 => ?_
  obtain ⟨args, σ, doms⟩ := r2
  refine ok_bind (ih g inDomain ground w _ _ st hr.1 hr.2.1 (hT.apply _ _ _ hx hr2.1)
    (Typ.preds_subst hT.leafy σ hr2.2 hcod)) fun k hk => ok_pure ?_
  show Free isC (impliesC 1000 w (doms.foldr (fun d k => k.assuming d) k).result)
  rw [Check.assumings_result]
  exact hT.freeC_imp (hT.freeC_blocker hr.1 hr.2.1) hk

theorem ok_trecSigma (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (hp : isB p) (hpC : ¬ isC p) :
    ∀ (ps : List (SmtTerm × Typ)) (i : Nat) (S : SmtType) (x : SmtTerm) (st : RState)
      (σ : List (SmtTerm × SmtTerm)) (ks : List Check) (cs : String),
    Free isB x → Typ.PredsP (Free isB) ps → (∀ q ∈ σ, Free isB q.2) → (∀ k ∈ ks, Free isC k.result) →
    Ok isB isC (trecSigma t g inDomain ground n p ps i S x st σ ks cs)
      (fun r => (∀ q ∈ r.1, Free isB q.2) ∧ ∀ k ∈ r.2, Free isC k.result)
  | [], _, _, _, _, _, _, _, _, _, hσ, hks => by
    unfold trecSigma; exact ok_pure ⟨hσ, hks⟩
  | (v, T) :: ps, i, S, x, st, σ, ks, cs, hx, ⟨hT1, hps⟩, hσ, hks => by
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
    have hks' : ∀ k, Free isC k.result → ∀ k' ∈ ks ++ [k], Free isC k'.result := by
      intro k hk k' hk'
      rcases List.mem_append.mp hk' with h | h
      · exact hks _ h
      · simp only [List.mem_singleton] at h; subst h; exact hk
    dsimp only
    split
    · exact ok_bind (ih g inDomain ground p T _ st hp hpC hsel hT1) fun k hk =>
        ok_trecSigma g inDomain ground hp hpC ps _ S x st _ _ cs hx hps hσ' (hks' k hk)
    · refine ok_bind (ok_guardedBy hT _ cs hp hpC (hT.freeC_all hks)) fun pv hpv => ?_
      refine ok_bind (ih g inDomain ground pv _ _ st hpv.1 hpv.2 hsel (Typ.preds_subst hT.leafy σ hσ hT1))
        fun k hk => ?_
      refine ok_bind (ok_guardedResult hT _ _ _ _ cs (by decide) hk) fun r hr => ?_
      exact ok_bind (ok_pure (Q := fun k' : Check => Free isC k'.result) hr) fun k' hk' =>
        ok_trecSigma g inDomain ground hp hpC ps _ S x st _ _ cs hx hps hσ' (hks' k' hk')

theorem ok_trecFields (g : TGen) (inDomain ground : Bool) {b x : SmtTerm} (σ : List (SmtTerm × SmtTerm))
    (st : RState) (hb : isB b) (hbC : ¬ isC b) (hx : Free isB x) (hσ : ∀ q ∈ σ, Free isB q.2) :
    ∀ (fs : List (SmtTerm × SmtTerm × Typ)), (∀ f ∈ fs, Free isB f.2.1 ∧ f.2.2.Preds (Free isB)) →
    Ok isB isC (trecFields t g inDomain ground n b x σ st fs) (fun _ => True)
  | [], _ => by unfold trecFields; exact ok_pure trivial
  | (v, sel, T) :: fs, hfs => by
    unfold trecFields
    have h1 := hfs (v, sel, T) (by simp)
    refine ok_bind (ih g inDomain ground b _ _ st hb hbC (free_apply hT.good.leaf h1.1 hx)
      (Typ.preds_subst hT.leafy σ hσ h1.2)) fun _ _ => ?_
    exact ok_bind (ok_trecFields g inDomain ground σ st hb hbC hx hσ fs fun f hf => hfs f (by simp [hf]))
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
    Ok isB isC (trecCons t g inDomain ground n p x e st one cons cs) (fun _ => True)
  | [], _, _ => by unfold trecCons; exact ok_pure trivial
  | c :: cons, cs, hcs => by
    unfold trecCons
    have hc := hcs c (by simp)
    have hrest : ∀ c ∈ cons, _ := fun c' h => hcs c' (by simp [h])
    split
    · refine ok_bind (ok_fresh_bC hT) fun b hb => ?_
      refine ok_bind (ok_trecFields hT ih g inDomain ground _ st hb.1 hb.2 hx ?_ c.fields hc.2) fun _ _ => ?_
      · intro q hq
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
        exact free_apply hT.good.leaf (hc.2 f hf).1 hx
      refine ok_bind (ok_define _ _ hp hb.1 (hT.freeC (free_test hT one hc.1 hx))) fun _ _ => ?_
      refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
      exact ok_bind (ok_trecCons g inDomain ground e st one hp hx cons cs hrest) fun _ _ => ok_pure trivial
    · dsimp only
      split
      · exact ok_bind (ok_guarded _ _ _) fun _ _ => ok_trecCons g inDomain ground e st one hp hx cons cs hrest
      · exact ok_trecCons g inDomain ground e st one hp hx cons cs hrest

theorem ok_trecTuple (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (hp : isB p) (hpC : ¬ isC p) :
    ∀ (ts : List Typ) (S : SmtType) (i : Nat) (x : SmtTerm) (st : RState), Free isB x →
    Typ.PredsL (Free isB) ts →
    Ok isB isC (trecTuple t g inDomain ground n p ts S i x st) (fun ks => ∀ k ∈ ks, Free isC k.result)
  | [], _, _, _, _, _, _ => by unfold trecTuple; exact ok_pure (by simp)
  | T :: ts, S, i, x, st, hx, ⟨h1, h2⟩ => by
    unfold trecTuple
    refine ok_bind (ih g inDomain ground p T _ st hp hpC (free_apply hT.good.leaf (hT.tupleSel _ _) hx) h1)
      fun k hk => ?_
    exact ok_bind (ok_trecTuple g inDomain ground hp hpC ts S (i + 1) x st hx h2) fun ks hks =>
      ok_pure (by
        intro k' hk'
        rcases List.mem_cons.mp hk' with rfl | h
        · exact hk
        · exact hks _ h)

theorem ok_trecMap (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (tp d cod : Typ) (T : SmtType)
    (x : SmtTerm) (st : RState) (cs : String) (hp : isB p) (hpC : ¬ isC p) (htp : tp.Preds (Free isB))
    (hd : d.Preds (Free isB)) (hcod : cod.Preds (Free isB)) :
    Ok isB isC (trecMap t g inDomain ground n p tp d cod T x st cs) (fun k => Free isC k.result) := by
  unfold trecMap
  refine ok_bind (ok_fresh_bC hT) fun b1 _ => ?_
  refine ok_bind (ok_fresh_bC hT) fun b2 hb2 => ?_
  refine ok_bind (ok_fresh _ _ _) fun _ _ => ?_
  refine ok_bind (ok_fresh_freeC hT (by decide) _) fun r hr => ?_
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
  refine ok_bind (ih g inDomain ground b2 tp rest _ hb2.1 hb2.2 hrest htp) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 d key st hb2.1 hb2.2 hkey hd) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 cod value st hb2.1 hb2.2 hvalue hcod) fun _ _ => ?_
  refine ok_bind (ok_definition _ _ _ _ _) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground p cod dflt st hp hpC hdflt hcod) fun kd hkd => ?_
  exact ok_bind (ok_storeReads hT _ _ _ _ _) fun _ hkr =>
    ok_pure (hT.freeC_and2 (hT.freeC_and2 hkd hr.2) hkr)

theorem ok_trecSet (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (tp b : Typ) (T : SmtType)
    (x : SmtTerm) (st : RState) (cs : String) (htp : tp.Preds (Free isB))
    (hb : b.Preds (Free isB)) :
    Ok isB isC (trecSet t g inDomain ground n p tp b T x st cs) (fun k => Free isC k.result) := by
  unfold trecSet
  refine ok_bind (ok_fresh_bC hT) fun b1 _ => ?_
  refine ok_bind (ok_fresh_bC hT) fun b2 hb2 => ?_
  refine ok_bind (ok_fresh _ _ _) fun _ _ => ?_
  refine ok_bind (ok_fresh_freeC hT (by decide) _) fun r hr => ?_
  refine ok_bind (ok_fresh_free hT.good (by decide) _) fun elem helem => ?_
  refine ok_bind (ok_fresh_free hT.good (by decide) _) fun rest hrest => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ok_meaning _ _) fun _ _ => ?_
  refine ok_bind (ok_defineBlocker _ _ _) fun _ _ => ?_
  refine ok_bind (ok_defineBlocker _ _ _) fun _ _ => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 tp rest _ hb2.1 hb2.2 hrest htp) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 b elem st hb2.1 hb2.2 helem hb) fun _ _ => ?_
  refine ok_bind (ok_definition _ _ _ _ _) fun _ _ => ?_
  exact ok_bind (ok_storeReads hT _ _ _ _ _) fun _ hkr =>
    ok_pure (hT.freeC_and2 (a := ⟨r, _⟩) hr.2 hkr)

theorem ok_trecBag (g : TGen) (inDomain ground : Bool) {p : SmtTerm} (tp b : Typ) (T : SmtType)
    (x : SmtTerm) (st : RState) (cs : String) (htp : tp.Preds (Free isB))
    (hb : b.Preds (Free isB)) :
    Ok isB isC (trecBag t g inDomain ground n p tp b T x st cs) (fun k => Free isC k.result) := by
  unfold trecBag
  refine ok_bind (ok_fresh_bC hT) fun b1 _ => ?_
  refine ok_bind (ok_fresh_bC hT) fun b2 hb2 => ?_
  refine ok_bind (ok_fresh _ _ _) fun _ _ => ?_
  refine ok_bind (ok_fresh_freeC hT (by decide) _) fun r hr => ?_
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
  refine ok_bind (ih g inDomain ground b2 tp rest _ hb2.1 hb2.2 hrest htp) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 b elem st hb2.1 hb2.2 helem hb) fun _ _ => ?_
  refine ok_bind (ih g inDomain ground b2 (.other .Int) mult st hb2.1 hb2.2 hmult trivial) fun _ _ => ?_
  refine ok_bind (ok_definition _ _ _ _ _) fun _ _ => ?_
  exact ok_bind (ok_storeReads hT _ _ _ _ _) fun _ hkr =>
    ok_pure (hT.freeC_and2 (a := ⟨r, _⟩) hr.2 hkr)

end

theorem trecOk_zero {t : TOps} (hT : TGood t isB isC) : TrecOk t isB isC 0 := by
  intro g inDomain ground p tp x st _ _ _ _
  unfold trec
  exact ok_bind (ok_outside _) fun _ _ => ok_pure (free_bool hT.leafyC _)

theorem trecOk_succ {t : TOps} (hT : TGood t isB isC) {n : Nat} (ih : TrecOk t isB isC n) :
    TrecOk t isB isC (n + 1) := by
  intro g inDomain ground p tp x st hp hpC hx htp
  have htriv : Free isC Check.trivial.result := free_bool hT.leafyC _
  cases tp with
  | other _ =>
    rw [trec]
    split
    · exact ok_pure htriv
    split
    · exact ok_storeType hT _ _ _ _ _
    exact ok_bind (ok_outside _) fun _ _ => ok_pure htriv
  | param i _ =>
    rw [trec]
    split
    · exact ok_pure htriv
    split
    · exact ok_storeType hT _ _ _ _ _
    split
    · exact ok_bind (ok_meaning _ _) fun _ _ => ok_pure (hT.typeParam i)
    · exact ok_bind (ok_outside _) fun _ _ => ok_pure htriv
  | fn ds cod T =>
    rw [trec]
    split
    · exact ok_pure htriv
    split
    · exact ok_storeType hT _ _ _ _ _
    split
    · exact ok_trecFn hT ih _ _ _ _ _ _ _ _ _ _ hx (Typ.predsP_of_predsL _ htp.1) htp.2
    · exact ok_storeType hT _ _ _ _ _
  | pi ps cod T =>
    rw [trec]
    split
    · exact ok_pure htriv
    split
    · exact ok_storeType hT _ _ _ _ _
    split
    · exact ok_trecFn hT ih _ _ _ _ _ _ _ _ _ _ hx htp.1 htp.2
    · exact ok_storeType hT _ _ _ _ _
  | map d cod T =>
    rw [trec]
    split
    · exact ok_pure htriv
    split
    · exact ok_storeType hT _ _ _ _ _
    split
    · refine ok_bind (ok_membershipGuard hT p _) fun r hr => ?_
      obtain ⟨w, c⟩ := r
      refine ok_bind (ok_fresh_free hT.good (by decide) _) fun key hkey => ?_
      exact ok_bind (ih _ _ _ w cod _ st hr.1 hr.2.1 (hT.mapApply _ _ _ hx hkey) htp.2) fun _ hk =>
        ok_pure (hT.freeC_imp (hT.freeC_blocker hr.1 hr.2.1) hk)
    · split
      · exact ok_storeType hT _ _ _ _ _
      · exact ok_trecMap hT ih _ _ _ _ _ _ _ _ _ _ hp hpC htp htp.1 htp.2
  | set b T =>
    rw [trec]
    split
    · exact ok_pure htriv
    split
    · exact ok_storeType hT _ _ _ _ _
    split
    · refine ok_bind (ok_fresh_free hT.good (by decide) _) fun e he => ?_
      exact ok_elementGuard hT _ hp (hT.member _ _ _ he hx) fun w hw hwC => ih _ _ _ w b e st hw hwC he htp
    · split
      · exact ok_storeType hT _ _ _ _ _
      · exact ok_trecSet hT ih _ _ _ _ _ _ _ _ _ htp htp
  | bag b T =>
    rw [trec]
    split
    · exact ok_pure htriv
    split
    · exact ok_storeType hT _ _ _ _ _
    split
    · refine ok_bind (ok_fresh_free hT.good (by decide) _) fun e he => ?_
      have h0 : Free isB (.Numeral 0) := free_nonconst hT.good.leaf (fun _ _ h => by cases h) (by simp [argsOf]) rfl
      have hm : Free isB (.gt (t.multiplicity T e x) (.Numeral 0)) :=
        free_nonconst hT.good.leaf (fun _ _ h => by cases h)
          (by simp [argsOf]; exact ⟨hT.multiplicity _ _ _ he hx, h0⟩) rfl
      exact ok_elementGuard hT _ hp hm fun w hw hwC => ih _ _ _ w b e st hw hwC he htp
    · split
      · exact ok_storeType hT _ _ _ _ _
      · exact ok_trecBag hT ih _ _ _ _ _ _ _ _ _ htp htp
  | refine v base pred =>
    rw [trec]
    split
    · exact ok_pure htriv
    split
    · exact ok_storeType hT _ _ _ _ _
    obtain ⟨hpred, hbase⟩ := htp
    refine ok_bind (ok_fresh_free hT.good (by decide) _) fun lt hlt => ?_
    refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
    refine ok_bind (ok_meaning _ _) fun _ _ => ?_
    refine ok_bind (ih _ _ _ p base x st hp hpC hx hbase) fun kb hkb => ?_
    refine ok_bind (ok_guardedBy hT _ _ hp hpC hkb) fun pv hpv => ?_
    have hV : Free isB (replaceT v lt 1000 pred) := free_replaceT hT.leafy hlt 1000 hpred
    dsimp only
    split
    · refine ok_bind (ok_membershipGuard hT pv _) fun r hr => ?_
      obtain ⟨w, c⟩ := r
      refine ok_bind ((ok_gen hT.good hT.blockC _).1 w [] _ _ hr.1 hV) fun _ _ => ?_
      exact ok_bind (ok_guarded _ _ _) fun _ _ => ok_pure (hT.freeC_and2 hkb
        (hT.freeC_imp (hT.freeC_blocker hpv.1 hpv.2) (hT.freeC_blocker hr.1 hr.2.1)))
    · refine ok_bind ((ok_gen hT.good hT.blockC _).1 pv [] _ _ hpv.1 hV) fun q hq => ?_
      exact ok_bind (ok_guardedResult hT _ _ _ _ _ (by decide) (hT.freeC hq)) fun r hr =>
        ok_pure (hT.freeC_and2 (b := ⟨r, _⟩) hkb hr)
  | sigma ps cod T =>
    rw [trec]
    split
    · exact ok_pure htriv
    split
    · exact ok_storeType hT _ _ _ _ _
    refine ok_bind (ok_trecSigma hT ih g inDomain ground hp hpC ps 1 T x st [] [] _ hx htp.1 (by simp) (by simp))
      fun r hr => ?_
    obtain ⟨σ, ks⟩ := r
    dsimp only
    refine ok_bind (ok_guardedBy hT _ _ hp hpC (hT.freeC_all hr.2)) fun tv htv => ?_
    refine ok_bind (ih _ _ _ tv _ _ st htv.1 htv.2 (free_apply hT.good.leaf (hT.tupleSel _ _) hx)
      (Typ.preds_subst hT.leafy σ hr.1 htp.2)) fun k hk => ?_
    refine ok_bind (ok_guardedResult hT _ _ _ _ _ (by decide) hk) fun r' hr' => ok_pure ?_
    exact hT.freeC_all (by
      intro k' hk'
      rcases List.mem_append.mp hk' with h | h
      · exact hr.2 _ h
      · simp only [List.mem_singleton] at h; subst h; exact hr')
  | adt s as T =>
    rw [trec]
    split
    · exact ok_pure htriv
    split
    · exact ok_storeType hT _ _ _ _ _
    split
    · exact ok_bind (ok_outside _) fun _ _ => ok_pure htriv
    · rename_i d hd
      have hinvF := (hT.cons _ _ _ d hd).1
      have hsort : ∀ u ∈ (if (g == TGen.free) = true then Option.map (fun y => SmtTerm.Apply y x) d.invariant
          else none).toList, Free isC u := by
        intro u hu
        split at hu
        · cases hi : d.invariant with
          | none => simp [hi] at hu
          | some f =>
            simp only [hi, Option.map_some, Option.toList_some, List.mem_singleton] at hu
            subst hu
            exact hT.freeC (free_apply hT.good.leaf (hinvF f hi) hx)
        · simp at hu
      dsimp only
      split
      all_goals
        first
        | refine ok_bind (ok_fresh_free hT.good (by decide) _) fun abs habs =>
            ok_bind (ok_definition _ _ _ _ _) fun _ _ => ?_
        | skip
      all_goals
        refine ok_bind (ok_pure (Q := fun qs : List SmtTerm => ∀ u ∈ qs, Free isC u) ?_) fun qs hqs => ?_
        · first
          | exact fun u hu => by
              simp only [List.mem_singleton] at hu; subst hu
              exact hT.freeC (free_nonconst hT.good.leaf (fun _ _ h => by cases h)
                (by simp [argsOf]; exact ⟨hx, habs⟩) rfl)
          | exact fun u hu => by simp at hu
        have hinv : Free isC (andC (qs ++ (if (g == TGen.free) = true then
            Option.map (fun y => SmtTerm.Apply y x) d.invariant else none).toList)) :=
          free_andC hT.leafyC (by
            intro u hu
            rcases List.mem_append.mp hu with h | h
            · exact hqs u h
            · exact hsort u h)
        try dsimp only
        split
        · exact ok_pure hinv
        split
        · exact ok_bind (ok_storeType hT _ _ _ _ _) fun _ hk => ok_pure (hT.freeC_and2 (a := ⟨_, _⟩) hinv hk)
        refine ok_bind (ok_fresh_freeC hT (by decide) _) fun e he => ?_
        try dsimp only
        split
        all_goals
          first
          | refine ok_bind (ok_fresh_free hT.good (by decide) _) fun rep hrep => ok_bind (ok_meaning _ _) fun _ _ => ?_
          | skip
      all_goals
        refine ok_bind (ok_pure (Q := Free isB) (by assumption)) fun value hvalue => ?_
        try dsimp only
        refine ok_bind (ok_trecCons hT ih _ _ _ _ _ _ hp hvalue d.cons _ (hT.cons _ _ _ d hd).2)
          fun _ _ => ?_
        refine ok_bind (ok_meaning _ _) fun _ _ => ?_
        split
        · exact ok_pure (hT.freeC_and2 (a := ⟨_, _⟩) (b := Check.trivial) (by assumption) (free_bool hT.leafyC _))
        · exact ok_pure (hT.freeC_and2 (a := ⟨_, _⟩) (b := ⟨e, _⟩) (by assumption) he.2)
  | tuple ts T =>
    rw [trec]
    split
    · exact ok_pure htriv
    split
    · exact ok_storeType hT _ _ _ _ _
    exact ok_bind (ok_trecTuple hT ih _ _ _ hp hpC ts T 1 x st hx htp) fun _ hks => ok_pure (hT.freeC_all hks)

theorem trecOk {t : TOps} (hT : TGood t isB isC) : ∀ n, TrecOk t isB isC n
  | 0 => trecOk_zero hT
  | n + 1 => trecOk_succ hT (trecOk hT n)

/-- **The typing clauses keep their paths apart**: checking that a value that mentions no blocker
lies in a type whose predicates mention none, from a blocker `start` that `isC` doesn't say, every
path definition `(id, g, c)` defines a blocker `id` on a path `g` of a blocker, under a condition `c`
that mentions none of the blockers that `isC` says: those other than the fresh blockers and
the start. -/
theorem typeClauses_paths {t : TOps} (hT : TGood t isB isC) (g : TGen) {start x : SmtTerm} {tp : Typ}
    (hs : isB start) (hsC : ¬ isC start) (hx : Free isB x) (htp : tp.Preds (Free isB)) (next : Nat) :
    ∀ q ∈ (typeClauses t g start tp x next).1.paths, isB q.1 ∧ isB q.2.1 ∧ Free isC q.2.2.1 := by
  have h := (ok_typeCheck (trecOk hT typeFuel) g false false tp hs hsC hx htp) { next }
    ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  simp only [typeClauses]
  exact h.2.paths

/-- The same of the template of a typing (`constraintClauses`). -/
theorem constraintClauses_paths {t : TOps} (hT : TGood t isB isC) (g : TGen) (inDomain ground : Bool)
    {start result x : SmtTerm} {tp : Typ} (hs : isB start) (hsC : ¬ isC start) (hx : Free isB x)
    (htp : tp.Preds (Free isB)) (next : Nat) :
    ∀ q ∈ (constraintClauses t g inDomain ground start result tp x next).1.paths,
      isB q.1 ∧ isB q.2.1 ∧ Free isC q.2.2.1 := by
  have h := (ok_typeCheck (trecOk hT typeFuel) g inDomain ground tp hs hsC hx htp) { next }
    ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  simp only [constraintClauses]
  exact h.2.paths

end Inox.Rules.Coverage.Gen
