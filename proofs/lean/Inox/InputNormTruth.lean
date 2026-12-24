/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputNormEval
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputNormTr
import all Inox.InputNormEval
import all Inox.InputEval

@[expose] public section

/-!
# The truth of a translation of a proposition

`TSimAt` is the simulation of truth: where the source proposition holds or fails in a good
environment, its translation does the same in the rewritten environment and program. A
proposition's truth reads quantifiers through the assumptions (`FaHolds`), and the truth of a
leaf, an expression that isn't a proposition of its own, that of its value: a Boolean, or a
proposition that a value holds, whose truth is read with one unit of fuel less. `TTr` relates
propositions by steps whose truth is simulated, and `ttr_sim` gives the simulation at every fuel
by induction on the fuel.
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.InputEval

section
variable (f : Expr → Expr) (Good : Expr → Prop) (As As' : Asm) (O : Oracle) (P : Program)

/-- At the fuel `fuel`, wherever `a` holds or fails in a good environment, `a'` does the same in the
rewritten environment and program. -/
def TSimAt (fuel : Int) (a a' : Expr) : Prop :=
  ∀ env b, WFEnv Good env → ftruthA As noGraph O P fuel env a = .Ok b →
    ftruthA As' noGraph O (normP f P) fuel (normEnv f env) a' = .Ok b

/-- At the fuel `fuel`, the good propositions that values hold have truths simulated by those of
their rewritings, which are propositions too. -/
def TBodiesAt (fuel : Int) : Prop :=
  ∀ t, Good t → Inox.FMono.propForm t = true →
    Inox.FMono.propForm (f t) = true ∧ TSimAt f Good As As' O P fuel t (f t)

/-- Where the source's assumptions give a quantifier a truth in a good environment, the target's
give its translation the same truth in the rewritten one. -/
def FaHolds (ps : List Param) (b b' : Expr) : Prop :=
  ∀ env r, WFEnv Good env → As env ps b = some r → As' (normEnv f env) ps b' = some r

end

section
variable {f : Expr → Expr} {Good : Expr → Prop} {As As' : Asm} {O : Oracle} {P : Program}
  {fuel : Int}

theorem tsim_leaf {a a' : Expr} (ha : truthForm a = false) (ha' : truthForm a' = false)
    (hs : SimAt f Good As As' O P fuel a a') (hT : 0 < fuel → TBodiesAt f Good As As' O P (fuel - 1)) :
    TSimAt f Good As As' O P fuel a a' := by
  intro env b he h
  rw [ftruth_leaf a ha] at h
  rw [ftruth_leaf a' ha']
  unfold leafTruth at h ⊢
  rcases hv : fevalA As noGraph O P fuel env a with w | _ | _ <;> simp only [hv] at h <;>
    try cases h
  obtain ⟨hw, e⟩ := hs env w he hv
  rw [e]
  cases w with
  | BoolV x => exact h
  | PropV t penv =>
    obtain ⟨gt, gp⟩ := hw
    simp only [normV]
    by_cases hf : fuel ≤ 0
    · simp only [hf, ↓reduceDIte] at h; cases h
    simp only [hf, ↓reduceDIte] at h ⊢
    by_cases hp : Inox.FMono.propForm t = true
    · obtain ⟨hp', hts⟩ := hT (by omega) t gt hp
      simp only [hp, ↓reduceIte] at h
      simp only [hp', ↓reduceIte]
      exact hts penv b gp h
    · simp only [hp] at h; cases h
  | _ => cases h

theorem tsim_Forall {ps : List Param} {b b' : Expr} (h : FaHolds f Good As As' ps b b') :
    TSimAt f Good As As' O P fuel (.Forall ps b) (.Forall ps b') := by
  intro env r he hr
  rw [ftruthA] at hr ⊢
  rcases e : As env ps b with _ | x <;> simp only [e] at hr
  · cases hr
  · cases hr; rw [h env _ he e]

theorem tsim_all {env : Env} (he : WFEnv Good env) : ∀ {es es' : List Expr},
    Trs (TSimAt f Good As As' O P fuel) es es' → ∀ {b : Bool},
      ftruth_allA As noGraph O P fuel env es = .Ok b →
        ftruth_allA As' noGraph O (normP f P) fuel (normEnv f env) es' = .Ok b
  | [], [], .nil, _, hv => by rw [ftruth_allA] at hv ⊢; exact hv
  | _ :: _, _ :: _, .cons h hs, _, hv => by
    rw [ftruth_allA] at hv ⊢
    split at hv
    · next b hb =>
      rw [h env b he hb]
      by_cases e : b = true
      · subst e
        simp only [dite_true] at hv ⊢
        exact tsim_all he hs hv
      · simp only [e] at hv ⊢
        exact hv
    · cases hv
    · cases hv

theorem tsim_any {env : Env} (he : WFEnv Good env) : ∀ {es es' : List Expr},
    Trs (TSimAt f Good As As' O P fuel) es es' → ∀ {b : Bool},
      ftruth_anyA As noGraph O P fuel env es = .Ok b →
        ftruth_anyA As' noGraph O (normP f P) fuel (normEnv f env) es' = .Ok b
  | [], [], .nil, _, hv => by rw [ftruth_anyA] at hv ⊢; exact hv
  | _ :: _, _ :: _, .cons h hs, _, hv => by
    rw [ftruth_anyA] at hv ⊢
    split at hv
    · next b hb =>
      rw [h env b he hb]
      by_cases e : b = true
      · subst e
        simp only [dite_true] at hv ⊢
        exact hv
      · simp only [e] at hv ⊢
        exact tsim_any he hs hv
    · cases hv
    · cases hv

theorem tsim_PropAnd {es es' : List Expr} (h : Trs (TSimAt f Good As As' O P fuel) es es') :
    TSimAt f Good As As' O P fuel (.PropAnd es) (.PropAnd es') := by
  intro env b he hb
  rw [ftruthA] at hb ⊢
  exact tsim_all he h hb

theorem tsim_PropOr {es es' : List Expr} (h : Trs (TSimAt f Good As As' O P fuel) es es') :
    TSimAt f Good As As' O P fuel (.PropOr es) (.PropOr es') := by
  intro env b he hb
  rw [ftruthA] at hb ⊢
  exact tsim_any he h hb

theorem tsim_PropNot {a a' : Expr} (h : TSimAt f Good As As' O P fuel a a') :
    TSimAt f Good As As' O P fuel (.PropNot a) (.PropNot a') := by
  intro env b he hb
  rw [ftruthA] at hb ⊢
  split at hb
  · next x hx => rw [h env x he hx]; exact hb
  · cases hb
  · cases hb

theorem tsim_PropImplies {a a' b b' : Expr} (h1 : TSimAt f Good As As' O P fuel a a')
    (h2 : TSimAt f Good As As' O P fuel b b') :
    TSimAt f Good As As' O P fuel (.PropImplies a b) (.PropImplies a' b') := by
  intro env r he hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx =>
    rw [h1 env x he hx]
    by_cases e : x = true
    · subst e
      simp only [dite_true] at hr ⊢
      exact h2 env r he hr
    · simp only [e] at hr ⊢
      exact hr
  · cases hr
  · cases hr

theorem tsim_PropEquals {a a' b b' : Expr} (h1 : TSimAt f Good As As' O P fuel a a')
    (h2 : TSimAt f Good As As' O P fuel b b') :
    TSimAt f Good As As' O P fuel (.PropEquals a b) (.PropEquals a' b') := by
  intro env r he hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx =>
    rw [h1 env x he hx]
    split at hr
    · next y hy => simp only [h2 env y he hy]; exact hr
    · cases hr
    · cases hr
  · cases hr
  · cases hr

theorem tsim_PropIf {i i' a a' b b' : Expr} (h0 : TSimAt f Good As As' O P fuel i i')
    (h1 : TSimAt f Good As As' O P fuel a a') (h2 : TSimAt f Good As As' O P fuel b b') :
    TSimAt f Good As As' O P fuel (.PropIf i a b) (.PropIf i' a' b') := by
  intro env r he hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx =>
    rw [h0 env x he hx]
    by_cases e : x = true
    · subst e
      simp only [dite_true] at hr ⊢
      exact h1 env r he hr
    · simp only [e] at hr ⊢
      exact h2 env r he hr
  · cases hr
  · cases hr

/-- An extensional equality is simulated by the Boolean equality of the translations of its
operands where `value_eq` agrees with extensional equality on the operands' values. -/
theorem tsim_ExtEquals (hN : NormResp f O P) {a a' b b' : Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hb : SimAt f Good As As' O P fuel b b') (hag : ExtAgree As O P a b) :
    TSimAt f Good As As' O P fuel (.ExtEquals a b) (.Equals a' b') := by
  intro env r he hr
  rw [ftruthA] at hr
  rcases hva : fevalA As noGraph O P fuel env a with va | _ | _ <;> simp only [hva] at hr <;>
    try cases hr
  rcases hvb : fevalA As noGraph O P fuel env b with vb | _ | _ <;> simp only [hvb] at hr <;>
    try cases hr
  split at hr
  · cases hr
    rw [ftruth_leaf _ rfl]
    unfold leafTruth
    rw [fevalA, (ha env va he hva).2, (hb env vb he hvb).2]
    simp only [hN.value_eq _ _ _ _ (hag fuel env va vb hva hvb)]
  · cases hr

theorem tsim_ExtElementOfSet (hN : NormResp f O P) {e e' t t' : Expr}
    (he : SimAt f Good As As' O P fuel e e') (ht : SimAt f Good As As' O P fuel t t')
    (hag : ExtMemAgree As O P e t) :
    TSimAt f Good As As' O P fuel (.ExtElementOfSet e t) (.ElementOfSet e' t') := by
  intro env r hE hr
  rw [ftruthA] at hr
  rcases hv : fevalA As noGraph O P fuel env e with v | _ | _ <;> simp only [hv] at hr <;>
    try cases hr
  rcases hs : fevalA As noGraph O P fuel env t with u | _ | _ <;> simp only [hs] at hr <;>
    try cases hr
  cases u <;> simp only at hr <;> try cases hr
  rename_i k xs
  split at hr
  · cases hr
    rw [ftruth_leaf _ rfl]
    unfold leafTruth
    rw [fevalA, (he env v hE hv).2, feval_setA, (ht env _ hE hs).2]
    simp only [normV, set_elems, hN.set_contains _ _ _ _ (hag fuel env v k xs hv hs)]
  · cases hr

theorem tsim_ExtSubsetOf (hN : NormResp f O P) {a a' b b' : Expr}
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b')
    (hag : ExtSubAgree As O P a b) :
    TSimAt f Good As As' O P fuel (.ExtSubsetOf a b) (.SubsetOf a' b') := by
  intro env r hE hr
  rw [ftruthA] at hr
  rcases hva : fevalA As noGraph O P fuel env a with u | _ | _ <;> simp only [hva] at hr <;>
    try cases hr
  cases u <;> simp only at hr <;> try cases hr
  rename_i k1 xs
  rcases hvb : fevalA As noGraph O P fuel env b with w | _ | _ <;> simp only [hvb] at hr <;>
    try cases hr
  cases w <;> simp only at hr <;> try cases hr
  rename_i k2 ys
  split at hr
  · cases hr
    rw [ftruth_leaf _ rfl]
    unfold leafTruth
    rw [fevalA, feval_setA, (ha env _ hE hva).2, feval_setA, (hb env _ hE hvb).2]
    simp only [normV, set_elems, hN.subset _ _ _ _ (hag fuel env k1 xs k2 ys hva hvb)]
  · cases hr

end

section
variable (f : Expr → Expr) (Good : Expr → Prop) (As As' : Asm) (O : Oracle) (P : Program)

/-- A translation of propositions, built of steps whose truth is simulated. -/
inductive TTr : Expr → Expr → Prop where
  /-- An expression that isn't a proposition of its own, translated as a value. -/
  | leaf {a a' : Expr} (ha : truthForm a = false) (ha' : truthForm a' = false)
      (h : Tr f Good As As' O P a a') : TTr a a'
  | forall_ {ps : List Param} {b b' : Expr} (h : FaHolds f Good As As' ps b b') :
      TTr (.Forall ps b) (.Forall ps b')
  | and_ {es es' : List Expr} (hs : es.length = es'.length) (ht : ∀ p ∈ es.zip es', TTr p.1 p.2) :
      TTr (.PropAnd es) (.PropAnd es')
  | or_ {es es' : List Expr} (hs : es.length = es'.length) (ht : ∀ p ∈ es.zip es', TTr p.1 p.2) :
      TTr (.PropOr es) (.PropOr es')
  | not_ {a a' : Expr} (h : TTr a a') : TTr (.PropNot a) (.PropNot a')
  | implies {a a' b b' : Expr} (h1 : TTr a a') (h2 : TTr b b') :
      TTr (.PropImplies a b) (.PropImplies a' b')
  | equals {a a' b b' : Expr} (h1 : TTr a a') (h2 : TTr b b') :
      TTr (.PropEquals a b) (.PropEquals a' b')
  | if_ {i i' a a' b b' : Expr} (h0 : TTr i i') (h1 : TTr a a') (h2 : TTr b b') :
      TTr (.PropIf i a b) (.PropIf i' a' b')
  | extEquals (hN : NormResp f O P) {a a' b b' : Expr} (ha : Tr f Good As As' O P a a')
      (hb : Tr f Good As As' O P b b') (hag : ExtAgree As O P a b) :
      TTr (.ExtEquals a b) (.Equals a' b')
  | extMember (hN : NormResp f O P) {e e' t t' : Expr} (he : Tr f Good As As' O P e e')
      (ht : Tr f Good As As' O P t t') (hag : ExtMemAgree As O P e t) :
      TTr (.ExtElementOfSet e t) (.ElementOfSet e' t')
  | extSubset (hN : NormResp f O P) {a a' b b' : Expr} (ha : Tr f Good As As' O P a a')
      (hb : Tr f Good As As' O P b b') (hag : ExtSubAgree As O P a b) :
      TTr (.ExtSubsetOf a b) (.SubsetOf a' b')
  /-- A refinement of the truth of the translation, in the rewritten program. -/
  | ref {a a' a'' : Expr} (h : TTr a a') (hr : TRef As' O (normP f P) a' a'') : TTr a a''

end

section
variable {f : Expr → Expr} {Good : Expr → Prop} {As As' : Asm} {O : Oracle} {P : Program}

theorem trs_of_zip {R S : Expr → Expr → Prop} :
    ∀ {es es' : List Expr}, es.length = es'.length → (∀ p ∈ es.zip es', R p.1 p.2) →
      (∀ p ∈ es.zip es', R p.1 p.2 → S p.1 p.2) → Trs S es es'
  | [], [], _, _, _ => .nil
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: as, a' :: as', h, hr, hs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    refine .cons (hs (a, a') List.mem_cons_self (hr _ List.mem_cons_self)) ?_
    exact trs_of_zip h (fun p hp => hr p (List.mem_cons_of_mem _ hp))
      (fun p hp => hs p (List.mem_cons_of_mem _ hp))

theorem ttr_sim_at {n : Int} (hP : GoodP Good P) (hG : ∀ b, Good b → Tr f Good As As' O P b (f b))
    (hT : 0 < n → TBodiesAt f Good As As' O P (n - 1)) {a a' : Expr}
    (h : TTr f Good As As' O P a a') : TSimAt f Good As As' O P n a a' := by
  induction h with
  | leaf ha ha' h => exact tsim_leaf ha ha' (tr_sim hP hG h n) hT
  | forall_ h => exact tsim_Forall h
  | and_ hs _ ih => exact tsim_PropAnd (trs_of_zip hs ih (fun _ _ h => h))
  | or_ hs _ ih => exact tsim_PropOr (trs_of_zip hs ih (fun _ _ h => h))
  | not_ _ ih => exact tsim_PropNot ih
  | implies _ _ ih1 ih2 => exact tsim_PropImplies ih1 ih2
  | equals _ _ ih1 ih2 => exact tsim_PropEquals ih1 ih2
  | if_ _ _ _ ih0 ih1 ih2 => exact tsim_PropIf ih0 ih1 ih2
  | extEquals hN ha hb hag => exact tsim_ExtEquals hN (tr_sim hP hG ha n) (tr_sim hP hG hb n) hag
  | extMember hN he ht hag =>
    exact tsim_ExtElementOfSet hN (tr_sim hP hG he n) (tr_sim hP hG ht n) hag
  | extSubset hN ha hb hag =>
    exact tsim_ExtSubsetOf hN (tr_sim hP hG ha n) (tr_sim hP hG hb n) hag
  | ref _ hr ih => exact fun env b he hb => hr _ _ _ (ih env b he hb)

/-- Where every good body is translated into its rewriting and every good proposition that a value
holds is translated as a proposition into its rewriting, every translation of propositions is
simulated at every fuel. -/
theorem ttr_sim (hP : GoodP Good P) (hG : ∀ b, Good b → Tr f Good As As' O P b (f b))
    (hGT : ∀ t, Good t → Inox.FMono.propForm t = true →
      Inox.FMono.propForm (f t) = true ∧ TTr f Good As As' O P t (f t))
    {a a' : Expr} (h : TTr f Good As As' O P a a') (n : Int) : TSimAt f Good As As' O P n a a' := by
  have hB : ∀ k : Nat, ∀ n : Int, n.toNat = k → TBodiesAt f Good As As' O P n := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro n hn t gt hp
      obtain ⟨hp', ht⟩ := hGT t gt hp
      exact ⟨hp', ttr_sim_at hP hG (fun _ => ih _ (by omega) _ rfl) ht⟩
  exact ttr_sim_at hP hG (fun _ => hB _ _ rfl) h

end

end Inox.InputNorm
