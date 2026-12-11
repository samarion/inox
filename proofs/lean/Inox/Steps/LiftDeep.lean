/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Steps.LiftAssumptions
import Inox.Steps.Quant

/-!
# Steps of the rule `lift-assumptions` deep in a body

Inox's simplifier lifts the assumptions of the body `B` of an assumption `assume p B` into its
condition (`SymbolOps.liftAssumptions`): each assumption of `q` that it reaches, through
quantifiers whose parameters have values, the operands of conjunctions and implications of
propositions and assumptions, becomes the condition `cs => q`, where `cs` are the conditions on the
way to it, and the body loses it. So `assume p (and a (forall ps (assume q b)))` becomes
`assume (and p (=> a q)) (and a (forall ps b))`.

`lw` finds the lifted conditions by going down `B` and its rewrite `B'` together. Where `B` holds
or fails, each lifted condition is `true` (`lw_sound`): either evaluation reaches the assumption, in
some instance of each quantifier on the way (there is one, as the types of the parameters have
values), where the conditions on the way are `true`, and then so is `q`; or a condition on the way
is `false`, the first that isn't `true` (`FP`), and the implication is `true`. The lifted conditions
and those on their way read no parameter of the quantifiers on the way, so they have the value in
each instance that they have outside (`Drop.feval_avoids`), and the conditions are of Boolean shape,
so that they are `true` or `false` where they hold or fail. `B'` holds or fails as `B` does, as
each assumption that it loses is `true` where it is reached.

The condition of `t'` is the conjunction of `p`, or its conjuncts, and of the lifted conditions,
in any order (`liftDeep`).
-/

namespace Inox.Steps.LiftDeep

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Steps.LiftAsm

/-- The conjuncts that a condition adds to the conditions of a path (`TopLevelAnds`). -/
def splitC : Nat → Expr → List Expr
  | 0, e => [e]
  | n + 1, e => match e with
    | .And es => es.flatMap (splitC n)
    | _ => [e]

/-- The condition `q` lifted from under the conditions `cs` (`Path.implies`). -/
def liftE (cs : List Expr) (q : Expr) : Expr :=
  if cs.isEmpty then q else .Implies (andJoin cs) q

/-- The lifted conditions: the conditions on the way, and the condition of the assumption. -/
abbrev Lifts := List (List Expr × Expr)

/-- `lw` of the operands of a conjunction: each operand is under the conditions of those before
it. -/
def lwList (f : List Expr → Expr → Expr → Option Lifts) :
    List Expr → List Expr → List Expr → Option Lifts
  | cs, a :: es, a' :: es' =>
    match f cs a a', lwList f (cs ++ splitC 64 a) es es' with
    | some l1, some l2 => some (l1 ++ l2)
    | _, _ => none
  | _, [], [] => some []
  | _, _, _ => none

/-- The conditions lifted out of `e` into its rewrite `e'`, under the conditions `cs`, where the
quantifiers on the way bind `bd`, where `rec` finds those of the subterms. -/
def lwCore (inhP : List Param → Bool) (rec : List Id → List Expr → Expr → Expr → Option Lifts)
    (bd : List Id) (cs : List Expr) : Expr → Expr → Option Lifts
  | .Assume q b, e' =>
    if avoids bd q && cs.all (fun c => avoids bd c && boolShaped 1000 c) then
      (rec bd (cs ++ splitC 64 q) b e').map ((cs, q) :: ·)
    else none
  | .Forall ps b, .Forall ps' b' =>
    if exprEq 1000 (.Forall ps (.BooleanLiteral true)) (.Forall ps' (.BooleanLiteral true)) &&
        cs.all (avoids (param_ids ps)) then
      (rec (bd ++ param_ids ps) cs b b').bind fun ls =>
        if ls.isEmpty || inhP ps then some ls else none
    else none
  | .PropAnd es, .PropAnd es' => lwList (rec bd) cs es es'
  | .PropImplies a b, .PropImplies a' b' =>
    (rec bd cs a a').bind fun l1 => (rec bd (cs ++ splitC 64 a) b b').map (l1 ++ ·)
  | _, _ => none

/-- `lwCore`, or no condition where `e'` is `e`. -/
def lw (inhP : List Param → Bool) : Nat → List Id → List Expr → Expr → Expr → Option Lifts
  | 0, _, _, e, e' => if exprEq 1000 e e' then some [] else none
  | n + 1, bd, cs, e, e' =>
    (lwCore inhP (lw inhP n) bd cs e e').or (if exprEq 1000 e e' then some [] else none)

/-- The conjuncts of a condition. -/
def conjs : Expr → List Expr
  | .And es => es
  | e => [e]

/-- A conjunct of the condition of `t'`: `p`, one of its conjuncts, a lifted condition, or a
conjunct of a lifted condition without conditions on its way. -/
def justified (p : Expr) (ls : Lifts) (c : Expr) : Bool :=
  exprEq 1000 c p || (conjs p).any (exprEq 1000 c) ||
    ls.any fun l => exprEq 1000 c (liftE l.1 l.2) || (l.1.isEmpty && (conjs l.2).any (exprEq 1000 c))

/-- `lift-assumptions`: the assumptions of the body of the assumption `t` are lifted into its
condition. -/
def liftDeep (inhP : List Param → Bool) (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Assume p B, .Assume C B' =>
    match lw inhP 1000 [] [] B B' with
    | some ls => (conjs C).all (justified p ls)
    | none => false
  | _, _ => false

/-! ## Conjunctions -/

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem andA_true {n : Int} {E : Env} : ∀ {es : List Expr},
    feval_andA A G O P n E es = .Ok (.BoolV true) →
      ∀ e ∈ es, feval_boolA A G O P n E e = .Ok true
  | [], _, e, he => by simp at he
  | a :: es, h, e, he => by
    rw [feval_andA] at h
    cases ha : feval_boolA A G O P n E a with
    | Ok b =>
      rw [ha] at h
      cases b with
      | true =>
        simp only [dite_true] at h
        rcases List.mem_cons.mp he with rfl | he
        · exact ha
        · exact andA_true h e he
      | false => simp at h
    | Stuck => rw [ha] at h; cases h
    | OutOfFuel => rw [ha] at h; cases h

/-- A list whose first element that isn't `true` is `false`, with the fuel `n`. -/
def FPk (A : Asm) (G : Graph) (O : Oracle) (P : Program) (n : Int) (E : Env) (cs : List Expr) :
    Prop :=
  ∃ pre x post, cs = pre ++ x :: post ∧ (∀ c ∈ pre, feval_boolA A G O P n E c = .Ok true) ∧
    feval_boolA A G O P n E x = .Ok false

theorem andA_false {n : Int} {E : Env} : ∀ {es : List Expr},
    feval_andA A G O P n E es = .Ok (.BoolV false) → FPk A G O P n E es
  | [], h => by simp [feval_andA] at h
  | a :: es, h => by
    rw [feval_andA] at h
    cases ha : feval_boolA A G O P n E a with
    | Ok b =>
      rw [ha] at h
      cases b with
      | true =>
        simp only [dite_true] at h
        obtain ⟨pre, x, post, rfl, hpre, hx⟩ := andA_false h
        refine ⟨a :: pre, x, post, rfl, fun c hc => ?_, hx⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ha
        · exact hpre c hc
      | false => exact ⟨[], a, es, rfl, by simp, ha⟩
    | Stuck => rw [ha] at h; cases h
    | OutOfFuel => rw [ha] at h; cases h

theorem andA_prefix {n : Int} {E : Env} {x : Expr} (hx : feval_boolA A G O P n E x = .Ok false)
    (post : List Expr) : ∀ {pre : List Expr}, (∀ c ∈ pre, feval_boolA A G O P n E c = .Ok true) →
      feval_andA A G O P n E (pre ++ x :: post) = .Ok (.BoolV false)
  | [], _ => by rw [List.nil_append, feval_andA, hx]; simp
  | a :: pre, h => by
    rw [List.cons_append, feval_andA, h a List.mem_cons_self]
    simp only [dite_true]
    exact andA_prefix hx post fun c hc => h c (List.mem_cons_of_mem _ hc)

theorem bool_val {n : Int} {E : Env} {e : Expr} {c : Bool}
    (h : feval_boolA A G O P n E e = .Ok c) : fevalA A G O P n E e = .Ok (.BoolV c) := by
  unfold feval_boolA at h
  split at h
  · next v hv => split at h <;> simp_all
  · cases h
  · cases h

theorem split_true {n : Int} {E : Env} : ∀ (k : Nat) {c : Expr},
    feval_boolA A G O P n E c = .Ok true → ∀ d ∈ splitC k c, feval_boolA A G O P n E d = .Ok true
  | 0, c, h, d, hd => by simp [splitC] at hd; rw [hd]; exact h
  | k + 1, c, h, d, hd => by
    unfold splitC at hd
    split at hd
    · next es =>
      obtain ⟨e, he, hd⟩ := List.mem_flatMap.mp hd
      have hv := bool_val h
      simp only [fevalA] at hv
      exact split_true k (andA_true hv e he) d hd
    · simp at hd; rw [hd]; exact h

theorem split_false {n : Int} {E : Env} : ∀ (k : Nat) {c : Expr},
    feval_boolA A G O P n E c = .Ok false → FPk A G O P n E (splitC k c)
  | 0, c, h => ⟨[], c, [], by simp [splitC], by simp, h⟩
  | k + 1, c, h => by
    unfold splitC
    split
    · next es =>
      have hv := bool_val h
      simp only [fevalA] at hv
      obtain ⟨pre, x, post, rfl, hpre, hx⟩ := andA_false hv
      obtain ⟨pre2, y, post2, hsx, hpre2, hy⟩ := split_false k hx
      refine ⟨pre.flatMap (splitC k) ++ pre2, y, post2 ++ post.flatMap (splitC k), ?_, ?_, hy⟩
      · simp [List.flatMap_append, hsx]
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨e, he, hd⟩ := List.mem_flatMap.mp hd
          exact split_true k (hpre e he) d hd
        · exact hpre2 d hd
    · exact ⟨[], c, [], rfl, by simp, h⟩

theorem andJoin_false {n : Int} {E : Env} {cs : List Expr} (h : FPk A G O P n E cs) :
    feval_boolA A G O P n E (andJoin cs) = .Ok false := by
  obtain ⟨pre, x, post, rfl, hpre, hx⟩ := h
  unfold andJoin
  split
  · next s hs =>
    cases pre with
    | nil => simp at hs; rw [← hs.1]; exact hx
    | cons a pre => simp at hs
  · unfold feval_boolA
    simp only [fevalA]
    rw [andA_prefix hx post hpre]

end

/-! ## Lifted conditions -/

section
variable {O : Oracle} {P : Program}

theorem liftE_true {n : Int} {E : Env} {cs : List Expr} {q : Expr}
    (hcs : ∀ c ∈ cs, feval_bool noGraph O P n E c = .Ok true)
    (hq : feval_bool noGraph O P n E q = .Ok true) :
    feval_bool noGraph O P n E (liftE cs q) = .Ok true := by
  unfold liftE
  split
  · exact hq
  · apply bool_of_val
    simp only [fevalA]
    simp [andJoin_true hcs, hq]

theorem liftE_fp {n : Int} {E : Env} {cs : List Expr} {q : Expr}
    (h : FPk (asmC noGraph O P) noGraph O P n E cs) :
    feval_bool noGraph O P n E (liftE cs q) = .Ok true := by
  have hne : cs.isEmpty = false := by
    obtain ⟨pre, x, post, rfl, -, -⟩ := h
    simp
  unfold liftE
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  apply bool_of_val
  simp only [fevalA]
  simp [andJoin_false h]

theorem avoidsL_of {X : List Id} : ∀ {es : List Expr}, (∀ e ∈ es, avoids X e = true) →
    avoidsL X es = true
  | [], _ => by simp [avoidsL]
  | e :: es, h => by
    simp only [avoidsL, Bool.and_eq_true]
    exact ⟨h e List.mem_cons_self, avoidsL_of fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem avoids_liftE {X : List Id} {cs : List Expr} {q : Expr}
    (hcs : ∀ c ∈ cs, avoids X c = true) (hq : avoids X q = true) : avoids X (liftE cs q) = true := by
  unfold liftE
  split
  · exact hq
  · simp only [avoids, Bool.and_eq_true]
    refine ⟨?_, hq⟩
    unfold andJoin
    split
    · exact hcs _ List.mem_cons_self
    · simp only [avoids]; exact avoidsL_of hcs

/-- A condition that reads no variable of `X` is `true` in an environment whose variables outside
`X` have the values that they have in another one, where it is `true` there. -/
theorem bool_transfer {X : List Id} {tys : List TypeBinding} {vs vs' : List Binding}
    (h : ∀ y, y ∉ X → lookup_var vs y = lookup_var vs' y) {n : Int} {e : Expr} {c : Bool}
    (he : avoids X e = true) (hv : feval_bool noGraph O P n (.Env tys vs) e = .Ok c) :
    feval_bool noGraph O P n (.Env tys vs') e = .Ok c := by
  unfold feval_boolA at hv ⊢
  rw [← feval_avoids h e he]
  exact hv

end

/-! ## The shape of the lifted conditions -/

/-- The lifted conditions of `ls` are under the conditions `cs` and others, all of Boolean shape,
and they and their conditions read no variable that the quantifiers on the way bind, which `bd`
starts. -/
def St (bd : List Id) (cs : List Expr) (ls : Lifts) : Prop :=
  ∀ l ∈ ls, ∃ more X, l.1 = cs ++ more ∧
    (∀ c ∈ l.1, avoids (bd ++ X) c = true ∧ boolShaped 1000 c = true) ∧ avoids (bd ++ X) l.2 = true

theorem St.weaken {bd : List Id} {cs m : List Expr} {ls : Lifts} (h : St bd (cs ++ m) ls) :
    St bd cs ls := fun l hl => by
  obtain ⟨more, X, h1, h2, h3⟩ := h l hl
  exact ⟨m ++ more, X, by rw [h1, List.append_assoc], h2, h3⟩

theorem St.app {bd : List Id} {cs : List Expr} {l1 l2 : Lifts} (h1 : St bd cs l1)
    (h2 : St bd cs l2) : St bd cs (l1 ++ l2) := fun l hl =>
  (List.mem_append.mp hl).elim (h1 l) (h2 l)

theorem St.deeper {bd Y : List Id} {cs : List Expr} {ls : Lifts} (h : St (bd ++ Y) cs ls) :
    St bd cs ls := fun l hl => by
  obtain ⟨more, X, h1, h2, h3⟩ := h l hl
  exact ⟨more, Y ++ X, h1, by simpa [List.append_assoc] using h2,
    by simpa [List.append_assoc] using h3⟩

theorem St.nil {bd : List Id} {cs : List Expr} : St bd cs [] := fun _ hl => by simp at hl

theorem lwList_st {bd : List Id} {f : List Expr → Expr → Expr → Option Lifts}
    (hf : ∀ cs a a' ls, f cs a a' = some ls → St bd cs ls) :
    ∀ {cs es es' : List Expr} {ls : Lifts}, lwList f cs es es' = some ls → St bd cs ls
  | cs, a :: es, a' :: es', ls, h => by
    simp only [lwList] at h
    split at h
    · next l1 l2 h1 h2 =>
      cases h
      exact (hf _ _ _ _ h1).app (lwList_st hf h2).weaken
    · cases h
  | _, [], [], ls, h => by simp only [lwList, Option.some.injEq] at h; subst h; exact St.nil
  | _, [], _ :: _, _, h => by simp [lwList] at h
  | _, _ :: _, [], _, h => by simp [lwList] at h

theorem lwCore_st {inhP : List Param → Bool} {rec : List Id → List Expr → Expr → Expr → Option Lifts}
    (hrec : ∀ bd cs e e' ls, rec bd cs e e' = some ls → St bd cs ls) {bd : List Id}
    {cs : List Expr} {e e' : Expr} {ls : Lifts} (h : lwCore inhP rec bd cs e e' = some ls) :
    St bd cs ls := by
  unfold lwCore at h
  split at h
  · next _ q b =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      cases hr : rec bd (cs ++ splitC 64 q) b e' with
      | none => rw [hr] at h; cases h
      | some l =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        intro l0 hl0
        rcases List.mem_cons.mp hl0 with rfl | hl0
        · refine ⟨[], [], by simp, fun c hc' => ?_, by simpa using hc.1⟩
          have := hc.2 c hc'
          exact ⟨by simpa using this.1, this.2⟩
        · exact (hrec _ _ _ _ _ hr).weaken l0 hl0
    · cases h
  · next ps b ps' b' =>
    split at h
    · cases hr : rec (bd ++ param_ids ps) cs b b' with
      | none => rw [hr] at h; cases h
      | some l =>
        rw [hr] at h
        simp only [Option.bind_some] at h
        split at h
        · cases h; exact (hrec _ _ _ _ _ hr).deeper
        · cases h
    · cases h
  · exact lwList_st (fun cs a a' ls h => hrec bd cs a a' ls h) h
  · next a b a' b' =>
    cases h1 : rec bd cs a a' with
    | none => rw [h1] at h; cases h
    | some l1 =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      cases h2 : rec bd (cs ++ splitC 64 a) b b' with
      | none => rw [h2] at h; cases h
      | some l2 =>
        rw [h2] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact (hrec _ _ _ _ _ h1).app (hrec _ _ _ _ _ h2).weaken
  · cases h

theorem lw_none {e e' : Expr} {ls : Lifts}
    (h : (if exprEq 1000 e e' = true then some [] else none) = some ls) : e = e' ∧ ls = [] := by
  split at h
  · next he => cases h; exact ⟨exprEq_eq _ _ _ he, rfl⟩
  · cases h

theorem lw_st {inhP : List Param → Bool} :
    ∀ n bd cs e e' ls, lw inhP n bd cs e e' = some ls → St bd cs ls
  | 0, bd, cs, e, e', ls, h => by
    simp only [lw] at h
    rw [(lw_none h).2]
    exact St.nil
  | n + 1, bd, cs, e, e', ls, h => by
    simp only [lw] at h
    cases hc : lwCore inhP (lw inhP n) bd cs e e' with
    | some l =>
      rw [hc] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      exact lwCore_st (lw_st n) hc
    | none =>
      rw [hc] at h
      simp only [Option.none_or] at h
      rw [(lw_none h).2]
      exact St.nil

/-! ## The lifted conditions are `true` -/

section
variable {O : Oracle} {P : Program}

/-- Where `e` holds or fails, under conditions `cs` whose conditions of Boolean shape are `true`,
in an environment whose variables outside `bd` have their values in `vars0`, the lifted conditions
`ls` are `true` in `vars0`, and `e'` holds or fails as `e` does. -/
def Snd (O : Oracle) (P : Program) (bd : List Id) (cs : List Expr) (e e' : Expr) (ls : Lifts) :
    Prop :=
  ∀ (tys : List TypeBinding) (vars0 vs : List Binding),
    (∀ y, y ∉ bd → lookup_var vs y = lookup_var vars0 y) →
    (∀ c ∈ cs, boolShaped 1000 c = true → ∃ k, feval_bool noGraph O P k (.Env tys vs) c = .Ok true) →
    ∀ m r, ftruth noGraph O P m (.Env tys vs) e = .Ok r →
      (∀ l ∈ ls, ∃ k, feval_bool noGraph O P k (.Env tys vars0) (liftE l.1 l.2) = .Ok true) ∧
        ∃ m', ftruth noGraph O P m' (.Env tys vs) e' = .Ok r

theorem bshape_and (es : List Expr) : boolShaped 1000 (.And es) = true := rfl

/-- The conjuncts that a condition that holds adds to the path are `true`, where they are of
Boolean shape. -/
theorem gate_true {m : Int} {E : Env} {a : Expr} (h : ftruth noGraph O P m E a = .Ok true) :
    ∀ d ∈ splitC 64 a, boolShaped 1000 d = true →
      ∃ k, feval_bool noGraph O P k E d = .Ok true := by
  intro d hd hbd
  cases hb : boolShaped 1000 a with
  | true =>
    have hv := (Inox.Steps.Quant.truth_bool hb).1 h
    exact ⟨m, split_true 64 (bool_of_val hv) d hd⟩
  | false =>
    unfold splitC at hd
    split at hd
    · next es => rw [bshape_and] at hb; cases hb
    · simp at hd; subst hd; rw [hb] at hbd; cases hbd

/-- The conjuncts that a condition that fails adds to the path, where they are of Boolean shape,
have a first one that isn't `true`, and is `false`. -/
theorem gate_false {m : Int} {E : Env} {a : Expr} (h : ftruth noGraph O P m E a = .Ok false)
    (hs : ∀ d ∈ splitC 64 a, boolShaped 1000 d = true) :
    ∃ k, FPk (asmC noGraph O P) noGraph O P k E (splitC 64 a) := by
  have hb : boolShaped 1000 a = true := by
    have hs' := hs
    unfold splitC at hs'
    split at hs'
    · exact bshape_and _
    · exact hs' a (by simp)
  exact ⟨m, split_false 64 (bool_of_val ((Inox.Steps.Quant.truth_bool hb).1 h))⟩

/-- The lifted conditions under conditions of which the first that isn't `true` is `false` are
`true`. -/
theorem unreached (hO : O.Sound) {bd : List Id} {cs D : List Expr} {ls : Lifts}
    (hst : St bd (cs ++ D) ls) {tys : List TypeBinding} {vars0 vs : List Binding}
    (hag : ∀ y, y ∉ bd → lookup_var vs y = lookup_var vars0 y)
    (hcs : ∀ c ∈ cs, boolShaped 1000 c = true →
      ∃ k, feval_bool noGraph O P k (.Env tys vs) c = .Ok true)
    (hD : (∀ d ∈ D, boolShaped 1000 d = true) →
      ∃ k, FPk (asmC noGraph O P) noGraph O P k (.Env tys vs) D) :
    ∀ l ∈ ls, ∃ k, feval_bool noGraph O P k (.Env tys vars0) (liftE l.1 l.2) = .Ok true := by
  intro l hl
  obtain ⟨more, X, h1, h2, h3⟩ := hst l hl
  have hin : ∀ c, c ∈ cs ++ D → c ∈ l.1 := fun c hc => by
    rw [h1]; exact List.mem_append_left _ hc
  obtain ⟨K1, hK1⟩ := common_fuel (P := P) hO cs fun c hc =>
    hcs c hc (h2 c (hin c (List.mem_append_left _ hc))).2
  obtain ⟨k2, pre, x, post, hD', hpre, hx⟩ :=
    hD fun d hd => (h2 d (hin d (List.mem_append_right _ hd))).2
  have hfp : FPk (asmC noGraph O P) noGraph O P (max K1 k2) (.Env tys vs) l.1 := by
    refine ⟨cs ++ pre, x, post ++ more, by rw [h1, hD']; simp, fun c hc => ?_,
      bool_mono hO (by omega) hx⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact bool_mono hO (by omega) (hK1 c hc)
    · exact bool_mono hO (by omega) (hpre c hc)
  refine ⟨max K1 k2, bool_transfer (X := bd ++ X) (fun y hy => hag y fun hb => hy
    (List.mem_append_left _ hb)) (avoids_liftE (fun c hc => (h2 c hc).1) h3) (liftE_fp hfp)⟩

theorem truth_all_up (hO : O.Sound) {n m : Int} (hle : n ≤ m) {E : Env} {es : List Expr}
    {r : Bool} (h : ftruth_all noGraph O P n E es = .Ok r) :
    ftruth_all noGraph O P m E es = .Ok r := by
  have := Inox.Steps.Quant.tmono hO hle (e := .PropAnd es) (by rw [ftruthA]; exact h)
  rw [ftruthA] at this
  exact this

theorem lwList_sound (hO : O.Sound) {bd : List Id} {f : List Expr → Expr → Expr → Option Lifts}
    (hf : ∀ cs a a' ls, f cs a a' = some ls → Snd O P bd cs a a' ls)
    (hfst : ∀ cs a a' ls, f cs a a' = some ls → St bd cs ls) :
    ∀ {cs es es' : List Expr} {ls : Lifts}, lwList f cs es es' = some ls →
      ∀ (tys : List TypeBinding) (vars0 vs : List Binding),
        (∀ y, y ∉ bd → lookup_var vs y = lookup_var vars0 y) →
        (∀ c ∈ cs, boolShaped 1000 c = true →
          ∃ k, feval_bool noGraph O P k (.Env tys vs) c = .Ok true) →
        ∀ m r, ftruth_all noGraph O P m (.Env tys vs) es = .Ok r →
          (∀ l ∈ ls, ∃ k, feval_bool noGraph O P k (.Env tys vars0) (liftE l.1 l.2) = .Ok true) ∧
            ∃ m', ftruth_all noGraph O P m' (.Env tys vs) es' = .Ok r
  | cs, a :: es, a' :: es', ls, h, tys, vars0, vs, hag, hcs, m, r, ht => by
    simp only [lwList] at h
    split at h
    · next l1 l2 h1 h2 =>
      cases h
      rw [ftruth_allA] at ht
      cases ha : ftruth noGraph O P m (.Env tys vs) a with
      | Ok c =>
        rw [ha] at ht
        cases c with
        | true =>
          simp only [dite_true] at ht
          obtain ⟨hl1, m1, ha'⟩ := hf _ _ _ _ h1 tys vars0 vs hag hcs m true ha
          obtain ⟨hl2, m2, hes'⟩ := lwList_sound hO hf hfst h2 tys vars0 vs hag (fun c hc hb => by
            rcases List.mem_append.mp hc with hc | hc
            · exact hcs c hc hb
            · exact gate_true ha c hc hb) m r ht
          refine ⟨fun l hl => ?_, max m1 m2, ?_⟩
          · rcases List.mem_append.mp hl with hl | hl
            · exact hl1 l hl
            · exact hl2 l hl
          · rw [ftruth_allA, Inox.Steps.Quant.tmono hO (show m1 ≤ max m1 m2 by omega) ha']
            simp only [dite_true]
            exact truth_all_up hO (by omega) hes'
        | false =>
          simp only [Bool.false_eq_true, dite_false] at ht
          cases ht
          obtain ⟨hl1, m1, ha'⟩ := hf _ _ _ _ h1 tys vars0 vs hag hcs m false ha
          refine ⟨fun l hl => ?_, m1, ?_⟩
          · rcases List.mem_append.mp hl with hl | hl
            · exact hl1 l hl
            · exact unreached hO (lwList_st hfst h2) hag hcs (gate_false ha) l hl
          · rw [ftruth_allA, ha']
            simp
      | Stuck => rw [ha] at ht; cases ht
      | OutOfFuel => rw [ha] at ht; cases ht
    · cases h
  | _, [], [], ls, h, tys, vars0, vs, hag, hcs, m, r, ht => by
    simp only [lwList, Option.some.injEq] at h
    subst h
    rw [ftruth_allA] at ht
    cases ht
    exact ⟨fun _ hl => by simp at hl, m, by rw [ftruth_allA]⟩
  | _, [], _ :: _, _, h, _, _, _, _, _, _, _, _ => by simp [lwList] at h
  | _, _ :: _, [], _, h, _, _, _, _, _, _, _, _ => by simp [lwList] at h

theorem lwCore_sound (hO : O.Sound) {inhP : List Param → Bool}
    (hI : ∀ ps, inhP ps = true → ∀ env, ∃ vs, O.params_have_types P env vs ps = true)
    {rec : List Id → List Expr → Expr → Expr → Option Lifts}
    (hrec : ∀ bd cs e e' ls, rec bd cs e e' = some ls → Snd O P bd cs e e' ls)
    (hrecst : ∀ bd cs e e' ls, rec bd cs e e' = some ls → St bd cs ls) {bd : List Id}
    {cs : List Expr} {e e' : Expr} {ls : Lifts} (h : lwCore inhP rec bd cs e e' = some ls) :
    Snd O P bd cs e e' ls := by
  intro tys vars0 vs hag hcs m r ht
  unfold lwCore at h
  split at h
  · next _ q b =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      cases hr : rec bd (cs ++ splitC 64 q) b e' with
      | none => rw [hr] at h; cases h
      | some l =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hq, m1, hb⟩ := assume_inv ht
        obtain ⟨hl, m', he'⟩ := hrec _ _ _ _ _ hr tys vars0 vs hag (fun c hc' hbc => by
          rcases List.mem_append.mp hc' with hc' | hc'
          · exact hcs c hc' hbc
          · exact ⟨m, split_true 64 hq c hc'⟩) m1 r hb
        refine ⟨fun l0 hl0 => ?_, m', he'⟩
        rcases List.mem_cons.mp hl0 with rfl | hl0
        · obtain ⟨K, hK⟩ := common_fuel (P := P) hO cs fun c hc' => hcs c hc' (hc.2 c hc').2
          refine ⟨max K m, bool_transfer (X := bd) hag
            (avoids_liftE (fun c hc' => (hc.2 c hc').1) hc.1) (liftE_true (fun c hc' => ?_) ?_)⟩
          · exact bool_mono hO (by omega) (hK c hc')
          · exact bool_mono hO (by omega) hq
        · exact hl l0 hl0
    · cases h
  · next ps b ps' b' =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      have hps : ps' = ps := by
        have := exprEq_eq _ _ _ hc.1
        simp only [Expr.Forall.injEq] at this
        exact this.1.symm
      subst hps
      cases hr : rec (bd ++ param_ids ps') cs b b' with
      | none => rw [hr] at h; cases h
      | some l =>
        rw [hr] at h
        simp only [Option.bind_some] at h
        split at h
        · next hin =>
          cases h
          -- An instance of the quantifier binds its parameters.
          have inst : ∀ vals c, O.params_have_types P (.Env tys vs) vals ps' = true →
              ∀ m1, ftinstance noGraph O P m1 (.Env tys vs) ps' vals b = .Ok c →
                (∀ l0 ∈ ls, ∃ k, feval_bool noGraph O P k (.Env tys vars0) (liftE l0.1 l0.2) =
                  .Ok true) ∧
                  ∃ m2, ftinstance noGraph O P m2 (.Env tys vs) ps' vals b' = .Ok c := by
            intro vals c hvals m1 hm1
            obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps') vals
              (by rw [param_ids_length]; exact params_length hO hvals)
            have hout : ∀ y, y ∉ param_ids ps' → lookup_var (append_env bs vs) y = lookup_var vs y :=
              fun y hy => lookup_append_out bs vs y (by rw [Inox.Scoped.bind_all_keys hbs]; exact hy)
            simp only [ftinstanceA, hbs] at hm1 ⊢
            obtain ⟨hl, m2, hb'⟩ := hrec _ _ _ _ _ hr tys vars0 (append_env bs vs)
              (fun y hy => by
                rw [hout y fun h' => hy (List.mem_append_right _ h')]
                exact hag y fun h' => hy (List.mem_append_left _ h'))
              (fun c hc' hbc => by
                obtain ⟨k, hk⟩ := hcs c hc' hbc
                exact ⟨k, bool_transfer (X := param_ids ps') (fun y hy => (hout y hy).symm)
                  (hc.2 c hc') hk⟩) m1 c hm1
            exact ⟨hl, m2, hb'⟩
          rw [Inox.FMono.ftruth_forall] at ht
          cases r with
          | false =>
            obtain ⟨hw, vals, hvals, m1, hm1⟩ := (Inox.FMono.asmC_false_iff hO).1 ht
            obtain ⟨hl, m2, hm2⟩ := inst vals false hvals m1 hm1
            exact ⟨hl, 0, (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).2
              ((Inox.FMono.asmC_false_iff hO).2 ⟨hw, vals, hvals, m2, hm2⟩)⟩
          | true =>
            obtain ⟨hw, hall⟩ := (Inox.FMono.asmC_true_iff hO).1 ht
            refine ⟨fun l0 hl0 => ?_, 0, (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).2
              ((Inox.FMono.asmC_true_iff hO).2 ⟨hw, fun vals hvals => ?_⟩)⟩
            · have hinh : inhP ps' = true := by
                cases hle : ls.isEmpty with
                | true => simp at hle; subst hle; simp at hl0
                | false => simpa [hle] using hin
              obtain ⟨vals, hvals⟩ := hI ps' hinh (.Env tys vs)
              obtain ⟨m1, hm1⟩ := hall vals hvals
              exact (inst vals true hvals m1 hm1).1 l0 hl0
            · obtain ⟨m1, hm1⟩ := hall vals hvals
              exact (inst vals true hvals m1 hm1).2
        · cases h
    · cases h
  · next es es' =>
    have ht' : ftruth_all noGraph O P m (.Env tys vs) es = .Ok r := by rw [ftruthA] at ht; exact ht
    obtain ⟨hl, m', hes'⟩ := lwList_sound hO (fun cs a a' ls h => hrec bd cs a a' ls h)
      (fun cs a a' ls h => hrecst bd cs a a' ls h) h tys vars0 vs hag hcs m r ht'
    exact ⟨hl, m', by rw [ftruthA]; exact hes'⟩
  · next a b a' b' =>
    cases h1 : rec bd cs a a' with
    | none => rw [h1] at h; cases h
    | some l1 =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      cases h2 : rec bd (cs ++ splitC 64 a) b b' with
      | none => rw [h2] at h; cases h
      | some l2 =>
        rw [h2] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        rw [ftruthA] at ht
        cases ha : ftruth noGraph O P m (.Env tys vs) a with
        | Ok c =>
          rw [ha] at ht
          cases c with
          | true =>
            simp only [dite_true] at ht
            obtain ⟨hl1, m1, ha'⟩ := hrec _ _ _ _ _ h1 tys vars0 vs hag hcs m true ha
            obtain ⟨hl2, m2, hb'⟩ := hrec _ _ _ _ _ h2 tys vars0 vs hag (fun c hc hb => by
              rcases List.mem_append.mp hc with hc | hc
              · exact hcs c hc hb
              · exact gate_true ha c hc hb) m r ht
            refine ⟨fun l hl => ?_, max m1 m2, ?_⟩
            · rcases List.mem_append.mp hl with hl | hl
              · exact hl1 l hl
              · exact hl2 l hl
            · rw [ftruthA, Inox.Steps.Quant.tmono hO (show m1 ≤ max m1 m2 by omega) ha']
              simp only [dite_true]
              exact Inox.Steps.Quant.tmono hO (by omega) hb'
          | false =>
            simp only [Bool.false_eq_true, dite_false] at ht
            cases ht
            obtain ⟨hl1, m1, ha'⟩ := hrec _ _ _ _ _ h1 tys vars0 vs hag hcs m false ha
            refine ⟨fun l hl => ?_, m1, ?_⟩
            · rcases List.mem_append.mp hl with hl | hl
              · exact hl1 l hl
              · exact unreached hO (hrecst _ _ _ _ _ h2) hag hcs (gate_false ha) l hl
            · rw [ftruthA, ha']
              simp
        | Stuck => rw [ha] at ht; cases ht
        | OutOfFuel => rw [ha] at ht; cases ht
  · cases h

theorem lw_sound (hO : O.Sound) {inhP : List Param → Bool}
    (hI : ∀ ps, inhP ps = true → ∀ env, ∃ vs, O.params_have_types P env vs ps = true) :
    ∀ n bd cs e e' ls, lw inhP n bd cs e e' = some ls → Snd O P bd cs e e' ls
  | 0, bd, cs, e, e', ls, h => by
    simp only [lw] at h
    obtain ⟨rfl, rfl⟩ := lw_none h
    exact fun _ _ _ _ _ m _ ht => ⟨fun _ hl => by simp at hl, m, ht⟩
  | n + 1, bd, cs, e, e', ls, h => by
    simp only [lw] at h
    cases hc : lwCore inhP (lw inhP n) bd cs e e' with
    | some l =>
      rw [hc] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      exact lwCore_sound hO hI (lw_sound hO hI n) (lw_st n) hc
    | none =>
      rw [hc] at h
      simp only [Option.none_or] at h
      obtain ⟨rfl, rfl⟩ := lw_none h
      exact fun _ _ _ _ _ m _ ht => ⟨fun _ hl => by simp at hl, m, ht⟩

theorem conjs_true {n : Int} {E : Env} {e : Expr} (h : feval_bool noGraph O P n E e = .Ok true) :
    ∀ c ∈ conjs e, feval_bool noGraph O P n E c = .Ok true := by
  intro c hc
  unfold conjs at hc
  split at hc
  · next es =>
    have hv := bool_val h
    simp only [fevalA] at hv
    exact andA_true hv c hc
  · simp at hc; subst hc; exact h

theorem of_conjs (hO : O.Sound) {E : Env} {e : Expr}
    (h : ∀ c ∈ conjs e, ∃ k, feval_bool noGraph O P k E c = .Ok true) :
    ∃ k, feval_bool noGraph O P k E e = .Ok true := by
  unfold conjs at h
  split at h
  · next es =>
    obtain ⟨K, hK⟩ := common_fuel (P := P) hO es h
    exact ⟨K, and_true hK⟩
  · exact h e (by simp)

theorem liftDeep_sound (hO : O.Sound) {inhP : List Param → Bool}
    (hI : ∀ ps, inhP ps = true → ∀ env, ∃ vs, O.params_have_types P env vs ps = true)
    {Fs : List Fact} {t t' : Expr} (h : liftDeep inhP Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold liftDeep at h
  split at h
  · next p B C B' =>
    split at h
    · next ls hls =>
      cases env with
      | Env tys vars =>
      obtain ⟨hp, m1, hB⟩ := assume_inv ht
      obtain ⟨hl, m2, hB'⟩ := lw_sound hO hI _ _ _ _ _ _ hls tys vars vars (fun _ _ => rfl)
        (fun c hc => by simp at hc) m1 r hB
      obtain ⟨k, hk⟩ := of_conjs (P := P) hO (E := .Env tys vars) (e := C) fun c hc => by
        have hj := List.all_eq_true.mp h c hc
        unfold justified at hj
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hj
        rcases hj with (hj | ⟨d, hd, hj⟩) | ⟨l, hl', hj | ⟨hemp, d, hd, hj⟩⟩
        · rw [exprEq_eq _ _ _ hj]; exact ⟨fuel, hp⟩
        · rw [exprEq_eq _ _ _ hj]; exact ⟨fuel, conjs_true hp d hd⟩
        · rw [exprEq_eq _ _ _ hj]; exact hl l hl'
        · obtain ⟨k, hk⟩ := hl l hl'
          have hq : feval_bool noGraph O P k (.Env tys vars) l.2 = .Ok true := by
            unfold liftE at hk; simp only [hemp, ↓reduceIte] at hk; exact hk
          rw [exprEq_eq _ _ _ hj]; exact ⟨k, conjs_true hq d hd⟩
      exact assume_of hO hk hB'
    · cases h
  · cases h

end

end Inox.Steps.LiftDeep
