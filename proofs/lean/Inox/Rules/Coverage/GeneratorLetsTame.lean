/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach
public import Inox.Rules.Coverage.GeneratorCone
public import Inox.Rules.Coverage.GeneratorInoxOps

@[expose] public section

/-!
# Replacing the mark of a let variable keeps a term tame

`recLets` walks the body of a let with the marked value `m` of each variable replaced by the symbol `bd` that
the variable is bound to (`replaceT m bd 1000 b`). The proofs that the calls of the generator are reached walk
that body as they walk the source, under `TameAt`, so the replacement has to keep it.

- The shape of a replaced term (`rt_view`), read back (`rt_ite`, `rt_and`, …): a replaced node that isn't `bd`
  is the node with its arguments replaced. `Rt m bd u u'` says that `u'` is `u` replaced, to some depth.
- The readings of the marks commute with the replacement: `assumeOf_rt`, `letVarOf_rt`, `letOf_rt`,
  `markOf_rt`, and `NoShadow` is kept (`noShadow_rt`).
- `andParts`, `orParts` and `letMarks` of a replaced term are those of the term, replaced (`andParts_rt`, …).
- `mentions` and calls: `mentions_rt_false`, `mentions_rt_true`, `call_rt`. Whether a term is special is a
  property of the operations (`ReplHyp`), which `inoxOps` has (`inoxOps_replHyp`).
- `andC_rt`, `orC_rt`, `visited_rt`: the operands that `andC`/`orC` keep, and those that `rec` visits, are kept
  where the replacement tells the subterms that it reaches apart (`SubOut`).
- `termSize_rt`: the replacement doesn't make a term bigger.
- `tameF_rtP`: **the replacement keeps `TameF`** (`TameAt` without its let fields, in the form that it takes once
  lets are walked), given that it tells apart the subterms that it reaches. Two cases of it:
  - `tameF_rt`: the symbol is fresh in the term (`mentionsName`), at any depth;
  - `tameF_rt_full`: the symbol is a constant whose name occurs in the term only inside copies of the mark
    (`nameOnlyIn`, a `Bool`), and the depth covers the term (`termSize t ≤ k`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

namespace LetsTame

/-- `u'` is `u` with `m` replaced by `bd`, to some depth. -/
def Rt (m bd u u' : SmtTerm) : Prop := ∃ j, u' = replaceT m bd j u

theorem Rt.refl (m bd u : SmtTerm) : Rt m bd u u := ⟨0, rfl⟩

section
variable {m bd : SmtTerm}

theorem replaceT_zero (u : SmtTerm) : replaceT m bd 0 u = u := rfl

theorem map_replaceT_zero (l : List SmtTerm) : l.map (replaceT m bd 0) = l := by
  have : replaceT m bd 0 = id := funext fun _ => rfl
  rw [this, List.map_id]

/-- A replaced node is `bd`, where it is `m` and the depth isn't `0`, or the node with its arguments replaced
one level less deep. -/
theorem rt_view (k : Nat) (e : SmtTerm) :
    (e = m ∧ k ≠ 0 ∧ replaceT m bd k e = bd) ∨
      ((e ≠ m ∨ k = 0) ∧ replaceT m bd k e = withArgsOf e ((argsOf e).map (replaceT m bd (k - 1)))) := by
  cases k with
  | zero => exact .inr ⟨.inr rfl, by rw [Nat.zero_sub, map_replaceT_zero, withArgsOf_self]; rfl⟩
  | succ k =>
    rw [replaceT_succ]
    by_cases h : e = m
    · exact .inl ⟨h, by omega, by simp [h]⟩
    · exact .inr ⟨.inl h, by simp [h]⟩

theorem rt_ne {k : Nat} {e : SmtTerm} (h : e ≠ m) :
    replaceT m bd k e = withArgsOf e ((argsOf e).map (replaceT m bd (k - 1))) := by
  rcases rt_view k e with ⟨h', _h1⟩ | ⟨_h1, h'⟩
  · exact absurd h' h
  · exact h'

variable (hbd : ∃ s T, bd = .UConst s T)
include hbd

/-- A replaced node that is no constant is the node with its arguments replaced. -/
theorem rt_of_ne {k : Nat} {e : SmtTerm} (h : ∀ s T, replaceT m bd k e ≠ .UConst s T) :
    replaceT m bd k e = withArgsOf e ((argsOf e).map (replaceT m bd (k - 1))) := by
  rcases rt_view (m := m) (bd := bd) k e with h' | h'
  · obtain ⟨s, T, rfl⟩ := hbd; exact (h s T h'.2.2).elim
  · exact h'.2

theorem rt_ite {k : Nat} {e c' x' y' : SmtTerm} (h : replaceT m bd k e = .ite c' x' y') :
    ∃ c x y, e = .ite c x y ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x ∧ y' = replaceT m bd (k - 1) y := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.ite.injEq] at hj
  exact ⟨_, _, _, rfl, hj⟩

theorem rt_xor {k : Nat} {e c' x' : SmtTerm} (h : replaceT m bd k e = .xor c' x') :
    ∃ c x, e = .xor c x ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.xor.injEq] at hj
  exact ⟨_, _, rfl, hj⟩

theorem rt_eq {k : Nat} {e c' x' : SmtTerm} (h : replaceT m bd k e = .eq c' x') :
    ∃ c x, e = .eq c x ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.eq.injEq] at hj
  exact ⟨_, _, rfl, hj⟩

theorem rt_and {k : Nat} {e c' x' : SmtTerm} (h : replaceT m bd k e = .and c' x') :
    ∃ c x, e = .and c x ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.and.injEq] at hj
  exact ⟨_, _, rfl, hj⟩

theorem rt_or {k : Nat} {e c' x' : SmtTerm} (h : replaceT m bd k e = .or c' x') :
    ∃ c x, e = .or c x ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.or.injEq] at hj
  exact ⟨_, _, rfl, hj⟩

theorem rt_imp {k : Nat} {e c' x' : SmtTerm} (h : replaceT m bd k e = .imp c' x') :
    ∃ c x, e = .imp c x ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.imp.injEq] at hj
  exact ⟨_, _, rfl, hj⟩

theorem rt_apply {k : Nat} {e c' x' : SmtTerm} (h : replaceT m bd k e = .Apply c' x') :
    ∃ c x, e = .Apply c x ∧ c' = replaceT m bd (k - 1) c ∧ x' = replaceT m bd (k - 1) x := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.Apply.injEq] at hj
  exact ⟨_, _, rfl, hj⟩

theorem rt_bool {k : Nat} {e : SmtTerm} {b : Bool} (h : replaceT m bd k e = .Boolean b) : e = .Boolean b := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.Boolean.injEq] at hj
  rw [hj]

theorem rt_string {k : Nat} {e : SmtTerm} {s : native_String} (h : replaceT m bd k e = .String s) : e = .String s := by
  have hj := rt_of_ne hbd (k := k) (e := e) (by rw [h]; intro _ _ h; cases h)
  rw [h] at hj
  cases e <;> simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    reduceCtorEq, SmtTerm.String.injEq] at hj
  rw [hj]

theorem rt_forall {k : Nat} {e : SmtTerm} (h : isForall (replaceT m bd k e) = true) : isForall e = true := by
  rcases rt_view (m := m) (bd := bd) k e with h' | h'
  · obtain ⟨s, T, rfl⟩ := hbd; rw [h'.2.2] at h; simp [isForall] at h
  · rw [h'.2] at h
    cases e <;> simp_all [withArgsOf, isForall]

end

section
variable {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) (hbd : ∃ s T, bd = .UConst s T)

include hm in
theorem ne_of_not_ite {u : SmtTerm} (hu : ∀ c x y, u ≠ .ite c x y) : u ≠ m := by
  obtain ⟨c, x, y, rfl⟩ := hm; exact hu c x y

include hm in
/-- A node without arguments other than `m` is kept. -/
theorem rt_leaf {u : SmtTerm} (h0 : argsOf u = []) : ∀ k, replaceT m bd k u = u
  | 0 => rfl
  | k + 1 => by
    have hne : u ≠ m := by obtain ⟨c, x, y, rfl⟩ := hm; intro h; subst h; simp [argsOf] at h0
    rw [replaceT_succ]; simp only [hne, ↓reduceIte, h0, List.map_nil]; exact withArgsOf_of_nil u _ h0

/-- A term in which `m` doesn't occur is kept. -/
theorem rt_free : ∀ (k : Nat) (u : SmtTerm), Free (fun s => s = m) u → replaceT m bd k u = u
  | 0, _, _ => rfl
  | k + 1, u, h => by
    have hne : ¬ u = m := h.not
    rw [replaceT_succ]; simp only [hne, ↓reduceIte]
    rw [List.map_congr_left (g := id) fun a ha => rt_free k a (h.args a ha), List.map_id, withArgsOf_self]

include hm in
/-- The condition of the mark of a let variable, in which `m` doesn't occur. -/
theorem free_letLit (x y : native_String) :
    Free (fun s => s = m) (.xor (.eq (.String x) (.String y)) (.Boolean true)) := by
  obtain ⟨c, a, b, rfl⟩ := hm
  have hs : ∀ z, Free (fun s => s = SmtTerm.ite c a b) (.String z) :=
    fun z => ⟨fun h => (by cases h), by simp [argsOf], by simp [bodiesOf]⟩
  have hb : Free (fun s => s = SmtTerm.ite c a b) (.Boolean true) :=
    ⟨fun h => (by cases h), by simp [argsOf], by simp [bodiesOf]⟩
  refine ⟨fun h => (by cases h), fun u hu => ?_, by simp [bodiesOf]⟩
  simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · refine ⟨fun h => (by cases h), fun u hu => ?_, by simp [bodiesOf]⟩
    simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact hs _
  · exact hb

theorem andParts_single {c : SmtTerm} (hA : ¬ ∃ x y, c = .and x y) (hT : c ≠ .Boolean true) : andParts c = [c] := by
  cases c
  case Boolean b => cases b <;> simp_all [andParts]
  case and x y => exact (hA ⟨x, y, rfl⟩).elim
  all_goals simp [andParts]

theorem orParts_single {c : SmtTerm} (hA : ¬ ∃ x y, c = .or x y) (hT : c ≠ .Boolean false) : orParts c = [c] := by
  cases c
  case Boolean b => cases b <;> simp_all [orParts]
  case or x y => exact (hA ⟨x, y, rfl⟩).elim
  all_goals simp [orParts]

/-- `u'` is `u` replaced to a depth `j` at which `P` holds of `u`. -/
def RtP (P : Nat → SmtTerm → Prop) (m bd u u' : SmtTerm) : Prop := ∃ j, u' = replaceT m bd j u ∧ P j u

theorem RtP.rt {P : Nat → SmtTerm → Prop} {u u' : SmtTerm} (h : RtP P m bd u u') : Rt m bd u u' :=
  let ⟨j, h, _⟩ := h; ⟨j, h⟩

section
variable {P : Nat → SmtTerm → Prop} (hP : ∀ j e a, P j e → a ∈ argsOf e → P (j - 1) a)

include hm hbd hP in
/-- The operands of a replaced conjunction are those of the conjunction, replaced. -/
theorem andParts_rtP (k : Nat) (c : SmtTerm) (hk : P k c) :
    List.Forall₂ (RtP P m bd) (andParts c) (andParts (replaceT m bd k c)) := by
  by_cases hA : ∃ x y, c = .and x y
  · obtain ⟨x, y, hc⟩ := hA
    rw [hc] at hk ⊢
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, andParts]
    exact .cons ⟨k - 1, rfl, hP _ _ _ hk (by simp [argsOf])⟩
      (andParts_rtP (k - 1) y (hP _ _ _ hk (by simp [argsOf])))
  · by_cases hT : c = .Boolean true
    · subst hT; rw [rt_leaf hm (by simp [argsOf])]; simp [andParts]
    · have h2 : andParts (replaceT m bd k c) = [replaceT m bd k c] :=
        andParts_single (fun ⟨_, _, h⟩ => hA (let ⟨x, y, h1, _⟩ := rt_and hbd h; ⟨x, y, h1⟩))
          (fun h => hT (rt_bool hbd h))
      rw [andParts_single hA hT, h2]; exact .cons ⟨k, rfl, hk⟩ .nil
termination_by sizeOf c
decreasing_by subst_vars; simp

include hm hbd hP in
theorem orParts_rtP (k : Nat) (c : SmtTerm) (hk : P k c) :
    List.Forall₂ (RtP P m bd) (orParts c) (orParts (replaceT m bd k c)) := by
  by_cases hA : ∃ x y, c = .or x y
  · obtain ⟨x, y, hc⟩ := hA
    rw [hc] at hk ⊢
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, orParts]
    exact .cons ⟨k - 1, rfl, hP _ _ _ hk (by simp [argsOf])⟩
      (orParts_rtP (k - 1) y (hP _ _ _ hk (by simp [argsOf])))
  · by_cases hT : c = .Boolean false
    · subst hT; rw [rt_leaf hm (by simp [argsOf])]; simp [orParts]
    · have h2 : orParts (replaceT m bd k c) = [replaceT m bd k c] :=
        orParts_single (fun ⟨_, _, h⟩ => hA (let ⟨x, y, h1, _⟩ := rt_or hbd h; ⟨x, y, h1⟩))
          (fun h => hT (rt_bool hbd h))
      rw [orParts_single hA hT, h2]; exact .cons ⟨k, rfl, hk⟩ .nil
termination_by sizeOf c
decreasing_by subst_vars; simp

end

include hm hbd in
theorem andParts_rt (k : Nat) (c : SmtTerm) :
    List.Forall₂ (Rt m bd) (andParts c) (andParts (replaceT m bd k c)) :=
  (andParts_rtP (P := fun _ _ => True) hm hbd (fun _ _ _ _ _ => trivial) k c trivial).imp fun _ _ h => h.rt

include hm hbd in
theorem orParts_rt (k : Nat) (c : SmtTerm) :
    List.Forall₂ (Rt m bd) (orParts c) (orParts (replaceT m bd k c)) :=
  (orParts_rtP (P := fun _ _ => True) hm hbd (fun _ _ _ _ _ => trivial) k c trivial).imp fun _ _ h => h.rt

/-- The left operand of an equality. -/
def eqLeft : SmtTerm → Option SmtTerm
  | .eq a _ => some a
  | _ => none

theorem letMarks_ne {c : SmtTerm} (h : ∀ a b, c ≠ .eq a b) : letMarks c = (andParts c).filterMap eqLeft := by
  unfold letMarks
  split
  · exact absurd rfl (h _ _)
  · exact List.filterMap_congr (fun e _ => by cases e <;> rfl)

include hm hbd in
theorem eqLeft_rt {p p' : SmtTerm} (h : Rt m bd p p') :
    (eqLeft p = none → eqLeft p' = none) ∧ ∀ a, eqLeft p = some a → ∃ a', eqLeft p' = some a' ∧ Rt m bd a a' := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨fun hp => ?_, fun a hp => ?_⟩
  · cases hq : eqLeft (replaceT m bd i p) with
    | none => rfl
    | some a' =>
      have : ∃ x y, replaceT m bd i p = .eq x y := by
        revert hq; cases replaceT m bd i p <;> simp [eqLeft]
      obtain ⟨x, y, hxy⟩ := this
      obtain ⟨a, b, rfl, _, _⟩ := rt_eq hbd hxy
      simp [eqLeft] at hp
  · have : ∃ b, p = .eq a b := by revert hp; cases p <;> simp [eqLeft]
    obtain ⟨b, rfl⟩ := this
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]
    exact ⟨_, by simp [withArgsOf, argsOf, eqLeft], ⟨i - 1, rfl⟩⟩

include hm hbd in
theorem filterMap_eqLeft_rt : ∀ {ps ps' : List SmtTerm}, List.Forall₂ (Rt m bd) ps ps' →
    List.Forall₂ (Rt m bd) (ps.filterMap eqLeft) (ps'.filterMap eqLeft)
  | [], [], .nil => .nil
  | p :: _, p' :: _, .cons h hs => by
    simp only [List.filterMap_cons]
    cases hp : eqLeft p with
    | none => rw [(eqLeft_rt hm hbd h).1 hp]; exact filterMap_eqLeft_rt hs
    | some a =>
      obtain ⟨a', ha', hr⟩ := (eqLeft_rt hm hbd h).2 a hp
      rw [ha']; exact .cons hr (filterMap_eqLeft_rt hs)

include hm hbd in
/-- The marks of a replaced let condition are those of the condition, replaced. -/
theorem letMarks_rt (k : Nat) (c : SmtTerm) :
    List.Forall₂ (Rt m bd) (letMarks c) (letMarks (replaceT m bd k c)) := by
  by_cases hE : ∃ a b, c = .eq a b
  · obtain ⟨a, b, rfl⟩ := hE
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, letMarks]
    exact .cons ⟨k - 1, rfl⟩ .nil
  · have hE' : ∀ a b, c ≠ .eq a b := fun a b h => hE ⟨a, b, h⟩
    have hE'' : ∀ a b, replaceT m bd k c ≠ .eq a b := fun a b h =>
      let ⟨x, y, h1, _⟩ := rt_eq hbd h; hE ⟨x, y, h1⟩
    rw [letMarks_ne hE', letMarks_ne hE'']
    exact filterMap_eqLeft_rt hm hbd (andParts_rt hm hbd k c)

theorem letVarOf_some {t : SmtTerm} {x : native_String} {v : SmtTerm} (h : letVarOf t = some (x, v)) :
    ∃ y z, t = .ite (.xor (.eq (.String x) (.String y)) (.Boolean true)) v z := by
  unfold letVarOf at h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

theorem assumeOf_some {t c b : SmtTerm} (h : assumeOf t = some (c, b)) : ∃ z, t = .ite (.xor c (.Boolean false)) b z := by
  unfold assumeOf at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

include hbd in
/-- A marked let variable of a replaced term is one of the term, of the same name. -/
theorem letVarOf_rt {k : Nat} {u : SmtTerm} {x : native_String} {v' : SmtTerm}
    (h : letVarOf (replaceT m bd k u) = some (x, v')) : ∃ v, letVarOf u = some (x, v) ∧ Rt m bd v v' := by
  obtain ⟨y, z, hu⟩ := letVarOf_some h
  obtain ⟨c0, v, z0, rfl, hc, hv, -⟩ := rt_ite hbd hu
  obtain ⟨c1, t1, rfl, hc1, ht1⟩ := rt_xor hbd hc.symm
  obtain rfl := rt_bool hbd ht1.symm
  obtain ⟨a, b, rfl, ha, hb⟩ := rt_eq hbd hc1.symm
  obtain rfl := rt_string hbd ha.symm
  obtain rfl := rt_string hbd hb.symm
  exact ⟨v, rfl, ⟨_, hv⟩⟩

include hbd in
/-- An assumption of a replaced term is one of the term, replaced. -/
theorem assumeOf_rt {k : Nat} {e c' b' : SmtTerm} (h : assumeOf (replaceT m bd k e) = some (c', b')) :
    ∃ c b, assumeOf e = some (c, b) ∧ Rt m bd c c' ∧ Rt m bd b b' := by
  obtain ⟨z, he⟩ := assumeOf_some h
  obtain ⟨X, b, z0, rfl, hX, hb, -⟩ := rt_ite hbd he
  obtain ⟨c, t1, rfl, hc, ht1⟩ := rt_xor hbd hX.symm
  obtain rfl := rt_bool hbd ht1.symm
  exact ⟨c, b, rfl, ⟨_, hc⟩, ⟨_, hb⟩⟩

theorem letOf_some {t b : SmtTerm} {ms : List SmtTerm} (h : letOf t = some (ms, b)) :
    ∃ c z, t = .ite (.xor c (.Boolean true)) b z ∧ letVarOf c = none ∧ ms = letMarks c ∧ ms ≠ [] ∧
      ∀ m ∈ ms, (letVarOf m).isSome = true := by
  unfold letOf at h
  split at h
  · rename_i c b0 z
    split at h
    · cases h
    · rename_i hv
      split at h
      · cases h
      · rename_i hc
        cases h
        simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.all_eq_false, not_or] at hc
        refine ⟨c, z, rfl, by simpa using hv, rfl, hc.1, fun m hm => ?_⟩
        by_contra hn
        exact hc.2 ⟨m, hm, by simpa using hn⟩
  · cases h

theorem letOf_mk {c b z : SmtTerm} (hv : letVarOf c = none) (hne : letMarks c ≠ [])
    (hall : ∀ m ∈ letMarks c, (letVarOf m).isSome = true) :
    letOf (.ite (.xor c (.Boolean true)) b z) = some (letMarks c, b) := by
  have h1 : (letMarks c).isEmpty = false := by simpa using hne
  have h2 : (letMarks c).all (fun m => (letVarOf m).isSome) = true := List.all_eq_true.mpr hall
  simp [letOf, hv, h1, h2]

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {L : List α} {M : List β} (h : List.Forall₂ R L M) {a : α}
    (ha : a ∈ L) : ∃ b ∈ M, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

include hm hbd in
/-- A let of a replaced term is a let of the term, with its marks and body replaced. -/
theorem letOf_rt {k : Nat} {e b' : SmtTerm} {ms' : List SmtTerm} (h : letOf (replaceT m bd k e) = some (ms', b')) :
    ∃ ms b, letOf e = some (ms, b) ∧ List.Forall₂ (Rt m bd) ms ms' ∧ Rt m bd b b' := by
  obtain ⟨c', z', he', hv', hms', hne', hall'⟩ := letOf_some h
  obtain ⟨X, b, z, rfl, hX, hb, -⟩ := rt_ite hbd he'
  obtain ⟨c, t1, rfl, hc, ht1⟩ := rt_xor hbd hX.symm
  obtain rfl := rt_bool hbd ht1.symm
  have hF : List.Forall₂ (Rt m bd) (letMarks c) ms' := by rw [hms', hc]; exact letMarks_rt hm hbd _ c
  have hvc : letVarOf c = none := by
    cases hvc : letVarOf c with
    | none => rfl
    | some p =>
      exfalso
      obtain ⟨x, v⟩ := p
      obtain ⟨y, z0, rfl⟩ := letVarOf_some hvc
      rcases rt_view (m := m) (bd := bd) (k - 1 - 1) (.ite (.xor (.eq (.String x) (.String y)) (.Boolean true)) v z0) with
        ⟨_, _, hcb⟩ | ⟨_, hi'⟩
      · rw [hc, hcb] at hms'
        obtain ⟨s, T, rfl⟩ := hbd
        simp [letMarks, andParts] at hms'
        exact hne' hms'
      · rw [hc, hi'] at hv'
        simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at hv'
        rw [rt_free _ _ (free_letLit hm x y)] at hv'
        simp [letVarOf] at hv'
  refine ⟨letMarks c, b, letOf_mk hvc (fun h0 => hne' (by rw [h0] at hF; cases hF; rfl)) (fun m0 hm0 => ?_), hF,
    ⟨_, hb⟩⟩
  obtain ⟨m0', hm0', ⟨i0, rfl⟩⟩ := forall₂_mem_left hF hm0
  have := hall' _ hm0'
  obtain ⟨⟨x, v'⟩, hx⟩ := Option.isSome_iff_exists.mp this
  obtain ⟨v, hv, -⟩ := letVarOf_rt hbd hx
  simp [hv]

theorem markOf_ne_of_letVarOf {f : SmtTerm} {x : native_String} {v : SmtTerm} (h : letVarOf f = some (x, v)) :
    markOf f ≠ none := by
  obtain ⟨y, z, rfl⟩ := letVarOf_some h
  simp [markOf, letVarOf]

theorem markOf_ne_of_letOf {f b : SmtTerm} {ms : List SmtTerm} (h : letOf f = some (ms, b)) : markOf f ≠ none := by
  obtain ⟨c, z, rfl, -⟩ := letOf_some h
  simp [markOf, h]

include hm hbd in
/-- A replaced term that isn't a mark comes from a term that isn't one. -/
theorem markOf_rt {k : Nat} {f : SmtTerm} (h : markOf f = none) : markOf (replaceT m bd k f) = none := by
  apply markOf_none
  · cases ha : assumeOf (replaceT m bd k f) with
    | none => rfl
    | some p =>
      obtain ⟨c, b, ha0, -⟩ := assumeOf_rt hbd (c' := p.1) (b' := p.2) ha
      rw [markOf_of_assumeOf ha0] at h; cases h
  · cases hl : letOf (replaceT m bd k f) with
    | none => rfl
    | some p =>
      obtain ⟨ms, b, hl0, -⟩ := letOf_rt hm hbd (ms' := p.1) (b' := p.2) hl
      exact (markOf_ne_of_letOf hl0 h).elim
  · cases hv : letVarOf (replaceT m bd k f) with
    | none => rfl
    | some p =>
      obtain ⟨v, hv0, -⟩ := letVarOf_rt hbd (x := p.1) (v' := p.2) hv
      exact (markOf_ne_of_letVarOf hv0 h).elim

include hbd in
/-- A subterm of a replaced term is `bd`, or a subterm of the term, replaced. -/
theorem subIn_rt : ∀ {T u' : SmtTerm}, SubIn T u' → ∀ k t, T = replaceT m bd k t →
    u' = bd ∨ ∃ u, SubIn t u ∧ Rt m bd u u' := by
  intro T u' h
  induction h with
  | refl => intro k t hT; exact .inr ⟨t, .refl, ⟨k, hT⟩⟩
  | @arg T a s ha _ ih =>
    intro k t hT
    rcases rt_view (m := m) (bd := bd) k t with ⟨_, _, hb⟩ | ⟨_, hj⟩
    · rw [hT, hb] at ha; obtain ⟨s, U, rfl⟩ := hbd; simp [argsOf] at ha
    · rw [hT, hj, argsOf_withArgsOf _ _ (by simp)] at ha
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      rcases ih _ a0 rfl with h | ⟨u, hu, hr⟩
      · exact .inl h
      · exact .inr ⟨u, .arg ha0 hu, hr⟩

include hm hbd in
/-- **The replacement keeps `NoShadow`**: the names of the marks don't change. -/
theorem noShadow_rt {x : native_String} {t : SmtTerm} (h : NoShadow x t) (k : Nat) :
    NoShadow x (replaceT m bd k t) := by
  intro u' hu' ms' b' hl m' hm' v' hv'
  rcases subIn_rt hbd hu' k t rfl with rfl | ⟨u, hu, ⟨i, rfl⟩⟩
  · obtain ⟨s, T, rfl⟩ := hbd; simp [letOf] at hl
  · obtain ⟨ms, b, hl0, hF, -⟩ := letOf_rt hm hbd hl
    obtain ⟨m0, hm0, ⟨i0, rfl⟩⟩ := forall₂_mem_right' hF hm'
    obtain ⟨v, hv, -⟩ := letVarOf_rt hbd hv'
    exact h u hu ms b hl0 m0 hm0 v hv

end

section
variable {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) (hbd : ∃ s T, bd = .UConst s T)

include hbd in
/-- The arguments of a replaced node are those of the node, replaced. -/
theorem args_rt (k : Nat) (e : SmtTerm) :
    ∀ a' ∈ argsOf (replaceT m bd k e), ∃ a ∈ argsOf e, a' = replaceT m bd (k - 1) a := by
  intro a' ha'
  rcases rt_view (m := m) (bd := bd) k e with ⟨_, _, hb⟩ | ⟨_, hj⟩
  · rw [hb] at ha'; obtain ⟨s, T, rfl⟩ := hbd; simp [argsOf] at ha'
  · rw [hj, argsOf_withArgsOf _ _ (by simp)] at ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    exact ⟨a, ha, rfl⟩

include hbd in
theorem bodies_rt (k : Nat) (e : SmtTerm) : ∀ b ∈ bodiesOf (replaceT m bd k e), b ∈ bodiesOf e := by
  intro b hb
  rcases rt_view (m := m) (bd := bd) k e with ⟨_, _, h⟩ | ⟨_, hj⟩
  · rw [h] at hb; obtain ⟨s, T, rfl⟩ := hbd; simp [bodiesOf] at hb
  · rw [hj] at hb; exact bodies_withArgsOf (by simp) hb

include hbd in
/-- What `q` doesn't say of a term and keeps doing so under the replacement, it doesn't say of the replaced
term. -/
theorem mentions_rt_false {q : SmtTerm → Bool} (hq : ∀ j u, q u = false → q (replaceT m bd j u) = false) :
    ∀ (n j : Nat) (c : SmtTerm), mentions q n c = false → mentions q n (replaceT m bd j c) = false
  | 0, _, _, h => by simp [mentions] at h
  | n + 1, j, c, h => by
    simp only [mentions, Bool.or_eq_false_iff, List.any_eq_false] at h ⊢
    refine ⟨hq j c h.1, fun ⟨a', ha'⟩ _ => ?_⟩
    obtain ⟨a, ha, rfl⟩ := args_rt hbd j c a' ha'
    have := h.2 ⟨a, ha⟩ (List.mem_attach _ _)
    simp only [Bool.not_eq_true] at this ⊢
    exact mentions_rt_false hq n _ a this

include hbd in
/-- What `q` says of a replaced term, where it says it of a term only if of its replacement and not of `bd`, it
says of the term. -/
theorem mentions_rt_true {q : SmtTerm → Bool} (hq : ∀ j u, q (replaceT m bd j u) = true → q u = true)
    (hqb : q bd = false) :
    ∀ (n j : Nat) (c : SmtTerm), mentions q n (replaceT m bd j c) = true → mentions q n c = true
  | 0, _, _, _ => by simp [mentions]
  | n + 1, j, c, h => by
    simp only [mentions, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨⟨a', ha'⟩, _, h⟩
    · exact .inl (hq j c h)
    · obtain ⟨a, ha, rfl⟩ := args_rt hbd j c a' ha'
      exact .inr ⟨⟨a, ha⟩, List.mem_attach _ _, mentions_rt_true hq hqb n _ a h⟩

include hbd in
/-- A replaced condition is polarized only where the condition is. -/
theorem polarized_rt {o : Ops} (hO : Hyp o) {j : Nat} {c : SmtTerm} (h : polarized o (replaceT m bd j c) = true) :
    polarized o c = true := by
  refine mentions_rt_true hbd (q := fun t => isForall t || o.quotEq t) (fun i u hu => ?_) ?_ 1000 j c h
  · simp only [Bool.or_eq_true, hO.noQuotEq, Bool.false_eq_true, or_false] at hu ⊢
    exact rt_forall hbd hu
  · obtain ⟨s, T, rfl⟩ := hbd; simp [isForall, hO.noQuotEq]

/-- **The replacement makes no call** where `bd` is not the function of one. -/
theorem call_rt {o : Ops} (hO : Hyp o) (hbd : ∃ s T, bd = .UConst s T) (hbh : Headless o bd) :
    ∀ (k : Nat) (u : SmtTerm), o.call u = false → o.call (replaceT m bd k u) = false
  | 0, _, h => h
  | k + 1, u, h => by
    have hbl : argsOf bd = [] := by obtain ⟨s, T, rfl⟩ := hbd; rfl
    rw [replaceT_succ]
    split
    · obtain ⟨s, T, rfl⟩ := hbd; exact hO.not_call fun _ _ h => by cases h
    · by_cases hA : ∃ g c, u = .Apply g c
      · obtain ⟨g, c, rfl⟩ := hA
        simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ]
        rcases spine_replaceT hbl k g with h' | h' | h'
        · rw [hO.callHead _ _ g c h']; exact h
        · exact hbh _ _ h'
        · exact headless_of_ne hO h' _ _ rfl
      · exact hO.not_call fun g c hw => by
          obtain ⟨g', c', h'⟩ := withArgsOf_apply hw; exact hA ⟨g', c', h'⟩

theorem sum_map_le {l : List SmtTerm} {f g : SmtTerm → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp); have := ih fun b hb => h b (by simp [hb]); omega

include hbd in
/-- **The replacement doesn't make a term bigger.** -/
theorem termSize_rt : ∀ (k : Nat) (t : SmtTerm), termSize (replaceT m bd k t) ≤ termSize t
  | 0, _ => Nat.le_refl _
  | k + 1, t => by
    rw [replaceT_succ]
    split
    · obtain ⟨s, T, rfl⟩ := hbd
      have := termSize_pos t
      rw [termSize_eq]; simp [argsOf]; omega
    · rw [termSize_eq (withArgsOf _ _), argsOf_withArgsOf _ _ (by simp), termSize_eq t, List.map_map]
      have := sum_map_le (l := argsOf t) (f := termSize ∘ replaceT m bd k) (g := termSize)
        fun a _ => termSize_rt k a
      omega

end

/-- What the operations need of whether a term is special for the replacement of the mark of a let variable
by a constant to keep the terms that aren't. -/
structure ReplHyp (o : Ops) : Prop where
  specialRepl : ∀ (m bd : SmtTerm) (n : Nat) (t : SmtTerm), (letVarOf m).isSome = true →
    (∃ s U, bd = .UConst s U) → o.special t = false → o.special (replaceT m bd n t) = false

theorem ite_of_letVarOf {m : SmtTerm} (h : (letVarOf m).isSome = true) : ∃ c x y, m = .ite c x y := by
  obtain ⟨⟨x, v⟩, hx⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨y, z, rfl⟩ := letVarOf_some hx
  exact ⟨_, _, _, rfl⟩

section
open InoxOps

theorem chainB_of_ne {f : SmtTerm} (hA : ∀ g b, f ≠ .Apply g b) :
    InoxOps.chainB f = ((argsOf f).isEmpty && (bodiesOf f).isEmpty) := by
  cases f <;> first | rfl | exact (hA _ _ rfl).elim

theorem chainB_rt {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) :
    ∀ (n : Nat) (f : SmtTerm), InoxOps.chainB f = true → InoxOps.chainB (replaceT m bd n f) = true
  | 0, _, h => h
  | n + 1, f, h => by
    by_cases hA : ∃ g b, f = .Apply g b
    · obtain ⟨g, b, rfl⟩ := hA
      have hne : ¬ SmtTerm.Apply g b = m := ne_of_not_ite hm fun _ _ _ h => by cases h
      rw [replaceT_succ]; simp only [hne, ↓reduceIte]
      simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ,
        InoxOps.chainB] at h ⊢
      exact chainB_rt hm n g h
    · have hA' : ∀ g b, f ≠ .Apply g b := fun g b h => hA ⟨g, b, h⟩
      have h0 : argsOf f = [] := by
        rw [chainB_of_ne hA'] at h; exact List.isEmpty_iff.mp (Bool.and_eq_true _ _ ▸ h).1
      rw [rt_leaf hm h0]; exact h

/-- **Inox's operations keep the terms that aren't special** under the replacement of a let variable. -/
theorem inoxOps_replHyp (heads : List (native_String × Nat)) : ReplHyp (inoxOps heads) where
  specialRepl m bd n t hm' hbd ht := by
    have hm := ite_of_letVarOf hm'
    rcases rt_view (m := m) (bd := bd) n t with hb | hj
    · rw [hb.2.2]; obtain ⟨s, U, rfl⟩ := hbd; rfl
    · rw [hj.2]
      by_cases hA : ∃ g x, t = .Apply g x
      · obtain ⟨g, x, rfl⟩ := hA
        have hf : InoxOps.chainB g = true := by
          have : (!InoxOps.chainB g) = false := ht
          simpa using this
        show (!InoxOps.chainB (replaceT m bd (n - 1) g)) = false
        rw [chainB_rt hm _ g hf]; rfl
      · cases t
        case Apply g x => exact (hA ⟨g, x, rfl⟩).elim
        all_goals exact ht

end

/-! ### The operands that `andC` and `orC` keep -/

section
variable {α : Type} [BEq α] [LawfulBEq α]

omit [LawfulBEq α] in
theorem eraseDups_sublist : ∀ (l : List α), l.eraseDups.Sublist l
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have : (as.filter fun b => !b == a).length < (a :: as).length := by
      have := List.length_filter_le (fun b => !b == a) as; simp; omega
    exact ((eraseDups_sublist _).trans (List.filter_sublist)).cons_cons a
termination_by l => l.length
decreasing_by (simp_wf; first | omega | exact List.length_filter_le _ _)

theorem nodup_eraseDups : ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have : (as.filter fun b => !b == a).length < (a :: as).length := by
      have := List.length_filter_le (fun b => !b == a) as; simp; omega
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length
decreasing_by (simp_wf; first | omega | exact List.length_filter_le _ _)

theorem eraseDups_of_nodup : ∀ {l : List α}, l.Nodup → l.eraseDups = l
  | [], _ => by simp
  | a :: as, h => by
    rw [List.eraseDups_cons]
    have ha := (List.nodup_cons.mp h).1
    have hf : (as.filter fun b => !b == a) = as :=
      List.filter_eq_self.mpr fun b hb => by
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; intro h; subst h; exact ha hb
    rw [hf, eraseDups_of_nodup (List.nodup_cons.mp h).2]

/-- `simpler` as a function of lists. -/
def simplerL (unit stop : α) (es : List α) : List α :=
  let kept := (es.filter (· != unit))
  let upTo := match kept.findIdx? (· == stop) with
    | some i => kept.take (i + 1)
    | none => kept
  upTo.eraseDups

theorem simplerL_eq_self {u s : α} {es : List α} :
    simplerL u s es = es ↔ u ∉ es ∧ s ∉ es.dropLast ∧ es.Nodup := by
  unfold simplerL
  dsimp only
  constructor
  · intro h
    have hs1 : (es.filter (· != u)).Sublist es := List.filter_sublist
    have hfil : es.filter (· != u) = es := by
      split at h
      · have h2 : es.Sublist (es.filter (· != u)) := by
          conv => lhs; rw [← h]
          exact (eraseDups_sublist _).trans (List.take_sublist _ _)
        exact hs1.eq_of_length (Nat.le_antisymm hs1.length_le h2.length_le)
      · have h2 : es.Sublist (es.filter (· != u)) := by
          conv => lhs; rw [← h]
          exact eraseDups_sublist _
        exact hs1.eq_of_length (Nat.le_antisymm hs1.length_le h2.length_le)
    rw [hfil] at h
    have hu : u ∉ es := fun hu => by
      rw [← hfil] at hu; have := (List.mem_filter.mp hu).2; simp at this
    split at h
    · rename_i i hi
      have hlen : es.length ≤ i + 1 := by
        have h1 := (eraseDups_sublist (List.take (i + 1) es)).length_le
        rw [h, List.length_take] at h1; omega
      refine ⟨hu, fun hs => ?_, h ▸ nodup_eraseDups _⟩
      obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp hs
      obtain ⟨hlt, _, hmin⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      simp only [List.length_dropLast] at hj
      have hij : i ≤ j := by
        refine Nat.le_of_not_lt fun hc => ?_
        have := hmin j hc
        rw [List.getElem_dropLast] at hjs
        simp [hjs] at this
      omega
    · rename_i hn
      refine ⟨hu, fun hs => ?_, h ▸ nodup_eraseDups _⟩
      have := List.findIdx?_eq_none_iff.mp hn s (((List.dropLast_sublist _).subset hs))
      simp at this
  · rintro ⟨hu, hs, hnd⟩
    have hfil : es.filter (· != u) = es :=
      List.filter_eq_self.mpr fun b hb => by simp only [bne_iff_ne, ne_eq]; intro h; subst h; exact hu hb
    simp only [hfil]
    split
    · rename_i i hi
      obtain ⟨hlt, hsi, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      have : i + 1 = es.length := by
        refine Classical.byContradiction fun hc => ?_
        apply hs
        have hi' : i < es.dropLast.length := by simp; omega
        have := List.getElem_mem hi'
        rw [List.getElem_dropLast] at this
        rwa [beq_iff_eq.mp hsi] at this
      rw [List.take_of_length_le (by omega), eraseDups_of_nodup hnd]
    · exact eraseDups_of_nodup hnd

omit [BEq α] [LawfulBEq α] in
theorem forall₂_dropLast {β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → List.Forall₂ R l.dropLast l'.dropLast
  | [], [], .nil => .nil
  | [_], [_], .cons _ .nil => .nil
  | _ :: b :: l, _ :: b' :: l', .cons h hs => by
    simp only [List.dropLast_cons_cons]
    exact .cons h (forall₂_dropLast hs)

omit [BEq α] [LawfulBEq α] in
/-- The conditions of `simplerL_eq_self` carry over a relation that reflects `u`, `s` and equality. -/
theorem simpler_cond_transport {R : α → α → Prop} {u s : α} :
    ∀ {l l' : List α}, List.Forall₂ R l l' → (∀ a a', a ∈ l → R a a' → a' = u → a = u) →
      (∀ a a', a ∈ l → R a a' → a' = s → a = s) →
      (∀ a b a' b', a ∈ l → b ∈ l → R a a' → R b b' → a' = b' → a = b) →
      (u ∉ l ∧ s ∉ l.dropLast ∧ l.Nodup) → (u ∉ l' ∧ s ∉ l'.dropLast ∧ l'.Nodup) := by
  intro l l' hF hu hs hinj ⟨hu0, hs0, hnd⟩
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · obtain ⟨a, ha, hr⟩ := forall₂_mem_right' hF h
    exact hu0 (hu a u ha hr rfl ▸ ha)
  · obtain ⟨a, ha, hr⟩ := forall₂_mem_right' (forall₂_dropLast hF) h
    exact hs0 (hs a s (((List.dropLast_sublist _).subset ha)) hr rfl ▸ ha)
  · clear hu hs hu0 hs0
    induction hF with
    | nil => simp
    | @cons a a' l l' hr hF ih =>
      refine List.nodup_cons.mpr ⟨fun h => ?_, ih (fun x y x' y' hx hy => hinj x y x' y' (by simp [hx]) (by simp [hy]))
        (List.nodup_cons.mp hnd).2⟩
      obtain ⟨b, hb, hr'⟩ := forall₂_mem_right' hF h
      have := hinj a b a' a' (by simp) (by simp [hb]) hr hr' rfl
      exact (List.nodup_cons.mp hnd).1 (this ▸ hb)


end

theorem simpler_eq_simplerL (u s : SmtTerm) (es : List SmtTerm) : simpler u s es = simplerL u s es := rfl

theorem andParts_foldr : ∀ (xs : List SmtTerm), andParts (xs.foldr SmtTerm.and (SmtTerm.Boolean true)) = xs
  | [] => rfl
  | x :: xs => by simp only [List.foldr_cons, andParts]; rw [andParts_foldr xs]

theorem orParts_foldr : ∀ (xs : List SmtTerm), orParts (xs.foldr SmtTerm.or (SmtTerm.Boolean false)) = xs
  | [] => rfl
  | x :: xs => by simp only [List.foldr_cons, orParts]; rw [orParts_foldr xs]

theorem andOf_eq_foldr (xs : List SmtTerm) : andOf xs = xs.foldr SmtTerm.and (SmtTerm.Boolean true) := by cases xs <;> rfl
theorem orOf_eq_foldr (xs : List SmtTerm) : orOf xs = xs.foldr SmtTerm.or (SmtTerm.Boolean false) := by cases xs <;> rfl

theorem flatMap_andFlat_and {x y : SmtTerm} : [SmtTerm.and x y].flatMap andFlat = andParts (.and x y) := by
  simp [andFlat]
theorem flatMap_orFlat_or {x y : SmtTerm} : [SmtTerm.or x y].flatMap orFlat = orParts (.or x y) := by
  simp [orFlat]

theorem sizeOf_andParts_lt {x y q : SmtTerm} (h : q ∈ andParts (.and x y)) : sizeOf q < sizeOf (SmtTerm.and x y) := by
  simp only [andParts, List.mem_cons] at h
  rcases h with rfl | h
  · simp; omega
  · have := mem_andParts_sub h; simp; omega

theorem sizeOf_orParts_lt {x y q : SmtTerm} (h : q ∈ orParts (.or x y)) : sizeOf q < sizeOf (SmtTerm.or x y) := by
  simp only [orParts, List.mem_cons] at h
  rcases h with rfl | h
  · simp; omega
  · have := mem_orParts_sub h; simp; omega

/-- A conjunction that `andC` keeps: its operands are those that `simpler` keeps, at least two, and it is their
conjunction. -/
theorem andC_self_and {x y : SmtTerm} (h : andC [.and x y] = .and x y) :
    simpler (.Boolean true) (.Boolean false) (andParts (.and x y)) = andParts (.and x y) ∧
      2 ≤ (andParts (.and x y)).length ∧ (andParts (.and x y)).foldr SmtTerm.and (SmtTerm.Boolean true) = .and x y := by
  rw [andC_eq, flatMap_andFlat_and] at h
  generalize hsx : simpler (.Boolean true) (.Boolean false) (andParts (.and x y)) = xs at h
  rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · cases h
  · simp only at h
    have hm : a ∈ andParts (.and x y) := mem_simpler (hsx ▸ List.mem_singleton_self a)
    have := sizeOf_andParts_lt hm
    rw [h] at this; omega
  · simp only at h
    rw [andOf_eq_foldr] at h
    have hp : andParts (.and x y) = a :: b :: rest := by rw [← h, andParts_foldr]
    refine ⟨hp.symm, by rw [hp]; simp, by rw [hp, h]⟩

theorem orC_self_or {x y : SmtTerm} (h : orC [.or x y] = .or x y) :
    simpler (.Boolean false) (.Boolean true) (orParts (.or x y)) = orParts (.or x y) ∧
      2 ≤ (orParts (.or x y)).length ∧ (orParts (.or x y)).foldr SmtTerm.or (SmtTerm.Boolean false) = .or x y := by
  rw [orC_eq, flatMap_orFlat_or] at h
  generalize hsx : simpler (.Boolean false) (.Boolean true) (orParts (.or x y)) = xs at h
  rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · cases h
  · simp only at h
    have hm : a ∈ orParts (.or x y) := mem_simpler (hsx ▸ List.mem_singleton_self a)
    have := sizeOf_orParts_lt hm
    rw [h] at this; omega
  · simp only at h
    rw [orOf_eq_foldr] at h
    have hp : orParts (.or x y) = a :: b :: rest := by rw [← h, orParts_foldr]
    refine ⟨hp.symm, by rw [hp]; simp, by rw [hp, h]⟩

theorem andC_of_parts {x y : SmtTerm}
    (hs : simpler (.Boolean true) (.Boolean false) (andParts (.and x y)) = andParts (.and x y))
    (hl : 2 ≤ (andParts (.and x y)).length) (hf : (andParts (.and x y)).foldr SmtTerm.and (SmtTerm.Boolean true) = .and x y) :
    andC [.and x y] = .and x y := by
  rw [andC_eq, flatMap_andFlat_and, hs]
  revert hl hf
  generalize andParts (.and x y) = ps
  intro hl hf
  rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hl
  · simp at hl
  · simp only [andOf_eq_foldr]; exact hf

theorem orC_of_parts {x y : SmtTerm}
    (hs : simpler (.Boolean false) (.Boolean true) (orParts (.or x y)) = orParts (.or x y))
    (hl : 2 ≤ (orParts (.or x y)).length) (hf : (orParts (.or x y)).foldr SmtTerm.or (SmtTerm.Boolean false) = .or x y) :
    orC [.or x y] = .or x y := by
  rw [orC_eq, flatMap_orFlat_or, hs]
  revert hl hf
  generalize orParts (.or x y) = ps
  intro hl hf
  rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hl
  · simp at hl
  · simp only [orOf_eq_foldr]; exact hf

/-- `andC` keeps a term that is no conjunction. -/
theorem andC_single {q : SmtTerm} (hA : ¬ ∃ x y, q = .and x y) : andC [q] = q := by
  have hf : [q].flatMap andFlat = [q] := by
    cases q <;> first | (exact (hA ⟨_, _, rfl⟩).elim) | simp [andFlat]
  rw [andC_eq, hf]
  by_cases hT : q = .Boolean true
  · subst hT; rfl
  · have : simpler (.Boolean true) (.Boolean false) [q] = [q] := by
      rw [simpler_eq_simplerL, simplerL_eq_self]
      exact ⟨by simpa [eq_comm] using hT, by simp, by simp⟩
    rw [this]

theorem orC_single {q : SmtTerm} (hA : ¬ ∃ x y, q = .or x y) : orC [q] = q := by
  have hf : [q].flatMap orFlat = [q] := by
    cases q <;> first | (exact (hA ⟨_, _, rfl⟩).elim) | simp [orFlat]
  rw [orC_eq, hf]
  by_cases hT : q = .Boolean false
  · subst hT; rfl
  · have : simpler (.Boolean false) (.Boolean true) [q] = [q] := by
      rw [simpler_eq_simplerL, simplerL_eq_self]
      exact ⟨by simpa [eq_comm] using hT, by simp, by simp⟩
    rw [this]

section
variable {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) (hbd : ∃ s T, bd = .UConst s T)

include hm in
/-- A replaced conjunction of the operands of a term is the conjunction of the replaced operands. -/
theorem foldr_andParts_rt : ∀ (i : Nat) (q : SmtTerm), (andParts q).foldr SmtTerm.and (SmtTerm.Boolean true) = q →
    (andParts (replaceT m bd i q)).foldr SmtTerm.and (SmtTerm.Boolean true) = replaceT m bd i q := by
  intro i q hf
  by_cases hA : ∃ x y, q = .and x y
  · obtain ⟨x, y, hc⟩ := hA
    rw [hc] at hf ⊢
    simp only [andParts, List.foldr_cons, SmtTerm.and.injEq, true_and] at hf
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, andParts,
      List.foldr_cons]
    rw [foldr_andParts_rt (i - 1) y hf]
  · by_cases hT : q = .Boolean true
    · subst hT; rw [rt_leaf hm (by simp [argsOf])]; rfl
    · rw [andParts_single hA hT] at hf
      have := congrArg sizeOf hf; simp at this; omega
termination_by _ q => sizeOf q
decreasing_by subst_vars; simp

include hm in
theorem foldr_orParts_rt : ∀ (i : Nat) (q : SmtTerm), (orParts q).foldr SmtTerm.or (SmtTerm.Boolean false) = q →
    (orParts (replaceT m bd i q)).foldr SmtTerm.or (SmtTerm.Boolean false) = replaceT m bd i q := by
  intro i q hf
  by_cases hA : ∃ x y, q = .or x y
  · obtain ⟨x, y, hc⟩ := hA
    rw [hc] at hf ⊢
    simp only [orParts, List.foldr_cons, SmtTerm.or.injEq, true_and] at hf
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, orParts,
      List.foldr_cons]
    rw [foldr_orParts_rt (i - 1) y hf]
  · by_cases hT : q = .Boolean false
    · subst hT; rw [rt_leaf hm (by simp [argsOf])]; rfl
    · rw [orParts_single hA hT] at hf
      have := congrArg sizeOf hf; simp at this; omega
termination_by _ q => sizeOf q
decreasing_by subst_vars; simp

variable {P : Nat → SmtTerm → Prop} (hP : ∀ j e a, P j e → a ∈ argsOf e → P (j - 1) a)

include hm hbd hP in
/-- **`andC` keeps a replaced operand** that it keeps, where the replacement tells its operands apart. -/
theorem andC_rt {i : Nat} {q : SmtTerm} (hq : andC [q] = q) (hi : P i q)
    (hinj : ∀ a b i₁ i₂, a ∈ andParts q → b ∈ andParts q → P i₁ a → P i₂ b →
      replaceT m bd i₁ a = replaceT m bd i₂ b → a = b) :
    andC [replaceT m bd i q] = replaceT m bd i q := by
  by_cases hA : ∃ x y, q = .and x y
  · obtain ⟨x, y, rfl⟩ := hA
    obtain ⟨hs, hl, hf⟩ := andC_self_and hq
    have he := rt_ne (k := i) (bd := bd) (ne_of_not_ite hm (u := .and x y) fun _ _ _ h => by cases h)
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at he
    have hF := andParts_rtP hm hbd hP i (.and x y) hi
    have hf' := foldr_andParts_rt (bd := bd) hm i _ hf
    rw [he] at hF hf' ⊢
    refine andC_of_parts ?_ (hF.length_eq ▸ hl) hf'
    rw [simpler_eq_simplerL, simplerL_eq_self]
    rw [simpler_eq_simplerL, simplerL_eq_self] at hs
    refine simpler_cond_transport hF (fun a a' _ ⟨j, h, _⟩ hu => rt_bool hbd (h ▸ hu))
      (fun a a' _ ⟨j, h, _⟩ hu => rt_bool hbd (h ▸ hu))
      (fun a b a' b' ha hb ⟨j₁, h₁, p₁⟩ ⟨j₂, h₂, p₂⟩ hab => hinj a b j₁ j₂ ha hb p₁ p₂ (h₁ ▸ h₂ ▸ hab)) hs
  · exact andC_single fun ⟨x', y', h⟩ => hA (let ⟨x, y, h1, _⟩ := rt_and hbd h; ⟨x, y, h1⟩)

include hm hbd hP in
theorem orC_rt {i : Nat} {q : SmtTerm} (hq : orC [q] = q) (hi : P i q)
    (hinj : ∀ a b i₁ i₂, a ∈ orParts q → b ∈ orParts q → P i₁ a → P i₂ b →
      replaceT m bd i₁ a = replaceT m bd i₂ b → a = b) :
    orC [replaceT m bd i q] = replaceT m bd i q := by
  by_cases hA : ∃ x y, q = .or x y
  · obtain ⟨x, y, rfl⟩ := hA
    obtain ⟨hs, hl, hf⟩ := orC_self_or hq
    have he := rt_ne (k := i) (bd := bd) (ne_of_not_ite hm (u := .or x y) fun _ _ _ h => by cases h)
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at he
    have hF := orParts_rtP hm hbd hP i (.or x y) hi
    have hf' := foldr_orParts_rt (bd := bd) hm i _ hf
    rw [he] at hF hf' ⊢
    refine orC_of_parts ?_ (hF.length_eq ▸ hl) hf'
    rw [simpler_eq_simplerL, simplerL_eq_self]
    rw [simpler_eq_simplerL, simplerL_eq_self] at hs
    refine simpler_cond_transport hF (fun a a' _ ⟨j, h, _⟩ hu => rt_bool hbd (h ▸ hu))
      (fun a a' _ ⟨j, h, _⟩ hu => rt_bool hbd (h ▸ hu))
      (fun a b a' b' ha hb ⟨j₁, h₁, p₁⟩ ⟨j₂, h₂, p₂⟩ hab => hinj a b j₁ j₂ ha hb p₁ p₂ (h₁ ▸ h₂ ▸ hab)) hs
  · exact orC_single fun ⟨x', y', h⟩ => hA (let ⟨x, y, h1, _⟩ := rt_or hbd h; ⟨x, y, h1⟩)

end

/-! ### The replacement keeps `TameAt` -/

/-- `s` is a subterm of `t`, through `argsOf`, that isn't under an occurrence of `m`: where the replacement of `m`
reaches, as a subterm of its own. -/
inductive SubOut (m : SmtTerm) : SmtTerm → SmtTerm → Prop
  | refl {t : SmtTerm} : SubOut m t t
  | arg {t a s : SmtTerm} : t ≠ m → a ∈ argsOf t → SubOut m a s → SubOut m t s

theorem SubOut.subIn {m t s : SmtTerm} (h : SubOut m t s) : SubIn t s := by
  induction h with
  | refl => exact .refl
  | arg _ ha _ ih => exact .arg ha ih

theorem SubOut.trans {m t u s : SmtTerm} (h : SubOut m t u) (h' : SubOut m u s) : SubOut m t s := by
  induction h with
  | refl => exact h'
  | arg hne ha _ ih => exact .arg hne ha (ih h')

section
variable {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) (hbd : ∃ s T, bd = .UConst s T)

include hm in
theorem subOut_andParts : ∀ {c q : SmtTerm}, q ∈ andParts c → SubOut m c q := by
  intro c q h
  by_cases hA : ∃ x y, c = .and x y
  · obtain ⟨x, y, hc⟩ := hA
    rw [hc] at h ⊢
    have hne := ne_of_not_ite hm (u := .and x y) fun _ _ _ h => by cases h
    simp only [andParts, List.mem_cons] at h
    rcases h with rfl | h
    · exact .arg hne (by simp [argsOf]) .refl
    · exact .arg hne (by simp [argsOf]) (subOut_andParts h)
  · by_cases hT : c = .Boolean true
    · subst hT; simp [andParts] at h
    · rw [andParts_single hA hT, List.mem_singleton] at h; subst h; exact .refl
termination_by c => sizeOf c
decreasing_by subst_vars; simp

include hm in
theorem subOut_orParts : ∀ {c q : SmtTerm}, q ∈ orParts c → SubOut m c q := by
  intro c q h
  by_cases hA : ∃ x y, c = .or x y
  · obtain ⟨x, y, hc⟩ := hA
    rw [hc] at h ⊢
    have hne := ne_of_not_ite hm (u := .or x y) fun _ _ _ h => by cases h
    simp only [orParts, List.mem_cons] at h
    rcases h with rfl | h
    · exact .arg hne (by simp [argsOf]) .refl
    · exact .arg hne (by simp [argsOf]) (subOut_orParts h)
  · by_cases hT : c = .Boolean false
    · subst hT; simp [orParts] at h
    · rw [orParts_single hA hT, List.mem_singleton] at h; subst h; exact .refl
termination_by c => sizeOf c
decreasing_by subst_vars; simp

include hm hbd in
theorem isAndB_rt (k : Nat) (y : SmtTerm) : isAndB (replaceT m bd k y) = isAndB y := by
  by_cases hA : ∃ a b, y = .and a b
  · obtain ⟨a, b, rfl⟩ := hA
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]; rfl
  · have h1 : isAndB y = false := by cases y <;> first | rfl | exact (hA ⟨_, _, rfl⟩).elim
    rw [h1]
    cases h : isAndB (replaceT m bd k y)
    · rfl
    · have : ∃ a b, replaceT m bd k y = .and a b := by
        revert h; cases replaceT m bd k y <;> simp [isAndB]
      obtain ⟨a, b, hab⟩ := this
      obtain ⟨x, z, rfl, -⟩ := rt_and hbd hab
      exact (hA ⟨x, z, rfl⟩).elim

include hm hbd in
theorem isOrB_rt (k : Nat) (y : SmtTerm) : isOrB (replaceT m bd k y) = isOrB y := by
  by_cases hA : ∃ a b, y = .or a b
  · obtain ⟨a, b, rfl⟩ := hA
    rw [rt_ne (ne_of_not_ite hm fun _ _ _ h => by cases h)]; rfl
  · have h1 : isOrB y = false := by cases y <;> first | rfl | exact (hA ⟨_, _, rfl⟩).elim
    rw [h1]
    cases h : isOrB (replaceT m bd k y)
    · rfl
    · have : ∃ a b, replaceT m bd k y = .or a b := by
        revert h; cases replaceT m bd k y <;> simp [isOrB]
      obtain ⟨a, b, hab⟩ := this
      obtain ⟨x, z, rfl, -⟩ := rt_or hbd hab
      exact (hA ⟨x, z, rfl⟩).elim

include hm hbd in
/-- `rec` visits a replaced operand where it visits the operand, where the replacement tells the operands apart. -/
theorem visited_rt {k : Nat} {e a : SmtTerm} (hne : e ≠ m) (ha : a ∈ argsOf e)
    (hinj : ∀ a b, a ∈ argsOf e → b ∈ argsOf e → replaceT m bd (k - 1) a = replaceT m bd (k - 1) b → a = b) :
    replaceT m bd (k - 1) a ∈ visited (replaceT m bd k e) ↔ a ∈ visited e := by
  rw [rt_ne hne]
  by_cases hA : ∃ x y, e = .and x y
  · obtain ⟨x, y, rfl⟩ := hA
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, visited,
      isAndB_rt hm hbd]
    split
    · simp only [List.mem_singleton]
      exact ⟨fun h => hinj a x ha (by simp [argsOf]) h, fun h => h ▸ rfl⟩
    · simp only [argsOf] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with rfl | rfl <;> simp
  · by_cases hO : ∃ x y, e = .or x y
    · obtain ⟨x, y, rfl⟩ := hO
      simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, visited,
        isOrB_rt hm hbd]
      split
      · simp only [List.mem_singleton]
        exact ⟨fun h => hinj a x ha (by simp [argsOf]) h, fun h => h ▸ rfl⟩
      · simp only [argsOf] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
        rcases ha with rfl | rfl <;> simp
    · have h1 : isAndB e = false := by cases e <;> first | rfl | exact (hA ⟨_, _, rfl⟩).elim
      have h2 : isOrB e = false := by cases e <;> first | rfl | exact (hO ⟨_, _, rfl⟩).elim
      have hl : ((argsOf e).map (replaceT m bd (k - 1))).length = (argsOf e).length := by simp
      have h1' : isAndB (withArgsOf e ((argsOf e).map (replaceT m bd (k - 1)))) = false := by
        rw [← rt_ne hne, isAndB_rt hm hbd, h1]
      have h2' : isOrB (withArgsOf e ((argsOf e).map (replaceT m bd (k - 1)))) = false := by
        rw [← rt_ne hne, isOrB_rt hm hbd, h2]
      rw [visited_eq h1 h2, visited_eq h1' h2', argsOf_withArgsOf _ _ hl]
      exact ⟨fun _ => ha, fun _ => List.mem_map_of_mem ha⟩

end

/-- `TameAt` as it will be once lets are walked: no `letOf e = none` field, the marks of let variables are of
the shape of `markVar` with a `Bare` value, and no mark is in the condition of an assumption. -/
inductive TameF (o : Ops) (st : Bool) : Bool → SmtTerm → Prop
  | mk {v : Bool} {e : SmtTerm} : o.special e = false →
      (∀ c b, assumeOf e = some (c, b) → ((st || (o.partialFns && polarized o c)) = true →
        Free (fun t => o.call t = true) c) ∧ mentions o.special 1000 c = false ∧
        Free (fun t => (letVarOf t).isSome = true) c) →
      (∀ x v, letVarOf e = some (x, v) → e = .ite (.xor (.eq (.String x) (.String x)) (.Boolean true)) v v ∧
        Free (fun s => ¬ Headless o s) v) →
      (∀ ms b, letOf e = some (ms, b) → ∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → NoShadow x b) →
      (∀ f a, e = .Apply f a → o.call f = false ∧ markOf f = none) →
      (∀ x y, e = .and x y → (v = true → 2 ≤ (andParts e).length) ∧ ∀ q ∈ andParts e, andC [q] = q) →
      (∀ x y, e = .or x y → (v = true → 2 ≤ (orParts e).length) ∧ ∀ q ∈ orParts e, orC [q] = q) →
      (∀ x y, e = .imp x y → orC [y] = y) →
      (∀ b ∈ bodiesOf e, Free (fun t => o.call t = true ∨ (letVarOf t).isSome = true) b) →
      (∀ a ∈ argsOf e, TameF o st (decide (a ∈ visited e)) a) → TameF o st v e

section
variable {o : Ops} {st : Bool} {m bd : SmtTerm}

/-- The symbol that replaces a mark is tame where it isn't special. -/
theorem tameF_uconst {v : Bool} {s : native_String} {T : SmtType} (h : o.special (.UConst s T) = false) :
    TameF o st v (.UConst s T) :=
  .mk h (fun _ _ h => by simp [assumeOf] at h) (fun _ _ h => by simp [letVarOf] at h)
    (fun _ _ h => by simp [letOf] at h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ h => by simp [bodiesOf] at h) (fun _ h => by simp [argsOf] at h)

theorem noCall_uconst (hO : Hyp o) (s : native_String) (T : SmtType) : NoCall o (.UConst s T) := by
  intro x h
  cases h with
  | here hc => rw [hO.not_call fun _ _ h => by cases h] at hc; cases hc
  | arg ha _ => simp [argsOf] at ha
  | body hb _ => simp [bodiesOf] at hb

variable (hO : Hyp o) (hR : ReplHyp o) (hmv : (letVarOf m).isSome = true) (hbd : ∃ s T, bd = .UConst s T)
  (hbare : Bare o bd) {P : Nat → SmtTerm → Prop} (hP : ∀ j e a, P j e → a ∈ argsOf e → P (j - 1) a)
include hO hR hmv hbd hbare hP

/-- **The replacement of the mark `m` of a let variable by a constant keeps `TameF`**, where it tells apart the
subterms that it reaches, at the depths `P` allows (`P` holds of the term at the depth of the replacement, and of
the arguments of a term one level less deep). -/
theorem tameF_rtP : ∀ {v : Bool} {e : SmtTerm}, TameF o st v e → ∀ (k : Nat), P k e →
    (∀ s s' i j, SubOut m e s → SubOut m e s' → P i s → P j s' →
      replaceT m bd i s = replaceT m bd j s' → s = s') →
    TameF o st v (replaceT m bd k e) := by
  have hm := ite_of_letVarOf hmv
  have hbh : Headless o bd := Classical.not_not.mp hbare.not
  have hbl : argsOf bd = [] := by obtain ⟨s, T, rfl⟩ := hbd; rfl
  have hbc : NoCall o bd := by obtain ⟨s, T, rfl⟩ := hbd; exact noCall_uconst hO s T
  intro v e h
  induction h with
  | @mk v e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih =>
  intro k hk hinj
  rcases rt_view (m := m) (bd := bd) k e with ⟨_, _, hb⟩ | ⟨hne, hw⟩
  · have hs := hR.specialRepl m bd k e hmv hbd h1
    rw [hb] at hs ⊢
    obtain ⟨s, T, rfl⟩ := hbd
    exact tameF_uconst hs
  by_cases k0 : k = 0
  · subst k0; exact .mk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hne : e ≠ m := hne.resolve_right k0
  have hinjA : ∀ a b, a ∈ argsOf e → b ∈ argsOf e →
      replaceT m bd (k - 1) a = replaceT m bd (k - 1) b → a = b := fun a b ha hb hab =>
    hinj a b _ _ (.arg hne ha .refl) (.arg hne hb .refl) (hP _ _ _ hk ha) (hP _ _ _ hk hb) hab
  refine .mk (hR.specialRepl m bd k e hmv hbd h1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the conditions of assumptions
    intro c' b' ha'
    obtain ⟨c, b, ha, ⟨i, rfl⟩, -⟩ := assumeOf_rt hbd ha'
    obtain ⟨hfree, hmen, hmk⟩ := h2 c b ha
    refine ⟨fun hpol => ?_, mentions_rt_false hbd (q := o.special)
      (fun j u hu => hR.specialRepl m bd j u hmv hbd hu) 1000 i c hmen, ?_⟩
    · have : (st || (o.partialFns && polarized o c)) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hpol ⊢
        rcases hpol with h | ⟨h, hp⟩
        · exact .inl h
        · exact .inr ⟨h, polarized_rt hbd hO hp⟩
      exact free_of_noCall (noCall_replaceT hO hbl hbh hbc i (noCall_of_free (hfree this)))
    · rw [rt_free i c (hmk.weaken fun u hu => by subst hu; exact hmv)]; exact hmk
  · -- the marks of let variables
    intro x v' hv'
    obtain ⟨v, hv, -⟩ := letVarOf_rt hbd hv'
    obtain ⟨he, hvb⟩ := h3 x v hv
    subst he
    rw [rt_ne hne] at hv' ⊢
    simp only [withArgsOf, argsOf, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      rt_free (k - 1) _ (free_letLit hm x x)] at hv' ⊢
    simp only [letVarOf, Option.some.injEq, Prod.mk.injEq, true_and] at hv'
    rw [← hv']
    exact ⟨rfl, free_replaceT (leafy_bare hO) hbare (k - 1) hvb⟩
  · -- lets don't bind their variables again
    intro ms' b' hl m' hm' x v' hv'
    obtain ⟨ms, b, hl0, hF, ⟨i, rfl⟩⟩ := letOf_rt hm hbd hl
    obtain ⟨m0, hm0, ⟨i0, rfl⟩⟩ := forall₂_mem_right' hF hm'
    obtain ⟨v0, hv0, -⟩ := letVarOf_rt hbd hv'
    exact noShadow_rt hm hbd (h4 ms b hl0 m0 hm0 x v0 hv0) i
  · -- applications
    intro f' a' hfa
    obtain ⟨f, a, rfl, rfl, rfl⟩ := rt_apply hbd hfa
    exact ⟨call_rt hO hbd hbh _ f (h5 f a rfl).1, markOf_rt hm hbd (h5 f a rfl).2⟩
  · -- conjunctions
    intro x' y' hxy
    obtain ⟨x, y, rfl, -, -⟩ := rt_and hbd hxy
    obtain ⟨hl, hq⟩ := h6 x y rfl
    have hF := andParts_rtP hm hbd hP k (.and x y) hk
    refine ⟨fun hv => hF.length_eq ▸ hl hv, fun q' hq' => ?_⟩
    obtain ⟨q, hqm, ⟨i, rfl, hi⟩⟩ := forall₂_mem_right' hF hq'
    exact andC_rt hm hbd hP (hq q hqm) hi fun a b i₁ i₂ ha hb =>
      hinj a b i₁ i₂ ((subOut_andParts hm hqm).trans (subOut_andParts hm ha))
        ((subOut_andParts hm hqm).trans (subOut_andParts hm hb))
  · -- disjunctions
    intro x' y' hxy
    obtain ⟨x, y, rfl, -, -⟩ := rt_or hbd hxy
    obtain ⟨hl, hq⟩ := h7 x y rfl
    have hF := orParts_rtP hm hbd hP k (.or x y) hk
    refine ⟨fun hv => hF.length_eq ▸ hl hv, fun q' hq' => ?_⟩
    obtain ⟨q, hqm, ⟨i, rfl, hi⟩⟩ := forall₂_mem_right' hF hq'
    exact orC_rt hm hbd hP (hq q hqm) hi fun a b i₁ i₂ ha hb =>
      hinj a b i₁ i₂ ((subOut_orParts hm hqm).trans (subOut_orParts hm ha))
        ((subOut_orParts hm hqm).trans (subOut_orParts hm hb))
  · -- implications
    intro x' y' hxy
    obtain ⟨x, y, rfl, -, rfl⟩ := rt_imp hbd hxy
    have hy : y ∈ argsOf (.imp x y) := by simp [argsOf]
    have hpy := hP _ _ _ hk hy
    exact orC_rt hm hbd hP (h8 x y rfl) hpy fun a b i₁ i₂ ha hb =>
      hinj a b i₁ i₂ (.arg hne hy (subOut_orParts hm ha)) (.arg hne hy (subOut_orParts hm hb))
  · -- quantifiers
    intro b hb
    exact h9 b (bodies_rt hbd k e b hb)
  · -- the operands
    intro a' ha'
    obtain ⟨a, ha, rfl⟩ := args_rt hbd k e a' ha'
    have := ih a ha (k - 1) (hP _ _ _ hk ha) fun s s' i j hs hs' =>
      hinj s s' i j (.arg hne ha hs) (.arg hne ha hs')
    rwa [show decide (replaceT m bd (k - 1) a ∈ visited (replaceT m bd k e)) = decide (a ∈ visited e) from
      decide_eq_decide.mpr (visited_rt hm hbd hne ha hinjA)]

end

/-! #### Where the symbol is fresh -/

theorem mentionsName_subIn {w : native_String} {t s : SmtTerm} (h : SubIn t s) (ht : mentionsName w t = false) :
    mentionsName w s = false := by
  induction h with
  | refl => exact ht
  | arg ha _ ih =>
    apply ih
    cases hm : mentionsName w _
    · rfl
    · rw [mentionsName_of_arg ha hm] at ht; cases ht

/-- **The replacement of the mark `m` of a let variable by a fresh constant keeps `TameF`**, at any depth. -/
theorem tameF_rt {o : Ops} {st v : Bool} {m : SmtTerm} {w : native_String} {T : SmtType} (hO : Hyp o)
    (hR : ReplHyp o) (hmv : (letVarOf m).isSome = true) (hbare : Bare o (.UConst w T)) {t : SmtTerm}
    (ht : TameF o st v t) (hw : mentionsName w t = false) (k : Nat) :
    TameF o st v (replaceT m (.UConst w T) k t) :=
  tameF_rtP (P := fun _ _ => True) hO hR hmv ⟨w, T, rfl⟩ hbare (fun _ _ _ _ _ => trivial) ht k trivial
    fun _ _ _ _ hs hs' _ _ h => replaceT_inj (mentionsName_subIn hs.subIn hw) (mentionsName_subIn hs'.subIn hw) h

/-! #### Where the symbol is a constant of the source: the replacement is complete -/

/-- Whether `t` is a constant named `w`. -/
def isNamed (w : native_String) : SmtTerm → Bool
  | .UConst s _ => s == w
  | _ => false

/-- Whether the constant named `w` occurs in `t` (through `argsOf`) only inside copies of `m`. -/
def nameOnlyIn (m : SmtTerm) (w : native_String) (t : SmtTerm) : Bool :=
  t == m || (!isNamed w t && (argsOf t).attach.all fun ⟨a, _⟩ => nameOnlyIn m w a)
termination_by sizeOf t
decreasing_by exact argsOf_lt ‹_›

theorem nameOnlyIn_arg {m : SmtTerm} {w : native_String} {t a : SmtTerm} (h : nameOnlyIn m w t = true) (hne : t ≠ m)
    (ha : a ∈ argsOf t) : nameOnlyIn m w a = true := by
  rw [nameOnlyIn] at h
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 ⟨a, ha⟩ (List.mem_attach _ _)

theorem nameOnlyIn_named {m : SmtTerm} {w : native_String} {T : SmtType} (hne : SmtTerm.UConst w T ≠ m) :
    nameOnlyIn m w (.UConst w T) = false := by
  rw [nameOnlyIn]; simp [hne, isNamed]

theorem nameOnlyIn_subOut {m : SmtTerm} {w : native_String} {t s : SmtTerm} (h : SubOut m t s)
    (ht : nameOnlyIn m w t = true) : nameOnlyIn m w s = true := by
  induction h with
  | refl => exact ht
  | arg hne ha _ ih => exact ih (nameOnlyIn_arg ht hne ha)

theorem eq_of_map_eq' {f g : SmtTerm → SmtTerm} :
    ∀ {l1 l2 : List SmtTerm}, (∀ x ∈ l1, ∀ y ∈ l2, f x = g y → x = y) → l1.map f = l2.map g → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: l1, y :: l2, hi, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hi x (by simp) y (by simp) h.1,
      eq_of_map_eq' (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy])) h.2]

/-- **A complete replacement by a constant tells apart the terms in which its name occurs only inside copies of
`m`.** -/
theorem replaceT_inj_full {m : SmtTerm} {w : native_String} {T : SmtType} (hm : ∃ c x y, m = .ite c x y) :
    ∀ {i j : Nat} {s s' : SmtTerm}, termSize s ≤ i → termSize s' ≤ j → nameOnlyIn m w s = true →
      nameOnlyIn m w s' = true → replaceT m (.UConst w T) i s = replaceT m (.UConst w T) j s' → s = s'
  | 0, _, s, _, hs, _, _, _, _ => by have := termSize_pos s; omega
  | _ + 1, 0, _, s', _, hs', _, _, _ => by have := termSize_pos s'; omega
  | i + 1, j + 1, s, s', hs, hs', ns, ns', h => by
    have hU : SmtTerm.UConst w T ≠ m := ne_of_not_ite hm fun _ _ _ h => by cases h
    rw [replaceT_succ, replaceT_succ] at h
    by_cases hsm : s = m <;> by_cases hsm' : s' = m
    · rw [hsm, hsm']
    · simp only [hsm, hsm', ↓reduceIte] at h
      have := withArgsOf_uconst _ _ h.symm
      subst this; rw [nameOnlyIn_named hU] at ns'; cases ns'
    · simp only [hsm, hsm', ↓reduceIte] at h
      have := withArgsOf_uconst _ _ h
      subst this; rw [nameOnlyIn_named hU] at ns; cases ns
    · simp only [hsm, hsm', ↓reduceIte] at h
      have hla : ((argsOf s).map (replaceT m (.UConst w T) i)).length = (argsOf s).length := by simp
      have hlb : ((argsOf s').map (replaceT m (.UConst w T) j)).length = (argsOf s').length := by simp
      have hargs : argsOf s = argsOf s' := by
        have := congrArg argsOf h
        rw [argsOf_withArgsOf _ _ hla, argsOf_withArgsOf _ _ hlb] at this
        refine eq_of_map_eq' (fun x hx y hy hxy => replaceT_inj_full hm ?_ ?_ (nameOnlyIn_arg ns hsm hx)
          (nameOnlyIn_arg ns' hsm' hy) hxy) this
        · have := termSize_arg hx; omega
        · have := termSize_arg hy; omega
      calc s = withArgsOf s (argsOf s) := (withArgsOf_self s).symm
        _ = withArgsOf (withArgsOf s ((argsOf s).map (replaceT m (.UConst w T) i))) (argsOf s) := by
          rw [withArgsOf_withArgsOf]
        _ = withArgsOf (withArgsOf s' ((argsOf s').map (replaceT m (.UConst w T) j))) (argsOf s') := by
          rw [h, hargs]
        _ = s' := by rw [withArgsOf_withArgsOf, withArgsOf_self]

/-- **The complete replacement of the mark `m` of a let variable by a constant keeps `TameF`**, where the name of
the constant occurs in the term only inside copies of `m`, and the depth of the replacement covers the term. -/
theorem tameF_rt_full {o : Ops} {st v : Bool} {m : SmtTerm} {w : native_String} {T : SmtType} (hO : Hyp o)
    (hR : ReplHyp o) (hmv : (letVarOf m).isSome = true) (hbare : Bare o (.UConst w T)) {t : SmtTerm}
    (ht : TameF o st v t) (hw : nameOnlyIn m w t = true) {k : Nat} (hk : termSize t ≤ k) :
    TameF o st v (replaceT m (.UConst w T) k t) :=
  tameF_rtP (P := fun j u => termSize u ≤ j) hO hR hmv ⟨w, T, rfl⟩ hbare
    (fun _ _ _ h ha => by have := termSize_arg ha; omega) ht k hk
    fun _ _ _ _ hs hs' hi hj h => replaceT_inj_full (ite_of_letVarOf hmv) hi hj (nameOnlyIn_subOut hs hw)
      (nameOnlyIn_subOut hs' hw) h

end LetsTame

end Sites

end Inox.Rules.Coverage.Gen
