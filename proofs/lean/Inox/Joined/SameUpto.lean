/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FoEq
import Inox.MonoWith
import Inox.QEquiv
import Inox.TypingClass

/-!
# What `same-upto` of the semantics says of the parts of values

`sameR n` is `same-upto` of `semantics.md` at the depth `n`. A closure is `congruent` where it takes arguments that are the same to results that are (`congruent_of_takesSame`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

/-- The values are the same at the depth `n`, as `same-upto` of `semantics.md` says. -/
def sameR (O : Oracle) (P : Program) (n : Int) (a b : Value) : Prop := same_upto O P n a b = true

/-! ## The parts of values -/

theorem same_zero {n : Int} (hn : n ≤ 0) (a b : Value) : sameR O P n a b := by
  rw [sameR, same_upto.eq_def]; simp [hn]

theorem all_same_iff {n : Int} : ∀ {xs ys : List Value},
    all_same_upto O P n xs ys = true ↔ List.Forall₂ (sameR O P n) xs ys
  | [], [] => by rw [all_same_upto.eq_def]; simp
  | [], _ :: _ => by rw [all_same_upto.eq_def]; simp
  | _ :: _, [] => by rw [all_same_upto.eq_def]; simp
  | x :: xs, y :: ys => by
    rw [all_same_upto.eq_def]
    simp [List.forall₂_cons, all_same_iff (xs := xs) (ys := ys), sameR]

theorem same_member_iff {n : Int} {v : Value} : ∀ {xs : List Value},
    same_member O P n xs v = true ↔ ∃ x ∈ xs, sameR O P n v x
  | [] => by rw [same_member.eq_def]; simp
  | x :: xs => by
    rw [same_member.eq_def]; simp [same_member_iff (xs := xs), sameR]

theorem same_subset_iff {n : Int} {ys : List Value} : ∀ {xs : List Value},
    same_subset O P n xs ys = true ↔ ∀ x ∈ xs, ∃ y ∈ ys, sameR O P n x y
  | [] => by rw [same_subset.eq_def]; simp
  | x :: xs => by
    rw [same_subset.eq_def]; simp [same_subset_iff (xs := xs), same_member_iff]

theorem same_tuple {n : Int} (hn : 0 < n) {xs ys : List Value} :
    sameR O P n (.TupleV xs) (.TupleV ys) ↔ List.Forall₂ (sameR O P n) xs ys := by
  rw [sameR, same_upto.eq_def]; simp [not_le.mpr hn, all_same_iff]

theorem same_adt {n : Int} (hn : 0 < n) {c d : Id} {t t' : List Ty} {xs ys : List Value}
    (hc : sort_equality P c = none) :
    sameR O P n (.ADTV c t xs) (.ADTV d t' ys) ↔ c = d ∧ List.Forall₂ (sameR O P n) xs ys := by
  rw [sameR, same_upto.eq_def]; simp [not_le.mpr hn, all_same_iff, hc]

theorem same_set {n : Int} (hn : 0 < n) {t t' : Ty} {xs ys : List Value} :
    sameR O P n (.SetV t xs) (.SetV t' ys) ↔ (∀ x ∈ xs, ∃ y ∈ ys, sameR O P n x y) ∧
      ∀ y ∈ ys, ∃ x ∈ xs, sameR O P n y x := by
  rw [sameR, same_upto.eq_def]; simp [not_le.mpr hn, same_subset_iff]

theorem same_clo {n : Int} (hn : 0 < n) {ps : List Param} {b : Expr} {e : Env} {g : Value} :
    sameR O P n (.ClosureV ps b e) g ↔ (∃ ps' b' e', g = .ClosureV ps' b' e') ∧
      ∀ vs, O.have_types P (.Env [] []) vs
          (erase_all (O.resolve_all (env_types e) (param_types ps))) = true →
        (∀ m x, apply O P true m (.ClosureV ps b e) vs ≠ .Ok x ∧ apply O P true m g vs ≠ .Ok x) ∨
        ∃ m x y, apply O P true m (.ClosureV ps b e) vs = .Ok x ∧ apply O P true m g vs = .Ok y ∧
          sameR O P (n - 1) x y := by
  rw [sameR, same_upto.eq_def]
  cases g <;> simp [not_le.mpr hn, sameR, and_assoc]
  exact forall_congr' fun vs => by
    cases O.have_types P (.Env [] []) vs
      (erase_all (O.resolve_all (env_types e) (param_types ps))) <;> simp

/-- A value without parts that evaluation tells apart is the same as another where the equality of
the semantics finds them equal. -/
theorem same_value_eq {n : Int} (hn : 0 < n) {T : Ty} {a b : Value} (ha : baseV T a = true) :
    sameR O P n a b ↔ ∃ m, O.value_eq P m a b = .Ok true := by
  rw [sameR, same_upto.eq_def]
  cases T <;> cases a <;> simp only [baseV, Bool.false_eq_true] at ha <;> simp [not_le.mpr hn]

theorem same_map {n : Int} (hn : 0 < n) {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value} :
    sameR O P n (.MapV k t xs d) (.MapV k' t' ys e) ↔ sameR O P n d e ∧
      same_entries_of O P n [] xs ys e = true ∧ same_entries_of O P n [] ys xs d = true := by
  rw [sameR, same_upto.eq_def]; simp [not_le.mpr hn, sameR]


/-- More fuel keeps the values of applications. -/
def ApplyMono (O : Oracle) (P : Program) : Prop :=
  ∀ n m, n ≤ m → ∀ f vs x, apply O P true n f vs = .Ok x → apply O P true m f vs = .Ok x

/-- More fuel keeps the results of calls, whatever answers the oracle is given. -/
theorem applyMono_withAnswers (hO : O.Sound) (qa : Question → Bool) :
    ApplyMono (O.withAnswers qa) P :=
  fun n m h f vs x hx => by
    rw [← Inox.QEquiv.apply_with_eq] at hx ⊢
    exact (Inox.BridgeWith.apply_mono_all hO h f vs).ok hx

/-- The closure takes arguments that Inox gives the types of its parameters and that are the same
at every depth to results that are, as `congruent` of `semantics.md` asks. -/
def TakesSame (O : Oracle) (P : Program) (ps : List Param) (b : Expr) (e : Env) : Prop :=
  ∀ vs ws,
    O.have_types P (.Env [] []) vs
      (erase_all (O.resolve_all (env_types e) (param_types ps))) = true →
    O.have_types P (.Env [] []) ws
      (erase_all (O.resolve_all (env_types e) (param_types ps))) = true →
    (∀ n, 0 < n → List.Forall₂ (sameR O P n) vs ws) →
    (∀ m x, apply O P true m (.ClosureV ps b e) vs ≠ .Ok x ∧
      apply O P true m (.ClosureV ps b e) ws ≠ .Ok x) ∨
    ∃ m x y, apply O P true m (.ClosureV ps b e) vs = .Ok x ∧
      apply O P true m (.ClosureV ps b e) ws = .Ok y ∧ ∀ n, sameR O P n x y

/-- A closure is congruent where it takes arguments that are the same to results that are, whatever
the answers to the questions that agree with determination. -/
theorem congruent_of_takesSame {P' : Program} (hTW : O.TypingWF P') {ps : List Param} {b : Expr}
    {e : Env} (h : ∀ qa, O.ConsistentC qa → TakesSame (O.withAnswers qa) P ps b e) :
    O.congruent P (.ClosureV ps b e) = true := by
  refine hTW.detC (.congruent P (.ClosureV ps b e)) _ (hTW.step fun qa hqa => ?_)
  have h := h qa hqa
  rw [show O.rhsWith qa = (O.withAnswers qa).rhsWith (O.withAnswers qa).answer by
    rw [Oracle.rhsWith_withAnswers, Oracle.answer_withAnswers]]
  revert h
  generalize O.withAnswers qa = O
  intro h
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  intro vs ws
  simp only [Oracle.answer, apply_with_answer', same_upto_with_answer, all_same_upto_with_answer]
  by_cases hv : O.have_types P (.Env [] []) vs
      (erase_all (O.resolve_all (env_types e) (param_types ps))) = true
  swap
  · simp [hv]
  by_cases hw : O.have_types P (.Env [] []) ws
      (erase_all (O.resolve_all (env_types e) (param_types ps))) = true
  swap
  · simp [hw]
  by_cases hs : ∀ n, all_same_upto O P n vs ws = true
  swap
  · simp [hs]
  have := h vs ws hv hw fun n _ => all_same_iff.1 (hs n)
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  refine .inr ?_
  rcases this with h | ⟨m, x, y, hx, hy, hxy⟩
  · exact .inl fun m x => by simp [(h m x).1, (h m x).2]
  · refine .inr ⟨m, x, y, ?_⟩
    simp only [apply_with_answer', same_upto_with_answer, hx, hy, decide_true, Bool.and_self,
      Bool.true_and, decide_eq_true_eq]
    exact hxy

/-- The value is the same as itself at every depth, whatever the answers to the questions that agree
with determination. -/
def SelfSame (O : Oracle) (P : Program) (v : Value) : Prop :=
  ∀ qa, O.ConsistentC qa → ∀ n, sameR (O.withAnswers qa) P n v v

theorem sameR_base (hO : O.SoundRest) {n : Int} {T : Ty} {v : Value} (h : baseV T v = true) :
    sameR O P n v v := by
  by_cases hn : n ≤ 0
  · exact same_zero hn _ _
  refine (same_value_eq (by omega) h).2 ⟨0, ?_⟩
  cases T <;> cases v <;> simp only [baseV, Bool.false_eq_true] at h <;> rw [hO.value_eq] <;> simp

theorem sameR_set_nil {n : Int} {t : Ty} : sameR O P n (.SetV t []) (.SetV t []) := by
  by_cases hn : n ≤ 0
  · exact same_zero hn _ _
  · exact (same_set (by omega)).2 (by simp)

theorem sameR_bag_nil {n : Int} {t : Ty} : sameR O P n (.BagV t []) (.BagV t []) := by
  by_cases hn : n ≤ 0
  · exact same_zero hn _ _
  · rw [sameR, same_upto.eq_def]; simp [hn, same_counts.eq_def]

theorem sameR_map_nil {n : Int} {k t : Ty} {d : Value} (h : sameR O P n d d) :
    sameR O P n (.MapV k t [] d) (.MapV k t [] d) := by
  by_cases hn : n ≤ 0
  · exact same_zero hn _ _
  · exact (same_map (by omega)).2 ⟨h, by rw [same_entries_of.eq_def], by rw [same_entries_of.eq_def]⟩

theorem sameR_adt {n : Int} {c : Id} {t t' : List Ty} {xs ys : List Value}
    (hc : sort_equality P c = none) (h : List.Forall₂ (sameR O P n) xs ys) :
    sameR O P n (.ADTV c t xs) (.ADTV c t' ys) := by
  by_cases hn : n ≤ 0
  · exact same_zero hn _ _
  · exact (same_adt (by omega) hc).2 ⟨rfl, h⟩

end Inox.Joined
