/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach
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
# The values of the conditions where the literals don't clash

`red_of_dec` gives a term the value that the literals derive for it (`Dec`) where they are coherent: no term
gets both values. The checker doesn't ask for that: where the literals clash (`clashK`), it accepts the case,
as the blocker can't hold. `red_of_dec_clash` does without coherence. It asks that the literals be closed
under what `lits` makes of the connectives (`ClosedB`, as those that `lits` and `closeK` make are:
`closedB_lits`, `closedB_closeK`), that `clashK` sees no clash, and that there be none of the two forms that
`clashK` doesn't look for: a false conjunction whose operands reduce to true, and a true implication whose
premise reduces to true and whose conclusion reduces to false (`NoHiddenClash`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

/-- What `lits` makes known of a literal of a connective. -/
def NeedB (K : List (SmtTerm × Bool)) (q : SmtTerm × Bool) : Prop :=
  (∀ x, q.1 = .not x → (x, !q.2) ∈ K) ∧
  (∀ x y, q = (.and x y, true) → (x, true) ∈ K ∧ (y, true) ∈ K) ∧
  (∀ x y, q = (.or x y, false) → (x, false) ∈ K ∧ (y, false) ∈ K) ∧
  (∀ a r, q = (.imp a r, false) → (a = .Boolean true ∨ (a, true) ∈ K) ∧ (r, false) ∈ K)

/-- The literals have those that `lits` makes of their connectives. -/
def ClosedB (K : List (SmtTerm × Bool)) : Prop := ∀ q ∈ K, NeedB K q

/-- The two clashes that `clashK` doesn't look for: a false conjunction whose operands reduce to true, and a
true implication whose premise reduces to true and whose conclusion reduces to false. -/
def NoHiddenClash (K : List (SmtTerm × Bool)) : Prop :=
  (∀ x y, (.and x y, false) ∈ K → red K x = .Boolean true → red K y = .Boolean true → False) ∧
  (∀ a q, (.imp a q, true) ∈ K → red K a = .Boolean true → red K q = .Boolean false → False)

section
variable {K K' : List (SmtTerm × Bool)}

theorem NeedB.mono (h : ∀ l ∈ K, l ∈ K') {q : SmtTerm × Bool} (hq : NeedB K q) : NeedB K' q :=
  ⟨fun x e => h _ (hq.1 x e), fun x y e => (hq.2.1 x y e).imp (h _) (h _),
    fun x y e => (hq.2.2.1 x y e).imp (h _) (h _), fun a r e => (hq.2.2.2 a r e).imp (Or.imp_right (h _)) (h _)⟩

theorem ClosedB.append (h : ClosedB K) (h' : ClosedB K') : ClosedB (K ++ K') := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact NeedB.mono (fun l hl => List.mem_append_left _ hl) (h q hq)
  · exact NeedB.mono (fun l hl => List.mem_append_right _ hl) (h' q hq)

theorem ClosedB.flatMap {α : Type} {xs : List α} {f : α → List (SmtTerm × Bool)}
    (h : ∀ a ∈ xs, ClosedB (f a)) : ClosedB (xs.flatMap f) := by
  intro q hq
  obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
  exact NeedB.mono (fun l hl => List.mem_flatMap.mpr ⟨a, ha, hl⟩) (h a ha q hq)

theorem closedB_nil : ClosedB [] := fun _ h => by simp at h

end

theorem lits_self (t : SmtTerm) (b : Bool) : (t, b) ∈ lits t b := by
  unfold lits; exact List.mem_cons_self

theorem ClosedB.cons {K : List (SmtTerm × Bool)} {q : SmtTerm × Bool} (hK : ClosedB K) (hq : NeedB (q :: K) q) :
    ClosedB (q :: K) := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact hq
  · exact NeedB.mono (fun l hl => List.mem_cons_of_mem _ hl) (hK l hl)

theorem needB_atom {K : List (SmtTerm × Bool)} {q : SmtTerm × Bool} (h1 : ∀ x, q.1 ≠ .not x)
    (h2 : ∀ x y, q.1 ≠ .and x y) (h3 : ∀ x y, q.1 ≠ .or x y) (h4 : ∀ x y, q.1 ≠ .imp x y) : NeedB K q :=
  ⟨fun x e => (h1 x e).elim, fun x y e => (h2 x y (by rw [e])).elim, fun x y e => (h3 x y (by rw [e])).elim,
    fun x y e => (h4 x y (by rw [e])).elim⟩

theorem closedB_single {q : SmtTerm × Bool} (h1 : ∀ x, q.1 ≠ .not x)
    (h2 : ∀ x y, q.1 ≠ .and x y) (h3 : ∀ x y, q.1 ≠ .or x y) (h4 : ∀ x y, q.1 ≠ .imp x y) : ClosedB [q] :=
  closedB_nil.cons (needB_atom h1 h2 h3 h4)

set_option linter.unusedSimpArgs false in
/-- The literals that `lits` makes are closed. -/
theorem closedB_lits (t : SmtTerm) (b : Bool) : ClosedB (lits t b) := by
  unfold lits
  split
  · exact ((closedB_lits _ true).append (closedB_lits _ true)).cons
      ⟨by simp, fun x y e => by cases e; simp [lits_self], by simp, by simp⟩
  · exact ((closedB_lits _ false).append (closedB_lits _ false)).cons
      ⟨by simp, by simp, fun x y e => by cases e; simp [lits_self], by simp⟩
  · exact (closedB_lits _ _).cons ⟨fun x e => by cases e; simp [lits_self], by simp, by simp, by simp⟩
  · refine ClosedB.cons ?_ (needB_atom (by simp) (by simp) (by simp) (by simp))
    split
    · exact closedB_lits _ _
    · split
      · exact closedB_lits _ _
      · exact closedB_nil
  · split
    · next h =>
      subst h
      exact (closedB_lits _ _).cons ⟨by simp, by simp, by simp, fun x y e => by cases e; simp [lits_self]⟩
    · split
      · exact closedB_nil.cons ⟨by simp, by simp, by simp, fun x y e => by cases e; simp_all⟩
      · exact ((closedB_lits _ _).append (closedB_lits _ _)).cons
          ⟨by simp, by simp, by simp, fun x y e => by cases e; simp [lits_self]⟩
  all_goals
    refine ClosedB.cons ?_ ⟨fun x e => by simp_all, fun x y e => by simp_all, fun x y e => by simp_all,
      fun x y e => by simp_all⟩
    intro q hq
    refine ⟨fun x e => ?_, fun x y e => ?_, fun x y e => ?_, fun x y e => ?_⟩ <;>
      first
        | (simp only [List.mem_singleton] at hq; subst hq; simp at e)
        | (simp only [Option.mem_toList, Option.mem_def, Option.map_eq_some_iff, Option.bind_eq_some_iff,
            Function.comp_apply] at hq
           obtain ⟨_, h1, hq⟩ := hq
           first
             | (subst hq; obtain ⟨_, _, _, _, rfl⟩ := h1; simp at e)
             | (subst hq; simp at e))
        | simp at hq

/-- `closeK` adds the literals that `lits` makes of definitions: it keeps the literals closed. -/
theorem closedB_closeK (defs : List (SmtTerm × SmtTerm)) :
    ∀ (n : Nat) (X : List (SmtTerm × Bool)), ClosedB X → ClosedB (closeK defs n X)
  | 0, _, h => h
  | n + 1, X, h => by
    unfold closeK
    refine h.append (closedB_closeK defs n _ (ClosedB.flatMap fun p _ => ?_))
    split
    · exact ClosedB.flatMap fun d _ => closedB_lits _ _
    · exact closedB_nil

/-- The testers that `testerUnits` adds are atoms. -/
theorem closedB_testerUnits (K : List (SmtTerm × Bool)) : ClosedB (testerUnits K) := by
  intro q hq
  unfold testerUnits at hq
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hq
  have : ∃ s d j x, q = (.Apply (.DtTester s d j) x, true) := by
    split at hp
    · split at hp
      · split at hp
        · cases hp; exact ⟨_, _, _, _, rfl⟩
        · cases hp
      · cases hp
    · cases hp
  obtain ⟨s, d, j, x, rfl⟩ := this
  exact needB_atom (by simp) (by simp) (by simp) (by simp)

/-- The literals that the check makes of a blocker are closed, where those of the base are. -/
theorem closedB_under (p : Paths) (g : SmtTerm) (h0 : ClosedB p.K0) : ClosedB (p.under g) := by
  unfold Paths.under
  have hK := (closedB_closeK (p.defs ++ p.ones) (p.defs.length + p.ones.length) _ (closedB_lits g true)).append h0
  exact hK.append (closedB_testerUnits _)

/-- The literals with the definitions of constants in place are closed where those without are, and the copies
have what `lits` makes of them. `flatT` groups conjunctions to the right, so that the copy of a conjunction of a
conjunction may not have its operands: this asks for them. -/
theorem closedB_withNorm (p : Paths) {K : List (SmtTerm × Bool)} (hK : ClosedB K)
    (hn : ∀ k ∈ K, NeedB (p.withNorm K) (p.norm k.1, k.2)) : ClosedB (p.withNorm K) := by
  intro q hq
  unfold Paths.withNorm at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact NeedB.mono (fun l hl => by unfold Paths.withNorm; exact List.mem_append_left _ hl) (hK q hq)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    exact hn k hk

section
variable {K : List (SmtTerm × Bool)}

theorem clashK_of_known {t : SmtTerm} {v : Bool} (hm : (t, v) ∈ K) (hk : known K t = some (!v)) :
    clashK K = true := by
  unfold clashK
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inl ⟨_, hm, by simp [hk]⟩

theorem clashK_of_bool {v : Bool} (hm : (.Boolean v, !v) ∈ K) : clashK K = true := by
  unfold clashK
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inl ⟨_, hm, by simp⟩

theorem clashK_of_or {x y : SmtTerm} (hm : (.or x y, true) ∈ K) (hx : red K x = .Boolean false)
    (hy : red K y = .Boolean false) : clashK K = true := by
  unfold clashK
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inr ⟨_, hm, by simp [hx, hy]⟩

/-- Where the literals don't clash, a literal gives its term its value. -/
theorem red_of_mem (hcl : clashK K = false) {t : SmtTerm} {v : Bool} (hm : (t, v) ∈ K) :
    red K t = .Boolean v := by
  obtain ⟨v', hk⟩ := Option.isSome_iff_exists.mp (known_of_mem hm)
  rw [red_of_known hk]
  cases v <;> cases v' <;> first | rfl | (rw [clashK_of_known hm hk] at hcl; cases hcl)

theorem red_bool_of_clash (hcl : clashK K = false) (v : Bool) : red K (.Boolean v) = .Boolean v := by
  cases hk : known K (.Boolean v) with
  | some v' =>
    rw [red_of_known hk]
    have hm := mem_of_known hk
    cases v <;> cases v' <;> first | rfl | (rw [clashK_of_bool hm] at hcl; cases hcl)
  | none => unfold red; rw [red_lookup_none hk]; rfl

/-- **The literals give a term the value that they derive for it, where they don't clash**: without
coherence, where the literals are closed (`ClosedB`), `clashK` sees no clash and there is none of the two
forms that it doesn't look for (`NoHiddenClash`). -/
theorem red_of_dec_clash (hC : ClosedB K) (hcl : clashK K = false) (hH : NoHiddenClash K) {t : SmtTerm}
    {v : Bool} (h : Dec K t v) : red K t = .Boolean v := by
  have bv : ∀ {a b : Bool}, SmtTerm.Boolean a = .Boolean b → a = b := fun e => by cases e; rfl
  induction h with
  | mem h => exact red_of_mem hcl h
  | lit v => exact red_bool_of_clash hcl v
  | not hx ih =>
    rename_i x v
    cases hk : known K (.not x) with
    | some v' =>
      rw [red_of_known hk]
      have := bv (ih.symm.trans (red_of_mem hcl ((hC _ (mem_of_known hk)).1 x rfl)))
      subst this; simp
    | none => unfold red; rw [red_lookup_none hk, ih]; rfl
  | andT hx hy ihx ihy =>
    rename_i x y
    cases hk : known K (.and x y) with
    | some v' =>
      rw [red_of_known hk]
      cases v'
      · exact (hH.1 x y (mem_of_known hk) ihx ihy).elim
      · rfl
    | none => unfold red; rw [red_lookup_none hk, ihx, ihy]; simp [andR, typeof_boolean]
  | andF hx hy hv ihx ihy =>
    rename_i x y vx vy
    cases hk : known K (.and x y) with
    | some v' =>
      rw [red_of_known hk]
      cases v'
      · rfl
      · have h2 := (hC _ (mem_of_known hk)).2.1 x y rfl
        rw [bv (ihx.symm.trans (red_of_mem hcl h2.1)), bv (ihy.symm.trans (red_of_mem hcl h2.2))] at hv
        cases hv
    | none =>
      unfold red; rw [red_lookup_none hk, ihx, ihy]
      revert hv; cases vx <;> cases vy <;> simp [andR, typeof_boolean]
  | orT hx hy hv ihx ihy =>
    rename_i x y vx vy
    cases hk : known K (.or x y) with
    | some v' =>
      rw [red_of_known hk]
      cases v'
      · have h2 := (hC _ (mem_of_known hk)).2.2.1 x y rfl
        rw [bv (ihx.symm.trans (red_of_mem hcl h2.1)), bv (ihy.symm.trans (red_of_mem hcl h2.2))] at hv
        cases hv
      · rfl
    | none =>
      unfold red; rw [red_lookup_none hk, ihx, ihy]
      revert hv; cases vx <;> cases vy <;> simp [orR, typeof_boolean]
  | orF hx hy ihx ihy =>
    rename_i x y
    cases hk : known K (.or x y) with
    | some v' =>
      rw [red_of_known hk]
      cases v'
      · rfl
      · rw [clashK_of_or (mem_of_known hk) ihx ihy] at hcl; cases hcl
    | none => unfold red; rw [red_lookup_none hk, ihx, ihy]; simp [orR, typeof_boolean]
  | impT hx hy hv ihx ihy =>
    rename_i a q va vq
    cases hk : known K (.imp a q) with
    | some v' =>
      rw [red_of_known hk]
      cases v'
      · have h2 := (hC _ (mem_of_known hk)).2.2.2 a q rfl
        have ha : red K a = .Boolean true := h2.1.elim (fun e => e ▸ red_bool_of_clash hcl true) (red_of_mem hcl)
        rw [bv (ihx.symm.trans ha), bv (ihy.symm.trans (red_of_mem hcl h2.2))] at hv
        cases hv
      · rfl
    | none =>
      unfold red; rw [red_lookup_none hk, ihx, ihy]
      revert hv; cases va <;> cases vq <;> simp [impR, typeof_boolean]
  | impF hx hy ihx ihy =>
    rename_i a q
    cases hk : known K (.imp a q) with
    | some v' =>
      rw [red_of_known hk]
      cases v'
      · rfl
      · exact (hH.2 a q (mem_of_known hk) ihx ihy).elim
    | none => unfold red; rw [red_lookup_none hk, ihx, ihy]; simp [impR, typeof_boolean]

end

end Inox.Rules.Coverage.Gen
