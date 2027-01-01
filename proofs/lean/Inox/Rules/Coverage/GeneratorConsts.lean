/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorRuns
public import Inox.Rules.Coverage.GeneratorCone

@[expose] public section

/-!
# The constants that the generator gives back are fresh

What `rec` (or `recLets`) makes of a term is a constant only where the term may be one (`mayConst`):
a constant, a conjunction or a disjunction of which an operand is a constant or the mark of a let
variable, the body of an assumption or of a let that may be one, a let variable, an implication or a
quantifier. Of any other term, a constant that the run gives back is a fresh symbol made during the run
(`rec_constOut`).

The marks of the let variables are replaced by constants in the bodies of the lets (`recLets`), which
keeps the terms that may be no constant so (`mayConst_replaceT`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

/-! ## The terms that may be constants -/

/-- A constant, or the mark of a let variable, which `recLets` replaces by a constant. -/
def leafy (t : SmtTerm) : Bool :=
  match t with
  | .UConst _ _ => true
  | t => (letVarOf t).isSome

/-- The operands that `andC` reads of `e`. -/
def andFlat (e : SmtTerm) : List SmtTerm := match e with
  | .and _ _ => andParts e
  | e => [e]

/-- The operands that `orC` reads of `e`. -/
def orFlat (e : SmtTerm) : List SmtTerm := match e with
  | .or _ _ => orParts e
  | e => [e]

/-- The condition of the mark of a let variable. -/
def isMarkCond : SmtTerm → Bool
  | .eq (.String _) (.String _) => true
  | _ => false

/-- **Whether what `rec` makes of a term may be a constant that the run didn't make.** -/
def mayConst : SmtTerm → Bool
  | .UConst _ _ => true
  | .ite (.xor _ (.Boolean false)) b _ => mayConst b
  | .ite (.xor c (.Boolean true)) b _ => isMarkCond c || mayConst b
  | .imp _ _ => true
  | .forall _ _ _ => true
  | .and x y => (andParts (.and x y)).any fun q => (andFlat q).any leafy
  | .or x y => (orParts (.or x y)).any fun q => (orFlat q).any leafy
  | _ => false

theorem ne_uconst_of_mayConst {e : SmtTerm} (h : mayConst e = false) : ∀ w T, e ≠ .UConst w T := by
  rintro w T rfl; simp [mayConst] at h

theorem letVarOf_isSome_shape {m : SmtTerm} (h : (letVarOf m).isSome = true) :
    ∃ x y v w, m = .ite (.xor (.eq (.String x) (.String y)) (.Boolean true)) v w := by
  unfold letVarOf at h
  split at h
  · exact ⟨_, _, _, _, rfl⟩
  · simp at h

theorem mayConst_of_letVarOf {m : SmtTerm} (h : (letVarOf m).isSome = true) : mayConst m = true := by
  obtain ⟨x, y, v, w, rfl⟩ := letVarOf_isSome_shape h
  simp [mayConst, isMarkCond]

theorem leafy_of_letVarOf {m : SmtTerm} (h : (letVarOf m).isSome = true) : leafy m = true := by
  obtain ⟨x, y, v, w, rfl⟩ := letVarOf_isSome_shape h
  simp [leafy, letVarOf]

theorem leafy_eq {t : SmtTerm} (h : ∀ w T, t ≠ .UConst w T) : leafy t = (letVarOf t).isSome := by
  unfold leafy
  split
  · exact absurd rfl (h _ _)
  · rfl

theorem andParts_eq_single {x : SmtTerm} (h1 : ∀ a b, x ≠ .and a b) (h2 : x ≠ .Boolean true) : andParts x = [x] := by
  cases x
  case and a b => exact absurd rfl (h1 a b)
  case Boolean v => cases v <;> simp_all [andParts]
  all_goals simp [andParts]

theorem orParts_eq_single {x : SmtTerm} (h1 : ∀ a b, x ≠ .or a b) (h2 : x ≠ .Boolean false) : orParts x = [x] := by
  cases x
  case or a b => exact absurd rfl (h1 a b)
  case Boolean v => cases v <;> simp_all [orParts]
  all_goals simp [orParts]

/-- A term that `andC` reads a leaf of has a conjunct that is a leaf. -/
theorem andFlat_leafy {q : SmtTerm} : (∃ u ∈ andFlat q, leafy u = true) ↔ ∃ u ∈ andParts q, leafy u = true := by
  by_cases ha : ∃ a b, q = .and a b
  · obtain ⟨a, b, rfl⟩ := ha; rfl
  · have hf : andFlat q = [q] := by
      unfold andFlat; split
      · exact absurd ⟨_, _, rfl⟩ ha
      · rfl
    rw [hf]
    by_cases hb : q = .Boolean true
    · subst hb; simp [leafy, letVarOf, andParts]
    · rw [andParts_eq_single (fun a b h => ha ⟨a, b, h⟩) hb]

theorem orFlat_leafy {q : SmtTerm} : (∃ u ∈ orFlat q, leafy u = true) ↔ ∃ u ∈ orParts q, leafy u = true := by
  by_cases ha : ∃ a b, q = .or a b
  · obtain ⟨a, b, rfl⟩ := ha; rfl
  · have hf : orFlat q = [q] := by
      unfold orFlat; split
      · exact absurd ⟨_, _, rfl⟩ ha
      · rfl
    rw [hf]
    by_cases hb : q = .Boolean false
    · subst hb; simp [leafy, letVarOf, orParts]
    · rw [orParts_eq_single (fun a b h => ha ⟨a, b, h⟩) hb]

/-! ## Replacing the mark of a let variable by a constant -/

private theorem withArgsOf_argsOf_c (t : SmtTerm) : withArgsOf t (argsOf t) = t := by
  cases t <;> rfl

theorem withArgsOf_map_and {f : SmtTerm → SmtTerm} {t a b : SmtTerm}
    (h : withArgsOf t ((argsOf t).map f) = .and a b) : ∃ a0 b0, t = .and a0 b0 ∧ f a0 = a ∧ f b0 = b := by
  cases t <;> simp_all [withArgsOf, argsOf]

theorem withArgsOf_map_or {f : SmtTerm → SmtTerm} {t a b : SmtTerm}
    (h : withArgsOf t ((argsOf t).map f) = .or a b) : ∃ a0 b0, t = .or a0 b0 ∧ f a0 = a ∧ f b0 = b := by
  cases t <;> simp_all [withArgsOf, argsOf]

theorem withArgsOf_map_xor {f : SmtTerm → SmtTerm} {t a b : SmtTerm}
    (h : withArgsOf t ((argsOf t).map f) = .xor a b) : ∃ a0 b0, t = .xor a0 b0 ∧ f a0 = a ∧ f b0 = b := by
  cases t <;> simp_all [withArgsOf, argsOf]

theorem withArgsOf_map_eq {f : SmtTerm → SmtTerm} {t a b : SmtTerm}
    (h : withArgsOf t ((argsOf t).map f) = .eq a b) : ∃ a0 b0, t = .eq a0 b0 ∧ f a0 = a ∧ f b0 = b := by
  cases t <;> simp_all [withArgsOf, argsOf]

theorem withArgsOf_map_ite {f : SmtTerm → SmtTerm} {t a b c : SmtTerm}
    (h : withArgsOf t ((argsOf t).map f) = .ite a b c) :
    ∃ a0 b0 c0, t = .ite a0 b0 c0 ∧ f a0 = a ∧ f b0 = b ∧ f c0 = c := by
  cases t <;> simp_all [withArgsOf, argsOf]

theorem withArgsOf_map_bool {f : SmtTerm → SmtTerm} {t : SmtTerm} {v : Bool}
    (h : withArgsOf t ((argsOf t).map f) = .Boolean v) : t = .Boolean v := by
  cases t <;> simp_all [withArgsOf, argsOf]

theorem withArgsOf_map_string {f : SmtTerm → SmtTerm} {t : SmtTerm} {x : native_String}
    (h : withArgsOf t ((argsOf t).map f) = .String x) : t = .String x := by
  cases t <;> simp_all [withArgsOf, argsOf]

section
variable {m bd : SmtTerm}

/-- What a replacement makes of a term: the constant, in place of the mark, or the term with its
arguments replaced. -/
theorem replaceT_cases {k : Nat} {t : SmtTerm} :
    (t = m ∧ replaceT m bd k t = bd) ∨ ∃ k', replaceT m bd k t = withArgsOf t ((argsOf t).map (replaceT m bd k')) := by
  cases k with
  | zero =>
    refine .inr ⟨0, ?_⟩
    have : (argsOf t).map (replaceT m bd 0) = argsOf t := by
      have h0 : ∀ x, replaceT m bd 0 x = x := fun _ => rfl
      induction argsOf t with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, h0, ih]
    rw [this, withArgsOf_argsOf_c]; rfl
  | succ k =>
    rw [replaceT_succ]
    by_cases h : t = m
    · exact .inl ⟨h, by simp [h]⟩
    · exact .inr ⟨k, by simp [h]⟩

theorem replaceT_inv_and (hbd : ∃ s T, bd = .UConst s T) {k : Nat} {t a b : SmtTerm} (h : replaceT m bd k t = .and a b) :
    ∃ k' a0 b0, t = .and a0 b0 ∧ replaceT m bd k' a0 = a ∧ replaceT m bd k' b0 = b := by
  obtain ⟨s, T, rfl⟩ := hbd
  rcases replaceT_cases (k := k) (t := t) (m := m) (bd := .UConst s T) with ⟨-, h'⟩ | ⟨k', h'⟩
  · rw [h'] at h; cases h
  · rw [h'] at h; obtain ⟨a0, b0, h1, h2, h3⟩ := withArgsOf_map_and h; exact ⟨k', a0, b0, h1, h2, h3⟩

theorem replaceT_inv_or (hbd : ∃ s T, bd = .UConst s T) {k : Nat} {t a b : SmtTerm} (h : replaceT m bd k t = .or a b) :
    ∃ k' a0 b0, t = .or a0 b0 ∧ replaceT m bd k' a0 = a ∧ replaceT m bd k' b0 = b := by
  obtain ⟨s, T, rfl⟩ := hbd
  rcases replaceT_cases (k := k) (t := t) (m := m) (bd := .UConst s T) with ⟨-, h'⟩ | ⟨k', h'⟩
  · rw [h'] at h; cases h
  · rw [h'] at h; obtain ⟨a0, b0, h1, h2, h3⟩ := withArgsOf_map_or h; exact ⟨k', a0, b0, h1, h2, h3⟩

theorem replaceT_inv_xor (hbd : ∃ s T, bd = .UConst s T) {k : Nat} {t a b : SmtTerm} (h : replaceT m bd k t = .xor a b) :
    ∃ k' a0 b0, t = .xor a0 b0 ∧ replaceT m bd k' a0 = a ∧ replaceT m bd k' b0 = b := by
  obtain ⟨s, T, rfl⟩ := hbd
  rcases replaceT_cases (k := k) (t := t) (m := m) (bd := .UConst s T) with ⟨-, h'⟩ | ⟨k', h'⟩
  · rw [h'] at h; cases h
  · rw [h'] at h; obtain ⟨a0, b0, h1, h2, h3⟩ := withArgsOf_map_xor h; exact ⟨k', a0, b0, h1, h2, h3⟩

theorem replaceT_inv_eq (hbd : ∃ s T, bd = .UConst s T) {k : Nat} {t a b : SmtTerm} (h : replaceT m bd k t = .eq a b) :
    ∃ k' a0 b0, t = .eq a0 b0 ∧ replaceT m bd k' a0 = a ∧ replaceT m bd k' b0 = b := by
  obtain ⟨s, T, rfl⟩ := hbd
  rcases replaceT_cases (k := k) (t := t) (m := m) (bd := .UConst s T) with ⟨-, h'⟩ | ⟨k', h'⟩
  · rw [h'] at h; cases h
  · rw [h'] at h; obtain ⟨a0, b0, h1, h2, h3⟩ := withArgsOf_map_eq h; exact ⟨k', a0, b0, h1, h2, h3⟩

theorem replaceT_inv_ite (hbd : ∃ s T, bd = .UConst s T) {k : Nat} {t a b c : SmtTerm} (h : replaceT m bd k t = .ite a b c) :
    ∃ k' a0 b0 c0, t = .ite a0 b0 c0 ∧ replaceT m bd k' a0 = a ∧ replaceT m bd k' b0 = b ∧
      replaceT m bd k' c0 = c := by
  obtain ⟨s, T, rfl⟩ := hbd
  rcases replaceT_cases (k := k) (t := t) (m := m) (bd := .UConst s T) with ⟨-, h'⟩ | ⟨k', h'⟩
  · rw [h'] at h; cases h
  · rw [h'] at h; obtain ⟨a0, b0, c0, h1, h2, h3, h4⟩ := withArgsOf_map_ite h; exact ⟨k', a0, b0, c0, h1, h2, h3, h4⟩

theorem replaceT_inv_bool (hbd : ∃ s T, bd = .UConst s T) {k : Nat} {t : SmtTerm} {v : Bool} (h : replaceT m bd k t = .Boolean v) :
    t = .Boolean v := by
  obtain ⟨s, T, rfl⟩ := hbd
  rcases replaceT_cases (k := k) (t := t) (m := m) (bd := .UConst s T) with ⟨-, h'⟩ | ⟨k', h'⟩
  · rw [h'] at h; cases h
  · rw [h'] at h; exact withArgsOf_map_bool h

theorem replaceT_inv_string (hbd : ∃ s T, bd = .UConst s T) {k : Nat} {t : SmtTerm} {x : native_String} (h : replaceT m bd k t = .String x) :
    t = .String x := by
  obtain ⟨s, T, rfl⟩ := hbd
  rcases replaceT_cases (k := k) (t := t) (m := m) (bd := .UConst s T) with ⟨-, h'⟩ | ⟨k', h'⟩
  · rw [h'] at h; cases h
  · rw [h'] at h; exact withArgsOf_map_string h

theorem replaceT_inv_uconst {k : Nat} {t : SmtTerm} {w : native_String} {T : SmtType}
    (h : replaceT m bd k t = .UConst w T) : t = .UConst w T ∨ t = m := by
  rcases replaceT_cases (k := k) (t := t) (m := m) (bd := bd) with ⟨h1, -⟩ | ⟨k', h'⟩
  · exact .inr h1
  · rw [h'] at h; exact .inl (withArgsOf_uconst _ _ h)

/-- **A term that is no leaf stays no leaf.** -/
theorem leafy_replaceT_back (hm : (letVarOf m).isSome = true) (hbd : ∃ s T, bd = .UConst s T) {k : Nat} {t : SmtTerm} (h : leafy (replaceT m bd k t) = true) : leafy t = true := by
  by_cases hu : ∃ w T, replaceT m bd k t = .UConst w T
  · obtain ⟨w, T, hu⟩ := hu
    rcases replaceT_inv_uconst hu with rfl | rfl
    · rfl
    · exact leafy_of_letVarOf hm
  · rw [leafy_eq (fun w T h => hu ⟨w, T, h⟩)] at h
    obtain ⟨x, y, v, w, hx⟩ := letVarOf_isSome_shape h
    obtain ⟨k1, a0, b0, c0, rfl, h1, -, -⟩ := replaceT_inv_ite hbd hx
    obtain ⟨k2, a1, b1, rfl, h2, h3⟩ := replaceT_inv_xor hbd h1
    obtain ⟨k3, a2, b2, rfl, h4, h5⟩ := replaceT_inv_eq hbd h2
    rw [replaceT_inv_bool hbd h3, replaceT_inv_string hbd h4, replaceT_inv_string hbd h5]
    simp [leafy, letVarOf]

theorem m_ne_and (hm : (letVarOf m).isSome = true) (a b : SmtTerm) : SmtTerm.and a b ≠ m := by
  obtain ⟨x, y, v, w, rfl⟩ := letVarOf_isSome_shape hm; intro h; cases h

theorem m_ne_or (hm : (letVarOf m).isSome = true) (a b : SmtTerm) : SmtTerm.or a b ≠ m := by
  obtain ⟨x, y, v, w, rfl⟩ := letVarOf_isSome_shape hm; intro h; cases h

theorem replaceT_and (hm : (letVarOf m).isSome = true) {k : Nat} {a b : SmtTerm} :
    ∃ k', replaceT m bd k (.and a b) = .and (replaceT m bd k' a) (replaceT m bd k' b) := by
  cases k with
  | zero => exact ⟨0, rfl⟩
  | succ k => exact ⟨k, by rw [replaceT_succ]; simp [m_ne_and hm a b, withArgsOf, argsOf]⟩

theorem replaceT_or (hm : (letVarOf m).isSome = true) {k : Nat} {a b : SmtTerm} :
    ∃ k', replaceT m bd k (.or a b) = .or (replaceT m bd k' a) (replaceT m bd k' b) := by
  cases k with
  | zero => exact ⟨0, rfl⟩
  | succ k => exact ⟨k, by rw [replaceT_succ]; simp [m_ne_or hm a b, withArgsOf, argsOf]⟩

section
variable {P : SmtTerm → Prop}
theorem andParts_back_single (hbd : ∃ s T, bd = .UConst s T) (hP : ∀ k q, P (replaceT m bd k q) → P q) {k : Nat} {t : SmtTerm} (h1 : ∀ a b, t ≠ .and a b) (h2 : t ≠ .Boolean true)
    (h : ∃ q ∈ andParts (replaceT m bd k t), P q) : ∃ q ∈ andParts t, P q := by
  rw [andParts_eq_single h1 h2]
  have h1' : ∀ a b, replaceT m bd k t ≠ .and a b := fun a b he => by
    obtain ⟨_, a0, b0, rfl, -, -⟩ := replaceT_inv_and hbd he; exact h1 a0 b0 rfl
  have h2' : replaceT m bd k t ≠ .Boolean true := fun he => h2 (replaceT_inv_bool hbd he)
  rw [andParts_eq_single h1' h2'] at h
  obtain ⟨q, hq, hPq⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨t, by simp, hP _ _ hPq⟩

/-- **A conjunct that a replacement makes has what `P` says where the conjunct it replaces has.** -/
theorem andParts_back (hm : (letVarOf m).isSome = true) (hbd : ∃ s T, bd = .UConst s T) (hP : ∀ k q, P (replaceT m bd k q) → P q) (t : SmtTerm) (k : Nat)
    (h : ∃ q ∈ andParts (replaceT m bd k t), P q) : ∃ q ∈ andParts t, P q := by
  cases t
  case and a b =>
    obtain ⟨k', hk⟩ := replaceT_and hm (k := k) (a := a) (b := b) (bd := bd)
    rw [hk] at h
    simp only [andParts, List.mem_cons] at h ⊢
    obtain ⟨q, hq, hPq⟩ := h
    rcases hq with rfl | hq
    · exact ⟨a, .inl rfl, hP _ _ hPq⟩
    · obtain ⟨q', hq', hPq'⟩ := andParts_back hm hbd hP b k' ⟨q, hq, hPq⟩
      exact ⟨q', .inr hq', hPq'⟩
  case Boolean v =>
    cases v
    · exact andParts_back_single hbd hP (fun _ _ h => by cases h) (by intro h; cases h) h
    · obtain ⟨q, hq, -⟩ := h
      rcases replaceT_cases (k := k) (t := .Boolean true) (m := m) (bd := bd) with ⟨h1, -⟩ | ⟨k', h'⟩
      · obtain ⟨x, y, v, w, rfl⟩ := letVarOf_isSome_shape hm; cases h1
      · rw [h'] at hq; simp [withArgsOf, andParts] at hq
  all_goals exact andParts_back_single hbd hP (fun _ _ h => by cases h) (by intro h; cases h) h
termination_by sizeOf t

theorem orParts_back_single (hbd : ∃ s T, bd = .UConst s T) (hP : ∀ k q, P (replaceT m bd k q) → P q) {k : Nat} {t : SmtTerm} (h1 : ∀ a b, t ≠ .or a b) (h2 : t ≠ .Boolean false)
    (h : ∃ q ∈ orParts (replaceT m bd k t), P q) : ∃ q ∈ orParts t, P q := by
  rw [orParts_eq_single h1 h2]
  have h1' : ∀ a b, replaceT m bd k t ≠ .or a b := fun a b he => by
    obtain ⟨_, a0, b0, rfl, -, -⟩ := replaceT_inv_or hbd he; exact h1 a0 b0 rfl
  have h2' : replaceT m bd k t ≠ .Boolean false := fun he => h2 (replaceT_inv_bool hbd he)
  rw [orParts_eq_single h1' h2'] at h
  obtain ⟨q, hq, hPq⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨t, by simp, hP _ _ hPq⟩

theorem orParts_back (hm : (letVarOf m).isSome = true) (hbd : ∃ s T, bd = .UConst s T) (hP : ∀ k q, P (replaceT m bd k q) → P q) (t : SmtTerm) (k : Nat)
    (h : ∃ q ∈ orParts (replaceT m bd k t), P q) : ∃ q ∈ orParts t, P q := by
  cases t
  case or a b =>
    obtain ⟨k', hk⟩ := replaceT_or hm (k := k) (a := a) (b := b) (bd := bd)
    rw [hk] at h
    simp only [orParts, List.mem_cons] at h ⊢
    obtain ⟨q, hq, hPq⟩ := h
    rcases hq with rfl | hq
    · exact ⟨a, .inl rfl, hP _ _ hPq⟩
    · obtain ⟨q', hq', hPq'⟩ := orParts_back hm hbd hP b k' ⟨q, hq, hPq⟩
      exact ⟨q', .inr hq', hPq'⟩
  case Boolean v =>
    cases v
    · obtain ⟨q, hq, -⟩ := h
      rcases replaceT_cases (k := k) (t := .Boolean false) (m := m) (bd := bd) with ⟨h1, -⟩ | ⟨k', h'⟩
      · obtain ⟨x, y, v, w, rfl⟩ := letVarOf_isSome_shape hm; cases h1
      · rw [h'] at hq; simp [withArgsOf, orParts] at hq
    · exact orParts_back_single hbd hP (fun _ _ h => by cases h) (by intro h; cases h) h
  all_goals exact orParts_back_single hbd hP (fun _ _ h => by cases h) (by intro h; cases h) h
termination_by sizeOf t

end

theorem andFlat_back (hm : (letVarOf m).isSome = true) (hbd : ∃ s T, bd = .UConst s T) {k : Nat} {q : SmtTerm} (h : ∃ u ∈ andFlat (replaceT m bd k q), leafy u = true) :
    ∃ u ∈ andFlat q, leafy u = true := by
  rw [andFlat_leafy] at h ⊢
  exact andParts_back hm hbd (P := fun u => leafy u = true) (fun _ _ h => leafy_replaceT_back hm hbd h) q k h

theorem orFlat_back (hm : (letVarOf m).isSome = true) (hbd : ∃ s T, bd = .UConst s T) {k : Nat} {q : SmtTerm} (h : ∃ u ∈ orFlat (replaceT m bd k q), leafy u = true) :
    ∃ u ∈ orFlat q, leafy u = true := by
  rw [orFlat_leafy] at h ⊢
  exact orParts_back hm hbd (P := fun u => leafy u = true) (fun _ _ h => leafy_replaceT_back hm hbd h) q k h

theorem mayConst_ite_back (hbd : ∃ s T, bd = .UConst s T) {k : Nat} {a b c b' c' a' : SmtTerm} (ha : replaceT m bd k a = a')
    (hb : mayConst b' = true → mayConst b = true) (h : mayConst (.ite a' b' c') = true) :
    mayConst (.ite a b c) = true := by
  have key : (∃ x, a' = .xor x (.Boolean false) ∧ mayConst b' = true) ∨
      (∃ x, a' = .xor x (.Boolean true) ∧ (isMarkCond x || mayConst b') = true) := by
    cases a'
    case xor x y =>
      cases y
      case Boolean v =>
        cases v
        · exact .inl ⟨x, rfl, by simpa [mayConst] using h⟩
        · exact .inr ⟨x, rfl, by simpa [mayConst] using h⟩
      all_goals simp [mayConst] at h
    all_goals simp [mayConst] at h
  rcases key with ⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩
  · obtain ⟨_, a0, b0, rfl, -, h2⟩ := replaceT_inv_xor hbd ha
    rw [replaceT_inv_bool hbd h2]
    simpa [mayConst] using hb hx
  · obtain ⟨_, a0, b0, rfl, h1, h2⟩ := replaceT_inv_xor hbd ha
    rw [replaceT_inv_bool hbd h2]
    simp only [mayConst, Bool.or_eq_true] at hx ⊢
    rcases hx with hx | hx
    · left
      unfold isMarkCond at hx
      split at hx
      · obtain ⟨_, a1, b1, rfl, h3, h4⟩ := replaceT_inv_eq hbd h1
        rw [replaceT_inv_string hbd h3, replaceT_inv_string hbd h4]
        rfl
      · cases hx
    · exact .inr (hb hx)

theorem mayConst_back_gen (hm : (letVarOf m).isSome = true) {k : Nat} {t : SmtTerm} (h : mayConst (replaceT m bd k t) = true)
    (hw : ∀ as, mayConst (withArgsOf t as) = false) : mayConst t = true := by
  rcases replaceT_cases (k := k) (t := t) (m := m) (bd := bd) with ⟨h1, -⟩ | ⟨k', h'⟩
  · rw [h1]; exact mayConst_of_letVarOf hm
  · rw [h', hw] at h; cases h

/-- **A term that may be no constant stays so, once a mark is replaced by a constant.** -/
theorem mayConst_replaceT_back (hm : (letVarOf m).isSome = true) (hbd : ∃ s T, bd = .UConst s T) (t : SmtTerm) (k : Nat)
    (h : mayConst (replaceT m bd k t) = true) : mayConst t = true := by
  cases t
  case ite a b c =>
    by_cases htm : SmtTerm.ite a b c = m
    · rw [htm]; exact mayConst_of_letVarOf hm
    rcases replaceT_cases (k := k) (t := .ite a b c) (m := m) (bd := bd) with ⟨h1, -⟩ | ⟨k', h'⟩
    · exact absurd h1 htm
    · rw [h'] at h
      exact mayConst_ite_back hbd (k := k') (a' := replaceT m bd k' a) (b' := replaceT m bd k' b)
        (c' := replaceT m bd k' c) rfl (mayConst_replaceT_back hm hbd b k') h
  case and a b =>
    obtain ⟨k', hk⟩ := replaceT_and hm (k := k) (a := a) (b := b) (bd := bd)
    rw [hk] at h
    have h' : ∃ q ∈ andParts (replaceT m bd k (.and a b)), ∃ u ∈ andFlat q, leafy u = true := by
      rw [hk]; simpa [mayConst, List.any_eq_true] using h
    obtain ⟨q, hq, hu⟩ := andParts_back hm hbd (P := fun q => ∃ u ∈ andFlat q, leafy u = true)
      (fun _ _ h => andFlat_back hm hbd h) _ k h'
    simp only [mayConst, List.any_eq_true]
    exact ⟨q, hq, hu⟩
  case or a b =>
    obtain ⟨k', hk⟩ := replaceT_or hm (k := k) (a := a) (b := b) (bd := bd)
    rw [hk] at h
    have h' : ∃ q ∈ orParts (replaceT m bd k (.or a b)), ∃ u ∈ orFlat q, leafy u = true := by
      rw [hk]; simpa [mayConst, List.any_eq_true] using h
    obtain ⟨q, hq, hu⟩ := orParts_back hm hbd (P := fun q => ∃ u ∈ orFlat q, leafy u = true)
      (fun _ _ h => orFlat_back hm hbd h) _ k h'
    simp only [mayConst, List.any_eq_true]
    exact ⟨q, hq, hu⟩
  case UConst => rfl
  case imp => rfl
  case «forall» => rfl
  all_goals exact mayConst_back_gen hm h fun as => by simp [withArgsOf, mayConst]
termination_by sizeOf t

end

/-- **Replacing the mark of a let variable by a constant keeps a term that may be no constant so.** -/
theorem mayConst_replaceT {m bd b : SmtTerm} {s : native_String} {T : SmtType} {k : Nat}
    (hb : mayConst b = false) (hm : (letVarOf m).isSome = true) (hbd : bd = .UConst s T) :
    mayConst (replaceT m bd k b) = false := by
  cases h : mayConst (replaceT m bd k b)
  · rfl
  · rw [mayConst_replaceT_back hm ⟨s, T, hbd⟩ b k h] at hb; cases hb

/-! ## The runs -/

/-- A constant that the run `r` from `s` gives back is a fresh symbol made during the run. -/
def ConstOut (o : Ops) (s : St) (r : SmtTerm × St) : Prop :=
  ∀ w T, r.1 = .UConst w T → ∃ j pfx U, s.next ≤ j ∧ j < r.2.next ∧ o.fresh j pfx U = .UConst w T

variable {o : Ops}

/-- From a state with `L` symbols made at least, each run of `m` makes no fewer symbols, and gives
what `Q` says. -/
def NK {α : Type} (L : Nat) (m : G α) (Q : α → Prop) : Prop :=
  ∀ s, L ≤ s.next → s.next ≤ (m s).2.next ∧ Q (m s).1

/-- From a state with `L` symbols made at least, each run of `m` gives back a constant only where it is
fresh in the run. -/
def CK (o : Ops) (L : Nat) (m : G SmtTerm) : Prop := ∀ s, L ≤ s.next → ConstOut o s (m s)

variable {L : Nat}

theorem nk_of (o : Ops) {α : Type} {m : G α} {Q : α → Prop} (h : RK o (fun _ => True) (fun _ => True) L m Q) :
    NK L m Q :=
  fun s hs => ⟨(h s hs).1.next, (h s hs).2⟩

theorem nk_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : NK L (pure a : G α) Q :=
  fun _ _ => ⟨Nat.le_refl _, h⟩

theorem nk_bind {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : β → Prop} (hm : NK L m Q)
    (hf : ∀ a, Q a → NK L (f a) R) : NK L (m >>= f) R := fun s hs => by
  rw [run_bind]
  obtain ⟨h1, h2⟩ := hm s hs
  obtain ⟨h3, h4⟩ := hf _ h2 (m s).2 (Nat.le_trans hs h1)
  exact ⟨Nat.le_trans h1 h3, h4⟩

theorem nk_guarded {b e : SmtTerm} {t : Tag} : NK L (G.guarded b e t) (fun _ => True) :=
  fun _ _ => ⟨Nat.le_refl _, trivial⟩

theorem CK.of0 {m : G SmtTerm} (h : CK o 0 m) : CK o L m := fun s _ => h s (Nat.zero_le _)

theorem ck_pure {a : SmtTerm} (h : ∀ w T, a ≠ .UConst w T) : CK o L (pure a) :=
  fun _ _ w T he => absurd he (h w T)

theorem ck_bind {α : Type} {m : G α} {f : α → G SmtTerm} {Q : α → Prop} (hm : NK L m Q)
    (hf : ∀ a, Q a → CK o L (f a)) : CK o L (m >>= f) := fun s hs w T he => by
  rw [run_bind] at he ⊢
  obtain ⟨h1, h2⟩ := hm s hs
  obtain ⟨j, pfx, U, hj1, hj2, hj3⟩ := hf _ h2 (m s).2 (Nat.le_trans hs h1) w T he
  exact ⟨j, pfx, U, Nat.le_trans h1 hj1, hj2, hj3⟩

theorem ck_fresh_bind {pfx : String} {T : SmtType} {f : SmtTerm → G SmtTerm}
    (hf : ∀ n, L ≤ n → CK o (n + 1) (f (o.fresh n pfx T))) : CK o L (G.fresh o pfx T >>= f) := fun s hs w U he => by
  rw [run_bind, run_fresh] at he ⊢
  obtain ⟨j, pfx', U', hj1, hj2, hj3⟩ := hf s.next hs { s with next := s.next + 1 } (Nat.le_refl _) w U he
  exact ⟨j, pfx', U', by have : s.next + 1 ≤ j := hj1; omega, hj2, hj3⟩

/-- **A fresh symbol**, such as the floor's. -/
theorem ck_fresh {pfx : String} {T : SmtType} : CK o L (G.fresh o pfx T) := fun s _ w U he => by
  rw [run_fresh] at he ⊢
  exact ⟨s.next, pfx, T, Nat.le_refl _, Nat.lt_succ_self _, he⟩

/-- **A run that gives back the fresh symbol it starts with.** -/
theorem ck_fresh_ret {pfx : String} {T : SmtType} {f : SmtTerm → G SmtTerm}
    (hf : ∀ n, L ≤ n → NK (n + 1) (f (o.fresh n pfx T)) (· = o.fresh n pfx T)) :
    CK o L (G.fresh o pfx T >>= f) := fun s hs w U he => by
  rw [run_bind, run_fresh] at he ⊢
  obtain ⟨h1, h2⟩ := hf s.next hs { s with next := s.next + 1 } (Nat.le_refl _)
  refine ⟨s.next, pfx, T, Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1, ?_⟩
  rw [← h2]; exact he

/-! ## The generator -/

theorem mayConst_assume {e c b : SmtTerm} (h : assumeOf e = some (c, b)) : mayConst e = mayConst b := by
  unfold assumeOf at h
  split at h
  · cases h; simp [mayConst]
  · cases h

theorem mayConst_letOf {e b : SmtTerm} {ms : List SmtTerm} (h : letOf e = some (ms, b)) (he : mayConst e = false) :
    mayConst b = false := by
  unfold letOf at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp only [mayConst, Bool.or_eq_false_iff] at he; exact he.2
  · cases h

theorem andOf_ne_uconst' {c : native_String} {T : SmtType} : ∀ xs : List SmtTerm, andOf xs ≠ .UConst c T
  | [] => fun h => by cases h
  | _ :: _ => fun h => by simp [andOf] at h

theorem orOf_ne_uconst' {c : native_String} {T : SmtType} : ∀ xs : List SmtTerm, orOf xs ≠ .UConst c T
  | [] => fun h => by cases h
  | _ :: _ => fun h => by simp [orOf] at h

theorem ne_uconst_of_leafy {u : SmtTerm} (h : leafy u = false) : ∀ w T, u ≠ .UConst w T := by
  rintro w T rfl; simp [leafy] at h

/-- The conjunction of terms none of whose operands is a constant is no constant. -/
theorem andC_ne_uconst {g : List SmtTerm} (h : ∀ q ∈ g, ∀ u ∈ andFlat q, leafy u = false) :
    ∀ w T, andC g ≠ .UConst w T := by
  intro w T
  show (match simpler (SmtTerm.Boolean true) (SmtTerm.Boolean false) (g.flatMap andFlat) with
    | [] => SmtTerm.Boolean true
    | [x] => x
    | xs => andOf xs) ≠ _
  split
  · intro h; cases h
  · rename_i x hx
    have hm : x ∈ g.flatMap andFlat := mem_simpler (by rw [hx]; exact List.mem_singleton_self x)
    obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp hm
    exact ne_uconst_of_leafy (h q hq x hu) w T
  · exact andOf_ne_uconst' _

theorem orC_ne_uconst' {g : List SmtTerm} (h : ∀ q ∈ g, ∀ u ∈ orFlat q, leafy u = false) :
    ∀ w T, orC g ≠ .UConst w T := by
  intro w T
  show (match simpler (SmtTerm.Boolean false) (SmtTerm.Boolean true) (g.flatMap orFlat) with
    | [] => SmtTerm.Boolean false
    | [x] => x
    | xs => orOf xs) ≠ _
  split
  · intro h; cases h
  · rename_i x hx
    have hm : x ∈ g.flatMap orFlat := mem_simpler (by rw [hx]; exact List.mem_singleton_self x)
    obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp hm
    exact ne_uconst_of_leafy (h q hq x hu) w T
  · exact orOf_ne_uconst' _

section
variable (hfresh : ∀ n pfx T, ∃ d, o.fresh n pfx T = .UConst d T)
  (hinj : ∀ n m p q T T', o.fresh n p T = o.fresh m q T' → n = m ∧ p = q)

include hfresh in
theorem nk_letBound (p re : SmtTerm) : NK L (letBound o p re) (fun b => ∃ s T, b = .UConst s T) := by
  unfold letBound
  split
  · exact nk_pure ⟨_, _, rfl⟩
  · refine nk_of o (rk_fresh_bind fun n _ => rk_bind (rk_guarded (hiddenTag_false (by decide) (by decide)))
      fun _ _ => rk_bind (rk_meaning _ (.inl trivial)) fun _ _ => rk_pure ?_)
    obtain ⟨d, hd⟩ := hfresh n "lt" (o.sortOf re)
    exact ⟨d, _, hd⟩

theorem ck_recOp {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hr : ∀ a, RK o (fun _ => True) (fun _ => True) L (r a) (fun _ => True)) (he : ∀ w T, e ≠ .UConst w T) :
    CK o L (recOp o r p fs e) := by
  unfold recOp
  have hm : NK L (mapArgsM r e) (fun res => ∃ as, res = withArgsOf e as) := by
    unfold mapArgsM
    exact nk_bind (nk_of o (rk_mapM fun a _ => hr a)) fun as _ => nk_pure ⟨as, rfl⟩
  refine ck_bind hm fun res hres => ?_
  obtain ⟨as, rfl⟩ := hres
  have hne : ∀ w T, withArgsOf e as ≠ .UConst w T := fun w T h => he w T (withArgsOf_uconst _ _ h)
  split
  · split
    · exact ck_pure hne
    · split
      · exact ck_bind (nk_of o (rk_failure _ _ _)) fun _ _ => ck_pure hne
      · exact ck_pure hne
  · exact ck_pure hne

theorem ck_recCons {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hr : ∀ {I D : SmtTerm → Prop} {L : Nat} a, RK o I D L (r a) (fun _ => True)) :
    CK o L (recCons o r p fs e) := by
  unfold recCons
  refine ck_bind (nk_of o (rk_mapArgsM fun a => hr a)) fun res _ => ?_
  dsimp only
  generalize (if (o.classOf res).isSome = true then "abs" else "adt") = pfx
  refine ck_fresh_ret fun n _ => nk_of o ?_
  refine rk_bind (rk_guarded (hiddenTag_false (by decide) (by decide))) fun _ _ =>
    rk_bind (rk_meaning _ trivial) fun _ _ => rk_bind (rk_noteBuild _ _ _) fun _ _ => ?_
  split
  · split
    · exact rk_pure rfl
    · split
      · exact rk_bind (hr _) fun c _ => rk_bind (rk_failure _ _ _) fun _ _ => rk_pure rfl
      · exact rk_pure rfl
  · exact rk_pure rfl

include hfresh hinj

theorem ck_recAnd {n : Nat} {p : SmtTerm} {fs ps : List SmtTerm} {pol : Option Bool}
    (hps : ∀ q ∈ ps, ∀ u ∈ andFlat q, leafy u = false) : CK o L (recAnd o n p fs ps pol) := by
  cases n with
  | zero =>
    rw [recAnd]
    exact ck_bind (nk_of o (rk_outside _)) fun _ _ => by
      split
      · exact ck_pure fun _ _ => andOf_ne_uconst' _
      · exact ck_fresh
  | succ n =>
    rw [recAnd]
    split
    · rename_i x hx
      have hx' : x ∈ (simpleGroups o fs ps conjunctsF).map andC := by rw [hx]; exact List.mem_singleton_self x
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx'
      exact ck_pure (andC_ne_uconst fun q hq => hps q (mem_simpleGroups hg hq))
    · exact ck_fresh_ret fun n1 _ => nk_of o (rk_bind ((rk_levels hfresh hinj n).2.2.2.1 _ p fs _ pol).gen
        fun _ _ => rk_bind (rk_meaning _ trivial) fun _ _ => rk_pure rfl)

theorem ck_recOr {n : Nat} {p : SmtTerm} {fs ps : List SmtTerm} {pol : Option Bool}
    (hps : ∀ q ∈ ps, ∀ u ∈ orFlat q, leafy u = false) : CK o L (recOr o n p fs ps pol) := by
  cases n with
  | zero =>
    rw [recOr]
    exact ck_bind (nk_of o (rk_outside _)) fun _ _ => by
      split
      · exact ck_pure fun _ _ => orOf_ne_uconst' _
      · exact ck_fresh
  | succ n =>
    rw [recOr]
    split
    · rename_i x hx
      have hx' : x ∈ (simpleGroups o fs ps negatedF).map orC := by rw [hx]; exact List.mem_singleton_self x
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx'
      exact ck_pure (orC_ne_uconst' fun q hq => hps q (mem_simpleGroups hg hq))
    · exact ck_fresh_ret fun n1 _ => nk_of o (rk_bind ((rk_levels hfresh hinj n).2.2.2.2.2 _ p fs _ pol).gen
        fun _ _ => rk_bind (rk_meaning _ trivial) fun _ _ => rk_pure rfl)

variable (hsel : ∀ e x r w T, o.quotArg e = some x → o.reselect e r ≠ .UConst w T)
include hsel

theorem ck_levels : ∀ n : Nat,
    (∀ p fs e pol, mayConst e = false → CK o 0 (rec o n p fs e pol)) ∧
    (∀ p fs ms b pol, mayConst b = false → CK o 0 (recLets o n p fs ms b pol))
  | 0 => by
    refine ⟨fun p fs e pol he => ?_, fun p fs ms b pol hb => ?_⟩
    · rw [rec]; exact ck_bind (nk_of o (rk_outside e)) fun _ _ => by
        split
        · exact ck_pure (ne_uconst_of_mayConst he)
        · exact ck_fresh
    · rw [recLets]; exact ck_bind (nk_of o (rk_outside b)) fun _ _ => by
        split
        · exact ck_pure (ne_uconst_of_mayConst hb)
        · exact ck_fresh
  | n + 1 => by
    obtain ⟨ihrec, ihlets⟩ := ck_levels n
    obtain ⟨hrec, -, -, -, -, -⟩ := rk_levels hfresh hinj n
    have hg : ∀ {cs r : String}, r ≠ "representative" → r ≠ "meaning" → ∀ {I D : SmtTerm → Prop} {L : Nat} {b e : SmtTerm},
        RK o I D L (G.guarded b e (cs, r)) (fun _ => True) := fun h1 h2 => rk_guarded (hiddenTag_false h1 h2)
    refine ⟨fun p fs e pol hme => ?_, fun p fs ms b pol hmb => ?_⟩
    · have hne := ne_uconst_of_mayConst hme
      unfold rec
      by_cases hs : o.special e = true
      · simp only [hs, ↓reduceIte]; exact ck_bind (nk_of o (rk_outside e)) fun _ _ => ck_pure hne
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        have hmb : mayConst b = false := by rw [← mayConst_assume hab]; exact hme
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]; exact ck_bind (nk_of o (rk_outside e)) fun _ _ => ck_pure hne
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · exact ck_fresh_bind fun n1 _ => ck_bind nk_guarded fun _ _ =>
              ck_bind (nk_of o (rk_meaning _ trivial)) fun _ _ =>
              ck_bind (nk_of o (rk_noteFailure _)) fun _ _ => ck_bind (nk_of o (rk_defn_imp _ _ _)) fun _ _ =>
              ck_fresh_bind fun n2 _ => ck_bind (nk_of o (rk_define _ _ _ _ _ trivial)) fun _ _ =>
              ck_bind (nk_of o (hrec _ fs c _).gen) fun _ _ => ck_bind nk_guarded fun _ _ =>
              (ihrec p fs b pol hmb).of0
          · split
            · exact ck_bind (nk_of o (hrec p fs c _).gen) fun c' _ => ck_bind (nk_of o (rk_failure _ _ _)) fun _ _ =>
                (ihrec p fs b pol hmb).of0
            · exact ck_fresh_bind fun n1 _ => ck_bind nk_guarded fun _ _ =>
                ck_bind (nk_of o (rk_meaning _ trivial)) fun _ _ =>
                ck_bind (nk_of o (rk_noteFailure _)) fun _ _ => ck_bind (nk_of o (rk_defn_imp _ _ _)) fun _ _ =>
                ck_fresh_bind fun n2 _ => ck_fresh_bind fun n3 _ =>
                ck_bind (nk_of o (rk_define _ _ _ _ _ trivial)) fun _ _ =>
                ck_bind (nk_of o (rk_define _ _ _ _ _ trivial)) fun _ _ =>
                ck_bind (nk_of o (hrec _ fs c _).gen) fun _ _ => ck_bind nk_guarded fun _ _ =>
                ck_bind (nk_of o (hrec _ fs c _).gen) fun _ _ => ck_bind nk_guarded fun _ _ =>
                (ihrec p fs b pol hmb).of0
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb =>
        obtain ⟨marks, b⟩ := mb
        exact ihlets p fs marks b pol (mayConst_letOf hl hme)
      | none =>
      dsimp only
      cases e
      all_goals dsimp only
      all_goals try (
        split
        · rename_i x hx
          exact ck_bind (nk_of o (hrec p fs _ none).gen) fun x' _ => ck_bind (nk_of o (rk_quotRep _ x')) fun rep _ =>
            ck_pure (hsel _ _ rep · · hx)
        · split
          · exact ck_recCons fun a => (hrec p fs a none).gen
          · exact ck_recOp (fun a => (hrec p fs a none).gen) hne)
      case eq a b =>
        cases hq : o.quotEq (.eq a b)
        rotate_left
        · exact ck_bind (nk_of o (hrec p fs a none).gen) fun re1 _ => ck_bind (nk_of o (hrec p fs b none).gen) fun re2 _ =>
            ck_fresh_ret fun n1 _ => nk_of o (rk_bind (hg (by decide) (by decide)) fun _ _ =>
            rk_bind (rk_meaning _ trivial) fun _ _ =>
            rk_bind (hrec p fs _ none).gen fun r1 _ => rk_bind (hrec p fs _ none).gen fun r2 _ =>
            rk_bind (hrec p fs _ none).gen fun d _ => rk_bind (hg (by decide) (by decide)) fun _ _ =>
            rk_pure rfl)
        · dsimp only
          split
          · rename_i x hx
            exact ck_bind (nk_of o (hrec p fs _ none).gen) fun x' _ => ck_bind (nk_of o (rk_quotRep _ x')) fun rep _ =>
              ck_pure (hsel _ _ rep · · hx)
          · split
            · exact ck_recCons fun a => (hrec p fs a none).gen
            · exact ck_recOp (fun a => (hrec p fs a none).gen) hne
      case «forall» x T b => simp [mayConst] at hme
      case not x => exact ck_bind (nk_of o (hrec p fs x _).gen) fun _ _ => ck_pure fun _ _ h => by cases h
      case imp l r => simp [mayConst] at hme
      case and x y =>
        refine ck_recAnd hfresh hinj fun q hq u hu => ?_
        simp only [mayConst, List.any_eq_false, Bool.not_eq_true] at hme
        exact hme q hq u hu
      case or x y =>
        refine ck_recOr hfresh hinj fun q hq u hu => ?_
        simp only [mayConst, List.any_eq_false, Bool.not_eq_true] at hme
        exact hme q hq u hu
      case ite c t el =>
        split
        · exact ck_pure hne
        · refine ck_fresh_bind fun n1 hn1 => ck_fresh_bind fun n2 hn2 => ck_fresh_ret fun n3 hn3 => nk_of o ?_
          refine rk_bind (hrec p fs c none).gen fun c' _ => ?_
          refine rk_bind (rk_define _ _ _ _ _ trivial) fun _ _ =>
            rk_bind (rk_define _ _ _ _ _ trivial) fun _ _ => ?_
          have hlev := keeps_levels o n
          exact rk_iteTail (fun k0 k1 => G.mergeCalls o (fun q a => rec o n q [] a none) (o.fresh n1 "b" .Bool) k0 k1)
            (rk_own (hrec _ _ t pol).gen) (fun _ => hg (by decide) (by decide))
            (rk_own (hrec _ _ el pol).gen) (fun _ => hg (by decide) (by decide))
            (fun _ _ => rk_bind (rk_meaning _ trivial) fun _ _ => rk_pure rfl)
            (keeps_own (hlev.1 _ _ t pol)) (fun _ => keeps_guarded _ _ rfl)
            (keeps_own (hlev.1 _ _ el pol)) (fun _ => keeps_guarded _ _ rfl)
            (fun k0 k1 s PT PE hPT hPE hdisj h01 h1 hT hE =>
              mergeCalls_run (fun q a => (hrec q [] a none).gen) _ s hPT hPE hdisj h01 h1 hT hE)
            hfresh hinj rfl rfl (by omega) (by omega) (by omega)
    · cases ms with
      | nil => rw [recLets]; exact ihrec p fs b pol hmb
      | cons m ms =>
        rw [recLets]
        split
        · exact ihlets p fs ms b pol hmb
        · rename_i x v hv
          have hm : (letVarOf m).isSome = true := by rw [hv]; rfl
          exact ck_bind (nk_of o (hrec p fs _ none).gen) fun re _ => ck_bind (nk_letBound hfresh _ re) fun bd hbd => by
            obtain ⟨s, T, hbd⟩ := hbd
            exact ihlets p fs ms _ pol (mayConst_replaceT hmb hm hbd)

/-- **What `rec` makes of a term that may be no constant, or `recLets` of a body that may be none, is a
constant only where it is a fresh symbol made during the run.** -/
theorem rec_constOut : ∀ n,
    (∀ p fs e pol s, mayConst e = false → ConstOut o s (rec o n p fs e pol s)) ∧
    (∀ p fs ms b pol s, mayConst b = false → ConstOut o s (recLets o n p fs ms b pol s)) := fun n =>
  ⟨fun p fs e pol s he => (ck_levels hfresh hinj hsel n).1 p fs e pol he s (Nat.zero_le _),
   fun p fs ms b pol s hb => (ck_levels hfresh hinj hsel n).2 p fs ms b pol hb s (Nat.zero_le _)⟩

end

/-- Where no term reads the value of a quotient, no read of a representative is a constant. -/
theorem reselect_of_noQuotArg (h : ∀ t, o.quotArg t = none) :
    ∀ e x r w T, o.quotArg e = some x → o.reselect e r ≠ .UConst w T := by
  intro e x r w T hx; rw [h e] at hx; cases hx

end Inox.Rules.Coverage.Gen
