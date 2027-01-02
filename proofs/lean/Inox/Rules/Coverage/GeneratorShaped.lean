/- Copyright 2009-2026 EPFL, Lausanne -/
module
public import Inox.Rules.Coverage.GeneratorReach

@[expose] public section

/-!
# The shape of the terms that the generator keeps

`Shaped o st a`: `a` is tame (`TameS o st a`), has no quantifier with calls (`QFree`), the values of its lets are
`Bare` (`LetsOk`), it and each operand of an application in it is a call or has a bottom of its chain of
applications that heads no call (`HeadOk`), and the conjuncts without variables of its quantifiers, which `rec`
walks as terms of their own (`recForall`), are of this shape too. What `rec` makes of such a term is of this shape
(`Sites.Out.shaped`, `GeneratorRecShape`), so the arguments of the calls that the generator makes are.

`TameAt.closedQ` and `TameAt.quant` ask nothing of the form of a conjunct without variables, only that it has no
call: `rec` gives back what it makes of such a conjunct, which, of an `(exists …)` (special), is the term itself, so
a tame term alone doesn't make a tame output.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

namespace Sites

open LetsTame

/-- `t` is a call, or the bottom of its chain of applications heads no call: what `TameAt` asks of an operand that
is not the function of an application. -/
def HeadOk (o : Ops) (t : SmtTerm) : Prop := Headless o (spine t).1 ∨ o.call t = true

/-- The conjunction or disjunction `s` is in the form that Logos reads (`AndKept`, `OrKept`), and `s` is no implication of
`false` (which Inox's `implies` makes a negation). -/
def Kept (s : SmtTerm) : Prop := AndKept s ∧ OrKept s ∧ ∀ x, s ≠ .imp x (.Boolean false)

/-- **The shape that the generator keeps** (see the module's notes). -/
inductive Shaped (o : Ops) (st : Bool) : SmtTerm → Prop
  | mk {a : SmtTerm} : TameS o st a → QFree o a → LetsOk o a →
      (∀ s, SubIn a s → ∀ f x, s = .Apply f x → HeadOk o x) → (∀ s, SubIn a s → Kept s) →
      (∀ s, SubIn a s → isForall s = true → ∀ x ∈ quantConjs o s, x.2 = [] → Shaped o st x.1) →
      (∀ s, SubIn a s → isForall s = true → ∀ x ∈ quantConjs o s, x.2 = [] → HeadOk o x.1) →
      Shaped o st a

/-- What `Shaped` asks but the tameness of the term itself: it holds of the subterms of a term that it holds of. -/
def ShapedF (o : Ops) (st : Bool) (a : SmtTerm) : Prop :=
  QFree o a ∧ LetsOk o a ∧ (∀ s, SubIn a s → ∀ f x, s = .Apply f x → HeadOk o x) ∧ (∀ s, SubIn a s → Kept s) ∧
    (∀ s, SubIn a s → isForall s = true → ∀ x ∈ quantConjs o s, x.2 = [] → Shaped o st x.1 ∧ HeadOk o x.1)

section
variable {o : Ops} {st : Bool} {a : SmtTerm}

theorem Shaped.tame (h : Shaped o st a) : TameS o st a := by cases h with | mk h => exact h
theorem Shaped.f (h : Shaped o st a) : ShapedF o st a := by
  cases h with | mk _ h1 h2 h3 h4 h5 h6 => exact ⟨h1, h2, h3, h4, fun s hs hq x hx h0 => ⟨h5 s hs hq x hx h0, h6 s hs hq x hx h0⟩⟩
theorem Shaped.qfree (h : Shaped o st a) : QFree o a := h.f.1
theorem Shaped.letsOk (h : Shaped o st a) : LetsOk o a := h.f.2.1
theorem Shaped.appArg (h : Shaped o st a) : ∀ s, SubIn a s → ∀ f x, s = .Apply f x → HeadOk o x := h.f.2.2.1
theorem Shaped.kept (h : Shaped o st a) : ∀ s, SubIn a s → Kept s := h.f.2.2.2.1
theorem Shaped.conj (h : Shaped o st a) :
    ∀ s, SubIn a s → isForall s = true → ∀ x ∈ quantConjs o s, x.2 = [] → Shaped o st x.1 ∧ HeadOk o x.1 :=
  h.f.2.2.2.2
theorem Shaped.of (ht : TameS o st a) (hf : ShapedF o st a) : Shaped o st a :=
  .mk ht hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 (fun s hs hq x hx h0 => (hf.2.2.2.2 s hs hq x hx h0).1)
    (fun s hs hq x hx h0 => (hf.2.2.2.2 s hs hq x hx h0).2)

/-- `TameAt` at any flag of a shaped term. -/
theorem Shaped.tameAt (h : Shaped o st a) (v : Bool) : TameAt o st v a := h.tame.anyV v

theorem free_of_subIn {P : SmtTerm → Prop} {t u : SmtTerm} (h : Free P t) (hs : SubIn t u) : Free P u := by
  induction hs with
  | refl => exact h
  | arg ha _ ih => exact ih (h.args _ ha)

theorem ShapedF.sub {s : SmtTerm} (h : ShapedF o st a) (hs : SubIn a s) : ShapedF o st s :=
  ⟨free_of_subIn h.1 hs, free_of_subIn h.2.1 hs, fun u hu => h.2.2.1 u (LetsPaths.subIn_trans hs hu),
    fun u hu => h.2.2.2.1 u (LetsPaths.subIn_trans hs hu), fun u hu => h.2.2.2.2 u (LetsPaths.subIn_trans hs hu)⟩

/-- A subterm of a shaped term that is tame is shaped. -/
theorem Shaped.sub {s : SmtTerm} (h : Shaped o st a) (hs : SubIn a s) (ht : TameS o st s) : Shaped o st s :=
  .of ht (h.f.sub hs)

/-- An operand that `rec` visits of a shaped term that is no quantifier is shaped. -/
theorem Shaped.arg {x : SmtTerm} (h : Shaped o st a) (hx : x ∈ argsOf a) (hv : x ∈ visited a)
    (hq : isForall a = false := by simp [isForall, asForall]) : Shaped o st x :=
  h.sub (.arg hx .refl) (h.tame.arg hx hv hq)

/-- The operands of a tame term but the function of an application are calls or have bottoms that head no call. -/
theorem TameAt.headOk {v : Bool} {e x : SmtTerm} (h : TameAt o st v e) (hx : x ∈ argsOf e)
    (hne : ∀ y, e ≠ .Apply x y) : HeadOk o x := by
  by_contra hn
  simp only [HeadOk, not_or, Bool.not_eq_true] at hn
  obtain ⟨y, hy⟩ := h.heads x hx hn.1 hn.2
  exact hne y hy

theorem subIn_leaf {t u : SmtTerm} (h0 : argsOf t = []) (h : SubIn t u) : u = t := by
  cases h with
  | refl => rfl
  | arg ha _ => rw [h0] at ha; cases ha

theorem free_leaf {P : SmtTerm → Prop} {t : SmtTerm} (h0 : argsOf t = []) (hb : bodiesOf t = []) (hP : ¬ P t) :
    Free P t :=
  .mk hP (fun a ha => by rw [h0] at ha; cases ha) (fun b hb' => by rw [hb] at hb'; cases hb')

theorem ne_ite_of_leaf {t : SmtTerm} (h0 : argsOf t = []) : ∀ c x y, t ≠ .ite c x y := by
  rintro c x y rfl; simp [argsOf] at h0

theorem kept_leaf {t : SmtTerm} (h0 : argsOf t = []) : Kept t := by
  refine ⟨fun h => ?_, fun h => ?_, fun x he => ?_⟩
  · cases t <;> simp [isAndB] at h; simp [argsOf] at h0
  · cases t <;> simp [isOrB] at h; simp [argsOf] at h0
  · subst he; simp [argsOf] at h0

theorem kept_node {t : SmtTerm} (hand : ∀ x y, t ≠ .and x y) (hor : ∀ x y, t ≠ .or x y)
    (himp : ∀ x, t ≠ .imp x (.Boolean false)) : Kept t := by
  refine ⟨fun h => ?_, fun h => ?_, himp⟩
  · cases t <;> simp [isAndB] at h; exact (hand _ _ rfl).elim
  · cases t <;> simp [isOrB] at h; exact (hor _ _ rfl).elim

/-- **A term without operands that isn't special is shaped.** -/
theorem shaped_leaf {t : SmtTerm} (h0 : argsOf t = []) (hb : bodiesOf t = []) (hs : o.special t = false) :
    Shaped o st t := by
  have hi := ne_ite_of_leaf h0
  have hf : isForall t = false := by
    cases hq : isForall t
    · rfl
    · obtain ⟨y, T, c, rfl⟩ := exists_of_isForall hq; simp [argsOf] at h0
  refine .mk (.mk hs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (free_leaf h0 hb fun h => by rw [hf] at h; exact Bool.false_ne_true h.1)
    (free_leaf h0 hb fun ⟨x, v, h, _⟩ => by obtain ⟨y, z, rfl⟩ := letVarOf_some h; exact hi _ _ _ rfl) ?_ ?_ ?_ ?_
  · intro c b h; obtain ⟨z, rfl⟩ := assumeOf_some h; exact (hi _ _ _ rfl).elim
  · intro x v h; obtain ⟨y, z, rfl⟩ := letVarOf_some h; exact (hi _ _ _ rfl).elim
  · intro ms b h; obtain ⟨c, z, rfl, -⟩ := letOf_some h; exact (hi _ _ _ rfl).elim
  · rintro f x rfl; simp [argsOf] at h0
  · rintro x y rfl; simp [argsOf] at h0
  · rintro x y rfl; simp [argsOf] at h0
  · rintro x y rfl; simp [argsOf] at h0
  · intro b h; rw [hb] at h; cases h
  · intro x h; rw [h0] at h; cases h
  · intro x h; rw [h0] at h; cases h
  · intro u hu f x he; rw [subIn_leaf h0 hu] at he; subst he; simp [argsOf] at h0
  · intro u hu; rw [subIn_leaf h0 hu]; exact kept_leaf h0
  · intro u hu hq; rw [subIn_leaf h0 hu] at hq; rw [hf] at hq; cases hq
  · intro u hu hq; rw [subIn_leaf h0 hu] at hq; rw [hf] at hq; cases hq

theorem shaped_bool (hO : Hyp o) (b : Bool) : Shaped o st (.Boolean b) :=
  shaped_leaf (by simp [argsOf]) (by simp [bodiesOf]) (hO.specialBool b)

theorem headOk_of_ne (hO : Hyp o) {t : SmtTerm} (hA : ∀ f x, t ≠ .Apply f x) (h : ∀ s T, t ≠ .UConst s T) :
    HeadOk o t := by
  left; rw [spine_of_ne hA]; exact headless_of_ne hO h

theorem headOk_fresh (hO : Hyp o) (n : Nat) (pfx : String) (T : SmtType) : HeadOk o (o.fresh n pfx T) := by
  left
  obtain ⟨s, U, h⟩ := hO.freshLeaf n pfx T
  have := hO.freshHead n pfx T
  rw [h] at this ⊢
  exact this

/-- **A node that isn't special, a conjunction, a disjunction, a mark or a quantifier, of shaped operands, is
shaped**, where the operands but the function of an application are calls or have bottoms that head no call, the
function of an application is no call nor a mark, and the right operand of an implication is a disjunction that
`orC` keeps. -/
theorem shaped_node {t : SmtTerm} (hs : o.special t = false) (hi : ∀ c x y, t ≠ .ite c x y)
    (hA : ∀ f x, t = .Apply f x → o.call f = false ∧ markOf f = none)
    (hand : ∀ x y, t ≠ .and x y) (hor : ∀ x y, t ≠ .or x y) (himp : ∀ x y, t = .imp x y → OrKept y)
    (hb : bodiesOf t = []) (hf : isForall t = false)
    (hargs : ∀ x ∈ argsOf t, Shaped o st x ∧ (HeadOk o x ∨ ∃ y, t = .Apply x y))
    (happ : ∀ f x, t = .Apply f x → HeadOk o x) (himpF : ∀ x, t ≠ .imp x (.Boolean false)) : Shaped o st t := by
  have hvis : visited t = argsOf t := visited_eq
    (by cases t <;> first | rfl | exact absurd rfl (hand _ _)) (by cases t <;> first | rfl | exact absurd rfl (hor _ _))
  refine .of (.mk hs ?_ ?_ ?_ hA ?_ ?_ himp ?_ ?_ ?_) ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c b h; obtain ⟨z, rfl⟩ := assumeOf_some h; exact (hi _ _ _ rfl).elim
  · intro x v h; obtain ⟨y, z, rfl⟩ := letVarOf_some h; exact (hi _ _ _ rfl).elim
  · intro ms b h; obtain ⟨c, z, rfl, -⟩ := letOf_some h; exact (hi _ _ _ rfl).elim
  · intro x y h; exact (hand x y h).elim
  · intro x y h; exact (hor x y h).elim
  · intro b h; rw [hb] at h; cases h
  · intro x hx hh hc
    rcases (hargs x hx).2 with h | h
    · rcases h with h | h
      · exact (hh h).elim
      · rw [hc] at h; cases h
    · exact h
  · intro x hx
    have : x ∈ visited t := by rw [hvis]; exact hx
    simpa [this] using (hargs x hx).1.tame
  · exact .mk (fun h => by rw [hf] at h; exact Bool.false_ne_true h.1) (fun x hx => (hargs x hx).1.qfree)
      (fun b h => by rw [hb] at h; cases h)
  · exact .mk (fun ⟨x, v, h, _⟩ => by obtain ⟨y, z, rfl⟩ := letVarOf_some h; exact hi _ _ _ rfl)
      (fun x hx => (hargs x hx).1.letsOk) (fun b h => by rw [hb] at h; cases h)
  · intro u hu f x he
    cases hu with
    | refl => exact happ f x he
    | arg hx hu => exact (hargs _ hx).1.appArg u hu f x he
  · intro u hu
    cases hu with
    | refl => exact kept_node hand hor himpF
    | arg hx hu => exact (hargs _ hx).1.kept u hu
  · intro u hu hq
    cases hu with
    | refl => rw [hf] at hq; cases hq
    | arg hx hu => exact (hargs _ hx).1.conj u hu hq

end


/-! ### Conjunctions and disjunctions as `andC` and `orC` build them -/

section
variable {o : Ops} {st : Bool} (hO : Hyp o)
include hO

omit hO in
theorem isAndB_eq {e : SmtTerm} (h : isAndB e = true) : ∃ a b, e = .and a b := by
  cases e <;> simp_all [isAndB]

omit hO in
theorem isOrB_eq {e : SmtTerm} (h : isOrB e = true) : ∃ a b, e = .or a b := by
  cases e <;> simp_all [isOrB]

omit hO in
/-- The parts of a tame conjunction are operands of conjunctions in it, so calls or of bottoms that head no call. -/
theorem headOk_andParts : ∀ {v : Bool} {e q : SmtTerm}, TameAt o st v e → isAndB e = true → q ∈ andParts e →
    HeadOk o q := by
  intro v e q he hA hq
  obtain ⟨a, b, rfl⟩ := isAndB_eq hA
  simp only [andParts, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact he.headOk (by simp [argsOf]) (fun _ h => by cases h)
  · cases hb : isAndB b
    · rcases andParts_cases b with h0 | h1 | ⟨c, d, rfl⟩
      · rw [h0] at hq; cases hq
      · rw [h1, List.mem_singleton] at hq; subst hq; exact he.headOk (by simp [argsOf]) (fun _ h => by cases h)
      · simp [isAndB] at hb
    · exact headOk_andParts (he.arg (a := b) (by simp [argsOf])) hb hq
termination_by _ e => sizeOf e
decreasing_by simp_all

omit hO in
theorem headOk_orParts : ∀ {v : Bool} {e q : SmtTerm}, TameAt o st v e → isOrB e = true → q ∈ orParts e →
    HeadOk o q := by
  intro v e q he hA hq
  obtain ⟨a, b, rfl⟩ := isOrB_eq hA
  simp only [orParts, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact he.headOk (by simp [argsOf]) (fun _ h => by cases h)
  · cases hb : isOrB b
    · rcases orParts_cases b with h0 | h1 | ⟨c, d, rfl⟩
      · rw [h0] at hq; cases hq
      · rw [h1, List.mem_singleton] at hq; subst hq; exact he.headOk (by simp [argsOf]) (fun _ h => by cases h)
      · simp [isOrB] at hb
    · exact headOk_orParts (he.arg (a := b) (by simp [argsOf])) hb hq
termination_by _ e => sizeOf e
decreasing_by simp_all

/-- **A chain of conjunctions of shaped operands in their kept form is shaped**, where visited, of two operands at
least, none `true`. -/
theorem shaped_andChain : ∀ (xs : List SmtTerm), (∀ x ∈ xs, Shaped o st x ∧ HeadOk o x) → SmtTerm.Boolean true ∉ xs →
    ∀ v, (v = true → 2 ≤ xs.length) →
      TameAt o st v (xs.foldr .and (.Boolean true)) ∧ ShapedF o st (xs.foldr .and (.Boolean true))
  | [], _, _, v, _ => by have := shaped_bool (st := st) hO true; exact ⟨this.tameAt v, this.f⟩
  | x :: xs, h, hT, v, hv => by
    have hx := h x (by simp)
    have hT' : SmtTerm.Boolean true ∉ xs := fun h' => hT (by simp [h'])
    have ih := shaped_andChain xs (fun y hy => h y (by simp [hy])) hT' false (by simp)
    simp only [List.foldr_cons]
    generalize hr : xs.foldr SmtTerm.and (.Boolean true) = r at ih
    have hpr : andParts r = xs := by rw [← hr, andParts_foldr]
    have hrA : ∀ f y, r ≠ .Apply f y := by rintro f y rfl; cases xs <;> simp at hr
    have hrU : ∀ s T, r ≠ .UConst s T := by rintro s T rfl; cases xs <;> simp at hr
    have hrh : HeadOk o r := headOk_of_ne hO hrA hrU
    have hkx : AndKept x := (hx.1.kept x .refl).1
    have hkr : ∀ q ∈ xs, AndKept q := fun q hq => ((h q (by simp [hq])).1.kept q .refl).1
    refine ⟨.mk (hO.specialAnd x r) (fun c b h => by simp [assumeOf] at h) (fun _ _ h => by simp [letVarOf] at h)
      (fun _ _ h => by simp [letOf] at h) (fun _ _ h => by cases h) ?_ (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ h => by simp [bodiesOf] at h) ?_ ?_, ?_⟩
    · intro a b he
      cases he
      refine ⟨fun hv' => ?_, fun q hq => ?_⟩
      · have := hv hv'; simp only [andParts, hpr, List.length_cons] at this ⊢; omega
      · simp only [andParts, hpr, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hkx
        · exact hkr q hq
    · intro a ha hh hc
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | ha <;> rw [ha] at hh hc
      · rcases hx.2 with h' | h'
        · exact (hh h').elim
        · rw [hc] at h'; cases h'
      · rcases hrh with h' | h'
        · exact (hh h').elim
        · rw [hc] at h'; cases h'
    · intro a ha
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | ha <;> rw [ha]
      · have : x ∈ visited (.and x r) := by simp only [visited]; split <;> simp
        simpa [this] using hx.1.tame
      · by_cases hm : r ∈ visited (.and x r)
        · simp only [hm, decide_true]
          cases xs with
          | nil => simp at hr; subst hr; exact (shaped_bool hO true).tame
          | cons y ys =>
            have hb : isAndB r = true := by rw [← hr]; rfl
            simp only [visited, hb, ↓reduceIte, List.mem_singleton] at hm
            subst hm; exact hx.1.tame
        · simpa [hm] using ih.1
    · refine ⟨.mk (fun h => by simp [isForall, asForall] at h) ?_ (fun _ h => by simp [bodiesOf] at h),
        .mk (fun ⟨_, _, h, _⟩ => by simp [letVarOf] at h) ?_ (fun _ h => by simp [bodiesOf] at h), ?_, ?_, ?_⟩
      · intro a ha
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with ha | ha <;> rw [ha]
        · exact hx.1.qfree
        · exact ih.2.1
      · intro a ha
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with ha | ha <;> rw [ha]
        · exact hx.1.letsOk
        · exact ih.2.2.1
      · intro u hu f y he
        cases hu with
        | refl => cases he
        | arg ha hu =>
          simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ha | ha <;> rw [ha] at hu
          · exact hx.1.appArg u hu f y he
          · exact ih.2.2.2.1 u hu f y he
      · intro u hu
        cases hu with
        | refl =>
          refine ⟨fun _ => ⟨?_, ?_⟩, fun h => by simp [isOrB] at h, fun _ h => by cases h⟩
          · rw [andParts, hpr, List.foldr_cons, hr]
          · rw [andParts, hpr]; exact hT
        | arg ha hu =>
          simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ha | ha <;> rw [ha] at hu
          · exact hx.1.kept u hu
          · exact ih.2.2.2.2.1 u hu
      · intro u hu hq
        cases hu with
        | refl => simp [isForall, asForall] at hq
        | arg ha hu =>
          simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ha | ha <;> rw [ha] at hu
          · exact hx.1.conj u hu hq
          · exact ih.2.2.2.2.2 u hu hq

theorem shaped_orChain : ∀ (xs : List SmtTerm), (∀ x ∈ xs, Shaped o st x ∧ HeadOk o x) → SmtTerm.Boolean false ∉ xs →
    ∀ v, (v = true → 2 ≤ xs.length) →
      TameAt o st v (xs.foldr .or (.Boolean false)) ∧ ShapedF o st (xs.foldr .or (.Boolean false))
  | [], _, _, v, _ => by have := shaped_bool (st := st) hO false; exact ⟨this.tameAt v, this.f⟩
  | x :: xs, h, hT, v, hv => by
    have hx := h x (by simp)
    have hT' : SmtTerm.Boolean false ∉ xs := fun h' => hT (by simp [h'])
    have ih := shaped_orChain xs (fun y hy => h y (by simp [hy])) hT' false (by simp)
    simp only [List.foldr_cons]
    generalize hr : xs.foldr SmtTerm.or (.Boolean false) = r at ih
    have hpr : orParts r = xs := by rw [← hr, orParts_foldr]
    have hrA : ∀ f y, r ≠ .Apply f y := by rintro f y rfl; cases xs <;> simp at hr
    have hrU : ∀ s T, r ≠ .UConst s T := by rintro s T rfl; cases xs <;> simp at hr
    have hrh : HeadOk o r := headOk_of_ne hO hrA hrU
    have hkx : OrKept x := (hx.1.kept x .refl).2.1
    have hkr : ∀ q ∈ xs, OrKept q := fun q hq => ((h q (by simp [hq])).1.kept q .refl).2.1
    refine ⟨.mk (hO.specialOr x r) (fun c b h => by simp [assumeOf] at h) (fun _ _ h => by simp [letVarOf] at h)
      (fun _ _ h => by simp [letOf] at h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) ?_
      (fun _ _ h => by cases h) (fun _ h => by simp [bodiesOf] at h) ?_ ?_, ?_⟩
    · intro a b he
      cases he
      refine ⟨fun hv' => ?_, fun q hq => ?_⟩
      · have := hv hv'; simp only [orParts, hpr, List.length_cons] at this ⊢; omega
      · simp only [orParts, hpr, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hkx
        · exact hkr q hq
    · intro a ha hh hc
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | ha <;> rw [ha] at hh hc
      · rcases hx.2 with h' | h'
        · exact (hh h').elim
        · rw [hc] at h'; cases h'
      · rcases hrh with h' | h'
        · exact (hh h').elim
        · rw [hc] at h'; cases h'
    · intro a ha
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | ha <;> rw [ha]
      · have : x ∈ visited (.or x r) := by simp only [visited]; split <;> simp
        simpa [this] using hx.1.tame
      · by_cases hm : r ∈ visited (.or x r)
        · simp only [hm, decide_true]
          cases xs with
          | nil => simp at hr; subst hr; exact (shaped_bool hO false).tame
          | cons y ys =>
            have hb : isOrB r = true := by rw [← hr]; rfl
            simp only [visited, hb, ↓reduceIte, List.mem_singleton] at hm
            subst hm; exact hx.1.tame
        · simpa [hm] using ih.1
    · refine ⟨.mk (fun h => by simp [isForall, asForall] at h) ?_ (fun _ h => by simp [bodiesOf] at h),
        .mk (fun ⟨_, _, h, _⟩ => by simp [letVarOf] at h) ?_ (fun _ h => by simp [bodiesOf] at h), ?_, ?_, ?_⟩
      · intro a ha
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with ha | ha <;> rw [ha]
        · exact hx.1.qfree
        · exact ih.2.1
      · intro a ha
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with ha | ha <;> rw [ha]
        · exact hx.1.letsOk
        · exact ih.2.2.1
      · intro u hu f y he
        cases hu with
        | refl => cases he
        | arg ha hu =>
          simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ha | ha <;> rw [ha] at hu
          · exact hx.1.appArg u hu f y he
          · exact ih.2.2.2.1 u hu f y he
      · intro u hu
        cases hu with
        | refl =>
          refine ⟨fun h => by simp [isAndB] at h, fun _ => ⟨?_, ?_⟩, fun _ h => by cases h⟩
          · rw [orParts, hpr, List.foldr_cons, hr]
          · rw [orParts, hpr]; exact hT
        | arg ha hu =>
          simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ha | ha <;> rw [ha] at hu
          · exact hx.1.kept u hu
          · exact ih.2.2.2.2.1 u hu
      · intro u hu hq
        cases hu with
        | refl => simp [isForall, asForall] at hq
        | arg ha hu =>
          simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with ha | ha <;> rw [ha] at hu
          · exact hx.1.conj u hu hq
          · exact ih.2.2.2.2.2 u hu hq

omit hO in
/-- The operands that `andC` reads of a shaped term are shaped. -/
theorem shaped_andFlat {y : SmtTerm} (hy : Shaped o st y) (hh : HeadOk o y) :
    ∀ q ∈ andFlat y, Shaped o st q ∧ HeadOk o q := by
  intro q hq
  cases hA : isAndB y
  · have : andFlat y = [y] := by cases y <;> simp_all [andFlat, isAndB]
    rw [this, List.mem_singleton] at hq; subst hq; exact ⟨hy, hh⟩
  · obtain ⟨a, b, rfl⟩ := isAndB_eq hA
    have hq' : q ∈ andParts (.and a b) := hq
    exact ⟨hy.sub (subIn_andPartsT hq') (tame_andParts hy.tame hq'), headOk_andParts hy.tame hA hq'⟩

omit hO in
theorem shaped_orFlat {y : SmtTerm} (hy : Shaped o st y) (hh : HeadOk o y) :
    ∀ q ∈ orFlat y, Shaped o st q ∧ HeadOk o q := by
  intro q hq
  cases hA : isOrB y
  · have : orFlat y = [y] := by cases y <;> simp_all [orFlat, isOrB]
    rw [this, List.mem_singleton] at hq; subst hq; exact ⟨hy, hh⟩
  · obtain ⟨a, b, rfl⟩ := isOrB_eq hA
    have hq' : q ∈ orParts (.or a b) := hq
    exact ⟨hy.sub (subIn_orPartsT hq') (tame_orParts hy.tame hq'), headOk_orParts hy.tame hA hq'⟩

/-- **`andC` of shaped terms is shaped.** -/
theorem shaped_andC {ys : List SmtTerm} (h : ∀ y ∈ ys, Shaped o st y ∧ HeadOk o y) :
    Shaped o st (andC ys) ∧ HeadOk o (andC ys) := by
  have hq : ∀ q ∈ simpler (.Boolean true) (.Boolean false) (ys.flatMap andFlat), Shaped o st q ∧ HeadOk o q := by
    intro q hq
    obtain ⟨hq', -⟩ := mem_of_mem_simpler hq
    obtain ⟨y, hy, hqy⟩ := List.mem_flatMap.mp hq'
    exact shaped_andFlat (h y hy).1 (h y hy).2 q hqy
  have hT : SmtTerm.Boolean true ∉ simpler (.Boolean true) (.Boolean false) (ys.flatMap andFlat) :=
    fun h => (mem_of_mem_simpler h).2 rfl
  rw [andC_eq]
  generalize simpler (.Boolean true) (.Boolean false) (ys.flatMap andFlat) = xs at hq hT
  match xs, hq, hT with
  | [], _, _ => exact ⟨shaped_bool hO true, headOk_of_ne hO (fun _ _ h => by cases h) (fun _ _ h => by cases h)⟩
  | [x], hq, _ => exact hq x (by simp)
  | x :: y :: zs, hq, hT =>
    have hc := shaped_andChain hO (x :: y :: zs) hq hT true (by simp)
    refine ⟨?_, ?_⟩
    · show Shaped o st (andOf (x :: y :: zs)); rw [andOf_eq_foldr]; exact .of hc.1 hc.2
    · show HeadOk o (andOf (x :: y :: zs))
      exact headOk_of_ne hO (fun _ _ h => by rw [andOf_eq_foldr] at h; cases h)
        (fun _ _ h => by rw [andOf_eq_foldr] at h; cases h)

/-- **`orC` of shaped terms is shaped.** -/
theorem shaped_orC {ys : List SmtTerm} (h : ∀ y ∈ ys, Shaped o st y ∧ HeadOk o y) :
    Shaped o st (orC ys) ∧ HeadOk o (orC ys) := by
  have hq : ∀ q ∈ simpler (.Boolean false) (.Boolean true) (ys.flatMap orFlat), Shaped o st q ∧ HeadOk o q := by
    intro q hq
    obtain ⟨hq', -⟩ := mem_of_mem_simpler hq
    obtain ⟨y, hy, hqy⟩ := List.mem_flatMap.mp hq'
    exact shaped_orFlat (h y hy).1 (h y hy).2 q hqy
  have hT : SmtTerm.Boolean false ∉ simpler (.Boolean false) (.Boolean true) (ys.flatMap orFlat) :=
    fun h => (mem_of_mem_simpler h).2 rfl
  rw [orC_eq]
  generalize simpler (.Boolean false) (.Boolean true) (ys.flatMap orFlat) = xs at hq hT
  match xs, hq, hT with
  | [], _, _ => exact ⟨shaped_bool hO false, headOk_of_ne hO (fun _ _ h => by cases h) (fun _ _ h => by cases h)⟩
  | [x], hq, _ => exact hq x (by simp)
  | x :: y :: zs, hq, hT =>
    have hc := shaped_orChain hO (x :: y :: zs) hq hT true (by simp)
    refine ⟨?_, ?_⟩
    · show Shaped o st (orOf (x :: y :: zs)); rw [orOf_eq_foldr]; exact .of hc.1 hc.2
    · show HeadOk o (orOf (x :: y :: zs))
      exact headOk_of_ne hO (fun _ _ h => by rw [orOf_eq_foldr] at h; cases h)
        (fun _ _ h => by rw [orOf_eq_foldr] at h; cases h)

/-- `andOf` of two operands at least, shaped, none `true`, is shaped. -/
theorem shaped_andOf {xs : List SmtTerm} (h : ∀ x ∈ xs, Shaped o st x ∧ HeadOk o x) (hT : SmtTerm.Boolean true ∉ xs)
    (h2 : 2 ≤ xs.length) : Shaped o st (andOf xs) := by
  have hc := shaped_andChain hO xs h hT true (fun _ => h2)
  rw [andOf_eq_foldr]; exact .of hc.1 hc.2

theorem shaped_orOf {xs : List SmtTerm} (h : ∀ x ∈ xs, Shaped o st x ∧ HeadOk o x) (hT : SmtTerm.Boolean false ∉ xs)
    (h2 : 2 ≤ xs.length) : Shaped o st (orOf xs) := by
  have hc := shaped_orChain hO xs h hT true (fun _ => h2)
  rw [orOf_eq_foldr]; exact .of hc.1 hc.2

/-- A shaped term is no existential: that is special. -/
theorem Shaped.not_exists {x : SmtTerm} (h : Shaped o st x) : ∀ y T b, x ≠ .exists y T b := by
  rintro y T b rfl
  have := h.tame.special
  rw [hO.specialExists] at this; cases this

/-- **The negation of a shaped term is shaped.** -/
theorem shaped_not {x : SmtTerm} (hx : Shaped o st x) (hh : HeadOk o x) :
    Shaped o st (.not x) ∧ HeadOk o (.not x) := by
  refine ⟨shaped_node (hO.specialNot x) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (by simp [bodiesOf]) ?_
    (fun a ha => by simp only [argsOf, List.mem_singleton] at ha; subst ha; exact ⟨hx, .inl hh⟩)
    (fun _ _ h => by cases h) (fun _ h => by cases h), headOk_of_ne hO (fun _ _ h => by cases h) (fun _ _ h => by cases h)⟩
  cases hq : isForall (.not x)
  · rfl
  · obtain ⟨y, T, b, he⟩ := exists_of_isForall hq
    cases he; exact (hx.not_exists hO y T b rfl).elim

/-- **An implication of shaped terms is shaped**, where its right operand is kept and no `false`. -/
theorem shaped_imp (hsi : ∀ x y, o.special (.imp x y) = false) {l r : SmtTerm} (hl : Shaped o st l)
    (hhl : HeadOk o l) (hr : Shaped o st r) (hhr : HeadOk o r) (hrf : r ≠ .Boolean false) :
    Shaped o st (.imp l r) ∧ HeadOk o (.imp l r) := by
  refine ⟨shaped_node (hsi l r) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun x y h => by cases h; exact (hr.kept _ .refl).2.1)
    (by simp [bodiesOf]) (by simp [isForall, asForall]) ?_ (fun _ _ h => by cases h)
    (fun x h => by cases h; exact hrf rfl), headOk_of_ne hO (fun _ _ h => by cases h) (fun _ _ h => by cases h)⟩
  intro a ha
  simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ha | ha <;> rw [ha]
  · exact ⟨hl, .inl hhl⟩
  · exact ⟨hr, .inl hhr⟩

/-- **`impliesC` of shaped terms is shaped**, where at the depth 0 the right operand is no `false`. -/
theorem shaped_impliesC (hsi : ∀ x y, o.special (.imp x y) = false) :
    ∀ (n : Nat) {l r : SmtTerm}, Shaped o st l → HeadOk o l → Shaped o st r → HeadOk o r →
      (n = 0 → r ≠ .Boolean false) → Shaped o st (impliesC n l r) ∧ HeadOk o (impliesC n l r)
  | 0, l, r, hl, hhl, hr, hhr, h0 => by rw [impliesC]; exact shaped_imp hO hsi hl hhl hr hhr (h0 rfl)
  | n + 1, l, r, hl, hhl, hr, hhr, _ => by
    have hB : ∀ b, Shaped o st (SmtTerm.Boolean b) ∧ HeadOk o (SmtTerm.Boolean b) :=
      fun b => ⟨shaped_bool hO b, headOk_of_ne hO (fun _ _ h => by cases h) (fun _ _ h => by cases h)⟩
    unfold impliesC
    split
    · exact hB true
    · exact hB true
    · exact ⟨hr, hhr⟩
    · exact shaped_not hO hl hhl
    · rename_i l1 l2 r2 _ _ _
      have hl2 := hr.arg (x := l2) (by simp [argsOf]) (by simp [visited, argsOf])
      have hr2 := hr.arg (x := r2) (by simp [argsOf]) (by simp [visited, argsOf])
      have hhl2 : HeadOk o l2 := hr.tame.headOk (by simp [argsOf]) (fun _ h => by cases h)
      have hhr2 : HeadOk o r2 := hr.tame.headOk (by simp [argsOf]) (fun _ h => by cases h)
      have hA := shaped_andC hO (ys := [l, l2]) (by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with hy | hy <;> rw [hy]
        · exact ⟨hl, hhl⟩
        · exact ⟨hl2, hhl2⟩)
      exact shaped_impliesC hsi n hA.1 hA.2 hr2 hhr2 (fun _ h => (hr.kept _ .refl).2.2 l2 (by rw [h]))
    · rename_i l' r' _ _ _ _
      refine shaped_imp hO hsi hl hhl hr hhr ?_
      rintro rfl; simp_all

end

end Sites

end Inox.Rules.Coverage.Gen
