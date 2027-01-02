/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorOutKeeps
public import Inox.Rules.Coverage.GeneratorUnique

@[expose] public section

/-!
# The variables of what the generator makes

`rec` walks under no binder: a quantifier with variables is a template of its own (`recForall`), and the values of
lets become constants (`letBound`). So the variables of what it gives back, free or bound, are among those of what it
is given, and the names of the binders that `freshenLocals` gives the refinements (`VarsIn`, `outVarsOk`). The
conjuncts without variables that `recForall` walks are found by `mentionsVar`, which walks `argsOf`: that misses the
operands of some operators, so a quantified variable can be free in such a conjunct, and the binders of the source are
among the names kept.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Sites

/-! ## Terms built of connectives -/

/-- A property of terms that operands inherit and that the connectives keep. -/
structure Conn (P : SmtTerm → Prop) : Prop where
  arg : ArgClosed P
  bool : ∀ b, P (.Boolean b)
  not : ∀ x, P x → P (.not x)
  and : ∀ x y, P x → P y → P (.and x y)
  or : ∀ x y, P x → P y → P (.or x y)
  imp : ∀ x y, P x → P y → P (.imp x y)

section
variable {P : SmtTerm → Prop} (hP : Conn P)
include hP

theorem Conn.foldr_and : ∀ {xs : List SmtTerm}, (∀ x ∈ xs, P x) → P (xs.foldr .and (.Boolean true))
  | [], _ => hP.bool true
  | x :: xs, h => hP.and _ _ (h x (by simp)) (Conn.foldr_and fun y hy => h y (by simp [hy]))

theorem Conn.foldr_or : ∀ {xs : List SmtTerm}, (∀ x ∈ xs, P x) → P (xs.foldr .or (.Boolean false))
  | [], _ => hP.bool false
  | x :: xs, h => hP.or _ _ (h x (by simp)) (Conn.foldr_or fun y hy => h y (by simp [hy]))

theorem Conn.andOf {xs : List SmtTerm} (h : ∀ x ∈ xs, P x) : P (andOf xs) := by
  unfold Gen.andOf; split
  · exact hP.bool true
  · exact hP.foldr_and h

theorem Conn.orOf {xs : List SmtTerm} (h : ∀ x ∈ xs, P x) : P (orOf xs) := by
  unfold Gen.orOf; split
  · exact hP.bool false
  · exact hP.foldr_or h

theorem Conn.andC {es : List SmtTerm} (h : ∀ x ∈ es, P x) : P (andC es) := by
  have hf : ∀ x ∈ es.flatMap andFlat, P x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    have hpe := h e he
    cases e <;> simp only [andFlat] at hx <;>
      first
        | exact andParts_closed hP.arg hpe x hx
        | (simp only [List.mem_singleton] at hx; subst hx; exact hpe)
  have hs : ∀ x ∈ simpler (.Boolean true) (.Boolean false) (es.flatMap andFlat), P x := fun x hx => hf x (mem_simpler hx)
  rw [andC_eq]
  generalize simpler (.Boolean true) (.Boolean false) (es.flatMap andFlat) = xs at hs
  rcases xs with _ | ⟨y, _ | ⟨z, zs⟩⟩
  · exact hP.bool true
  · exact hs y (by simp)
  · exact hP.andOf hs

theorem Conn.orC {es : List SmtTerm} (h : ∀ x ∈ es, P x) : P (orC es) := by
  have hf : ∀ x ∈ es.flatMap orFlat, P x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    have hpe := h e he
    cases e <;> simp only [orFlat] at hx <;>
      first
        | exact orParts_closed hP.arg hpe x hx
        | (simp only [List.mem_singleton] at hx; subst hx; exact hpe)
  have hs : ∀ x ∈ simpler (.Boolean false) (.Boolean true) (es.flatMap orFlat), P x := fun x hx => hf x (mem_simpler hx)
  rw [orC_eq]
  generalize simpler (.Boolean false) (.Boolean true) (es.flatMap orFlat) = xs at hs
  rcases xs with _ | ⟨y, _ | ⟨z, zs⟩⟩
  · exact hP.bool false
  · exact hs y (by simp)
  · exact hP.orOf hs

theorem Conn.impliesC : ∀ (n : Nat) {l r : SmtTerm}, P l → P r → P (impliesC n l r)
  | 0, l, r, hl, hr => hP.imp l r hl hr
  | n + 1, l, r, hl, hr => by
    unfold Gen.impliesC
    split
    · exact hP.bool true
    · exact hP.bool true
    · exact hr
    · exact hP.not _ hl
    · next l1 l2 r2 =>
      exact Conn.impliesC n (hP.andC fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hl
        · exact hP.arg hr (by simp [argsOf])) (hP.arg hr (by simp [argsOf]))
    · exact hP.imp l r hl hr

end

/-! ## The variables of a term -/

set_option linter.internalConstructors false in
/-- The binders of the existentials of a term, with their sorts: those that `forallVars` makes variables of a body. -/
def qBinders : SmtTerm → List (native_String × SmtType)
  | .None => []
  | .Boolean _ => []
  | .Numeral _ => []
  | .Rational _ => []
  | .String _ => []
  | .Binary _ _ => []
  | .Apply x1 x2 => qBinders x1 ++ qBinders x2
  | .Var _ _ => []
  | .DtCons _ _ _ => []
  | .DtSel _ _ _ _ => []
  | .DtTester _ _ _ => []
  | .UConst _ _ => []
  | .ite x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .not x1 => qBinders x1
  | .or x1 x2 => qBinders x1 ++ qBinders x2
  | .and x1 x2 => qBinders x1 ++ qBinders x2
  | .imp x1 x2 => qBinders x1 ++ qBinders x2
  | .xor x1 x2 => qBinders x1 ++ qBinders x2
  | .eq x1 x2 => qBinders x1 ++ qBinders x2
  | ._at_purify x1 => qBinders x1
  | .plus x1 x2 => qBinders x1 ++ qBinders x2
  | .neg x1 x2 => qBinders x1 ++ qBinders x2
  | .mult x1 x2 => qBinders x1 ++ qBinders x2
  | .lt x1 x2 => qBinders x1 ++ qBinders x2
  | .leq x1 x2 => qBinders x1 ++ qBinders x2
  | .gt x1 x2 => qBinders x1 ++ qBinders x2
  | .geq x1 x2 => qBinders x1 ++ qBinders x2
  | .to_real x1 => qBinders x1
  | .to_int x1 => qBinders x1
  | .is_int x1 => qBinders x1
  | .abs x1 => qBinders x1
  | .uneg x1 => qBinders x1
  | .div x1 x2 => qBinders x1 ++ qBinders x2
  | .mod x1 x2 => qBinders x1 ++ qBinders x2
  | .divisible x1 x2 => qBinders x1 ++ qBinders x2
  | .int_pow2 x1 => qBinders x1
  | .int_log2 x1 => qBinders x1
  | .div_total x1 x2 => qBinders x1 ++ qBinders x2
  | .mod_total x1 x2 => qBinders x1 ++ qBinders x2
  | .select x1 x2 => qBinders x1 ++ qBinders x2
  | .store x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .map_diff x1 x2 => qBinders x1 ++ qBinders x2
  | .concat x1 x2 => qBinders x1 ++ qBinders x2
  | .extract x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .repeat x1 x2 => qBinders x1 ++ qBinders x2
  | .bvnot x1 => qBinders x1
  | .bvand x1 x2 => qBinders x1 ++ qBinders x2
  | .bvor x1 x2 => qBinders x1 ++ qBinders x2
  | .bvnand x1 x2 => qBinders x1 ++ qBinders x2
  | .bvnor x1 x2 => qBinders x1 ++ qBinders x2
  | .bvxor x1 x2 => qBinders x1 ++ qBinders x2
  | .bvxnor x1 x2 => qBinders x1 ++ qBinders x2
  | .bvcomp x1 x2 => qBinders x1 ++ qBinders x2
  | .bvneg x1 => qBinders x1
  | .bvadd x1 x2 => qBinders x1 ++ qBinders x2
  | .bvmul x1 x2 => qBinders x1 ++ qBinders x2
  | .bvudiv x1 x2 => qBinders x1 ++ qBinders x2
  | .bvurem x1 x2 => qBinders x1 ++ qBinders x2
  | .bvsub x1 x2 => qBinders x1 ++ qBinders x2
  | .bvsdiv x1 x2 => qBinders x1 ++ qBinders x2
  | .bvsrem x1 x2 => qBinders x1 ++ qBinders x2
  | .bvsmod x1 x2 => qBinders x1 ++ qBinders x2
  | .bvult x1 x2 => qBinders x1 ++ qBinders x2
  | .bvule x1 x2 => qBinders x1 ++ qBinders x2
  | .bvugt x1 x2 => qBinders x1 ++ qBinders x2
  | .bvuge x1 x2 => qBinders x1 ++ qBinders x2
  | .bvslt x1 x2 => qBinders x1 ++ qBinders x2
  | .bvsle x1 x2 => qBinders x1 ++ qBinders x2
  | .bvsgt x1 x2 => qBinders x1 ++ qBinders x2
  | .bvsge x1 x2 => qBinders x1 ++ qBinders x2
  | .bvshl x1 x2 => qBinders x1 ++ qBinders x2
  | .bvlshr x1 x2 => qBinders x1 ++ qBinders x2
  | .bvashr x1 x2 => qBinders x1 ++ qBinders x2
  | .zero_extend x1 x2 => qBinders x1 ++ qBinders x2
  | .sign_extend x1 x2 => qBinders x1 ++ qBinders x2
  | .rotate_left x1 x2 => qBinders x1 ++ qBinders x2
  | .rotate_right x1 x2 => qBinders x1 ++ qBinders x2
  | .bvuaddo x1 x2 => qBinders x1 ++ qBinders x2
  | .bvnego x1 => qBinders x1
  | .bvsaddo x1 x2 => qBinders x1 ++ qBinders x2
  | .bvumulo x1 x2 => qBinders x1 ++ qBinders x2
  | .bvsmulo x1 x2 => qBinders x1 ++ qBinders x2
  | .bvusubo x1 x2 => qBinders x1 ++ qBinders x2
  | .bvssubo x1 x2 => qBinders x1 ++ qBinders x2
  | .bvsdivo x1 x2 => qBinders x1 ++ qBinders x2
  | .seq_empty _ => []
  | .str_len x1 => qBinders x1
  | .str_concat x1 x2 => qBinders x1 ++ qBinders x2
  | .str_substr x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .str_contains x1 x2 => qBinders x1 ++ qBinders x2
  | .str_replace x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .str_indexof x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .str_at x1 x2 => qBinders x1 ++ qBinders x2
  | .str_prefixof x1 x2 => qBinders x1 ++ qBinders x2
  | .str_suffixof x1 x2 => qBinders x1 ++ qBinders x2
  | .str_rev x1 => qBinders x1
  | .str_update x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .str_to_lower x1 => qBinders x1
  | .str_to_upper x1 => qBinders x1
  | .str_to_code x1 => qBinders x1
  | .str_from_code x1 => qBinders x1
  | .str_is_digit x1 => qBinders x1
  | .str_to_int x1 => qBinders x1
  | .str_from_int x1 => qBinders x1
  | .str_lt x1 x2 => qBinders x1 ++ qBinders x2
  | .str_leq x1 x2 => qBinders x1 ++ qBinders x2
  | .str_replace_all x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .str_replace_re x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .str_replace_re_all x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .str_indexof_re x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .re_allchar => []
  | .re_none => []
  | .re_all => []
  | .str_to_re x1 => qBinders x1
  | .re_mult x1 => qBinders x1
  | .re_plus x1 => qBinders x1
  | .re_exp x1 x2 => qBinders x1 ++ qBinders x2
  | .re_opt x1 => qBinders x1
  | .re_comp x1 => qBinders x1
  | .re_range x1 x2 => qBinders x1 ++ qBinders x2
  | .re_concat x1 x2 => qBinders x1 ++ qBinders x2
  | .re_inter x1 x2 => qBinders x1 ++ qBinders x2
  | .re_union x1 x2 => qBinders x1 ++ qBinders x2
  | .re_diff x1 x2 => qBinders x1 ++ qBinders x2
  | .re_loop x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .str_in_re x1 x2 => qBinders x1 ++ qBinders x2
  | .seq_unit x1 => qBinders x1
  | .seq_nth x1 x2 => qBinders x1 ++ qBinders x2
  | .str_indexof_re_split x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .seq_diff x1 x2 => qBinders x1 ++ qBinders x2
  | ._at_strings_occur_index x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | ._at_strings_occur_index_re x1 x2 x3 => qBinders x1 ++ qBinders x2 ++ qBinders x3
  | .choice _ _ b => qBinders b
  | .set_empty _ => []
  | .set_singleton x1 => qBinders x1
  | .set_union x1 x2 => qBinders x1 ++ qBinders x2
  | .set_inter x1 x2 => qBinders x1 ++ qBinders x2
  | .set_minus x1 x2 => qBinders x1 ++ qBinders x2
  | .set_member x1 x2 => qBinders x1 ++ qBinders x2
  | .set_subset x1 x2 => qBinders x1 ++ qBinders x2
  | .qdiv x1 x2 => qBinders x1 ++ qBinders x2
  | .qdiv_total x1 x2 => qBinders x1 ++ qBinders x2
  | .«forall» _ _ b => qBinders b
  | .«exists» x T b => (x, T) :: qBinders b
  | .bind _ _ v b => qBinders v ++ qBinders b
  | .int_to_bv x1 x2 => qBinders x1 ++ qBinders x2
  | .ubv_to_int x1 => qBinders x1
  | .sbv_to_int x1 => qBinders x1

/-- The free variables of `t`, and the binders of its existentials, are among `A`. -/
def VarsIn (A : native_String × SmtType → Prop) (t : SmtTerm) : Prop :=
  (∀ q ∈ freeVars t, A q) ∧ ∀ q ∈ qBinders t, A q

theorem freeVars_of_mem_argsOf {t a : SmtTerm} (h : a ∈ argsOf t) : ∀ q ∈ freeVars a, q ∈ freeVars t := by
  intro q hq
  unfold argsOf at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals rcases h with rfl | rfl | rfl <;> simp [freeVars, hq]

theorem qBinders_of_mem_argsOf {t a : SmtTerm} (h : a ∈ argsOf t) : ∀ q ∈ qBinders a, q ∈ qBinders t := by
  intro q hq
  unfold argsOf at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals rcases h with rfl | rfl | rfl <;> simp [qBinders, hq]

theorem VarsIn.arg {A : native_String × SmtType → Prop} : ArgClosed (VarsIn A) := fun h ha =>
  ⟨fun q hq => h.1 q (freeVars_of_mem_argsOf ha q hq), fun q hq => h.2 q (qBinders_of_mem_argsOf ha q hq)⟩

theorem VarsIn.conn (A : native_String × SmtType → Prop) : Conn (VarsIn A) where
  arg := VarsIn.arg
  bool _ := ⟨by simp [freeVars], by simp [qBinders]⟩
  not _ h := ⟨by simpa [freeVars] using h.1, by simpa [qBinders] using h.2⟩
  and _ _ hx hy := ⟨fun q hq => by
      simp only [freeVars, List.mem_append] at hq; exact hq.elim (hx.1 q) (hy.1 q),
    fun q hq => by simp only [qBinders, List.mem_append] at hq; exact hq.elim (hx.2 q) (hy.2 q)⟩
  or _ _ hx hy := ⟨fun q hq => by
      simp only [freeVars, List.mem_append] at hq; exact hq.elim (hx.1 q) (hy.1 q),
    fun q hq => by simp only [qBinders, List.mem_append] at hq; exact hq.elim (hx.2 q) (hy.2 q)⟩
  imp _ _ hx hy := ⟨fun q hq => by
      simp only [freeVars, List.mem_append] at hq; exact hq.elim (hx.1 q) (hy.1 q),
    fun q hq => by simp only [qBinders, List.mem_append] at hq; exact hq.elim (hx.2 q) (hy.2 q)⟩

theorem VarsIn.getD {A : native_String × SmtType → Prop} {as : List SmtTerm} (h : ∀ a ∈ as, VarsIn A a) (i : Nat) :
    VarsIn A (as.getD i .None) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : as[i]? with
  | none => exact ⟨by simp [freeVars], by simp [qBinders]⟩
  | some a => exact h a (List.mem_of_getElem? hi)

theorem freeVars_withArgsOf (t : SmtTerm) (as : List SmtTerm) :
    ∀ q ∈ freeVars (withArgsOf t as), q ∈ freeVars t ∨ ∃ i, q ∈ freeVars (as.getD i .None) := by
  intro q hq
  cases t <;>
    first
      | exact .inl hq
      | (simp only [Gen.withArgsOf, freeVars, List.mem_append, or_assoc] at hq
         right
         iterate 2 (try (refine Or.elim hq (fun hq => ⟨_, hq⟩) (fun hq => ?_)))
         exact ⟨_, hq⟩)

theorem qBinders_withArgsOf (t : SmtTerm) (as : List SmtTerm) :
    ∀ q ∈ qBinders (withArgsOf t as), q ∈ qBinders t ∨ ∃ i, q ∈ qBinders (as.getD i .None) := by
  intro q hq
  cases t <;>
    first
      | exact .inl hq
      | (simp only [Gen.withArgsOf, qBinders, List.mem_append, or_assoc] at hq
         right
         iterate 2 (try (refine Or.elim hq (fun hq => ⟨_, hq⟩) (fun hq => ?_)))
         exact ⟨_, hq⟩)

theorem VarsIn.withArgsOf {A : native_String × SmtType → Prop} {t : SmtTerm} {as : List SmtTerm} (ht : VarsIn A t)
    (has : ∀ a ∈ as, VarsIn A a) : VarsIn A (withArgsOf t as) := by
  have hg := VarsIn.getD has
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rcases freeVars_withArgsOf t as q hq with h | ⟨i, h⟩
    · exact ht.1 q h
    · exact (hg i).1 q h
  · rcases qBinders_withArgsOf t as q hq with h | ⟨i, h⟩
    · exact ht.2 q h
    · exact (hg i).2 q h

theorem VarsIn.replaceT {A : native_String × SmtType → Prop} {a b : SmtTerm} (hb : VarsIn A b) :
    ∀ (k : Nat) {t : SmtTerm}, VarsIn A t → VarsIn A (replaceT a b k t)
  | 0, t, ht => by rw [Gen.replaceT]; exact ht
  | k + 1, t, ht => by
    rw [Gen.replaceT]
    split
    · exact hb
    · rw [run_mapArgsM_pure]
      exact ht.withArgsOf fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact VarsIn.replaceT hb k (VarsIn.arg ht hy)

theorem freeVars_existsOf_body : ∀ (vs : List (native_String × SmtType)) (b : SmtTerm),
    ∀ q ∈ freeVars b, q ∈ freeVars (existsOf vs b) ∨ q ∈ vs
  | [], b, q, hq => .inl (by simpa [existsOf] using hq)
  | (x, T) :: vs, b, q, hq => by
    rcases freeVars_existsOf_body vs b q hq with h | h
    · by_cases hx : q = (x, T)
      · exact .inr (by simp [hx])
      · exact .inl (by simp [existsOf, freeVars, List.mem_filter, hx] at h ⊢; exact h)
    · exact .inr (by simp [h])

theorem qBinders_existsOf_body : ∀ (vs : List (native_String × SmtType)) (b : SmtTerm),
    (∀ q ∈ qBinders b, q ∈ qBinders (existsOf vs b)) ∧ ∀ q ∈ vs, q ∈ qBinders (existsOf vs b)
  | [], b => ⟨fun q hq => by simpa [existsOf] using hq, fun q hq => by simp at hq⟩
  | (x, T) :: vs, b => by
    obtain ⟨h1, h2⟩ := qBinders_existsOf_body vs b
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · show q ∈ qBinders (.exists x T (existsOf vs b))
      simp only [qBinders, List.mem_cons]; exact .inr (h1 q hq)
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp [existsOf, qBinders]
      · show q ∈ qBinders (.exists x T (existsOf vs b))
        simp only [qBinders, List.mem_cons]; exact .inr (h2 q hq)

/-- The body of a quantifier has its variables among those of the quantifier. -/
theorem VarsIn.forallVars {A : native_String × SmtType → Prop} {e : SmtTerm} (he : VarsIn A e) :
    VarsIn A (forallVars e).2 := by
  unfold Gen.forallVars
  cases h : asForall e with
  | none => exact he
  | some vb =>
    obtain ⟨vs, b⟩ := vb
    simp only [Option.getD_some]
    obtain ⟨rfl, hvs⟩ := asForall_eq h
    cases vs with
    | nil => exact absurd rfl hvs
    | cons xT vs' =>
      obtain ⟨x, T⟩ := xT
      have hb := qBinders_existsOf_body vs' (.not b)
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · have hq' : q ∈ freeVars (.not b) := by simpa [freeVars] using hq
        rcases freeVars_existsOf_body vs' (.not b) q hq' with h' | h'
        · by_cases hx : q = (x, T)
          · exact he.2 q (by subst hx; simp [mkForall, qBinders])
          · exact he.1 q (by simp [mkForall, freeVars, List.mem_filter, hx, h'])
        · exact he.2 q (by simp [mkForall, qBinders, hb.2 q h'])
      · exact he.2 q (by simp [mkForall, qBinders, hb.1 q (by simpa [qBinders] using hq)])

/-! ## What `rec` keeps of the variables -/

theorem forall₂_all {R : SmtTerm → SmtTerm → Prop} {Q : SmtTerm → Prop} :
    ∀ {l ys : List SmtTerm}, List.Forall₂ R l ys → (∀ c ∈ l, ∀ y, R c y → Q y) → ∀ y ∈ ys, Q y
  | _, _, .nil, _, _, hy => by simp at hy
  | c :: l, y' :: ys, .cons hr hrs, h, y, hy => by
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h c (by simp) _ hr
    · exact forall₂_all hrs (fun c' hc' => h c' (by simp [hc'])) y hy

theorem VarsIn.conjs {A : native_String × SmtType → Prop} {e : SmtTerm} (he : VarsIn A e) (mf : SmtTerm → Bool) :
    ∀ c ∈ guardedConjs mf [] (andParts (Gen.forallVars e).2), VarsIn A c :=
  guardedConjs_closed (VarsIn.conn A).imp (fun _ h => (VarsIn.conn A).andC h) (by simp)
    (andParts_closed VarsIn.arg he.forallVars)

/-- **`rec` keeps the variables among `A`**, for any operations. -/
theorem varsIn_keepOk (o : Ops) (A : native_String × SmtType → Prop) : KeepOk o (VarsIn A) where
  const _ _ := ⟨by simp [freeVars], by simp [qBinders]⟩
  bool _ := (VarsIn.conn A).bool _
  arg _ _ ha h := VarsIn.arg h ha
  op t as _ _ _ ht has := ht.withArgsOf (forall₂_all has fun _ _ _ h => h.2)
  repl m s T k t _ ht := VarsIn.replaceT ⟨by simp [freeVars], by simp [qBinders]⟩ k ht
  andG x y g hg h := (VarsIn.conn A).andC fun z hz => andParts_closed VarsIn.arg h z (hg.subset hz)
  orG x y g hg h := (VarsIn.conn A).orC fun z hz => orParts_closed VarsIn.arg h z (hg.subset hz)
  impG l r g hg h := (VarsIn.conn A).orC fun z hz => by
    have := hg.subset hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact (VarsIn.conn A).not _ (VarsIn.arg h (by simp [argsOf]))
    · exact VarsIn.arg h (by simp [argsOf])
  andFloor x y h := (VarsIn.conn A).andOf (andParts_closed VarsIn.arg h)
  orFloor x y h := (VarsIn.conn A).orOf (orParts_closed VarsIn.arg h)
  impFloor l r h := (VarsIn.conn A).orOf fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact (VarsIn.conn A).not _ (VarsIn.arg h (by simp [argsOf]))
    · exact VarsIn.arg h (by simp [argsOf])
  implies l r l' r' _ hl hr := (VarsIn.conn A).impliesC 1000 hl hr
  quant e mf ys _ he hys := (VarsIn.conn A).andC
    (forall₂_all hys fun c hc _ h => h (he.conjs mf c hc))
  conj e mf _ he := he.conjs mf

/-- **What the generator makes of a source has its variables among those that the source's are among.** -/
theorem Sites.Out.varsIn {o : Ops} (hO : Hyp o) {A : native_String × SmtType → Prop} {x c : SmtTerm}
    (hx : VarsIn A x) (h : Sites.Out o x c) : VarsIn A c :=
  Sites.Out.keeps hO (varsIn_keepOk o A) hx h

end Inox.Rules.Coverage.Gen
