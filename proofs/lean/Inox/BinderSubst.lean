/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unfold
import Inox.BodyInst

/-!
# Substituting terms for constants under quantifiers

`eval_subst` (`Inox/Unfold.lean`) is about terms without binders. This module extends it to terms
whose binders are universal and existential quantifiers, provided no quantifier captures a
substituted term: the value of each term of the substitution doesn't depend on the variables that
the quantifiers bind (`capFree`). Substitution replaces constants and a quantifier binds a
variable, so the quantifier's own variable is never replaced; what could go wrong is only that a
substituted term mentions that variable.
-/

namespace Inox.Fresh

open SmtEval
open Smtm

set_option linter.internalConstructors false

/-- Whether the binders of a term are quantifiers whose variable `ok` accepts. -/
def capFree (ok : native_String → SmtType → Bool) : SmtTerm → Bool
  | .None => true
  | .Boolean _ => true
  | .Numeral _ => true
  | .Rational _ => true
  | .String _ => true
  | .Binary _ _ => true
  | .Apply x1 x2 => capFree ok x1 && capFree ok x2
  | .Var _ _ => true
  | .DtCons _ _ _ => true
  | .DtSel _ _ _ _ => true
  | .DtTester _ _ _ => true
  | .UConst _ _ => true
  | .ite x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .not x1 => capFree ok x1
  | .or x1 x2 => capFree ok x1 && capFree ok x2
  | .and x1 x2 => capFree ok x1 && capFree ok x2
  | .imp x1 x2 => capFree ok x1 && capFree ok x2
  | .xor x1 x2 => capFree ok x1 && capFree ok x2
  | .eq x1 x2 => capFree ok x1 && capFree ok x2
  | ._at_purify x1 => capFree ok x1
  | .plus x1 x2 => capFree ok x1 && capFree ok x2
  | .neg x1 x2 => capFree ok x1 && capFree ok x2
  | .mult x1 x2 => capFree ok x1 && capFree ok x2
  | .lt x1 x2 => capFree ok x1 && capFree ok x2
  | .leq x1 x2 => capFree ok x1 && capFree ok x2
  | .gt x1 x2 => capFree ok x1 && capFree ok x2
  | .geq x1 x2 => capFree ok x1 && capFree ok x2
  | .to_real x1 => capFree ok x1
  | .to_int x1 => capFree ok x1
  | .is_int x1 => capFree ok x1
  | .abs x1 => capFree ok x1
  | .uneg x1 => capFree ok x1
  | .div x1 x2 => capFree ok x1 && capFree ok x2
  | .mod x1 x2 => capFree ok x1 && capFree ok x2
  | .divisible x1 x2 => capFree ok x1 && capFree ok x2
  | .int_pow2 x1 => capFree ok x1
  | .int_log2 x1 => capFree ok x1
  | .div_total x1 x2 => capFree ok x1 && capFree ok x2
  | .mod_total x1 x2 => capFree ok x1 && capFree ok x2
  | .select x1 x2 => capFree ok x1 && capFree ok x2
  | .store x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .map_diff x1 x2 => capFree ok x1 && capFree ok x2
  | .concat x1 x2 => capFree ok x1 && capFree ok x2
  | .extract x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .repeat x1 x2 => capFree ok x1 && capFree ok x2
  | .bvnot x1 => capFree ok x1
  | .bvand x1 x2 => capFree ok x1 && capFree ok x2
  | .bvor x1 x2 => capFree ok x1 && capFree ok x2
  | .bvnand x1 x2 => capFree ok x1 && capFree ok x2
  | .bvnor x1 x2 => capFree ok x1 && capFree ok x2
  | .bvxor x1 x2 => capFree ok x1 && capFree ok x2
  | .bvxnor x1 x2 => capFree ok x1 && capFree ok x2
  | .bvcomp x1 x2 => capFree ok x1 && capFree ok x2
  | .bvneg x1 => capFree ok x1
  | .bvadd x1 x2 => capFree ok x1 && capFree ok x2
  | .bvmul x1 x2 => capFree ok x1 && capFree ok x2
  | .bvudiv x1 x2 => capFree ok x1 && capFree ok x2
  | .bvurem x1 x2 => capFree ok x1 && capFree ok x2
  | .bvsub x1 x2 => capFree ok x1 && capFree ok x2
  | .bvsdiv x1 x2 => capFree ok x1 && capFree ok x2
  | .bvsrem x1 x2 => capFree ok x1 && capFree ok x2
  | .bvsmod x1 x2 => capFree ok x1 && capFree ok x2
  | .bvult x1 x2 => capFree ok x1 && capFree ok x2
  | .bvule x1 x2 => capFree ok x1 && capFree ok x2
  | .bvugt x1 x2 => capFree ok x1 && capFree ok x2
  | .bvuge x1 x2 => capFree ok x1 && capFree ok x2
  | .bvslt x1 x2 => capFree ok x1 && capFree ok x2
  | .bvsle x1 x2 => capFree ok x1 && capFree ok x2
  | .bvsgt x1 x2 => capFree ok x1 && capFree ok x2
  | .bvsge x1 x2 => capFree ok x1 && capFree ok x2
  | .bvshl x1 x2 => capFree ok x1 && capFree ok x2
  | .bvlshr x1 x2 => capFree ok x1 && capFree ok x2
  | .bvashr x1 x2 => capFree ok x1 && capFree ok x2
  | .zero_extend x1 x2 => capFree ok x1 && capFree ok x2
  | .sign_extend x1 x2 => capFree ok x1 && capFree ok x2
  | .rotate_left x1 x2 => capFree ok x1 && capFree ok x2
  | .rotate_right x1 x2 => capFree ok x1 && capFree ok x2
  | .bvuaddo x1 x2 => capFree ok x1 && capFree ok x2
  | .bvnego x1 => capFree ok x1
  | .bvsaddo x1 x2 => capFree ok x1 && capFree ok x2
  | .bvumulo x1 x2 => capFree ok x1 && capFree ok x2
  | .bvsmulo x1 x2 => capFree ok x1 && capFree ok x2
  | .bvusubo x1 x2 => capFree ok x1 && capFree ok x2
  | .bvssubo x1 x2 => capFree ok x1 && capFree ok x2
  | .bvsdivo x1 x2 => capFree ok x1 && capFree ok x2
  | .seq_empty _ => true
  | .str_len x1 => capFree ok x1
  | .str_concat x1 x2 => capFree ok x1 && capFree ok x2
  | .str_substr x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .str_contains x1 x2 => capFree ok x1 && capFree ok x2
  | .str_replace x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .str_indexof x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .str_at x1 x2 => capFree ok x1 && capFree ok x2
  | .str_prefixof x1 x2 => capFree ok x1 && capFree ok x2
  | .str_suffixof x1 x2 => capFree ok x1 && capFree ok x2
  | .str_rev x1 => capFree ok x1
  | .str_update x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .str_to_lower x1 => capFree ok x1
  | .str_to_upper x1 => capFree ok x1
  | .str_to_code x1 => capFree ok x1
  | .str_from_code x1 => capFree ok x1
  | .str_is_digit x1 => capFree ok x1
  | .str_to_int x1 => capFree ok x1
  | .str_from_int x1 => capFree ok x1
  | .str_lt x1 x2 => capFree ok x1 && capFree ok x2
  | .str_leq x1 x2 => capFree ok x1 && capFree ok x2
  | .str_replace_all x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .str_replace_re x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .str_replace_re_all x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .str_indexof_re x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .re_allchar => true
  | .re_none => true
  | .re_all => true
  | .str_to_re x1 => capFree ok x1
  | .re_mult x1 => capFree ok x1
  | .re_plus x1 => capFree ok x1
  | .re_exp x1 x2 => capFree ok x1 && capFree ok x2
  | .re_opt x1 => capFree ok x1
  | .re_comp x1 => capFree ok x1
  | .re_range x1 x2 => capFree ok x1 && capFree ok x2
  | .re_concat x1 x2 => capFree ok x1 && capFree ok x2
  | .re_inter x1 x2 => capFree ok x1 && capFree ok x2
  | .re_union x1 x2 => capFree ok x1 && capFree ok x2
  | .re_diff x1 x2 => capFree ok x1 && capFree ok x2
  | .re_loop x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .str_in_re x1 x2 => capFree ok x1 && capFree ok x2
  | .seq_unit x1 => capFree ok x1
  | .seq_nth x1 x2 => capFree ok x1 && capFree ok x2
  | .str_indexof_re_split x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .seq_diff x1 x2 => capFree ok x1 && capFree ok x2
  | ._at_strings_occur_index x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | ._at_strings_occur_index_re x1 x2 x3 => capFree ok x1 && capFree ok x2 && capFree ok x3
  | .choice _ _ _ => false
  | .set_empty _ => true
  | .set_singleton x1 => capFree ok x1
  | .set_union x1 x2 => capFree ok x1 && capFree ok x2
  | .set_inter x1 x2 => capFree ok x1 && capFree ok x2
  | .set_minus x1 x2 => capFree ok x1 && capFree ok x2
  | .set_member x1 x2 => capFree ok x1 && capFree ok x2
  | .set_subset x1 x2 => capFree ok x1 && capFree ok x2
  | .qdiv x1 x2 => capFree ok x1 && capFree ok x2
  | .qdiv_total x1 x2 => capFree ok x1 && capFree ok x2
  | .«forall» s T b => ok s T && capFree ok b
  | .«exists» s T b => ok s T && capFree ok b
  | .bind _ _ _ _ => false
  | .int_to_bv x1 x2 => capFree ok x1 && capFree ok x2
  | .ubv_to_int x1 => capFree ok x1
  | .sbv_to_int x1 => capFree ok x1

/-- Binding a variable and interpreting constants commute: they set different keys. -/
theorem setConsts_push (M : SmtModel) (σ : List (native_String × SmtType × SmtValue))
    (s : native_String) (T : SmtType) (v : SmtValue) :
    setConsts (native_model_push M s T v) σ = native_model_push (setConsts M σ) s T v := by
  simp only [setConsts, native_model_push]
  congr 1
  funext k
  by_cases hk : k = { isVar := true, name := s, ty := T }
  · subst hk; simp
  · simp only [hk, ite_false]

/-- The terms of `σ` don't depend on the variable `s` of sort `T`. -/
def Stable (σ : List (native_String × SmtType × SmtTerm)) (s : native_String) (T : SmtType) :
    Prop :=
  ∀ e ∈ σ, ∀ (M : SmtModel) (v : SmtValue),
    __smtx_model_eval (native_model_push M s T v) e.2.2 = __smtx_model_eval M e.2.2

theorem bindingValues_push {σ : List (native_String × SmtType × SmtTerm)} {s : native_String}
    {T : SmtType} (h : Stable σ s T) (M : SmtModel) (v : SmtValue) :
    bindingValues (native_model_push M s T v) σ = bindingValues M σ := by
  simp only [bindingValues]
  apply List.map_congr_left
  intro e he
  rw [h e he]

/-- Substituting terms for constants, in a term whose binders are quantifiers that capture none of
the terms, gives the value of the term where those constants are interpreted as the values of
their terms: `eval_subst` under quantifiers. -/
theorem eval_subst_q {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, Unreserved e.1 ∧ plainHead e.2.2 = true)
    {ok : native_String → SmtType → Bool} (hok : ∀ s T, ok s T = true → Stable σ s T)
    (M : SmtModel) (t : SmtTerm) (hb : capFree ok t = true) :
    __smtx_model_eval M (substSmt σ t) =
      __smtx_model_eval (setConsts M (bindingValues M σ)) t := by
  have hu : ∀ e ∈ bindingValues M σ, Unreserved e.1 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact (hσ e' he').1
  cases t
  case UConst s T =>
    simp only [substSmt, __smtx_model_eval, lookup_setConsts, bindingOf_bindingValues]
    simp only [substConst, bindingOf]
    cases h : List.find? (fun e => e.1 == s && e.2.1 == T) σ <;>
      simp [__smtx_model_eval, native_model_lookup]
  case Apply f x =>
    simp only [capFree, Bool.and_eq_true] at hb
    have ihf := eval_subst_q hσ hok M f hb.1
    have ihx := eval_subst_q hσ hok M x hb.2
    cases f
    case UConst s T =>
      simp only [substSmt] at ihf ⊢
      rw [eval_apply_plain M (plainHead_substConst (fun e he => (hσ e he).2) s T), ihf, ihx]
      simp only [__smtx_model_eval, model_eval_apply_setConsts]
    all_goals
      simp only [substSmt] at ihf ⊢
      (try simp only [__smtx_model_eval, model_eval_apply_setConsts] at ihf)
      simp only [__smtx_model_eval, ihf, ihx, model_eval_apply_setConsts, dt_sel_setConsts hu]
  case «forall» s T b =>
    simp only [capFree, Bool.and_eq_true] at hb
    have key : ∀ v, __smtx_model_eval (native_model_push M s T v) (substSmt σ b) =
        __smtx_model_eval (native_model_push (setConsts M (bindingValues M σ)) s T v) b := by
      intro v
      rw [eval_subst_q hσ hok _ b hb.2, bindingValues_push (hok s T hb.1), setConsts_push]
    simp only [substSmt, __smtx_model_eval]
    split
    · next h1 =>
      split
      · rfl
      · next h2 => exact absurd (fun v h3 h4 => (key v).symm.trans (h1 v h3 h4)) h2
    · next h1 =>
      split
      · next h2 => exact absurd (fun v h3 h4 => (key v).trans (h2 v h3 h4)) h1
      · rfl
  case «exists» s T b =>
    simp only [capFree, Bool.and_eq_true] at hb
    have key : ∀ v, __smtx_model_eval (native_model_push M s T v) (substSmt σ b) =
        __smtx_model_eval (native_model_push (setConsts M (bindingValues M σ)) s T v) b := by
      intro v
      rw [eval_subst_q hσ hok _ b hb.2, bindingValues_push (hok s T hb.1), setConsts_push]
    simp only [substSmt, __smtx_model_eval]
    split
    · next h1 =>
      split
      · rfl
      · next h2 =>
        obtain ⟨v, h3, h4, h5⟩ := h1
        exact absurd ⟨v, h3, h4, (key v).symm.trans h5⟩ h2
    · next h1 =>
      split
      · next h2 =>
        obtain ⟨v, h3, h4, h5⟩ := h2
        exact absurd ⟨v, h3, h4, (key v).trans h5⟩ h1
      · rfl
  case choice => simp [capFree] at hb
  case bind => simp [capFree] at hb
  all_goals
    simp only [capFree, Bool.and_eq_true] at hb
    simp only [substSmt, __smtx_model_eval, native_model_var_lookup, setConsts_var,
      model_eval_apply_setConsts, map_diff_setConsts, seq_nth_setConsts hu,
      lookup_setConsts_reserved hu head_div,
      lookup_setConsts_reserved hu head_mod, lookup_setConsts_reserved hu head_qdiv,
      eval_subst_q hσ hok M, hb]
termination_by structural t

/-! ## Substitution keeps the sorts -/

theorem typeof_apply_plain {f : SmtTerm} (h : plainHead f = true) (x : SmtTerm) :
    __smtx_typeof (SmtTerm.Apply f x) = __smtx_typeof_apply (__smtx_typeof f) (__smtx_typeof x) := by
  cases f <;> first | (simp [plainHead] at h; done) | simp only [__smtx_typeof]

/-- The term that a substitution of variables for constants gives a constant is a variable or the
constant. -/
theorem substConst_var {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, e.2.2 = SmtTerm.Var e.1 e.2.1) (s : native_String) (T : SmtType) :
    substConst σ s T = SmtTerm.Var s T ∨ substConst σ s T = SmtTerm.UConst s T := by
  unfold substConst
  split
  · next e he =>
    have := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    left
    rw [hσ e (List.mem_of_find?_eq_some he), this.1, this.2]
  · right; rfl

theorem substSmt_numeral {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, e.2.2 = SmtTerm.Var e.1 e.2.1) {t : SmtTerm} {n : Int}
    (h : substSmt σ t = SmtTerm.Numeral n) : t = SmtTerm.Numeral n := by
  cases t <;> simp only [substSmt, reduceCtorEq] at h
  case Numeral => exact h ▸ rfl
  case UConst s T => rcases substConst_var hσ s T with h' | h' <;> rw [h'] at h <;> cases h

theorem substSmt_numeral_iff {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, e.2.2 = SmtTerm.Var e.1 e.2.1) (t : SmtTerm) (n : Int) :
    substSmt σ t = SmtTerm.Numeral n ↔ t = SmtTerm.Numeral n :=
  ⟨substSmt_numeral hσ, fun h => by subst h; rfl⟩

/-- Substituting variables for the constants of their names and sorts keeps the sort of a term. -/
theorem typeof_substSmt {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, e.2.2 = SmtTerm.Var e.1 e.2.1) (t : SmtTerm) :
    __smtx_typeof (substSmt σ t) = __smtx_typeof t := by
  have hc : ∀ s T, __smtx_typeof (substConst σ s T) = __smtx_typeof (SmtTerm.UConst s T) := by
    intro s T
    rcases substConst_var hσ s T with h | h <;> rw [h] <;> rfl
  have hp : ∀ s T, plainHead (substConst σ s T) = true := by
    intro s T
    rcases substConst_var hσ s T with h | h <;> rw [h] <;> rfl
  have hn := substSmt_numeral_iff hσ
  cases t
  case UConst s T => exact hc s T
  case Apply f x =>
    have ihf := typeof_substSmt hσ f
    have ihx := typeof_substSmt hσ x
    cases hf : plainHead f
    · cases f <;> simp only [plainHead, reduceCtorEq] at hf <;>
        simp only [substSmt, __smtx_typeof, ihx]
    · have hf' : plainHead (substSmt σ f) = true := by
        cases f
        case UConst s T => exact hp s T
        all_goals first | exact hf | rfl
      rw [show substSmt σ (.Apply f x) = .Apply (substSmt σ f) (substSmt σ x) from rfl,
        typeof_apply_plain hf', typeof_apply_plain hf, ihf, ihx]
  all_goals
    simp only [substSmt, __smtx_typeof, typeof_substSmt hσ]
  all_goals
    first
    | rfl
    | (unfold __smtx_typeof_extract; split <;> split <;> simp_all)
    | (unfold __smtx_typeof_re_loop; split <;> split <;> simp_all)
    | (unfold __smtx_typeof_repeat; split <;> split <;> simp_all)
    | (unfold __smtx_typeof_zero_extend; split <;> split <;> simp_all)
    | (unfold __smtx_typeof_sign_extend; split <;> split <;> simp_all)
    | (unfold __smtx_typeof_rotate_left; split <;> split <;> simp_all)
    | (unfold __smtx_typeof_rotate_right; split <;> split <;> simp_all)
    | (unfold __smtx_typeof_re_exp; split <;> split <;> simp_all)
    | (unfold __smtx_typeof_int_to_bv; split <;> split <;> simp_all)
termination_by structural t

/-! ## Terms whose binders are quantifiers -/

theorem capFree_of_noBinder (ok : native_String → SmtType → Bool) (t : SmtTerm)
    (h : noBinder t = true) : capFree ok t = true := by
  cases t
  all_goals
    (try simp only [noBinder, Bool.and_eq_true] at h)
    (try simp only [capFree, Bool.and_eq_true, capFree_of_noBinder ok _ h])
    (try simp_all [capFree, noBinder, capFree_of_noBinder ok])
termination_by structural t

theorem capFree_mono {ok ok' : native_String → SmtType → Bool}
    (hok : ∀ s T, ok s T = true → ok' s T = true) (t : SmtTerm) (h : capFree ok t = true) :
    capFree ok' t = true := by
  cases t
  all_goals
    (try simp only [capFree, Bool.and_eq_true] at h)
    (try simp only [capFree, Bool.and_eq_true, capFree_mono hok _ h])
    (try simp_all [capFree, capFree_mono hok])
termination_by structural t

theorem capFree_substSmt {ok : native_String → SmtType → Bool}
    {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, capFree ok e.2.2 = true) (t : SmtTerm) (h : capFree ok t = true) :
    capFree ok (substSmt σ t) = true := by
  cases t
  case UConst c U =>
    simp only [substSmt, substConst]
    cases he : List.find? (fun e => e.1 == c && e.2.1 == U) σ with
    | none => rfl
    | some e => exact hσ e (List.mem_of_find?_eq_some he)
  all_goals
    (try simp only [capFree, Bool.and_eq_true] at h)
    (try simp only [substSmt, capFree, Bool.and_eq_true, capFree_substSmt hσ _ h])
    (try simp_all [capFree, substSmt, capFree_substSmt hσ])
termination_by structural t

/-! ## Terms without variables don't depend on the bound ones -/

section Push

variable (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue)

theorem lookup_push_const (a : native_String) (A : SmtType) :
    native_model_lookup (native_model_push M s T w) a A = native_model_lookup M a A := by
  simp [native_model_lookup, native_model_push, model_key]

theorem model_eval_apply_push' :
    __smtx_model_eval_apply (native_model_push M s T w) = __smtx_model_eval_apply M := rfl

theorem map_diff_push : __smtx_map_diff (native_model_push M s T w) = __smtx_map_diff M := rfl

theorem seq_nth_push : __smtx_seq_nth (native_model_push M s T w) = __smtx_seq_nth M := by
  funext a b
  unfold __smtx_seq_nth __smtx_seq_nth_wrong
  simp only [lookup_push_const]

theorem dt_sel_push :
    __smtx_model_eval_dt_sel (native_model_push M s T w) = __smtx_model_eval_dt_sel M := by
  funext c dd n m a
  simp only [__smtx_model_eval_dt_sel, lookup_push_const, model_eval_apply_push']

end Push

/-- A term without variables and binders has the same value whatever the variables are. -/
theorem eval_push_noVarB (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue)
    (t : SmtTerm) (h : noVarB t = true) :
    __smtx_model_eval (native_model_push M s T w) t = __smtx_model_eval M t := by
  cases t
  case UConst a A => simp only [__smtx_model_eval, lookup_push_const]
  case Apply f x =>
    simp only [noVarB, Bool.and_eq_true] at h
    have ihf := eval_push_noVarB M s T w f h.1
    have ihx := eval_push_noVarB M s T w x h.2
    cases f
    all_goals
      (try simp only [__smtx_model_eval, map_diff_push, seq_nth_push, lookup_push_const,
        model_eval_apply_push'] at ihf)
      simp only [__smtx_model_eval, ihf, ihx, dt_sel_push, model_eval_apply_push', map_diff_push,
        seq_nth_push, lookup_push_const]
  all_goals
    (try (simp only [noVarB, Bool.false_eq_true] at h; done))
    (try simp only [noVarB, Bool.and_eq_true] at h)
    (try simp only [__smtx_model_eval, map_diff_push, seq_nth_push, lookup_push_const,
      model_eval_apply_push', eval_push_noVarB M s T w, h])
    (try rfl)
termination_by structural t

/-- Terms without variables and binders can be substituted under any quantifier. -/
theorem stable_of_noVarB {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, noVarB e.2.2 = true) (s : native_String) (T : SmtType) : Stable σ s T :=
  fun e he M v => eval_push_noVarB M s T v _ (hσ e he)

/-- Substitution never takes binders away. -/
theorem noBinder_of_substSmt (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm)
    (h : noBinder (substSmt σ t) = true) : noBinder t = true := by
  cases t
  case UConst => rfl
  all_goals
    (try simp only [substSmt, noBinder, Bool.and_eq_true] at h)
    (try simp only [noBinder, Bool.and_eq_true, noBinder_of_substSmt σ _ h])
    (try simp_all [noBinder, substSmt, noBinder_of_substSmt σ])
termination_by structural t

end Inox.Fresh
