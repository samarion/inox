/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorInoxTruth

@[expose] public section

/-!
# Inox's unique identifiers rule out capture

Inox's identifiers are unique: the binders of a function's templates are named by no variable of its callers, and
`freshenLocals` names each binder of an instance with a fresh identifier, so with a name of none of the identifiers of
the template and the arguments, and with a different name for each binder. Under these premises the instances of the
templates of a call capture no variable: the check `truthNoCaptureB` holds of every call
(`truthNoCaptureB_of_unique`), so the free variables of the arguments stay free in the refinements
(`inoxOps_truth_keeps_freeVars_of_unique`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh InoxOps

set_option linter.internalConstructors false in
/-- The binders of a term, with their sorts: those of `forall`, `exists`, `choice` and `bind`. -/
def bindersOf : SmtTerm → List (native_String × SmtType)
  | .None => []
  | .Boolean _ => []
  | .Numeral _ => []
  | .Rational _ => []
  | .String _ => []
  | .Binary _ _ => []
  | .Apply x1 x2 => bindersOf x1 ++ bindersOf x2
  | .Var _ _ => []
  | .DtCons _ _ _ => []
  | .DtSel _ _ _ _ => []
  | .DtTester _ _ _ => []
  | .UConst _ _ => []
  | .ite x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .not x1 => bindersOf x1
  | .or x1 x2 => bindersOf x1 ++ bindersOf x2
  | .and x1 x2 => bindersOf x1 ++ bindersOf x2
  | .imp x1 x2 => bindersOf x1 ++ bindersOf x2
  | .xor x1 x2 => bindersOf x1 ++ bindersOf x2
  | .eq x1 x2 => bindersOf x1 ++ bindersOf x2
  | ._at_purify x1 => bindersOf x1
  | .plus x1 x2 => bindersOf x1 ++ bindersOf x2
  | .neg x1 x2 => bindersOf x1 ++ bindersOf x2
  | .mult x1 x2 => bindersOf x1 ++ bindersOf x2
  | .lt x1 x2 => bindersOf x1 ++ bindersOf x2
  | .leq x1 x2 => bindersOf x1 ++ bindersOf x2
  | .gt x1 x2 => bindersOf x1 ++ bindersOf x2
  | .geq x1 x2 => bindersOf x1 ++ bindersOf x2
  | .to_real x1 => bindersOf x1
  | .to_int x1 => bindersOf x1
  | .is_int x1 => bindersOf x1
  | .abs x1 => bindersOf x1
  | .uneg x1 => bindersOf x1
  | .div x1 x2 => bindersOf x1 ++ bindersOf x2
  | .mod x1 x2 => bindersOf x1 ++ bindersOf x2
  | .divisible x1 x2 => bindersOf x1 ++ bindersOf x2
  | .int_pow2 x1 => bindersOf x1
  | .int_log2 x1 => bindersOf x1
  | .div_total x1 x2 => bindersOf x1 ++ bindersOf x2
  | .mod_total x1 x2 => bindersOf x1 ++ bindersOf x2
  | .select x1 x2 => bindersOf x1 ++ bindersOf x2
  | .store x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .map_diff x1 x2 => bindersOf x1 ++ bindersOf x2
  | .concat x1 x2 => bindersOf x1 ++ bindersOf x2
  | .extract x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .repeat x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvnot x1 => bindersOf x1
  | .bvand x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvor x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvnand x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvnor x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvxor x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvxnor x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvcomp x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvneg x1 => bindersOf x1
  | .bvadd x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvmul x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvudiv x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvurem x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvsub x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvsdiv x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvsrem x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvsmod x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvult x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvule x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvugt x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvuge x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvslt x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvsle x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvsgt x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvsge x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvshl x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvlshr x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvashr x1 x2 => bindersOf x1 ++ bindersOf x2
  | .zero_extend x1 x2 => bindersOf x1 ++ bindersOf x2
  | .sign_extend x1 x2 => bindersOf x1 ++ bindersOf x2
  | .rotate_left x1 x2 => bindersOf x1 ++ bindersOf x2
  | .rotate_right x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvuaddo x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvnego x1 => bindersOf x1
  | .bvsaddo x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvumulo x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvsmulo x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvusubo x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvssubo x1 x2 => bindersOf x1 ++ bindersOf x2
  | .bvsdivo x1 x2 => bindersOf x1 ++ bindersOf x2
  | .seq_empty _ => []
  | .str_len x1 => bindersOf x1
  | .str_concat x1 x2 => bindersOf x1 ++ bindersOf x2
  | .str_substr x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .str_contains x1 x2 => bindersOf x1 ++ bindersOf x2
  | .str_replace x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .str_indexof x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .str_at x1 x2 => bindersOf x1 ++ bindersOf x2
  | .str_prefixof x1 x2 => bindersOf x1 ++ bindersOf x2
  | .str_suffixof x1 x2 => bindersOf x1 ++ bindersOf x2
  | .str_rev x1 => bindersOf x1
  | .str_update x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .str_to_lower x1 => bindersOf x1
  | .str_to_upper x1 => bindersOf x1
  | .str_to_code x1 => bindersOf x1
  | .str_from_code x1 => bindersOf x1
  | .str_is_digit x1 => bindersOf x1
  | .str_to_int x1 => bindersOf x1
  | .str_from_int x1 => bindersOf x1
  | .str_lt x1 x2 => bindersOf x1 ++ bindersOf x2
  | .str_leq x1 x2 => bindersOf x1 ++ bindersOf x2
  | .str_replace_all x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .str_replace_re x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .str_replace_re_all x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .str_indexof_re x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .re_allchar => []
  | .re_none => []
  | .re_all => []
  | .str_to_re x1 => bindersOf x1
  | .re_mult x1 => bindersOf x1
  | .re_plus x1 => bindersOf x1
  | .re_exp x1 x2 => bindersOf x1 ++ bindersOf x2
  | .re_opt x1 => bindersOf x1
  | .re_comp x1 => bindersOf x1
  | .re_range x1 x2 => bindersOf x1 ++ bindersOf x2
  | .re_concat x1 x2 => bindersOf x1 ++ bindersOf x2
  | .re_inter x1 x2 => bindersOf x1 ++ bindersOf x2
  | .re_union x1 x2 => bindersOf x1 ++ bindersOf x2
  | .re_diff x1 x2 => bindersOf x1 ++ bindersOf x2
  | .re_loop x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .str_in_re x1 x2 => bindersOf x1 ++ bindersOf x2
  | .seq_unit x1 => bindersOf x1
  | .seq_nth x1 x2 => bindersOf x1 ++ bindersOf x2
  | .str_indexof_re_split x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .seq_diff x1 x2 => bindersOf x1 ++ bindersOf x2
  | ._at_strings_occur_index x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | ._at_strings_occur_index_re x1 x2 x3 => bindersOf x1 ++ bindersOf x2 ++ bindersOf x3
  | .choice x T b => (x, T) :: bindersOf b
  | .set_empty _ => []
  | .set_singleton x1 => bindersOf x1
  | .set_union x1 x2 => bindersOf x1 ++ bindersOf x2
  | .set_inter x1 x2 => bindersOf x1 ++ bindersOf x2
  | .set_minus x1 x2 => bindersOf x1 ++ bindersOf x2
  | .set_member x1 x2 => bindersOf x1 ++ bindersOf x2
  | .set_subset x1 x2 => bindersOf x1 ++ bindersOf x2
  | .qdiv x1 x2 => bindersOf x1 ++ bindersOf x2
  | .qdiv_total x1 x2 => bindersOf x1 ++ bindersOf x2
  | .«forall» x T b => (x, T) :: bindersOf b
  | .«exists» x T b => (x, T) :: bindersOf b
  | .bind x T v b => (x, T) :: (bindersOf v ++ bindersOf b)
  | .int_to_bv x1 x2 => bindersOf x1 ++ bindersOf x2
  | .ubv_to_int x1 => bindersOf x1
  | .sbv_to_int x1 => bindersOf x1

/-! ## The substitution -/

/-- **No free variable of the arguments is bound where its parameter occurs** when none is named as a binder of the
template, nor is in the scope `B`. -/
theorem noCaptureB_of_apart {σ : List (native_String × SmtType × SmtTerm)} :
    ∀ {B : List (native_String × SmtType)} {τ : SmtTerm},
    (∀ e ∈ σ, ∀ q ∈ freeVars e.2.2, q ∉ B ∧ q ∉ bindersOf τ) → noCaptureB B σ τ = true := by
  intro B τ
  fun_induction noCaptureB B σ τ <;> intro h
  all_goals first
    | with_reducible rfl
    | (rename_i x T b ih
       exact ih fun e he q hq => ⟨by
         simp only [List.mem_cons, not_or]
         exact ⟨fun hx => (h e he q hq).2 (by simp [bindersOf, hx]), (h e he q hq).1⟩,
         fun hb => (h e he q hq).2 (by simp [bindersOf, hb])⟩)
    | (rename_i x T v b ihv ihb
       simp only [Bool.and_eq_true]
       exact ⟨ihv fun e he q hq => ⟨(h e he q hq).1, fun hb => (h e he q hq).2 (by simp [bindersOf, hb])⟩,
         ihb fun e he q hq => ⟨by
           simp only [List.mem_cons, not_or]
           exact ⟨fun hx => (h e he q hq).2 (by simp [bindersOf, hx]), (h e he q hq).1⟩,
           fun hb => (h e he q hq).2 (by simp [bindersOf, hb])⟩⟩)
    | ((try simp only [Bool.and_eq_true])
       (try and_intros) <;>
       (apply_assumption
        exact fun e he q hq => ⟨(h e he q hq).1, fun hb => (h e he q hq).2 (by simp [bindersOf, hb])⟩))
    | (rename_i s T
       cases he : σ.find? (fun e => e.1 == s && e.2.1 == T) with
       | none => rfl
       | some e =>
         have hm := List.mem_of_find?_eq_some he
         simp only [Option.all_some, List.all_eq_true, Bool.not_eq_true']
         intro q hqB
         cases hc : (freeVars e.2.2).contains q
         · rfl
         · exact absurd hqB (h e hm q (by simpa using hc)).1)

theorem sub_two {α : Type} {a1 a2 b1 b2 S : List α} (h1 : a1 ⊆ b1 ++ S) (h2 : a2 ⊆ b2 ++ S) :
    a1 ++ a2 ⊆ (b1 ++ b2) ++ S := by
  intro q hq
  simp only [List.mem_append] at hq ⊢
  rcases hq with hq | hq
  · rcases List.mem_append.mp (h1 hq) with h | h
    · exact .inl (.inl h)
    · exact .inr h
  · rcases List.mem_append.mp (h2 hq) with h | h
    · exact .inl (.inr h)
    · exact .inr h

theorem sub_three {α : Type} {a1 a2 a3 b1 b2 b3 S : List α} (h1 : a1 ⊆ b1 ++ S) (h2 : a2 ⊆ b2 ++ S)
    (h3 : a3 ⊆ b3 ++ S) : a1 ++ a2 ++ a3 ⊆ (b1 ++ b2 ++ b3) ++ S :=
  sub_two (sub_two h1 h2) h3

theorem sub_filter {α : Type} {a b S : List α} (p : α → Bool) (h : a ⊆ b ++ S) : a.filter p ⊆ b.filter p ++ S := by
  intro q hq
  rw [List.mem_filter] at hq
  rcases List.mem_append.mp (h hq.1) with h' | h'
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h', hq.2⟩)
  · exact List.mem_append_right _ h'

theorem sub_cons {α : Type} {a b S : List α} (c : α) (h : a ⊆ b ++ S) : c :: a ⊆ (c :: b) ++ S := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact List.mem_cons_self
  · rcases List.mem_append.mp (h hq) with h' | h'
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ h')
    · exact List.mem_append_right _ h'

/-- The free variables of an instance are those of the template and of the arguments. -/
theorem freeVars_substSmt_sub (σ : List (native_String × SmtType × SmtTerm)) (τ : SmtTerm) :
    freeVars (substSmt σ τ) ⊆ freeVars τ ++ σ.flatMap fun e => freeVars e.2.2 := by
  fun_induction substSmt σ τ
  all_goals first
    | (rename_i s T
       simp only [substConst]
       cases he : σ.find? (fun e => e.1 == s && e.2.1 == T) with
       | none => exact List.nil_subset _
       | some e =>
         intro q hq
         exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_of_find?_eq_some he, hq⟩))
    | (simp only [freeVars]
       first
         | exact List.nil_subset _
         | with_reducible exact List.subset_append_left _ _
         | assumption
         | exact sub_two (by assumption) (by assumption)
         | exact sub_three (by assumption) (by assumption) (by assumption)
         | exact sub_filter _ (by assumption)
         | exact sub_two (by assumption) (sub_filter _ (by assumption)))

/-- The binders of an instance are those of the template and of the arguments. -/
theorem bindersOf_substSmt_sub (σ : List (native_String × SmtType × SmtTerm)) (τ : SmtTerm) :
    bindersOf (substSmt σ τ) ⊆ bindersOf τ ++ σ.flatMap fun e => bindersOf e.2.2 := by
  fun_induction substSmt σ τ
  all_goals first
    | (rename_i s T
       simp only [substConst]
       cases he : σ.find? (fun e => e.1 == s && e.2.1 == T) with
       | none => exact List.nil_subset _
       | some e =>
         intro q hq
         exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_of_find?_eq_some he, hq⟩))
    | (simp only [bindersOf]
       first
         | exact List.nil_subset _
         | assumption
         | exact sub_two (by assumption) (by assumption)
         | exact sub_three (by assumption) (by assumption) (by assumption)
         | exact sub_cons _ (by assumption)
         | exact sub_cons _ (sub_two (by assumption) (by assumption)))

theorem freeVars_substSmt {σ : List (native_String × SmtType × SmtTerm)} {q : native_String × SmtType}
    {τ : SmtTerm} (h : q ∈ freeVars (substSmt σ τ)) : q ∈ freeVars τ ∨ ∃ e ∈ σ, q ∈ freeVars e.2.2 := by
  rcases List.mem_append.mp (freeVars_substSmt_sub σ τ h) with h | h
  · exact .inl h
  · exact .inr (List.mem_flatMap.mp h)

theorem bindersOf_substSmt {σ : List (native_String × SmtType × SmtTerm)} {q : native_String × SmtType}
    {τ : SmtTerm} (h : q ∈ bindersOf (substSmt σ τ)) : q ∈ bindersOf τ ∨ ∃ e ∈ σ, q ∈ bindersOf e.2.2 := by
  rcases List.mem_append.mp (bindersOf_substSmt_sub σ τ h) with h | h
  · exact .inl h
  · exact .inr (List.mem_flatMap.mp h)

/-! ## The renaming -/

theorem ren_of_env {ρ : native_String → native_String} :
    ∀ {env : List ((native_String × SmtType) × native_String)}, (∀ e ∈ env, e.2 = ρ e.1.1) → ∀ y U,
      ren env y U = if (y, U) ∈ env.map Prod.fst then ρ y else y
  | [], _, _, _ => by simp [ren]
  | ((y', U'), z) :: env, h, y, U => by
    have hz : z = ρ y' := h _ List.mem_cons_self
    have ih := ren_of_env (fun e' he' => h e' (List.mem_cons_of_mem _ he')) y U
    simp only [ren] at ih ⊢
    by_cases he : (y, U) = (y', U')
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp [List.lookup, hz]
    · have hb : ((y, U) == (y', U')) = false := by simpa using he
      simp only [List.lookup, hb]
      rw [ih]
      by_cases hm : (y, U) ∈ List.map Prod.fst env
      · simp [hm]
      · have hm' : (y, U) ∉ List.map Prod.fst (((y', U'), z) :: env) := by
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨he, hm⟩
        simp only [hm, hm', ite_false]

/-- What the renaming `ρ` needs of a term in the scope of the renamings `env`: each renaming is of `ρ`, and the names
of the term's free variables outside of that scope and of its binders are in `N`. -/
structure FreshRen (ρ : native_String → native_String) (N : native_String → Prop)
    (env : List ((native_String × SmtType) × native_String)) (t : SmtTerm) : Prop where
  hren : ∀ e ∈ env, e.2 = ρ e.1.1
  free : ∀ q ∈ freeVars t, q ∈ env.map Prod.fst ∨ N q.1
  binders : ∀ q ∈ bindersOf t, N q.1

theorem FreshRen.sub {ρ : native_String → native_String} {N : native_String → Prop}
    {env : List ((native_String × SmtType) × native_String)} {t s : SmtTerm} (h : FreshRen ρ N env t)
    (hf : ∀ q ∈ freeVars s, q ∈ freeVars t) (hb : ∀ q ∈ bindersOf s, q ∈ bindersOf t) : FreshRen ρ N env s :=
  ⟨h.hren, fun q hq => h.free q (hf q hq), fun q hq => h.binders q (hb q hq)⟩

/-- The check at a binder renamed by `ρ`. -/
theorem binderCheck {ρ : native_String → native_String} {N : native_String → Prop}
    {env : List ((native_String × SmtType) × native_String)} {x : native_String} {T : SmtType} {b : SmtTerm}
    (hE : ∀ e ∈ env, e.2 = ρ e.1.1) (hf : ∀ q ∈ freeVars b, q ≠ (x, T) → q ∈ env.map Prod.fst ∨ N q.1)
    (hN : ∀ y, ¬ N (ρ y)) (hinj : ∀ x y, ρ x = ρ y → x = y) :
    ((freeVars b).all fun q => q == (x, T) || !(q.2 == T && ren env q.1 q.2 == ρ x)) = true := by
  refine List.all_eq_true.mpr fun q hq => ?_
  by_cases hx : q = (x, T)
  · simp [hx]
  · simp only [Bool.or_eq_true, beq_iff_eq, hx, false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq]
    by_contra hc
    simp only [not_or, Decidable.not_not] at hc
    obtain ⟨hT, hr⟩ := hc
    rw [ren_of_env hE] at hr
    split at hr
    · next hk => exact hx (Prod.ext (hinj _ _ hr) hT)
    · next hk =>
      rcases hf q hq hx with h | h
      · exact hk h
      · exact hN x (hr ▸ h)

/-- The check at the binder of a `choice`, which the environment renames. -/
theorem choiceCheck {ρ : native_String → native_String} {N : native_String → Prop}
    {env : List ((native_String × SmtType) × native_String)} {x : native_String} {T : SmtType} {b : SmtTerm}
    (hE : ∀ e ∈ env, e.2 = ρ e.1.1) (hf : ∀ q ∈ freeVars b, q ≠ (x, T) → q ∈ env.map Prod.fst ∨ N q.1)
    (hx : N x) (hN : ∀ y, ¬ N (ρ y)) (hinj : ∀ x y, ρ x = ρ y → x = y) :
    ((freeVars b).all fun q => q == (x, T) || !(q.2 == T && ren env q.1 q.2 == ren env x T)) = true := by
  refine List.all_eq_true.mpr fun q hq => ?_
  by_cases hqx : q = (x, T)
  · simp [hqx]
  · simp only [Bool.or_eq_true, beq_iff_eq, hqx, false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq]
    by_contra hc
    simp only [not_or, Decidable.not_not] at hc
    obtain ⟨hT, hr⟩ := hc
    have hq1 : q.1 ≠ x := fun h => hqx (Prod.ext h hT)
    rw [ren_of_env hE, ren_of_env hE] at hr
    split at hr <;> split at hr
    · exact hq1 (hinj _ _ hr)
    · exact hN _ (hr ▸ hx)
    · next hk _ =>
      rcases hf q hq hqx with h | h
      · exact hk h
      · exact hN x (hr ▸ h)
    · exact hq1 hr

/-- **A renaming to fresh names, a different one for each binder, captures nothing.** -/
theorem avoidB_of_fresh {ρ : native_String → native_String} {N : native_String → Prop}
    (hN : ∀ y, ¬ N (ρ y)) (hinj : ∀ x y, ρ x = ρ y → x = y) :
    ∀ {env : List ((native_String × SmtType) × native_String)} {t : SmtTerm}, FreshRen ρ N env t →
      avoidB ρ env t = true := by
  intro env t
  fun_induction avoidB ρ env t <;> intro h
  all_goals first
    | with_reducible rfl
    | ((try simp only [Bool.and_eq_true])
       (try and_intros) <;>
       (apply_assumption
        exact h.sub (fun q hq => by simp [freeVars, hq]) (fun q hq => by simp [bindersOf, hq])))
    | (rename_i env x T b ih
       simp only [Bool.and_eq_true]
       have hf : ∀ q ∈ freeVars b, q ≠ (x, T) → q ∈ env.map Prod.fst ∨ N q.1 := fun q hq hne =>
         h.free q (by simp [freeVars, List.mem_filter, hq, hne])
       first
         | exact ⟨binderCheck h.hren hf hN hinj, ih ⟨by
              intro e he
              rcases List.mem_cons.mp he with rfl | he
              · rfl
              · exact h.hren e he, fun q hq => by
              by_cases hne : q = (x, T)
              · simp [hne]
              · rcases hf q hq hne with h' | h'
                · exact .inl (List.mem_cons_of_mem _ h')
                · exact .inr h', fun q hq => h.binders q (by simp [bindersOf, hq])⟩⟩
         | exact ⟨choiceCheck h.hren hf (h.binders (x, T) (by simp [bindersOf])) hN hinj, ih ⟨h.hren, fun q hq => by
              by_cases hne : q = (x, T)
              · subst hne; exact .inr (h.binders (x, T) (by simp [bindersOf]))
              · exact hf q hq hne, fun q hq => h.binders q (by simp [bindersOf, hq])⟩⟩)
    | (rename_i env x T v b ihv ihb
       simp only [Bool.and_eq_true]
       have hf : ∀ q ∈ freeVars b, q ≠ (x, T) → q ∈ env.map Prod.fst ∨ N q.1 := fun q hq hne =>
         h.free q (by simp [freeVars, List.mem_filter, hq, hne])
       refine ⟨⟨ihv (h.sub (fun q hq => by simp [freeVars, hq]) (fun q hq => by simp [bindersOf, hq])),
         binderCheck h.hren hf hN hinj⟩, ihb ⟨by
              intro e he
              rcases List.mem_cons.mp he with rfl | he
              · rfl
              · exact h.hren e he, fun q hq => by
              by_cases hne : q = (x, T)
              · simp [hne]
              · rcases hf q hq hne with h' | h'
                · exact .inl (List.mem_cons_of_mem _ h')
                · exact .inr h', fun q hq => h.binders q (by simp [bindersOf, hq])⟩⟩)

/-! ## The instances of the templates of a call -/

/-- **An instance captures nothing** where no free variable of an argument is named as a binder of the template, and
the binders are renamed to fresh names (out of `N`, which has the names of the template and of the arguments), a
different one for each. -/
theorem instance_noCapture {ρ : native_String → native_String} {N : native_String → Prop}
    {σ : List (native_String × SmtType × SmtTerm)} {τ : SmtTerm}
    (hU : ∀ e ∈ σ, ∀ q ∈ freeVars e.2.2, q ∉ bindersOf τ)
    (hτ : (∀ q ∈ freeVars τ, N q.1) ∧ ∀ q ∈ bindersOf τ, N q.1)
    (hσ : ∀ e ∈ σ, (∀ q ∈ freeVars e.2.2, N q.1) ∧ ∀ q ∈ bindersOf e.2.2, N q.1)
    (hN : ∀ y, ¬ N (ρ y)) (hinj : ∀ x y, ρ x = ρ y → x = y) :
    noCaptureB [] σ τ = true ∧ avoidB ρ [] (substSmt σ τ) = true := by
  refine ⟨noCaptureB_of_apart fun e he q hq => ⟨List.not_mem_nil, hU e he q hq⟩,
    avoidB_of_fresh hN hinj ⟨by simp, fun q hq => .inr ?_, fun q hq => ?_⟩⟩
  · rcases freeVars_substSmt hq with h | ⟨e, he, h⟩
    · exact hτ.1 q h
    · exact (hσ e he).1 q h
  · rcases bindersOf_substSmt hq with h | ⟨e, he, h⟩
    · exact hτ.2 q h
    · exact (hσ e he).2 q h

theorem mem_argSubst {ps : List (native_String × SmtType)} {t : SmtTerm} {e : native_String × SmtType × SmtTerm}
    (he : e ∈ argSubst ps t) : e.2.2 ∈ (spineOf t).2 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact (List.of_mem_zip hq).2

section
variable {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}

/-- **Inox's unique identifiers: no call captures a variable.** Where no free variable of an argument of a call is named
as a binder of its function's templates (Inox's identifiers are unique), and the binders of the instances are renamed
to fresh names (out of `N`, which has the names of the templates and of the arguments), a different one for each
(`freshenLocals` gives each a fresh identifier), the check `truthNoCaptureB` holds of the call. -/
theorem truthNoCaptureB_of_unique {t : SmtTerm} (N : native_String → Prop)
    (hU : ∀ s r, refs s = some r → ∀ a ∈ (spineOf t).2, ∀ q ∈ freeVars a, q ∉ bindersOf r.2.1 ∧ q ∉ bindersOf r.2.2)
    (hτ : ∀ s r, refs s = some r → ∀ τ, (τ = r.2.1 ∨ τ = r.2.2) → (∀ q ∈ freeVars τ, N q.1) ∧ ∀ q ∈ bindersOf τ, N q.1)
    (ha : ∀ a ∈ (spineOf t).2, (∀ q ∈ freeVars a, N q.1) ∧ ∀ q ∈ bindersOf a, N q.1)
    (hN : ∀ y, ¬ N (bnd t y)) (hinj : ∀ x y, bnd t x = bnd t y → x = y) :
    truthNoCaptureB heads refs bnd t = true := by
  have key : ∀ s r, refs s = some r →
      (noCaptureB [] (argSubst r.1 t) r.2.1 && noCaptureB [] (argSubst r.1 t) r.2.2 &&
        avoidB (bnd t) [] (substSmt (argSubst r.1 t) r.2.1) &&
        avoidB (bnd t) [] (substSmt (argSubst r.1 t) r.2.2)) = true := by
    intro s r hr
    have hσ := fun e (he : e ∈ argSubst r.1 t) => ha _ (mem_argSubst he)
    have h1 := instance_noCapture (fun e he q hq => (hU s r hr _ (mem_argSubst he) q hq).1)
      (hτ s r hr _ (.inl rfl)) hσ hN hinj
    have h2 := instance_noCapture (fun e he q hq => (hU s r hr _ (mem_argSubst he) q hq).2)
      (hτ s r hr _ (.inr rfl)) hσ hN hinj
    simp only [h1, h2, Bool.and_self]
  unfold truthNoCaptureB
  split
  · split
    · split
      · split
        · next r hr => exact key _ r hr
        · rfl
      · rfl
    · rfl
  · rfl

/-- **Under Inox's unique identifiers, the refinements of a call keep the free variables of its arguments.** -/
theorem inoxOps_truth_keeps_freeVars_of_unique {t h f : SmtTerm} (N : native_String → Prop)
    (hU : ∀ s r, refs s = some r → ∀ a ∈ (spineOf t).2, ∀ q ∈ freeVars a, q ∉ bindersOf r.2.1 ∧ q ∉ bindersOf r.2.2)
    (hτ : ∀ s r, refs s = some r → ∀ τ, (τ = r.2.1 ∨ τ = r.2.2) → (∀ q ∈ freeVars τ, N q.1) ∧ ∀ q ∈ bindersOf τ, N q.1)
    (ha : ∀ a ∈ (spineOf t).2, (∀ q ∈ freeVars a, N q.1) ∧ ∀ q ∈ bindersOf a, N q.1)
    (hN : ∀ y, ¬ N (bnd t y)) (hinj : ∀ x y, bnd t x = bnd t y → x = y)
    (ht : (inoxOps heads refs bnd).truthOf t = some (h, f)) :
    ∃ s r, refs s = some r ∧
      (∀ p P q, Inox.Fresh.mentions p P r.2.1 = true → q ∈ freeVars (substConst (argSubst r.1 t) p P) →
        q ∈ freeVars h) ∧
      (∀ p P q, Inox.Fresh.mentions p P r.2.2 = true → q ∈ freeVars (substConst (argSubst r.1 t) p P) →
        q ∈ freeVars f) :=
  inoxOps_truth_keeps_freeVars (truthNoCaptureB_of_unique N hU hτ ha hN hinj) ht

end

/-! ## The premises met together

In the example, the binder `y` of the template is renamed `y!1`: the renaming that appends `!1` is injective and
gives names with a `!`, which no identifier of the template or of the argument has, and the argument is closed. -/

namespace Example

/-- The names without a `!`, as Inox's identifiers of a program are. -/
abbrev Plain (n : native_String) : Prop := 33 ∉ n

theorem bnd_injective (t : SmtTerm) : ∀ x y, bnd t x = bnd t y → x = y :=
  fun _ _ h => List.append_cancel_right h

theorem bnd_fresh (t : SmtTerm) : ∀ y, ¬ Plain (bnd t y) :=
  fun y h => h (List.mem_append_right _ (by decide))

/-- **The premises of `truthNoCaptureB_of_unique` hold of the example's call.** -/
theorem call_unique : truthNoCaptureB heads refs bnd call = true := by
  refine truthNoCaptureB_of_unique Plain ?_ ?_ ?_ (bnd_fresh call) (bnd_injective call)
  · intro s r _ a ha q hq
    simp [call, spineOf] at ha
    subst ha
    simp [freeVars] at hq
  · intro s r hr τ hτ
    simp only [refs] at hr
    split at hr
    · cases hr
      rcases hτ with rfl | rfl <;> decide
    · cases hr
  · intro a ha
    simp [call, spineOf] at ha
    subst ha
    simp [freeVars, bindersOf]

end Example

end Inox.Rules.Coverage.Gen
