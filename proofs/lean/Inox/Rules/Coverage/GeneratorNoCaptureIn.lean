/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorOutVars

@[expose] public section

/-!
# No call that the generator reaches captures a variable

Every call that a template prints is at a site of the source (`SiteD`): a call of the source, reached by the walk
(`WithinA`), with its let values replaced by constants (`Repl`) and its arguments what `rec` made of the source's
(`Out`), or a call in a refinement of such a call. Each of these steps keeps the variables among those of the source
and the names that `freshenLocals` gives (`VarsIn`, `SiteD.varsIn`). So where the source's variables and the binders
of its existentials are no binders of the templates (`InputApart`, decidable: `inputApartB`), and the renaming gives
names that no identifier of the call or of the templates has, a different one for each binder (`FreshFor`), every
reached call passes `truthNoCaptureB` (`reached_truthNoCaptureB`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh InoxOps Sites

/-! ## The steps to a site -/

theorem VarsIn.subF {A : native_String × SmtType → Prop} {u : SmtTerm} :
    ∀ {t : SmtTerm}, SubF u t → VarsIn A t → VarsIn A u := by
  intro t h ht
  induction h with
  | refl => exact ht
  | arg ha _ ih => exact ih (VarsIn.arg ht ha)
  | body hb _ ih =>
    apply ih
    rename_i t b _
    unfold bodiesOf at hb
    split at hb
    · next x T b' =>
      simp only [List.mem_singleton] at hb; subst hb
      refine ⟨fun q hq => ?_, fun q hq => ht.2 q (by simp [qBinders, hq])⟩
      by_cases hx : q = (x, T)
      · exact ht.2 q (by simp [qBinders, hx])
      · exact ht.1 q (by simp [freeVars, List.mem_filter, hq, hx])
    · simp at hb

theorem VarsIn.spineOf {A : native_String × SmtType → Prop} {t : SmtTerm} (ht : VarsIn A t) :
    ∀ a ∈ (Gen.spineOf t).2, VarsIn A a :=
  fun _ ha => VarsIn.subF (subF_of_spineOf ha) ht

theorem WithinA.varsIn {A : native_String × SmtType → Prop} {L : List (SmtTerm × Bool)} {k top : Bool}
    {e s : SmtTerm} (h : WithinA L k top e s) (he : VarsIn A e) : VarsIn A s := by
  induction h with
  | here => exact he
  | fn _ ih => exact ih (VarsIn.arg he (by simp [argsOf]))
  | arg _ ih => exact ih (VarsIn.arg he (by simp [argsOf]))
  | mark hm _ ih => exact ih (VarsIn.arg he (markOf_mem_argsOf hm))
  | iteCond _ _ ih => exact ih (VarsIn.arg he (by simp [argsOf]))
  | iteThen _ _ _ ih => exact ih (VarsIn.arg he (by simp [argsOf]))
  | iteElse _ _ _ ih => exact ih (VarsIn.arg he (by simp [argsOf]))
  | andL _ ih => exact ih (VarsIn.arg he (by simp [argsOf]))
  | andR _ _ ih => exact ih (VarsIn.arg he (by simp [argsOf]))
  | orL _ ih => exact ih (VarsIn.arg he (by simp [argsOf]))
  | orR _ _ ih => exact ih (VarsIn.arg he (by simp [argsOf]))
  | impL _ ih => exact ih (VarsIn.arg he (by simp [argsOf]))
  | impR _ _ ih => exact ih (VarsIn.arg he (by simp [argsOf]))
  | op ha _ ih => exact ih (VarsIn.arg he (entered_sub_argsOf ha))
  | cond hc _ ih => exact ih (assumeOf_closed VarsIn.arg hc he).1
  | letVal hl hm _ ih => exact ih ((letOf_closed VarsIn.arg hl he).1 _ hm)

theorem Sites.Repl.varsIn {o : Ops} (hO : Hyp o) {A : native_String × SmtType → Prop} {x y : SmtTerm} (h : Repl o x y)
    (hx : VarsIn A x) : VarsIn A y := by
  induction h with
  | refl => exact hx
  | @step y' m v re bound nm k _ _ _ hb _ ih =>
    have hbd : VarsIn A bound := by
      rcases hb with ⟨rfl, s, T, rfl⟩ | ⟨n, rfl⟩
      · exact ⟨by simp [freeVars], by simp [qBinders]⟩
      · obtain ⟨d, hd⟩ := hO.freshSort n "lt" (o.sortOf re)
        rw [hd]; exact ⟨by simp [freeVars], by simp [qBinders]⟩
    exact VarsIn.replaceT hbd _ ih

/-- The terms that a template takes from a declaration keep the variables among `A`, where the refinements do and
no equality is of quotients. -/
structure VarsOps (o : Ops) (A : native_String × SmtType → Prop) : Prop where
  truth : ∀ x h f, o.truthOf x = some (h, f) → VarsIn A x → VarsIn A h ∧ VarsIn A f
  noQuotEq : ∀ x, o.quotEq x = false

theorem VarsOps.decl {o : Ops} {A : native_String × SmtType → Prop} (hV : VarsOps o A) {x u : SmtTerm}
    {b : Option Bool} (hd : DeclOf o x u b) (hx : VarsIn A x) : VarsIn A u := by
  rcases hd with ⟨h, f, ht, hu⟩ | ⟨hq, -⟩
  · have := hV.truth x h f ht hx
    rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact this.1
    · exact this.2
    · exact this.1
  · rw [hV.noQuotEq] at hq; cases hq

theorem varsIn_withArgs {o : Ops} (hO : Hyp o) {A : native_String × SmtType → Prop} {s : SmtTerm} {as : List SmtTerm}
    (hs : VarsIn A s) (has : List.Forall₂ (Out o) (argsOf s) as) : VarsIn A (withArgsOf s as) :=
  hs.withArgsOf (forall₂_all has fun _ ha _ h => h.varsIn hO (VarsIn.arg hs ha))

/-- **A call at a site of the source has its variables among `A`**, where the source has. -/
theorem Sites.SiteD.varsIn {o : Ops} (hO : Hyp o) {A : native_String × SmtType → Prop} (hV : VarsOps o A)
    {start e₀ : SmtTerm} {P : List PathRow} {g fi : SmtTerm} (h : SiteD o start e₀ P g fi) (he : VarsIn A e₀) :
    VarsIn A fi := by
  induction h with
  | site h =>
    obtain ⟨L, L', s, s', k, -, -, hw, hr, -, -, as, has, rfl⟩ := h
    exact varsIn_withArgs hO ((hr.varsIn hO) (hw.varsIn he)) has
  | decl _ hd hw has ih =>
    obtain ⟨as, has, rfl⟩ := has
    exact varsIn_withArgs hO (hw.varsIn (hV.decl hd ih)) has
  | declAt hx hd hw has =>
    obtain ⟨L, L', s, s', k, -, -, hw', hr, as', has', rfl⟩ := hx
    obtain ⟨as, has, rfl⟩ := has
    exact varsIn_withArgs hO (hw.varsIn (hV.decl hd (varsIn_withArgs hO ((hr.varsIn hO) (hw'.varsIn he)) has')))
      has

/-! ## The refinements of `inoxOps` -/

theorem app_sub {α : Type} {a1 a2 b1 b2 : List α} (h1 : a1 ⊆ b1) (h2 : a2 ⊆ b2) : a1 ++ a2 ⊆ b1 ++ b2 :=
  List.append_subset.mpr ⟨List.Subset.trans h1 (List.subset_append_left _ _), List.Subset.trans h2 (List.subset_append_right _ _)⟩

set_option linter.unusedSimpArgs false in
/-- The free variables of a renaming are those of the term, renamed as the binders in scope say. -/
theorem freeVars_freshenL_sub (ρ : native_String → native_String) (env : List ((native_String × SmtType) × native_String))
    (t : SmtTerm) : freeVars (freshenL ρ env t) ⊆ (freeVars t).map fun q => (ren env q.1 q.2, q.2) := by
  fun_induction freshenL ρ env t
  all_goals first
    | (rename_i env x T b ih
       intro q hq
       simp only [freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hq
       obtain ⟨hq, hne⟩ := hq
       obtain ⟨⟨y, U⟩, hy, rfl⟩ := List.mem_map.mp (ih hq)
       have hyx : (y, U) ≠ (x, T) := fun h => by
         simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
         exact hne (by simp [ren, List.lookup])
       refine List.mem_map.mpr ⟨(y, U), ?_, by simp [ren_cons_ne hyx]⟩
       simp only [freeVars, List.mem_filter, bne_iff_ne, ne_eq]
       exact ⟨hy, hyx⟩)
    | (rename_i env x T v b ihv ihb
       intro q hq
       simp only [freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hq
       rcases hq with hq | ⟨hq, hne⟩
       · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (ihv hq)
         exact List.mem_map.mpr ⟨y, by simp [freeVars, hy], rfl⟩
       · obtain ⟨⟨y, U⟩, hy, rfl⟩ := List.mem_map.mp (ihb hq)
         have hyx : (y, U) ≠ (x, T) := fun h => by
           simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
           exact hne (by simp [ren, List.lookup])
         refine List.mem_map.mpr ⟨(y, U), ?_, by simp [ren_cons_ne hyx]⟩
         simp only [freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq]
         exact .inr ⟨hy, hyx⟩)
    | (simp only [freeVars, List.map_append, List.map_cons, List.map_nil]
       first
         | exact List.nil_subset _
         | exact List.Subset.refl _
         | assumption
         | exact app_sub (by assumption) (by assumption)
         | exact app_sub (app_sub (by assumption) (by assumption)) (by assumption))

/-- The binders of the existentials of a renaming are renamed by `ρ`. -/
theorem qBinders_freshenL (ρ : native_String → native_String) (env : List ((native_String × SmtType) × native_String))
    (t : SmtTerm) : ∀ q ∈ qBinders (freshenL ρ env t), ∃ y, q.1 = ρ y := by
  fun_induction freshenL ρ env t <;> simp only [qBinders, List.forall_mem_append, List.forall_mem_cons] <;>
    first
      | exact fun _ h => by simp at h
      | assumption
      | exact ⟨by assumption, by assumption⟩
      | exact ⟨⟨by assumption, by assumption⟩, by assumption⟩
      | exact ⟨⟨_, rfl⟩, by assumption⟩

theorem qBinders_substSmt_sub (σ : List (native_String × SmtType × SmtTerm)) (τ : SmtTerm) :
    qBinders (substSmt σ τ) ⊆ qBinders τ ++ σ.flatMap fun e => qBinders e.2.2 := by
  fun_induction substSmt σ τ
  all_goals first
    | (rename_i s T
       simp only [substConst]
       cases he : σ.find? (fun e => e.1 == s && e.2.1 == T) with
       | none => exact List.nil_subset _
       | some e =>
         intro q hq
         exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_of_find?_eq_some he, hq⟩))
    | (simp only [qBinders]
       first
         | exact List.nil_subset _
         | assumption
         | exact sub_two (by assumption) (by assumption)
         | exact sub_three (by assumption) (by assumption) (by assumption)
         | exact sub_cons _ (by assumption))

/-- **An instance of a closed template has its variables among `A`** where the arguments have, and `A` has the
names that the renaming gives. -/
theorem instance_varsIn {A : native_String × SmtType → Prop} {ρ : native_String → native_String}
    {σ : List (native_String × SmtType × SmtTerm)} {τ : SmtTerm} (hτ : freeVars τ = [])
    (hσ : ∀ e ∈ σ, VarsIn A e.2.2) (hρ : ∀ y T, A (ρ y, T)) : VarsIn A (freshenL ρ [] (substSmt σ τ)) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp (freeVars_freshenL_sub ρ [] _ hq)
    simp only [ren, List.lookup, Option.getD_none]
    rcases List.mem_append.mp (freeVars_substSmt_sub σ τ hq') with h | h
    · rw [hτ] at h; cases h
    · obtain ⟨e, he, h⟩ := List.mem_flatMap.mp h
      exact (hσ e he).1 _ h
  · obtain ⟨y, hy⟩ := qBinders_freshenL ρ [] _ q hq
    obtain ⟨n, T⟩ := q
    simp only at hy; subst hy
    exact hρ y T

/-- The refinements of `inoxOps` have their variables among `A`, for closed templates and where `A` has the names
that the renaming gives. -/
theorem inoxOps_varsOps {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}
    {A : native_String × SmtType → Prop} (hclosed : ∀ s r, refs s = some r → freeVars r.2.1 = [] ∧ freeVars r.2.2 = [])
    (hbnd : ∀ t y T, A (bnd t y, T)) : VarsOps (inoxOps heads refs bnd) A where
  noQuotEq _ := rfl
  truth t h f ht htv := by
    obtain ⟨⟨g, y, rfl⟩, -⟩ := InoxOps.truthOf_call (heads := heads) (refs := refs) (bnd := bnd) (by rw [ht]; rfl)
    have hσ : ∀ ps, ∀ e ∈ argSubst ps (.Apply g y), VarsIn A e.2.2 := fun ps e he =>
      htv.spineOf _ (mem_argSubst he)
    rcases hsp : spine g with ⟨hd, k⟩
    cases hd
    case UConst s U =>
      simp only [inoxOps, hsp] at ht
      by_cases hhd : (heads.contains (s, k + 1) && !isFreshName s) = true
      · simp only [hhd, ite_true] at ht
        cases hr : refs s with
        | none => simp [hr] at ht
        | some r =>
          simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          exact ⟨instance_varsIn (hclosed s r hr).1 (hσ r.1) (hbnd _),
            instance_varsIn (hclosed s r hr).2 (hσ r.1) (hbnd _)⟩
      · rw [Bool.not_eq_true] at hhd
        simp only [hhd, Bool.false_eq_true, ↓reduceIte] at ht; cases ht
    all_goals (simp only [inoxOps, hsp] at ht; cases ht)

/-! ## The premises on the input and on the renaming -/

/-- The names that the renaming gives, at any call. -/
def BndName (bnd : Binders) (n : native_String) : Prop := ∃ t y, n = bnd t y

/-- What the variables of the terms that the generator makes of `e₀` are among: the free variables of `e₀`, the
binders of its existentials, and the names that the renaming gives. -/
def SrcVars (bnd : Binders) (e₀ : SmtTerm) (q : native_String × SmtType) : Prop :=
  q ∈ freeVars e₀ ∨ q ∈ qBinders e₀ ∨ BndName bnd q.1

/-- **The premise on the input** (Inox's unique identifiers): the templates are closed, and no free variable of the
source nor binder of its existentials is a binder of a template. -/
def InputApart (refs : Refs) (e₀ : SmtTerm) : Prop :=
  ∀ s r, refs s = some r → (freeVars r.2.1 = [] ∧ freeVars r.2.2 = []) ∧
    ∀ q, (q ∈ freeVars e₀ ∨ q ∈ qBinders e₀) → q ∉ bindersOf r.2.1 ∧ q ∉ bindersOf r.2.2

/-- `InputApart` as a check, for the refinements of the names `ds`. -/
def inputApartB (refs : Refs) (ds : List native_String) (e₀ : SmtTerm) : Bool :=
  ds.all fun s => match refs s with
    | some r => (freeVars r.2.1).isEmpty && (freeVars r.2.2).isEmpty &&
        (freeVars e₀ ++ qBinders e₀).all fun q => !(bindersOf r.2.1).contains q && !(bindersOf r.2.2).contains q
    | none => true

theorem inputApart_of_check {refs : Refs} {ds : List native_String} {e₀ : SmtTerm}
    (hds : ∀ s, (refs s).isSome = true → s ∈ ds) (h : inputApartB refs ds e₀ = true) : InputApart refs e₀ := by
  intro s r hr
  have hs := List.all_eq_true.mp h s (hds s (by simp [hr]))
  simp only [hr, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, List.mem_append, Bool.not_eq_true'] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  refine ⟨⟨h1, h2⟩, fun q hq => ?_⟩
  have := h3 q hq
  exact ⟨by simpa using this.1, by simpa using this.2⟩

/-- The identifiers of the call `t` and of the templates. -/
def NamesOf (refs : Refs) (t : SmtTerm) (n : native_String) : Prop :=
  (∃ s r, refs s = some r ∧ ∃ q, (q ∈ freeVars r.2.1 ∨ q ∈ bindersOf r.2.1 ∨ q ∈ freeVars r.2.2 ∨
    q ∈ bindersOf r.2.2) ∧ q.1 = n) ∨
  ∃ a ∈ (Gen.spineOf t).2, ∃ q, (q ∈ freeVars a ∨ q ∈ bindersOf a) ∧ q.1 = n

/-- **The premise on the renaming** (`freshenLocals` gives fresh identifiers): at the call `t`, the names are
distinct and none is an identifier of the call or of the templates. -/
def FreshFor (refs : Refs) (bnd : Binders) (t : SmtTerm) : Prop :=
  (∀ x y, bnd t x = bnd t y → x = y) ∧ ∀ y, ¬ NamesOf refs t (bnd t y)

/-- **No call that the generator reaches captures a variable**: every call at a site of the source passes
`truthNoCaptureB`, where the input's identifiers are apart from the templates' binders (`InputApart`) and the
renaming gives fresh names (`FreshFor`). -/
theorem reached_truthNoCaptureB {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}
    (hO : Hyp (inoxOps heads refs bnd)) {e₀ : SmtTerm} (hin : InputApart refs e₀)
    (hfresh : ∀ t, FreshFor refs bnd t) {start : SmtTerm} {P : List PathRow} {g fi : SmtTerm}
    (hsite : SiteD (inoxOps heads refs bnd) start e₀ P g fi) : truthNoCaptureB heads refs bnd fi = true := by
  have hV : VarsOps (inoxOps heads refs bnd) (SrcVars bnd e₀) :=
    inoxOps_varsOps (fun s r hr => (hin s r hr).1) fun t y T => .inr (.inr ⟨t, y, rfl⟩)
  have hfi := hsite.varsIn hO hV ⟨fun q hq => .inl hq, fun q hq => .inr (.inl hq)⟩
  refine truthNoCaptureB_of_unique (NamesOf refs fi) (fun s r hr a ha q hq => ?_)
    (fun s r hr τ hτ => ⟨fun q hq => ?_, fun q hq => ?_⟩) (fun a ha => ⟨fun q hq => ?_, fun q hq => ?_⟩)
    (hfresh fi).2 (hfresh fi).1
  · rcases (hfi.spineOf a ha).1 q hq with h | h | ⟨t, y, hty⟩
    · exact (hin s r hr).2 q (.inl h)
    · exact (hin s r hr).2 q (.inr h)
    · constructor
      · intro hb; exact (hfresh t).2 y (hty ▸ .inl ⟨s, r, hr, q, .inr (.inl hb), rfl⟩)
      · intro hb; exact (hfresh t).2 y (hty ▸ .inl ⟨s, r, hr, q, .inr (.inr (.inr hb)), rfl⟩)
  · rcases hτ with rfl | rfl
    · exact .inl ⟨s, r, hr, q, .inl hq, rfl⟩
    · exact .inl ⟨s, r, hr, q, .inr (.inr (.inl hq)), rfl⟩
  · rcases hτ with rfl | rfl
    · exact .inl ⟨s, r, hr, q, .inr (.inl hq), rfl⟩
    · exact .inl ⟨s, r, hr, q, .inr (.inr (.inr hq)), rfl⟩
  · exact .inr ⟨a, ha, q, .inl hq, rfl⟩
  · exact .inr ⟨a, ha, q, .inr hq, rfl⟩

end Inox.Rules.Coverage.Gen
