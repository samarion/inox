/- Copyright 2009-2026 EPFL, Lausanne -/
module
public import Inox.Rules.Coverage.GeneratorCost
public import Inox.Rules.Coverage.GeneratorFreshenCost
public import Inox.Rules.Coverage.GeneratorSubstTame
public import Inox.Rules.Coverage.GeneratorFreshenShape
public import Inox.Rules.Coverage.GeneratorInoxTruth
public import Inox.Rules.Coverage.GeneratorUnique

@[expose] public section

/-!
# The budget of the refinements of Inox's calls, from the order of the declarations

`refDecls refs rank` reads the declarations of Inox's operations (`inoxOps heads refs bnd`) as `Decls`: the templates of
the refinement of a function are those of `refs`, its parameters are the keys, and its rank is that of its name.
Where the refinements call only functions of lower rank (`RefsOk`), `truthDecl_inox` gives `TruthDecl`, and
`fuelOk_inox` the fuel that the generator needs for a source: any above `3 * termSize e₀ + outCost e₀`.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge InoxOps

/-- The declarations of the refinements `refs`, in the order `rank` of the names. -/
def refDecls (refs : Refs) (rank : native_String → Nat) : Decls where
  rank F := match nameOf F with
    | some s => rank s
    | none => 0
  tmpl F := match (nameOf F).bind refs with
    | some r => r.2
    | none => (.Boolean true, .Boolean true)
  keys F := match (nameOf F).bind refs with
    | some r => r.1.map fun p => (p.1, p.2, SmtTerm.None)
    | none => []

/-- **The refinements are declared in order**: each refinement of a function has a parameter for each argument of its
calls, applies no parameter, and calls only functions of lower rank. -/
structure RefsOk (heads : List (native_String × Nat)) (refs : Refs) (rank : native_String → Nat) : Prop where
  arity : ∀ s r k, refs s = some r → heads.contains (s, k) = true → r.1.length = k
  fixed : ∀ s r (σ : List (native_String × SmtType × SmtTerm)), refs s = some r → (∀ e ∈ σ, (e.1, e.2.1) ∈ r.1) →
    HeadsFixed σ r.2.1 ∧ HeadsFixed σ r.2.2
  lower : ∀ s r u, refs s = some r → (SubB r.2.1 u ∨ SubB r.2.2 u) → (inoxOps heads refs bnd).call u = true →
    (refDecls refs rank).rank (spine u).1 < rank s

theorem spineOf_apply (f a : SmtTerm) : spineOf (.Apply f a) = ((spineOf f).1, (spineOf f).2 ++ [a]) := rfl

theorem spineOf_spine (t : SmtTerm) : (spineOf t).1 = (spine t).1 ∧ (spineOf t).2.length = (spine t).2 := by
    cases t
    case Apply f a =>
      have := spineOf_spine f
      rw [spineOf_apply]
      simp only [spine, List.length_append, List.length_singleton]
      exact ⟨this.1, by rw [this.2]⟩
    all_goals exact ⟨rfl, rfl⟩
termination_by sizeOf t

theorem arg_of_mem_spineOf {t b : SmtTerm} (h : b ∈ (spineOf t).2) : ∃ a ∈ argsOf t, SubIn a b := by
    cases t
    case Apply f a =>
      rw [spineOf_apply] at h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · obtain ⟨c, hc, hs⟩ := arg_of_mem_spineOf h
        exact ⟨f, by simp [argsOf], .arg hc hs⟩
      · exact ⟨b, by simp [argsOf], .refl⟩
    all_goals simp [spineOf] at h
termination_by sizeOf t

theorem find_zip_isSome (P : native_String × SmtType × SmtTerm → Bool)
    (hP : ∀ a b c d, P (a, b, c) = P (a, b, d)) :
    ∀ (ps : List (native_String × SmtType)) (as : List SmtTerm), ps.length = as.length →
      (((ps.zip as).map fun q => (q.1.1, q.1.2, q.2)).find? P).isSome =
        ((ps.map fun p => (p.1, p.2, SmtTerm.None)).find? P).isSome
  | [], [], _ => rfl
  | p :: ps, a :: as, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.find?_cons]
    rw [hP p.1 p.2 a .None]
    split
    · rfl
    · exact find_zip_isSome P hP ps as (by simpa using h)

theorem subB_bool {b : Bool} {u : SmtTerm} (h : SubB (.Boolean b) u) : u = .Boolean b := by
  cases h with
  | refl => rfl
  | arg ha _ => simp [argsOf] at ha
  | body hb _ => simp [bodiesOf] at hb

section
variable {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders} {rank : native_String → Nat}

theorem call_bool {b : Bool} : (inoxOps heads refs bnd).call (.Boolean b) = false := rfl

/-- **Inox's refinements are instances of their declarations, in order.** -/
theorem truthDecl_inox (hlets : ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) →
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f) (hr : RefsOk heads refs rank)
    (hshape : ∀ e₀ L x u, Sites.DeclS (inoxOps heads refs bnd) e₀ L x → Sites.TruthU (inoxOps heads refs bnd) x u →
      ¬ Free (fun s => (inoxOps heads refs bnd).call s = true) u →
        Sites.TameS (inoxOps heads refs bnd) false u ∧ Sites.DeepR u ∧ Sites.QFree (inoxOps heads refs bnd) u) :
    TruthDecl (inoxOps heads refs bnd) (refDecls refs rank) where
  lower F u hu hc := by
    cases hF : (nameOf F).bind refs with
    | none =>
      simp only [refDecls, hF] at hu
      rcases hu with hu | hu <;> rw [subB_bool hu] at hc <;> cases hc
    | some r =>
      cases hn : nameOf F with
      | none => rw [hn] at hF; cases hF
      | some s =>
        rw [hn] at hF
        simp only [Option.bind_some] at hF
        simp only [refDecls, hn, Option.bind_some, hF] at hu ⊢
        exact hr.lower s r u hF hu hc
  inst x h f ht := by
    refine ⟨(truthOf_call (by rw [ht]; rfl)).2, ?_⟩
    cases x
    case Apply g a =>
      rcases hsp : spine g with ⟨hd, k⟩
      have hsx : (spine (.Apply g a)).1 = hd := by simp [spine, hsp]
      simp only [inoxOps, hsp] at ht
      cases hd
      case UConst s T =>
        simp only at ht
        split at ht
        · next hh =>
          cases hrs : refs s with
          | none => rw [hrs] at ht; cases ht
          | some r =>
            rw [hrs] at ht
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
            obtain ⟨rfl, rfl⟩ := ht
            have hnm : (nameOf (spine (SmtTerm.Apply g a)).1).bind refs = some r := by
              rw [hsx]; simp [nameOf, hrs]
            have htm : (refDecls refs rank).tmpl (spine (SmtTerm.Apply g a)).1 = r.2 := by
              simp only [refDecls, hnm]
            have hky : (refDecls refs rank).keys (spine (SmtTerm.Apply g a)).1 =
                r.1.map fun p => (p.1, p.2, SmtTerm.None) := by
              simp only [refDecls, hnm]
            rw [htm, hky]
            have hlen : r.1.length = (spineOf (SmtTerm.Apply g a)).2.length := by
              rw [(spineOf_spine _).2]
              simp only [spine, hsp]
              exact hr.arity s r (k + 1) hrs (by simp only [Bool.and_eq_true] at hh; exact hh.1)
            refine ⟨_, fun s' T' => find_zip_isSome _ (fun _ _ _ _ => rfl) _ _ hlen, fun e he => ?_,
              (hr.fixed s r _ hrs fun e he => ?_).1, (hr.fixed s r _ hrs fun e he => ?_).2,
              (inoxOps_outCost_freshenL ..).le, (inoxOps_outCost_freshenL ..).le⟩
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
              exact arg_of_mem_spineOf (List.of_mem_zip hq).2
            all_goals
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
              exact (List.of_mem_zip hq).1
        · cases ht
      all_goals simp at ht
    all_goals (change none = _ at ht; cases ht)
  shape e₀ L x u hd hu := by
    obtain ⟨h, f, ht, hu'⟩ := hu
    refine ⟨?_, hshape e₀ L x u hd ⟨h, f, ht, hu'⟩⟩
    rcases hu' with rfl | rfl
    · exact (hlets x _ _ ht).1
    · exact (hlets x _ _ ht).2

/-- **The fuel that the generator needs for a source of Inox**, where the refinements are declared in order: any
fuel above `3 * termSize e₀ + outCost e₀`, with the cost of the calls that the order gives. -/
theorem fuelOk_inox (hlets : ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) →
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f)
    (hR : Sites.LetsTame.ReplHyp (inoxOps heads refs bnd)) (hr : RefsOk heads refs rank)
    (hshape : ∀ e₀ L x u, Sites.DeclS (inoxOps heads refs bnd) e₀ L x → Sites.TruthU (inoxOps heads refs bnd) x u →
      ¬ Free (fun s => (inoxOps heads refs bnd).call s = true) u →
        Sites.TameS (inoxOps heads refs bnd) false u ∧ Sites.DeepR u ∧ Sites.QFree (inoxOps heads refs bnd) u)
    {e₀ : SmtTerm} (ht : Sites.TameS (inoxOps heads refs bnd) false e₀)
    (hq : Sites.QFree (inoxOps heads refs bnd) e₀) (hl : Sites.LetsOk (inoxOps heads refs bnd) e₀)
    {n : Nat} (hn : 3 * termSize e₀ + outCost (inoxOps heads refs bnd) ((refDecls refs rank).cost (inoxOps heads refs bnd)) e₀ < n) :
    Sites.FuelOk (inoxOps heads refs bnd) e₀ n :=
  have hO := inoxOps_hyp heads refs bnd hlets
  fuelOk_cost hO (truthDecl_inox hlets hr hshape)
    (outCost_of_repl hO (fun F _ _ h => Decls.cost_mono _ _ F h) hR) ht hq hl hn

end

/-! ## The refinements of Inox's calls, substituted -/

theorem chainB_spine (f : SmtTerm) : InoxOps.chainB f = InoxOps.chainB (spine f).1 := by
  cases f
  case Apply g b => simp only [InoxOps.chainB, spine]; exact chainB_spine g
  all_goals rfl
termination_by sizeOf f

/-- Whether a term is a binder that Inox's operations call special. -/
def ecB : SmtTerm → Bool
  | .exists .. | .choice .. => true
  | _ => false

theorem inox_special_of_ne {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders} {t : SmtTerm}
    (hA : ∀ f a, t ≠ .Apply f a) : (inoxOps heads refs bnd).special t = ecB t := by
  cases t
  case Apply f a => exact absurd rfl (hA f a)
  all_goals rfl

theorem inox_call_of_ne {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders} {t : SmtTerm}
    (hA : ∀ f a, t ≠ .Apply f a) : (inoxOps heads refs bnd).call t = false := by
  cases t
  case Apply f a => exact absurd rfl (hA f a)
  all_goals rfl

theorem ecB_subst {σ : Subst} {t : SmtTerm} (hu : ∀ s T, t ≠ .UConst s T) : ecB (substSmt σ t) = ecB t := by
  cases t
  case UConst s T => exact absurd rfl (hu s T)
  all_goals rfl

theorem inoxOps_opsSubst (heads : List (native_String × Nat)) (refs : Refs) (bnd : Binders) (σ : Subst) :
    OpsSubst (inoxOps heads refs bnd) σ where
  special t hh hm := by
    by_cases hA : ∃ f a, t = .Apply f a
    · obtain ⟨f, a, rfl⟩ := hA
      have hf := hh _ .refl f a rfl
      have hs := spine_substSmt σ f hf
      simp only [substSmt, inoxOps]
      rw [chainB_spine (substSmt σ f), hs, ← chainB_spine]
    · by_cases hu : ∃ s T, t = .UConst s T
      · obtain ⟨s, T, rfl⟩ := hu
        rw [substSmt, not_moved hm s T rfl]
      · have hA' : ∀ f a, t ≠ .Apply f a := fun f a h => hA ⟨f, a, h⟩
        have hA'' : ∀ f a, substSmt σ t ≠ .Apply f a := fun f a h =>
          let ⟨x, y, hx, _⟩ := inv_apply (fun ⟨s, T, h', _⟩ => hu ⟨s, T, h'⟩) h; hA' x y hx
        rw [inox_special_of_ne hA', inox_special_of_ne hA'', ecB_subst fun s T h => hu ⟨s, T, h⟩]
  call t hh hm := by
    by_cases hA : ∃ f a, t = .Apply f a
    · obtain ⟨f, a, rfl⟩ := hA
      have hs := spine_substSmt σ f (hh _ .refl f a rfl)
      simp only [substSmt, inoxOps, hs]
    · by_cases hu : ∃ s T, t = .UConst s T
      · obtain ⟨s, T, rfl⟩ := hu
        rw [substSmt, not_moved hm s T rfl]
      · have hA' : ∀ f a, t ≠ .Apply f a := fun f a h => hA ⟨f, a, h⟩
        have hA'' : ∀ f a, substSmt σ t ≠ .Apply f a := fun f a h =>
          let ⟨x, y, hx, _⟩ := inv_apply (fun ⟨s, T, h', _⟩ => hu ⟨s, T, h'⟩) h; hA' x y hx
        rw [inox_call_of_ne hA', inox_call_of_ne hA'']
  headConst t h := by
    by_contra hn
    refine h fun f y hf => ?_
    simp only [inoxOps]
    rcases hsp : spine f with ⟨hd, k⟩
    rw [hsp] at hf
    simp only at hf
    subst hf
    cases hd
    case UConst s T => exact absurd ⟨s, T, rfl⟩ hn
    all_goals rfl

/-! ## The shape of the refinements of Inox's calls -/

section
variable {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders} {rank : native_String → Nat}

theorem truthOf_inox {x h f : SmtTerm} (ht : (inoxOps heads refs bnd).truthOf x = some (h, f)) :
    ∃ s r, refs s = some r ∧ h = freshenL (bnd x) [] (substSmt (argSubst r.1 x) r.2.1) ∧
      f = freshenL (bnd x) [] (substSmt (argSubst r.1 x) r.2.2) := by
  cases x
  case Apply g a =>
    rcases hsp : spine g with ⟨hd, k⟩
    simp only [inoxOps, hsp] at ht
    cases hd
    case UConst s T =>
      simp only at ht
      split at ht
      · cases hrs : refs s with
        | none => rw [hrs] at ht; cases ht
        | some r =>
          rw [hrs] at ht
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          exact ⟨s, r, hrs, rfl, rfl⟩
      · cases ht
    all_goals simp at ht
  all_goals (change none = _ at ht; cases ht)

theorem letFree_of_freshenL {ρ : native_String → native_String} {t : SmtTerm}
    (h : Sites.LetFree (freshenL ρ [] t)) : Sites.LetFree t :=
  (free_freshenL_iff (P := fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true)
    (fun env s => by simp [letVarOf_freshenL, letOf_freshenL]) [] t).mp h

theorem bindersOf_arg {t a : SmtTerm} (ha : a ∈ argsOf t) {q : native_String × SmtType} (hq : q ∈ bindersOf a) :
    q ∈ bindersOf t := by
  cases t <;> simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    first
    | (subst ha; simp [bindersOf, hq])
    | (rcases ha with rfl | rfl <;> simp [bindersOf, hq])
    | (rcases ha with rfl | rfl | rfl <;> simp [bindersOf, hq])

theorem bindersOf_scope {t b : SmtTerm} (hb : b ∈ scopeOf t) {q : native_String × SmtType} (hq : q ∈ bindersOf b) :
    q ∈ bindersOf t := by
  unfold scopeOf at hb
  split at hb <;> simp only [List.mem_singleton, List.not_mem_nil] at hb <;> subst hb <;> simp [bindersOf, hq]

theorem scopeOf_lt {t b : SmtTerm} (hb : b ∈ scopeOf t) : sizeOf b < sizeOf t := by
  unfold scopeOf at hb
  split at hb <;> simp only [List.mem_singleton, List.not_mem_nil] at hb <;> subst hb <;> simp

/-- A term whose binders are names of `N` has no `choice` with a name that `ρ` makes, where `ρ` makes none of `N`. -/
theorem choiceFree_of_binders {ρ : native_String → native_String} {N : native_String → Prop} (hN : ∀ y, ¬ N (ρ y)) :
    ∀ t : SmtTerm, (∀ q ∈ bindersOf t, N q.1) → ChoiceFree ρ t
  | t, h => by
    refine .mk (fun ⟨w, V, b, q, he, hq⟩ => ?_) (fun a ha => choiceFree_of_binders hN a fun q hq => h q (bindersOf_arg ha hq))
      (fun b hb => choiceFree_of_binders hN b fun q hq => h q (bindersOf_scope hb hq))
    subst he
    exact hN q (hq ▸ h (w, V) (by simp [bindersOf]))
termination_by t => sizeOf t
decreasing_by
  · exact argsOf_lt ha
  · exact scopeOf_lt hb

/-- The instances of the templates have no `choice` with a name that the renaming makes, where the binders of the
templates and of the arguments are names of `N`, which the renamings make none of. -/
theorem inox_choiceFree (N : native_String → Prop) (hN : ∀ x y, ¬ N (bnd x y))
    (hτ : ∀ s r, refs s = some r → ∀ τ, (τ = r.2.1 ∨ τ = r.2.2) → ∀ q ∈ bindersOf τ, N q.1)
    {x : SmtTerm} (ha : ∀ a ∈ (spineOf x).2, ∀ q ∈ bindersOf a, N q.1) :
    ∀ s r, refs s = some r → ∀ t, (t = r.2.1 ∨ t = r.2.2) → ChoiceFree (bnd x) (substSmt (argSubst r.1 x) t) := by
  intro s r hr t ht
  refine choiceFree_of_binders (hN x) _ fun q hq => ?_
  rcases bindersOf_substSmt hq with h | ⟨e, he, h⟩
  · exact hτ s r hr t ht q h
  · exact ha _ (mem_argSubst he) q h

/-- **The refinements of Inox's calls at the calls that the generator makes are tame, deep and keep their
quantifiers without calls**, where the templates are, with their parameters at safe places, and the arguments of
the calls are (`hargs`). -/
theorem inox_shape (hρ : ∀ t, Function.Injective (bnd t)) (hr : RefsOk heads refs rank)
    (htm : ∀ s r (σ : Subst), refs s = some r → (∀ e ∈ σ, (e.1, e.2.1) ∈ r.1) → ∀ t, (t = r.2.1 ∨ t = r.2.2) →
      Sites.TameS (inoxOps heads refs bnd) false t ∧ Sites.Deep t ∧ Sites.QFree (inoxOps heads refs bnd) t ∧ PSafe σ t)
    (hch : ∀ e₀ L x, Sites.DeclS (inoxOps heads refs bnd) e₀ L x → (inoxOps heads refs bnd).call x = true →
      ∀ s r, refs s = some r → ∀ t, (t = r.2.1 ∨ t = r.2.2) → ChoiceFree (bnd x) (substSmt (argSubst r.1 x) t))
    (hlets : ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) →
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f)
    (hargs : ∀ e₀ L x, Sites.DeclS (inoxOps heads refs bnd) e₀ L x → (inoxOps heads refs bnd).call x = true →
      ∀ a ∈ (spineOf x).2, ArgOk (inoxOps heads refs bnd) false a) :
    ∀ e₀ L x u, Sites.DeclS (inoxOps heads refs bnd) e₀ L x → Sites.TruthU (inoxOps heads refs bnd) x u →
      ¬ Free (fun s => (inoxOps heads refs bnd).call s = true) u →
        Sites.TameS (inoxOps heads refs bnd) false u ∧ Sites.DeepR u ∧ Sites.QFree (inoxOps heads refs bnd) u := by
  intro e₀ L x u hd ⟨h, f, ht, hu⟩ _
  have hlf := hlets x h f ht
  obtain ⟨s, r, hrs, rfl, rfl⟩ := truthOf_inox ht
  have hc := (truthOf_call (heads := heads) (refs := refs) (bnd := bnd) (t := x) (by rw [ht]; rfl)).2
  have hσ : ∀ s' T, substConst (argSubst r.1 x) s' T ≠ .UConst s' T →
      ArgOk (inoxOps heads refs bnd) false (substConst (argSubst r.1 x) s' T) := by
    intro s' T hn
    rcases substConst_cases (argSubst r.1 x) s' T with ⟨e, he, heq⟩ | heq
    · rw [heq]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      exact hargs e₀ L x hd hc _ (List.of_mem_zip hq).2
    · exact absurd heq hn
  have hkeys : ∀ e ∈ argSubst r.1 x, (e.1, e.2.1) ∈ r.1 := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact (List.of_mem_zip hq).1
  have key : ∀ t, (t = r.2.1 ∨ t = r.2.2) → Sites.LetFree (freshenL (bnd x) [] (substSmt (argSubst r.1 x) t)) →
      Sites.TameS (inoxOps heads refs bnd) false (freshenL (bnd x) [] (substSmt (argSubst r.1 x) t)) ∧
        Sites.DeepR (freshenL (bnd x) [] (substSmt (argSubst r.1 x) t)) ∧
        Sites.QFree (inoxOps heads refs bnd) (freshenL (bnd x) [] (substSmt (argSubst r.1 x) t)) := by
    intro t ht' hl
    obtain ⟨hT, hD, hQ, hP⟩ := htm s r _ hrs hkeys t ht'
    have hH : HeadsFixed (argSubst r.1 x) t := by
      rcases ht' with rfl | rfl
      · exact (hr.fixed s r _ hrs hkeys).1
      · exact (hr.fixed s r _ hrs hkeys).2
    have htame := tameAt_subst (inoxOps_opsSubst heads refs bnd _) hσ t true hT hP hH (letFree_of_freshenL hl)
      fun _ => rfl
    exact ⟨inoxOps_tameAt_freshenL (hρ x) renEnv_nil htame (hch e₀ L x hd hc s r hrs t ht'),
      .inl (deep_freshenL (deep_subst hσ hD hP)),
      (inoxOps_qFree_freshenL []).mpr (qFree_subst hσ hQ hP)⟩
  rcases hu with rfl | rfl
  · exact key _ (.inl rfl) hlf.1
  · exact key _ (.inr rfl) hlf.2

/-- **The fuel that the generator needs for a source of Inox, with refinements that call earlier functions**:
`fuelOk_inox` with the shape of the refinements from that of their templates (`inox_shape`). -/
theorem fuelOk_inox_tmpl (hρ : ∀ t, Function.Injective (bnd t))
    (hlets : ∀ t h f, (inoxOps heads refs bnd).truthOf t = some (h, f) →
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) h ∧
      Free (fun s => (letVarOf s).isSome = true ∨ (letOf s).isSome = true) f)
    (hR : Sites.LetsTame.ReplHyp (inoxOps heads refs bnd)) (hr : RefsOk heads refs rank)
    (htm : ∀ s r (σ : Subst), refs s = some r → (∀ e ∈ σ, (e.1, e.2.1) ∈ r.1) → ∀ t, (t = r.2.1 ∨ t = r.2.2) →
      Sites.TameS (inoxOps heads refs bnd) false t ∧ Sites.Deep t ∧ Sites.QFree (inoxOps heads refs bnd) t ∧ PSafe σ t)
    (N : native_String → Prop) (hN : ∀ x y, ¬ N (bnd x y))
    (hτ : ∀ s r, refs s = some r → ∀ τ, (τ = r.2.1 ∨ τ = r.2.2) → ∀ q ∈ bindersOf τ, N q.1)
    (hargs : ∀ e₀ L x, Sites.DeclS (inoxOps heads refs bnd) e₀ L x → (inoxOps heads refs bnd).call x = true →
      ∀ a ∈ (spineOf x).2, ArgOk (inoxOps heads refs bnd) false a ∧ ∀ q ∈ bindersOf a, N q.1)
    {e₀ : SmtTerm} (ht : Sites.TameS (inoxOps heads refs bnd) false e₀)
    (hq : Sites.QFree (inoxOps heads refs bnd) e₀) (hl : Sites.LetsOk (inoxOps heads refs bnd) e₀)
    {n : Nat} (hn : 3 * termSize e₀ + outCost (inoxOps heads refs bnd) ((refDecls refs rank).cost (inoxOps heads refs bnd)) e₀ < n) :
    Sites.FuelOk (inoxOps heads refs bnd) e₀ n :=
  fuelOk_inox hlets hR hr (inox_shape hρ hr htm
    (fun e₀ L x hd hc => inox_choiceFree N hN hτ fun a ha => ((hargs e₀ L x hd hc) a ha).2) hlets
    (fun e₀ L x hd hc a ha => (hargs e₀ L x hd hc a ha).1)) ht hq hl hn

end

end Inox.Rules.Coverage.Gen
