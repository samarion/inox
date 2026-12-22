/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Shapes
import Inox.Joined.FnTyErase
import Inox.Joined.Admissible
import Inox.Joined.GTCombine
import Inox.Joined.ClassLower

/-!
# Inox types the closures of lambdas

A closure whose lambda type checks (`tcE`), over captured values that the semantics checks at the
types that the lambda is checked with, is admissible (`admissible_lam`). Where the programs'
functions are partial, Inox gives such a closure its type without refinements in every environment
(`has_type_of_funPlain`): its results are values of type-checked closures, which are of the shape of
their type and of that type at the types of results that Inox types as `OfTy` does, whatever the
parameters are, but for sets, bags and maps, whose shapes don't tell the types they are stored with.
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Simplified (OfTy)

/-! ## The checks of captured values -/

theorem ctorTys_tcvTys {fn : Bool} {cs : List Constructor} {ss : List ADTSort} {s c : Id}
    {tps Fs : List Ty} (hF : ctorTys cs ss s tps c = some Fs)
    (hT : tcvTy fn ss (tcvSorts fn cs ss) (.ADTType s tps) = true) :
    tcvTys fn ss (tcvSorts fn cs ss) (erase_all Fs) = true := by
  unfold ctorTys at hF
  split at hF <;> try cases hF
  next c' s' fs s3 tparams inv eqf hc hs =>
  split at hF <;> cases hF
  next hl =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨rfl, -⟩ := hl
  simp only [tcvTy, Bool.and_eq_true, decide_eq_true_eq] at hT
  have := List.all_eq_true.mp (tcvSorts_fields fn cs ss _ hT.1.1) _ (lookup_ctor_mem' hc)
  simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
  refine tcvTys_erase (tcvTys_all.mpr fun T hm => ?_)
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hm
  exact tcvTy_tsubst (fun x u h => lookup_zip_tcvTy hT.2 h) _ (tcvTy_erase (this U hU))

theorem erased_mem : ∀ {Ts : List Ty}, erase_all Ts = Ts → ∀ {T : Ty}, T ∈ Ts → erase T = T
  | _ :: _, h, _, .head _ => by simp only [erase_all, List.cons.injEq] at h; exact h.1
  | _ :: _, h, _, .tail _ hm => by
    simp only [erase_all, List.cons.injEq] at h; exact erased_mem h.2 hm

theorem tpFrees_mem : ∀ {Ts : List Ty}, Inox.Local.tpFrees Ts = true → ∀ {T : Ty}, T ∈ Ts →
    Inox.Local.tpFree T = true
  | _ :: _, h, _, .head _ => by
    simp only [Inox.Local.tpFrees, Bool.and_eq_true] at h; exact h.1
  | _ :: _, h, _, .tail _ hm => by
    simp only [Inox.Local.tpFrees, Bool.and_eq_true] at h; exact tpFrees_mem h.2 hm

theorem values_check_of_tcvl {O O' : Oracle} {P : Program} {gt : List Instance} :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ x ∈ xs, ∀ T ∈ Ts, TCV O' P T x → value_checks O P gt T x = true) →
      TCVL O' P Ts xs → values_check O P gt Ts xs = true
  | [], _, _, h => by cases h; simp [values_check]
  | T :: Ts, _, ih, h => by
    cases h with
    | cons h hs =>
      simp only [values_check, Bool.and_eq_true]
      exact ⟨ih _ (.head _) T (.head _) h,
        values_check_of_tcvl (fun x hx U hU => ih x (.tail _ hx) U (.tail _ hU)) hs⟩

/-- The semantics checks a value of type-checked closures at its type without refinements, if this
keeps no sets, bags, maps or function values. -/
theorem value_checks_of_tcv {O O' : Oracle} {P : Program} {gt : List Instance} (v : Value) (T : Ty)
    (hE : erase T = T) (hT : tcvTy false (pSs P) (tcvSorts false (pCs P) (pSs P)) T = true)
    (h : TCV O' P T v) : value_checks O P gt T v = true := by
  cases h with
  | base h =>
    cases T <;> first
      | (unfold value_checks; simp only [base_value_eq]; exact h)
      | simp [baseV] at h
  | @tuple Ts xs h =>
    simp only [tcvTy] at hT
    simp only [erase, Ty.TupleType.injEq] at hE
    unfold value_checks
    exact values_check_of_tcvl (fun x hx T hm hs =>
      have := List.sizeOf_lt_of_mem hx
      value_checks_of_tcv x T (erased_mem hE hm) (tcvTys_all.mp hT T hm) hs) h
  | @adt s tps c t xs Fs hF h hta =>
    subst hta
    simp only [erase, Ty.ADTType.injEq, true_and] at hE
    have hFs := ctorTys_tcvTys hF hT
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    unfold value_checks
    simp only [field_types_eq]
    rw [show ctorTys cs ss s t c = some Fs from hF]
    simp only [hE, decide_true, Bool.true_and]
    exact values_check_of_tcvl (fun x hx T hm hs =>
      have := List.sizeOf_lt_of_mem hx
      value_checks_of_tcv x T (erased_mem (erase_all_erase_all Fs) hm)
        (tcvTys_all.mp hFs T hm) hs) h
  | refine => exact absurd hE (erase_ne_refine _ _ _ _)
  | _ => simp [tcvTy] at hT
termination_by sizeOf v

theorem value_types_of_tcvl {O O' : Oracle} {P : Program} {gt : List Instance} :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ x ∈ xs, ∀ T ∈ Ts, TCV O' P T x → value_type O P gt x = some T) →
      TCVL O' P Ts xs → value_types O P gt xs = some Ts
  | [], _, _, h => by cases h; simp [value_types]
  | T :: Ts, _, ih, h => by
    cases h with
    | cons h hs =>
      simp only [value_types, ih _ (.head _) T (.head _) h,
        value_types_of_tcvl (fun x hx U hU => ih x (.tail _ hx) U (.tail _ hU)) hs]

/-- The type that the semantics gives a value of type-checked closures of a type without
refinements that keeps no sets, bags, maps, function values or values of type parameters. -/
theorem value_type_of_tcv {O O' : Oracle} {P : Program} {gt : List Instance} (v : Value) (T : Ty)
    (hE : erase T = T) (hT : tcvTy false (pSs P) (tcvSorts false (pCs P) (pSs P)) T = true)
    (hF : Inox.Local.tpFree T = true) (h : TCV O' P T v) : value_type O P gt v = some T := by
  cases h with
  | base h =>
    cases T <;> cases v <;> simp only [baseV, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      <;> first
        | (cases hF; done)
        | (simp only [value_type]; done)
        | (obtain ⟨⟨rfl, rfl⟩, -⟩ := h; simp [value_type])
  | @tuple Ts xs h =>
    simp only [tcvTy] at hT
    simp only [erase, Ty.TupleType.injEq] at hE
    simp only [Inox.Local.tpFree] at hF
    simp only [value_type, value_types_of_tcvl (O := O) (gt := gt) (fun x hx T hm hs =>
      have := List.sizeOf_lt_of_mem hx
      value_type_of_tcv x T (erased_mem hE hm) (tcvTys_all.mp hT T hm) (tpFrees_mem hF hm)
        hs) h, map_tuple_type]
  | @adt s tps c t xs Fs hF h hta =>
    subst hta
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    replace hF : ctorTys cs ss s t c = some Fs := hF
    unfold ctorTys at hF
    split at hF <;> try cases hF
    next c' s' fs s3 tparams inv eqf hc hs =>
    split at hF <;> cases hF
    next hl =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨rfl, -⟩ := hl
    simp [value_type, ctor_sort, hc]
  | refine => exact absurd hE (erase_ne_refine _ _ _ _)
  | _ => simp [tcvTy] at hT
termination_by sizeOf v

/-- A type of values that a closure captures and that the semantics checks at the type
(`capOk_of_tcv`): it keeps no sets, bags, maps, function values or values of type parameters. -/
def capTyped (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  tcvTy false ss (tcvSorts false cs ss) (erase T) && Inox.Local.tpFree (erase T)

theorem capOk_of_tcv {O O' : Oracle} {P : Program} {gt : List Instance} {v : Value} {T : Ty}
    (hT : capTyped (pCs P) (pSs P) T = true) (h : TCV O' P (erase T) v) :
    value_type O P gt v = some (erase T) ∧ Inox.QEquiv.capOk O P gt v = true := by
  simp only [capTyped, Bool.and_eq_true] at hT
  have h1 := value_type_of_tcv (O := O) (gt := gt) v _ (erase_erase T) hT.1 hT.2 h
  refine ⟨h1, ?_⟩
  simp only [Inox.QEquiv.capOk, h1, erase_erase]
  exact value_checks_of_tcv v _ (erase_erase T) hT.1 h

/-! ## Admissible closures -/

theorem ibVarTy_append {x : Id} : ∀ {A B C : List (Id × Ty)},
    (x ∉ A.map Prod.fst → ibVarTy B x = ibVarTy C x) → ibVarTy (A ++ B) x = ibVarTy (A ++ C) x
  | [], _, _, h => h (by simp)
  | (y, T) :: A, B, C, h => by
    simp only [List.cons_append, ibVarTy]
    split
    · rfl
    · next hy => exact ibVarTy_append fun hx => h (by
        simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hy, hx⟩)

/-- A closure of a lambda whose body type checks with the consistent instances `gt`, in the context
`Γ` of the types of the captured values that it reads, which the semantics checks at these types,
is admissible. -/
theorem admissible_lam {O : Oracle} (hO : O.SoundRest) {P : Program} {ps : List Param} {b : Expr}
    {Ts : List Ty} {U : Ty} {tys : List TypeBinding} {vs : List Binding} {Γ : List Param}
    {gt : List Instance} {X : List Id} (hgt : instances_ok P gt gt = true)
    (hcl : lamClosedIn X ps b = true) (hpe : erase_all (param_types ps) = erase_all Ts)
    (hvs : ∀ x, occurs_free x (.Lambda ps b) = true → ∃ v t, lookup_var vs x = .Ok v ∧
      value_type O P gt v = some t ∧ ibVarTy (ctxL Γ) x = some t ∧
      Inox.QEquiv.capOk O P gt v = true)
    (hty : tcE (pCs P) (pSs P) (instL gt) []
      ((param_ids ps).zip (erase_all (param_types ps)) ++ ctxL Γ) b = some (erase U)) :
    admissible O P (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs)) = true := by
  obtain ⟨h1, h2⟩ := lamClosedIn_noTy hcl
  obtain ⟨C, hC⟩ : ∃ C, captured_ctx O P gt (.Lambda ps b) [] vs = some C := by
    cases hc : captured_ctx O P gt (.Lambda ps b) [] vs with
    | some C => exact ⟨C, rfl⟩
    | none =>
      obtain ⟨x, v, hx, -, hl, hvt⟩ := (Inox.QEquiv.cc_none_iff O P gt _ [] vs).mp hc
      obtain ⟨v', t, hl', hvt', -⟩ := hvs x hx
      rw [hl] at hl'; cases hl'
      rw [hvt] at hvt'; cases hvt'
  have hck : captured_check O P gt (.Lambda ps b) [] vs = true := by
    refine (Inox.QEquiv.ck_iff O P gt _ [] vs).mpr fun x v hx _ hl => ?_
    obtain ⟨v', t, hl', -, -, hok⟩ := hvs x hx
    rw [hl] at hl'; cases hl'; exact hok
  have hsub : erase_all (subst_types (env_subst O tys) (param_types ps)) =
      erase_all (param_types ps) := by
    rw [subst_types_map, esubsts_noTy _ (dsubsts_param_types h1), erase_all_map_erase]
  have hty' : type_of P gt (env_subst O tys) (append_params (zip_params (param_ids ps)
      (erase_all (param_types ps))) C) b = some (erase U) := by
    rw [← hty]
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    rw [Inox.QEquiv.type_of_ctx_congr _ gt hO (env_subst O tys) b _
      (append_params (zip_params (param_ids ps) (erase_all (param_types ps))) Γ) fun x hx => ?_]
    · rw [type_of_eq fs cs ss is eqs ft gt _ b (Nat.lt_succ_self _), ctxL_append, ctxL_zip,
        tcE_noTyParams _ h2]
      rfl
    · rw [ctx_type_eq, ctx_type_eq, ctxL_append, ctxL_append, ctxL_zip]
      refine ibVarTy_append fun hxp => ?_
      have hxp' : x ∉ param_ids ps := by
        rwa [List.map_fst_zip (by
          rw [Inox.Simplified.param_ids_length, erase_all_len, param_types_len])] at hxp
      have hfl : occurs_free x (.Lambda ps b) = true := by
        simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        refine .inr ⟨?_, hx⟩
        cases hm : mem_id x (param_ids ps)
        · rfl
        · exact absurd (Inox.Canon.mem_id_iff.mp hm) hxp'
      obtain ⟨v, t, hl, hvt, hΓ, -⟩ := hvs x hfl
      rw [← ctx_type_eq, Inox.QEquiv.cc_type O _ gt _ [] vs C hC x hfl rfl]
      simp only [hl, hvt, hΓ]
  unfold admissible
  simp only [decide_eq_true_eq]
  refine ⟨gt, ?_⟩
  simp only [hgt, Bool.true_and]
  simp only [erase, value_checks, value_type, hC, hsub, hty', hck]
  simp only [Bool.and_true]
  refine @decide_eq_true _ (Classical.propDecidable _) ?_
  rw [erase_all_erase_all, hpe, erase_all_erase_all]

/-- The values that a lambda may capture: values of the types of `capTyped`, and admissible function
values. -/
def CapVal (O : Oracle) (P : Program) (T : Ty) (a : Value) : Prop :=
  capTyped (pCs P) (pSs P) T = true ∧ TCV O P (erase T) a ∨
    isArrow T = true ∧ admissible O P T a = true

/-- The instances that the semantics accepts are of functions of the program. -/
theorem funsOk_of_ok {P : Program} {gt : List Instance} (h : instances_ok P gt gt = true) :
    FunsOk P gt := fun g tps ts u hm => by
  have hc := instances_ok_mem h _ hm
  cases P with
  | Program fs cs ss is eqs x =>
    simp only [instances_ok, Bool.and_true] at hc
    split at hc
    · next hl => exact ⟨_, hl⟩
    · cases hc

/-- The semantics checks a value of `CapVal` at its type, with some consistent instances. -/
theorem capVal_checks {O : Oracle} {P : Program} {T : Ty} {a : Value} (h : CapVal O P T a) :
    ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧ value_checks O P gt (erase T) a = true := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [capTyped, Bool.and_eq_true] at h1
    exact ⟨[], by simp [instances_ok], fun _ _ _ _ h => by simp at h,
      value_checks_of_tcv a _ (erase_erase T) h1.1 h2⟩
  · unfold admissible at h2
    simp only [decide_eq_true_eq] at h2
    obtain ⟨gt, h2⟩ := h2
    simp only [Bool.and_eq_true] at h2
    exact ⟨gt, h2.1, funsOk_of_ok h2.1, h2.2⟩

/-- A value of `CapVal` that the semantics checks at its type is of the type without refinements, as
the check of a closure that captures it asks. -/
theorem capVal_ok {O : Oracle} {P : Program} {gt : List Instance} {T : Ty} {a : Value}
    (h : CapVal O P T a) (hc : value_checks O P gt (erase T) a = true) :
    value_type O P gt a = some (erase T) ∧ Inox.QEquiv.capOk O P gt a = true := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact capOk_of_tcv h1 h2
  · obtain ⟨As, W, hE⟩ : ∃ As W, erase T = .FunctionType As W := by
      cases T <;> try (cases h1; done)
      all_goals exact ⟨_, _, by simp only [erase]; rfl⟩
    have hvt : value_type O P gt a = some (erase T) := by
      have hc' := hc
      rw [hE] at hc'
      cases a with
      | ClosureV ps b e =>
        obtain ⟨tys, vs⟩ := e
        unfold value_checks at hc'
        dsimp only at hc'
        split at hc'
        · next ft hft =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
          rw [hft, ← value_type_closure_erased hft, hc'.1, ← hE, erase_erase]
        · cases hc'
      | _ => simp [value_checks] at hc'
    refine ⟨hvt, ?_⟩
    simp only [Inox.QEquiv.capOk, hvt, erase_erase]
    exact hc

/-- A closure of a lambda whose body type checks with the consistent instances `gt`, in the context
`Γ` of the types of the captured values that it reads, which are values of `CapVal`, is admissible:
the instances that the semantics checks these values with are merged. -/
theorem admissible_lam_caps {O : Oracle} (hO : O.SoundRest) {P : Program} {ps : List Param}
    {b : Expr} {Ts : List Ty} {U : Ty} {tys : List TypeBinding} {vs : List Binding}
    {Γ : List Param} {gt : List Instance} {X : List Id} (hgt : instances_ok P gt gt = true)
    (hcl : lamClosedIn X ps b = true) (hpe : erase_all (param_types ps) = erase_all Ts)
    (hvs : ∀ x ∈ X, ∃ v T, lookup_var vs x = .Ok v ∧ ibVarTy (ctxL Γ) x = some (erase T) ∧
      CapVal O P T v)
    (hty : tcE (pCs P) (pSs P) (instL gt) []
      ((param_ids ps).zip (erase_all (param_types ps)) ++ ctxL Γ) b = some (erase U)) :
    admissible O P (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs)) = true := by
  choose v T h1 h2 h3 using hvs
  obtain ⟨gt2, hgt2, hf2, hc2⟩ := combine_checks (O := O) (P := P)
    (X.attach.map fun x : {x // x ∈ X} => (T x.1 x.2, v x.1 x.2)) fun p hp => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
      exact capVal_checks (h3 x.1 x.2)
  have hf := funsOk_of_ok hgt
  have hA := instAgree_shadow hgt hgt2 hf
  refine admissible_lam hO (instances_ok_append hgt hgt2 hf) hcl hpe (fun x hx => ?_)
    (tcE_mono (by rw [instL_append]; exact instAgree_append _ _) b _ _ hty)
  have hX := free_lam_closedIn hcl hx
  obtain ⟨h4, h5⟩ := capVal_ok (h3 x hX) (value_checks_mono hA _ _ (Nat.lt_succ_self _) _
    (hc2 _ (List.mem_map.mpr ⟨⟨x, hX⟩, List.mem_attach _ _, rfl⟩)))
  exact ⟨_, _, h1 x hX, h4, h2 x hX, h5⟩

/-! ## Their types -/

/-- The function values that Inox types are admissible. -/
theorem admissible_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {T : Ty} {v : Value} (hT : isArrow T = true)
    (h : O.has_type R.program (.Env [] vars) v T = true) :
    admissible O R.program T v = true := by
  cases T <;> simp [isArrow] at hT
  all_goals
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true] at h
      have ha := h.2.2
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_empty hO,
        hTW.admitted] at ha
      exact ha
    | _ => simp at h

/-- An admissible function value of a type of `fnTypedTy` is of the type without refinements, as
Inox types it, in every environment, where the functions of the input are partial. -/
theorem has_type_of_funPlain {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {Ts : List Ty} {U : Ty} {x : Value} (hP : R.total = false)
    (hT : fnTypedTy R.ctors R.sorts Ts U = true) (h : FunPlain O R (.FunctionType Ts U) x)
    (hadm : admissible O R.program (.FunctionType Ts U) x = true) (E : List Binding) :
    O.has_type R.program (.Env [] E) x (erase (.FunctionType Ts U)) = true := by
  simp only [fnTypedTy, Bool.and_eq_true] at hT
  obtain ⟨⟨hTs, hU⟩, hUs⟩ := hT
  obtain ⟨ps, b, e, rfl, hpe⟩ := funPlain_params hO.toSoundRest h
  have hadm' : admissible O R.program (O.resolve [] (erase (.FunctionType Ts U)))
      (.ClosureV ps b e) = true := by
    rw [Inox.Bridge.resolve_empty hO, admissible_of_erase (erase_erase _)]; exact hadm
  have hf := h.2
  simp only [erase] at hadm' hf ⊢
  have hE : erase_all (Intended.resolveA [] (erase_all Ts)) = erase_all Ts := by
    rw [QEquiv.resolveA_nil, erase_all_erase_all]
  have hmem : ∀ T ∈ erase_all Ts, tcvTy true R.sorts (tcvSorts true R.ctors R.sorts)
      (erase (Intended.resolveT [] T)) = true := fun T hm => by
    rw [QEquiv.resolveT_nil]; exact tcvTy_erase (tcvTys_all.mp hTs T hm)
  have hS : ∀ vs, openAns O (.have_shapes R.program (.Env [] E) vs (erase_all Ts)) = true →
      TCVL O R.program (erase_all Ts) vs := fun vs hv => by
    have := tcvl_of_shapes hTW (tenv := []) (fun x _ T hm hs =>
      tcv_of_typed hO hTW x [] T E (hmem T hm) (.inl (open_shape hTW hs))) hv
    rwa [hE] at this
  have hV : ∀ vs, openAns O (.have_types R.program (.Env [] E) vs (erase_all Ts)) = true →
      TCVL O R.program (erase_all Ts) vs := fun vs hv => by
    have := tcvl_of_types hTW (tenv := []) (fun x _ T hm hs =>
      tcv_of_typed hO hTW x [] T E (hmem T hm) (.inr (open_type hTW hs))) hv
    rwa [hE] at this
  have hr1 : ∀ r, TCV O R.program (erase U) r →
      O.Det (.has_shape R.program (.Env [] E) r (erase U)) true := fun r hr =>
    det_has_shape_of_tcv hO r [] (erase U) E
      (by rw [QEquiv.resolveT_nil, erase_erase]; exact hUs)
      (by rw [QEquiv.resolveT_nil, erase_erase]; exact hr)
  have hr2 : ∀ r, TCV O R.program (erase U) r →
      O.Det (.has_type R.program (.Env [] E) r (erase U)) true := fun r hr =>
    det_has_type_argE hO (ofTy_of_tcv (P := R.program) hr) hU
  have hfd : O.DetC QEquiv.SQ (.function_has_type R.program (.Env [] E) (.ClosureV ps b e)
      (erase_all Ts) (erase U)) true := by
    refine hTW.step fun qa hqa => ?_
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r
    by_cases ha : apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r
    · have hres : TCVL O R.program (erase_all Ts) vs → TCV O R.program (erase U) r := fun hv =>
        resAll_tcv hO hf hv qa hqa fuel r ha
      have h1 : (!qa (.have_shapes R.program (.Env [] E) vs (erase_all Ts)) ||
          qa (.has_shape R.program (.Env [] E) r (erase U))) = true := by
        cases hv : qa (.have_shapes R.program (.Env [] E) vs (erase_all Ts))
        · rfl
        · simpa using hqa.2 _ _ (hTW.detC_of_det (hr1 r (hres (hS vs (openAns_of hqa hv)))))
      have h2 : (!qa (.have_types R.program (.Env [] E) vs (erase_all Ts)) ||
          qa (.has_type R.program (.Env [] E) r (erase U))) = true := by
        cases hv : qa (.have_types R.program (.Env [] E) vs (erase_all Ts))
        · rfl
        · simpa using hqa.2 _ _ (hTW.detC_of_det (hr2 r (hres (hV vs (openAns_of hqa hv)))))
      simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO,
        Inox.Bridge.resolve_empty hO]
      rw [erase_all_erase_all, erase_erase]
      simp only [ha, decide_true, Bool.not_true, Bool.false_or, h1, h2, Bool.and_self]
    · simp [ha]
  exact hTW.up_has_type hO fun qa hqa => by
    simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by
      rw [hpe]; simp only [env_types]
      rw [Inox.Bridge.resolve_all_empty hO, erase_all_erase_all], hqa _ (hTW.detC _ _ hfd)⟩,
      hqa _ (Inox.Typing.function_terminates_of_partial hO
        (by simp [InputRead.program, Inox.Typing.PartialFns, hP])), by
      rw [hTW.admitted]; simpa only [env_types] using hadm'⟩

end Inox.Joined
