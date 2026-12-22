/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Quotient.Table

/-!
# A check that decides whether a program meets the conditions

`Decls.check` decides what the derivation of the assumption on quotients asks of a program and of
constraints, but for the laws: the bodies of the declared functions and the constraints have the
types that `J` gives them (`infer`), the sorts whose values are compared hold values that are, the
read functions are only used to read, and the invariants of the values that are built are answered.

What stays to prove is the laws of the equivalences, of the members and of the constructors
(`Decls.Laws`), which Stainless proves of the program, and the discipline of the function values.
`assumption_of_check` gives the assumption from these.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA resolveP)

section
variable (P : Program) (dc : Decls)

/-- The type arguments of the functions that are answered. -/
def Decls.A (f : Id) : Option (List Ty) := (dc.ans.find? fun p => p.1 == f).map (·.2)

/-- `e` has the type `U`, by the table of `σ`. -/
def Decls.has (σ : List Param) (Γ : List (Id × ST)) (e : Expr) (U : ST) : Bool :=
  match infer (dc.table P σ) Γ U.isRep e with
  | some T => coe (dc.table P σ) T U
  | none => false

/-- The body of a function has the declared type, unless it has it by a law. -/
def Decls.sigOk (s : Sig) : Bool :=
  (readB P s.f).isNone && (match dc.A s.f with | some θ => tysBeq s.θ θ | none => !s.law) &&
    (s.law || match lookup_fun (funs P) s.f with
      | .Ok (.FunDef _ xs params _ _ body) => s.Ts.length == params.length &&
          dc.has P (zip_params xs s.θ) (params.zip s.Ts) body s.U
      | _ => true)

/-- The interpretation of an uninterpreted function has the declared type. -/
def Decls.intOk (p : Id × List Ty × List ST × ST) : Bool :=
  tysBeq p.2.1 p.2.1 && (interps P).all fun
    | .Interpretation f θ params body => !(p.1 == f && tysBeq p.2.1 θ) ||
        (p.2.2.1.length == params.length && dc.has P [] (params.zip p.2.2.1) body p.2.2.2)

/-- The invariant of the constructor is answered at the type arguments. -/
def Decls.invOk (c : Id) (θ : List Ty) : Bool :=
  match lookup_ctor (ctors P) c with
  | .Ok (.Constructor _ s _) =>
    match lookup_sort (sorts P) s with
    | .Ok (.Sort _ _ (some i) _) =>
      match dc.A i with
      | some θ' => tysBeq (erase_all θ') θ
      | none => false
    | _ => true
  | _ => true

/-- The sorts whose values are compared hold values that are, and quotients one representation. -/
def Decls.ctorOk (c : Id) : Bool :=
  match lookup_ctor (ctors P) c with
  | .Ok (.Constructor _ s fs) =>
    (!dc.E true s || cmpA dc.E true (param_types fs)) &&
    (!dc.E false s || (sort_equality P c).isSome || cmpA dc.E false (param_types fs)) &&
    ((sort_equality P c).isNone || fs.length == 1)
  | _ => true

/-- The values of a sort that aren't compared are of types that the check accepts. -/
def Decls.dataOk (p : Id × List Ty) : Bool :=
  tysBeq p.2 p.2 && allCtors P p.1 fun c => match fieldTysB P c p.2 with
    | some ts => (sort_equality P c).isNone && ts.all (okB dc.E dc.data)
    | none => true

/-- The sorts that quantifiers range over have no invariant and fields of data. -/
def Decls.detOk (p : Id × List Ty) : Bool :=
  allCtors P p.1 fun c => match lookup_ctor (ctors P) c with
    | .Ok (.Constructor _ s fs) =>
      (match lookup_sort (sorts P) s with
        | .Ok (.Sort _ _ inv _) => inv.isNone
        | _ => true) && simpleA (param_types fs) &&
        match fieldTysB P c p.2 with
          | some ts => detBs (inList dc.det) ts
          | none => true
    | _ => true

/-- A function that is answered has a body of a declared type, on values of its parameters. -/
def Decls.ansOk (p : Id × List Ty) : Bool :=
  (readB P p.1).isNone && match lookup_fun (funs P) p.1 with
    | .Ok (.FunDef _ xs _ ptypes _ _) =>
      let ts := erase_all (subst_types (zip_params xs p.2) ptypes)
      xs.length == p.2.length && ts.all (okB dc.E dc.data) &&
        dc.sigs.any fun s => s.f == p.1 && tysBeq s.θ p.2 && !s.law && ST.sameL s.Ts (stA dc.E ts) &&
          s.U.plain
    | _ => false

/-- The program and the constraints `qs` on the variables `vars` meet the conditions. -/
def Decls.check (vars : List (Id × Ty)) (qs : List Expr) : Bool :=
  (dc.ans.isEmpty || (ctors P).any fun k => (sort_equality P (ctorId k)).isSome) &&
  dc.cmpS.all (dc.cmp.contains ·) && (ctors P).all (fun k => dc.ctorOk P (ctorId k)) &&
  dc.data.all (dc.dataOk P) && dc.det.all (dc.detOk P) && dc.sigs.all (dc.sigOk P) && dc.ints.all (dc.intOk P) &&
  dc.claws.all (fun p => dc.invOk P p.1 p.2.1) && dc.cons.all (fun p => dc.invOk P p.1 p.2) &&
  dc.ans.all (dc.ansOk P) && vars.all (fun p => okB dc.E dc.data (erase p.2)) &&
  qs.all fun q => isTruthy (infer (dc.table P [])
    (vars.map fun p => (p.1, stT dc.E (erase p.2))) false q)

/-- What a program that is checked must satisfy: the laws of the functions, of the constructors and
of the templates that are declared, and that the declared plain types are of representations. -/
structure Decls.Laws (O : Oracle) (Rep : Id → List Ty → Value → Prop) : Prop where
  funs : LawRel (dc.rules P O) O P Rep (SameTys O)
  funsDef : LawDef (dc.rules P O) O P Rep (SameTys O)
  ctors : CtorRel (dc.rules P O) O P Rep (SameTys O)
  ctorsDef : CtorDef (dc.rules P O) O P Rep (SameTys O)
  exps : ∀ {t Ts U}, (t, Ts, U) ∈ dc.exps → ExpLaw (dc.rules P O) O P Rep (SameTys O) t Ts U
  reps : ∀ {g θ T x y}, (g, θ, T) ∈ dc.reps → R (dc.rules P O) O P Rep (SameTys O) T x y →
    RepR O P Rep g θ x y

end

section
variable {P : Program} {dc : Decls} {O : Oracle}

theorem A_mem {f : Id} {θ : List Ty} (h : dc.A f = some θ) : (f, θ) ∈ dc.ans := by
  simp only [Decls.A, Option.map_eq_some_iff] at h
  obtain ⟨⟨g, η⟩, h, rfl⟩ := h
  have := List.find?_some h
  simp only [beq_iff_eq] at this
  subst this
  exact List.mem_of_find?_eq_some h

section
variable (hO : O.Sound)
include hO

theorem has_ok {xs : List Id} {θ : List Ty} {tys : List TypeBinding} {Γ : List (Id × ST)}
    {e : Expr} {U : ST} (hs : SameTys O tys (bind_types xs θ []))
    (h : dc.has P (zip_params xs θ) Γ e U = true) : J (dc.rules P O) O P tys Γ e U := by
  unfold Decls.has at h
  split at h
  · next hi =>
    have hK := table_sound (P := P) (dc := dc) hO hs
    exact coe_sound hK h (infer_sound hK _ _ _ hi)
  · cases h

theorem body_ok (h : ∀ s ∈ dc.sigs, dc.sigOk P s = true) {f : Id} {tys : List TypeBinding}
    {Ts : List ST} {U : ST} {g : Id} {tparams params : List Id} {ptypes : List Ty} {r : Ty}
    {body : Expr} (hB : (dc.rules P O).Body f tys Ts U)
    (hf : lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body)) :
    Ts.length = params.length ∧ J (dc.rules P O) O P tys (params.zip Ts) body U := by
  obtain ⟨s, hm, rfl, rfl, rfl, hl, hs⟩ := hB
  have := h s hm
  simp only [Decls.sigOk, hl, hf, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
  simp only [tparamsOf, hf] at hs
  exact ⟨this.2.1, has_ok hO hs this.2.2⟩

omit hO in
theorem lookup_interpretation_mem {f g : Id} {θ ts : List Ty} {params : List Id} {body : Expr} :
    ∀ {is : List Interpretation}, lookup_interpretation is f θ =
      .Ok (.Interpretation g ts params body) → .Interpretation f θ params body ∈ is
  | [], h => by simp [lookup_interpretation] at h
  | .Interpretation g' us ps b :: is, h => by
    simp only [lookup_interpretation] at h
    split at h
    · next e => cases h; rw [e.1, e.2]; exact .head _
    · exact .tail _ (lookup_interpretation_mem h)

theorem int_ok (h : ∀ p ∈ dc.ints, dc.intOk P p = true) {f : Id} {θ : List Ty}
    {Ts : List ST} {U : ST} {g : Id} {ts : List Ty} {params : List Id} {body : Expr}
    (hB : (dc.rules P O).Int f θ Ts U)
    (hf : lookup_interpretation (interps P) f θ = .Ok (.Interpretation g ts params body)) :
    Ts.length = params.length ∧ J (dc.rules P O) O P [] (params.zip Ts) body U := by
  have := h _ hB
  simp only [Decls.intOk, Bool.and_eq_true] at this
  obtain ⟨h1, h2⟩ := this
  have := List.all_eq_true.1 h2 _ (lookup_interpretation_mem hf)
  simp only [h1, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at this
  exact ⟨this.1, has_ok (xs := []) (θ := []) hO (.refl _) this.2⟩

theorem inv_ok {c : Id} {θ : List Ty} (h : dc.invOk P c θ = true) {k s : Id} {fs : List Param}
    {n : Id} {tparams : List Id} {i : Id} {eq : Option Id}
    (hk : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs))
    (hs : lookup_sort (sorts P) s = .Ok (.Sort n tparams (some i) eq)) :
    ∃ θ', dc.A i = some θ' ∧ tag O [] θ' = θ := by
  simp only [Decls.invOk, hk, hs] at h
  split at h
  · next θ' hA => exact ⟨θ', hA, by rw [tag, resolveAll_nil hO.toSoundRest, tysBeq_eq _ _ h]⟩
  · cases h

omit hO in
theorem inst_ok (h : ∀ s ∈ dc.sigs, dc.sigOk P s = true) {law : Bool} {f : Id} {θ : List Ty}
    {g : Id} {tparams params : List Id} {ptypes : List Ty} {r : Ty} {body : Expr}
    {tys : List TypeBinding} {Ts : List ST} {U : ST} (hA : dc.A f = some θ)
    (hf : lookup_fun (funs P) f = .Ok (.FunDef g tparams params ptypes r body))
    (hB : dc.Has P O law f tys Ts U) : SameTys O tys (bind_types tparams θ []) ∧
      dc.Has P O law f (bind_types tparams θ []) Ts U := by
  obtain ⟨s, hm, rfl, h1, h2, hl, hs⟩ := hB
  have := h s hm
  simp only [Decls.sigOk, hA, Bool.and_eq_true] at this
  cases tysBeq_eq _ _ this.1.2
  have e : tparamsOf P s.f = tparams := by simp [tparamsOf, hf]
  rw [e] at hs
  exact ⟨hs, s, hm, rfl, h1, h2, hl, e.symm ▸ .refl _⟩

/-- The program meets what is asked of its functions and constructors. -/
theorem checked_of_check {P0 : Program} (hT : O.TypingWF P0) {Rep : Id → List Ty → Value → Prop}
    (hB : ∀ {tys bs ps xs}, simpleA (resolveA tys (param_types ps)) = true →
      (∀ t ∈ resolveA tys (param_types ps), bndB dc.E dc.data (inList dc.det) t = true) →
      (O.WFC (.params_have_types P (.Env tys bs) xs ps) →
        O.params_have_types P (.Env tys bs) xs ps = true) →
      RL (dc.rules P O) O P Rep (SameTys O) (stA dc.E (resolveA tys (param_types ps))) xs xs)
    (hL : dc.Laws P O Rep)
    (h1 : ∀ s ∈ dc.sigs, dc.sigOk P s = true) (h2 : ∀ p ∈ dc.ints, dc.intOk P p = true)
    (h3 : ∀ p ∈ dc.claws, dc.invOk P p.1 p.2.1 = true)
    (h4 : ∀ p ∈ dc.cons, dc.invOk P p.1 p.2 = true) (h5 : ∀ p ∈ dc.ans, dc.ansOk P p = true) :
    Checked (dc.rules P O) O P Rep (SameTys O) dc.A where
  ok := {
    rept := hL.reps
    tag := fun h => h.tag hO _
    bind := fun h => h.bind hO _ _
    body := fun h hf => body_ok hO h1 h hf
    interp := fun h hf => ⟨(int_ok hO h2 h hf).1, (int_ok hO h2 h hf).2, .refl _⟩
    bnd := fun {tys Γ ps Ts tys' vs vs' xs} h ht _ => by
      have e := ht.all hO (param_types ps)
      simp only [Decls.rules, Intended.soundRest_resolve_all_eq hO.toSoundRest] at h e
      obtain ⟨h1, h2, rfl⟩ := h
      have q := sq_bound (P := P) (vs := sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vs))
        (vs' := sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] vs')) (xs := xs) h1 e
      exact ⟨⟨fun ⟨β, d⟩ => ⟨β, d.inv hT.rhs_sq q⟩,
        fun ⟨β, d⟩ => ⟨β, d.inv hT.rhs_sq (QEquiv.sq_equivalence.symm q)⟩⟩,
        hT.respecting _ _ q, hB h1 h2⟩
    ext := False.elim
    exp := hL.exps }
  refl := .refl
  eucl := .eucl
  lawRel := hL.funs
  lawDef := hL.funsDef
  ctorRel := hL.ctors
  ctorDef := hL.ctorsDef
  inv hc hk hs := by
    rcases hc with ⟨_, _, h⟩ | h
    · exact inv_ok hO (h3 _ h) hk hs
    · exact inv_ok hO (h4 _ h) hk hs
  noRead := by
    intro f sel hr
    rw [← readB_eq] at hr
    have no : ∀ law tys Ts U, ¬ dc.Has P O law f tys Ts U := by
      rintro law tys Ts U ⟨s, hm, rfl, -⟩
      have := h1 s hm
      simp [Decls.sigOk, hr] at this
    refine ⟨?_, fun tys Ts U => ⟨no _ _ _ _, no _ _ _ _⟩⟩
    cases hA : dc.A f with
    | none => rfl
    | some θ =>
      have := h5 _ (A_mem hA)
      simp [Decls.ansOk, hr] at this
  answered := by
    rintro f tys Ts U ⟨s, hm, rfl, -, -, hl, -⟩ hA
    have := h1 s hm
    simp [Decls.sigOk, hA, hl] at this
  inst hA hf := ⟨inst_ok h1 hA hf, inst_ok h1 hA hf⟩

end

theorem sortsCmp_ok (h1 : ∀ s ∈ dc.cmpS, dc.cmp.contains s = true)
    (h2 : ∀ k ∈ ctors P, dc.ctorOk P (ctorId k) = true) : SortsCmp dc.E P := by
  have key : ∀ {c c' s fields}, lookup_ctor (ctors P) c = .Ok (.Constructor c' s fields) →
      _ := fun {c c' s fields} hk => by
    obtain ⟨h3, h4⟩ := lookup_ctor_spec hk
    have := h2 _ h3
    rw [h4] at this
    simp only [Decls.ctorOk, hk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at this
    exact this
  cases P with
  | Program fs cs ss is eqm ft =>
  refine .of_ctors (fun s h => ?_) (fun b c c' s fields hk hb hq => ?_)
    fun c c' s fields f hk he => ?_
  · simp only [Decls.E, ite_true] at h
    simpa [Decls.E] using h1 s (by simpa using h)
  · obtain ⟨⟨h3, h4⟩, -⟩ := key hk
    cases b with
    | true => exact h3.resolve_left (by simp [hb])
    | false =>
      refine h4.resolve_left ?_
      rw [hq.resolve_left (by simp)]; simp [hb]
  · obtain ⟨-, h3⟩ := key hk
    rw [he] at h3
    simpa using h3

theorem dataOk_beq {p : Id × List Ty} (h : dc.dataOk P p = true) : tysBeq p.2 p.2 = true := by
  simp only [Decls.dataOk, Bool.and_eq_true] at h; exact h.1

theorem sortsOk_ok (h : ∀ p ∈ dc.data, dc.dataOk P p = true) :
    SortsOk dc.E P fun s ts => (s, ts) ∈ dc.data := by
  intro c s θ ts hc hW hf
  have h' := h _ hW
  simp only [Decls.dataOk, Bool.and_eq_true] at h'
  have := allCtors_ok h'.2 hc
  simp only [fieldTysB_eq, hf, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  exact ⟨this.1, fun t ht => okB_ok (List.all_eq_true.1 this.2 t ht)⟩

theorem detSorts_ok (h : ∀ p ∈ dc.det, dc.detOk P p = true) : DetSorts P (inList dc.det) := by
  intro s θ c k fs hm hk
  have hc : ctorSort P c = some s := by
    cases P; simp only [ctors] at hk; simp only [ctorSort, hk]
  have := allCtors_ok (h _ (inList_mem hm)) hc
  simp only [hk, Bool.and_eq_true] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨fun n xs inv eq hl => ?_, h2, fun ts hf => ?_⟩
  · simpa [hl] using h1
  · simpa [fieldTysB_eq, hf] using h3

/-- The assumption of the solver on a program with quotients that the check accepts, from the laws
that are declared and the discipline of its function values. -/
theorem assumption_of_check {P0 : Program} {Rep : Id → List Ty → Value → Prop}
    {vars : List (Id × Ty)} {qs : List Expr} (hc : dc.check P vars qs = true) (hO : O.Sound)
    (hT : O.TypingWF P0) (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
      Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true))
    (hD : dc.Laws P O Rep) (hR : ReadDiscipline dc.E (dc.rules P O) O P Rep (SameTys O)) :
    QuotientAssumption Rep O P (fieldShapes P) dc.A vars qs := by
  simp only [Decls.check, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c3'⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩ := hc
  refine quotientAssumption_of (D := dc.rules P O) (E := dc.E) (Te := SameTys O)
    (W := fun s ts => (s, ts) ∈ dc.data) hO hT hL hS hE hR (fun hn => ?_)
    (fun hQ => checked_of_check hO hT (fun h1 h2 h3 => rl_bound hO hT hL hS (sortsCmp_ok c1 c2)
      (sortsOk_ok c3) (detSorts_ok c3') rfl
      (fun c s θ ts hs hm h => by
        simp only [Decls.rules, ft_data hs hm (dataOk_beq (c3 _ hm)), fieldTysB_eq, h, Option.map_some]) hQ hR h2 h1 h3) hD c4 c5 c6 c7 c8) (sortsCmp_ok c1 c2) (sortsOk_ok c3) rfl
    (fun c s θ ts hs hm h => by
        simp only [Decls.rules, ft_data hs hm (dataOk_beq (c3 _ hm)), fieldTysB_eq, h, Option.map_some]) (fun _ _ h => h) ?_ (fun _ h => h) ?_ ?_ ?_
  · rcases Bool.or_eq_true _ _ ▸ c0 with h | h
    · funext f; simp [Decls.A, List.isEmpty_iff.1 h]
    · obtain ⟨k, -, h⟩ := List.any_eq_true.1 h
      obtain ⟨g, h⟩ := Option.isSome_iff_exists.1 h
      exact absurd ⟨_, g, h⟩ hn
  · intro c θ Ts hf T hm
    simp only [Decls.rules, Decls.ft] at hf
    split at hf
    · cases hf
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨ts, -, rfl⟩ := hf
    exact stA_plain ts T hm
  · intro f θ hA
    have := c8 _ (A_mem hA)
    simp only [Decls.ansOk, Bool.and_eq_true] at this
    obtain ⟨-, h⟩ := this
    split at h
    case h_2 => cases h
    next g xs params ptypes r body hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, s, hm, ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩ := h
    have e : erase_all (resolveA (bind_types xs θ []) ptypes) =
        erase_all (subst_types (zip_params xs θ) ptypes) := by
      rw [← QEquiv.erase_subst_resolveA _ hO.toSoundRest, env_subst_closed hO.toSoundRest]
    refine ⟨g, xs, params, ptypes, r, body, s.U, hf, h1, fun t ht => okB_ok (h2 t (e ▸ ht)),
      ⟨s, hm, h3, ?_, rfl, h5, ?_⟩, ST.plain_ok h7⟩
    · rw [e]; exact ST.sameL_eq h6
    · simp only [tparamsOf, hf]
      rw [tysBeq_eq _ _ h4]; exact .refl _
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    rw [QEquiv.resolveT_nil]
    exact okB_ok (c9 p hp)
  · intro q hq
    obtain ⟨T, hT, h⟩ := truthy_of (c10 q hq)
    refine ⟨T, h, ?_⟩
    have := infer_sound (table_sound (P := P) (dc := dc) (xs := []) (θ := []) hO (.refl _)) _ _ _ hT
    rwa [show (vars.map Prod.fst).zip ((vars.map Prod.snd).map fun t =>
      stT dc.E (erase (resolveT [] t))) = vars.map fun p => (p.1, stT dc.E (erase p.2)) by
        simp only [QEquiv.resolveT_nil, List.map_map, List.zip_map']; rfl]

end

end Inox.Quotient
