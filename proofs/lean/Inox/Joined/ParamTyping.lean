/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ArgLow
import Inox.Joined.Link
import Inox.Joined.ScopedTyping
import Inox.Joined.TcvOfTyped
import Inox.Joined.TypedOfTy
import Inox.Joined.TypingGraphTy

/-!
# Parameters whose typing the query decides

The refinements of the results of an uninterpreted function hold where the arguments are of the
types of the parameters. The query asks for that of the lowered arguments, by the typing symbols
of these types. For types of values without function values, sets or maps (`Link.decTy`), with
refinements anywhere in them, values of the type without its refinements that are lowered to one
SMT value are the same, so that a typing symbol that is `true` at the lowering of an argument says
that the argument is of the type.

- `trV_inj_plain`: values of plain types that are the same SMT value are the same.
- `noColl_decTy`: the values of the types keep no sets, bags or maps.
- `ofTy_of_typed`: the values that Inox types are of the type for `OfTy`.
- `low_hasV`: the lowerings have the SMT values of values of the sort of the type (`parSort`).
- `low_inj`: values that are lowered to one SMT value are the same.
- `param_typed`: where the typing symbol is `true`, the value is of the type.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy OfTys)
open Inox.Encoded (IsPrim)

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]

mutual
/-- Values of a type of `plainQField S` that are the same SMT values are the same. -/
theorem trV_inj_plain {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (v v' : Value) (T : Ty), plainQField S T = true → HasV D v T → HasV D v' T →
      trV D v = trV D v' → v = v'
  | v, v', T, hT, h1, h2, h => by
    cases T with
    | IntegerType => cases v <;> cases v' <;> simp_all [HasV, trV]
    | BooleanType => cases v <;> cases v' <;> simp_all [HasV, trV]
    | RealType =>
      cases v <;> cases v' <;> simp [HasV] at h1 h2
      obtain ⟨q, rfl, rfl⟩ := h1
      obtain ⟨q', rfl, rfl⟩ := h2
      have hq : q = q' := by simpa [trV, ratOf_num_den, SmtEval.native_rat_to_real] using h
      subst hq; rfl
    | StringType =>
      cases v <;> cases v' <;> simp [HasV] at h1 h2
      simp only [trV, Smtm.SmtValue.Seq.injEq] at h
      rw [pack_string_inj (fun c hc => (h1 c hc).1) (fun c hc => (h2 c hc).1) h]
    | BVType sg w =>
      cases v <;> cases v' <;> simp [HasV] at h1 h2
      simp only [trV] at h
      injection h with _ hx
      obtain ⟨rfl, rfl, -⟩ := h1
      obtain ⟨rfl, rfl, -⟩ := h2
      rw [hx]
    | ADTType s args =>
      cases args with
      | cons _ _ => simp [plainQField] at hT
      | nil =>
      cases v <;> simp [HasV] at h1
      cases v' <;> simp [HasV] at h2
      rename_i c tps vs c' tps' vs'
      obtain ⟨rfl, d, i, fs, hc, hd, hvs⟩ := h1
      obtain ⟨rfl, d', i', fs', hc', hd', hvs'⟩ := h2
      have hl := (hasVs_iff.mp hvs).length_eq
      have hl' := (hasVs_iff.mp hvs').length_eq
      simp only [List.length_map] at hl hl'
      obtain ⟨rfl, hm⟩ := (trV_adt_eq hD hc hc' hl hl').mp h
      rw [hc] at hc'
      cases hc'
      simp only [plainQField, List.contains_iff_mem] at hT
      have hp := List.all_eq_true.mp hS s hT
      simp only [plainData] at hp
      split at hp
      · next d0 hd0 =>
        obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
        have := data_eq_of_name hD.nodup (findCtor_spec hc).1 hd0m (hd.trans hd0n.symm)
        subst this
        have hcm := List.mem_of_getElem? (findCtor_spec hc).2
        have hfs := List.all_eq_true.mp (List.all_eq_true.mp hp _ hcm)
        rw [trVs_inj_plain hD hS vs vs' (fs.map Prod.snd)
          (fun T hT => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
            exact hfs f hf) hvs hvs' hm]
      · cases hp
    | TupleType Ts =>
      cases v <;> simp [HasV] at h1
      cases v' <;> simp [HasV] at h2
      rename_i vs vs'
      obtain ⟨⟨-, hd⟩, hvs⟩ := h1
      obtain ⟨-, hvs'⟩ := h2
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
      have hf := hasVs_iff.mp hvs
      have hf' := hasVs_iff.mp hvs'
      rw [trV_tuple hD hd hf, trV_tuple hD hd hf'] at h
      have hm := (applyVs_inj _ _ _ _ (by simp [hf.length_eq, hf'.length_eq]) h).2
      simp only [plainQField] at hT
      rw [trVs_inj_plain hD hS vs vs' Ts (plainQFields_iff.mp hT) hvs hvs' hm]
    | _ => simp [plainQField] at hT
/-- `trV_inj_plain` of lists. -/
theorem trVs_inj_plain {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (vs vs' : List Value) (Ts : List Ty), (∀ T ∈ Ts, plainQField S T = true) →
      HasVs D vs Ts → HasVs D vs' Ts → vs.map (trV D) = vs'.map (trV D) → vs = vs'
  | [], [], _, _, _, _, _ => rfl
  | v :: vs, v' :: vs', T :: Ts, hT, h1, h2, h => by
    simp only [HasVs] at h1 h2
    simp only [List.map_cons, List.cons.injEq] at h
    rw [trV_inj_plain hD hS v v' T (hT T (by simp)) h1.1 h2.1 h.1,
      trVs_inj_plain hD hS vs vs' Ts (fun U hU => hT U (by simp [hU])) h1.2 h2.2 h.2]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h1, _, _ => by simp [HasVs] at h1
end

theorem trVs_map_congr {D : List Data} {vs ws : List Value} (h : vs.map (trV D) = ws.map (trV D)) :
    ∀ f, trVs D f vs = trVs D f ws := by
  induction vs generalizing ws with
  | nil => cases ws <;> simp_all
  | cons v vs ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.map_cons, List.cons.injEq] at h
      intro f
      simp only [trVs, h.1, ih h.2]

theorem trV_adt_congr {D : List Data} {c : Id} {t t' : List Ty} {vs ws : List Value}
    (h : vs.map (trV D) = ws.map (trV D)) : trV D (.ADTV c t vs) = trV D (.ADTV c t' ws) := by
  simp only [trV, trVs_map_congr h]

theorem trV_tuple_congr {D : List Data} {vs ws : List Value}
    (h : vs.map (trV D) = ws.map (trV D)) : trV D (.TupleV vs) = trV D (.TupleV ws) := by
  simp only [trV, trVl_eq, h, trVs_map_congr h]

theorem cloFree_tuple {vs : List Value} (h : CloFree (.TupleV vs)) : ∀ x ∈ vs, CloFree x := by
  cases h with
  | prim hp => simp [IsPrim] at hp
  | tuple h => exact h

theorem cloFree_adt {c : Id} {tps : List Ty} {vs : List Value}
    (h : CloFree (.ADTV c tps vs)) : ∀ x ∈ vs, CloFree x := by
  cases h with
  | prim hp => simp [IsPrim] at hp
  | adt h => exact h

theorem not_cloFree_closure {ps : List Param} {b : Expr} {e : Env} :
    ¬ CloFree (.ClosureV ps b e) := fun h => by
  cases h with
  | prim hp => simp [IsPrim] at hp

mutual
/-- A value without function values has one lowering up to the type arguments of the values of
datatypes, whatever the codes: one SMT value and one normal form. -/
theorem vr_cloFree {D : List Data} {K : CMap} {C C' : Codes} : ∀ {v a b : Value},
    CloFree v → VR K C v a → VR K C' v b → trV D a = trV D b ∧ canonD a = canonD b
  | _, _, _, _, .prim h, h2 => by
    obtain rfl := vr_prim h2 h
    exact ⟨rfl, rfl⟩
  | _, _, _, hv, .adt hc hs, .adt hc' hs' => by
    rw [hc] at hc'
    cases hc'
    obtain ⟨h1, h2⟩ := vrs_cloFree (D := D) (cloFree_adt hv) hs hs'
    exact ⟨trV_adt_congr h1, by simp only [canonD, h2]⟩
  | _, _, _, _, .adt _ _, .prim h => by simp [IsPrim] at h
  | _, _, _, hv, .tuple hs, .tuple hs' => by
    obtain ⟨h1, h2⟩ := vrs_cloFree (D := D) (cloFree_tuple hv) hs hs'
    exact ⟨trV_tuple_congr h1, by simp only [canonD, h2]⟩
  | _, _, _, _, .tuple _, .prim h => by simp [IsPrim] at h
  | _, _, _, hv, .code _ _, _ => absurd hv not_cloFree_closure
  | _, _, _, hv, .prop _ _ _ _, _ => by
    cases hv with
    | prim h => simp [IsPrim] at h
/-- `vr_cloFree` position by position. -/
theorem vrs_cloFree {D : List Data} {K : CMap} {C C' : Codes} :
    ∀ {vs as bs : List Value}, (∀ v ∈ vs, CloFree v) → VRs K C vs as → VRs K C' vs bs →
      as.map (trV D) = bs.map (trV D) ∧ canonDs as = canonDs bs
  | [], _, _, _, .nil, .nil => ⟨rfl, rfl⟩
  | v :: vs, _, _, hv, .cons h hs, .cons h' hs' => by
    obtain ⟨h1, h2⟩ := vr_cloFree (D := D) (hv v List.mem_cons_self) h h'
    obtain ⟨h3, h4⟩ := vrs_cloFree (D := D) (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hs hs'
    exact ⟨by simp only [List.map_cons, h1, h3], by simp only [canonDs, h2, h4]⟩
end

/-- The kinds of the fields of the plain sorts `S`: integers, Booleans and values of `S`. -/
def plK (S : List Id) : LK → Bool
  | .int | .bool => true
  | .data s => S.contains s
  | _ => false

/-- The fields of the constructors of the plain sorts `S` are of the kinds of `plK`. -/
def PlCtors (S : List Id) (T : Id → Option (Id × List Ty × List LK)) : Prop :=
  ∀ c s tps ks, T c = some (s, tps, ks) → S.contains s = true → ks.all (plK S) = true

mutual
/-- A value of a kind of `plK` is lowered to itself up to the names of the constructors. -/
theorem vr_of_plK {S : List Id} {K : CMap} {C : Codes} {CT : DCodes} (hP : PlCtors S K.kinds) :
    ∀ {v v' : Value} {k : LK}, plK S k = true → VK K C k v v' CT → VR K C v v'
  | v, v', .int, _, h => by
    simp only [VK] at h; obtain ⟨⟨_, rfl⟩, rfl⟩ := h; exact .prim rfl
  | v, v', .bool, _, h => by
    simp only [VK] at h; obtain ⟨⟨_, rfl⟩, rfl⟩ := h; exact .prim rfl
  | .ADTV c tps vs, v', .data s, hs, h => by
    simp only [plK] at hs
    cases vk_data.mp h with
    | mk hc hk hr => exact .adt hc (vrs_of_plK hP (hP _ _ _ _ hk hs) hr)
  | .IntV _, _, .data _, _, h | .BoolV _, _, .data _, _, h | .UnitV, _, .data _, _, h
  | .CharV _, _, .data _, _, h | .RealV _ _, _, .data _, _, h | .StringV _, _, .data _, _, h
  | .BVV _ _ _, _, .data _, _, h | .FPV _ _ _, _, .data _, _, h
  | .RoundingModeV _, _, .data _, _, h | .GenericV _ _, _, .data _, _, h
  | .ClosureV _ _ _, _, .data _, _, h | .TupleV _, _, .data _, _, h | .SetV _ _, _, .data _, _, h
  | .BagV _ _, _, .data _, _, h | .MapV _ _ _ _, _, .data _, _, h
  | .PropV _ _, _, .data _, _, h => by cases vk_data.mp h
/-- `vr_of_plK` position by position. -/
theorem vrs_of_plK {S : List Id} {K : CMap} {C : Codes} {CT : DCodes} (hP : PlCtors S K.kinds) :
    ∀ {vs vs' : List Value} {ks : List LK}, ks.all (plK S) = true →
      Rels (fun k v v' => VK K C k v v' CT) ks vs vs' → VRs K C vs vs'
  | [], [], [], _, _ => .nil
  | _ :: _, _ :: _, _ :: _, hk, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    exact .cons (vr_of_plK hP hk.1 h.1) (vrs_of_plK hP hk.2 h.2)
  | [], [], _ :: _, _, h | [], _ :: _, [], _, h | [], _ :: _, _ :: _, _, h | _ :: _, [], [], _, h
  | _ :: _, [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => h.elim
end

theorem valK_baseTy {τ : List (Id × Id)} {ds : Id → Bool} : ∀ T : Ty,
    valK τ ds (baseTy T) = valK τ ds T
  | .RefinementType _ T _ => by simp only [baseTy, valK]; exact valK_baseTy T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ => rfl

theorem argL_baseTy {S : List Id} {A : Id → List Ty} {τ : List (Id × Id)} {ds : Id → Bool}
    {fo : Ty → Bool} : ∀ {T : Ty},
    argL S A τ ds fo T = true → argL S A τ ds fo (baseTy T) = true
  | .RefinementType _ T _, h => by
    simp only [argL] at h; simp only [baseTy]; exact argL_baseTy h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .ADTType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => h

/-- The kind of the type of a field of a plain sort is one of `plK`. -/
theorem plainField_plK {S : List Id} {A : Id → List Ty} : ∀ T : Ty, plainField S A T = true →
    plK S (fieldKindOfTy T) = true
  | .RefinementType _ T _, h => by
    simp only [plainField] at h; simp only [fieldKindOfTy]; exact plainField_plK T h
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .ADTType s _, h => by
    simp only [plainField, Bool.and_eq_true] at h; simp only [fieldKindOfTy, plK, h.1]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [plainField] at h

/-- The constructors of the plain sorts have fields of the kinds of `plK`. -/
theorem plCtors_plain {S : List Id} {L : Link} {R : InputRead}
    (hS : S.all (plainSort R.ctors R.sorts S (L.instTargs R)) = true) :
    PlCtors S (L.sig R).kinds := by
  intro c s tps ks hc hs
  obtain ⟨fs, c0, hl, rfl, rfl⟩ : ∃ fs c0, lookup_ctor R.ctors c = .Ok (.Constructor c0 s fs) ∧
      tps = L.instTargs R s ∧ ks = (L.instFields R s fs).map (L.fieldKind R) := by
    revert hc
    simp only [Link.sig]
    split
    · intro hc
      cases hc
      exact ⟨_, _, by assumption, rfl, rfl⟩
    · intro hc
      cases hc
  obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hl
  cases hk
  obtain ⟨tparams, inv, eq, hls, hlen, herase, hcs⟩ :=
    plainSort_spec (List.all_eq_true.mp hS s (List.contains_iff_mem.mp hs))
  have hfs := hcs _ _ _ hmem rfl
  simp only [List.all_eq_true] at hfs
  rw [instFields_eq, instFieldsA_of hls,
    fieldKinds_nfn L R (fun f T hm => nfn_of_plainField (hfs (.Param f T) hm))]
  simp only [List.all_map, List.all_eq_true, Function.comp_apply]
  exact fun ⟨f, T⟩ hm => plainField_plK _ (hfs (.Param f T) hm)

section Args
variable {τ : List (Id × Id)} {ds : Id → Bool} {fo : Ty → Bool} {S : List Id}
  {cs : List Constructor} {ss : List ADTSort}

mutual
/-- The values of a type of `argL` whose values keep no sets or maps have none in them. -/
theorem noColl_decTy {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) {E : List Id} :
    ∀ (T : Ty), argL S A τ ds fo T = true → tcvTy ss E (erase T) = true →
      ∀ {v : Value}, OfTy cs ss T v → NoColl v
  | .RefinementType _ T _, h, ht, v, hv => by
    simp only [argL] at h
    rw [erase_refinement] at ht
    cases hv with
    | refine hv => exact noColl_decTy hS T h ht hv
  | .ADTType s Us, h, _, v, hv =>
    noColl_of_cloFree (cloFree_plain hS hv (by simpa only [plainField, argL] using h))
  | .TupleType Ts, h, ht, v, hv => by
    simp only [argL] at h
    simp only [erase, tcvTy] at ht
    cases hv with
    | tuple hv =>
      simp only [NoColl]
      exact noColls_iff.mpr (noColls_decTy hS Ts h ht (forall_of_ofTys hv))
  | .SigmaType ps U, h, ht, v, hv => by
    obtain ⟨vs, rfl⟩ : ∃ vs, v = .TupleV vs := by cases hv; exact ⟨_, rfl⟩
    rw [erase_sigma, tcvTy] at ht
    simp only [NoColl]
    exact noColls_iff.mpr (noColls_decTy hS _ (argL_sigma h) ht (ofTy_sigma.mp hv))
  | .IntegerType, _, _, v, hv | .BooleanType, _, _, v, hv | .UnitType, _, _, v, hv
  | .CharType, _, _, v, hv | .RealType, _, _, v, hv | .StringType, _, _, v, hv
  | .FPType _ _, _, _, v, hv | .RoundingModeType, _, _, v, hv | .BVType _ _, _, _, v, hv
  | .TypeParameter _, _, _, v, hv => by cases hv; exact trivial
  | .SetType _, _, ht, _, _ | .MapType _ _, _, ht, _, _ => by simp [erase, tcvTy] at ht
  | .BagType _, h, _, _, _ | .FunctionType _ _, h, _, _, _ | .PropType, h, _, _, _
  | .PiType _ _, h, _, _, _ => by simp [argL] at h
termination_by T => 2 * sizeOf T
decreasing_by all_goals argL_dec
/-- `noColl_decTy` position by position. -/
theorem noColls_decTy {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) {E : List Id} :
    ∀ (Ts : List Ty), argLs S A τ ds fo Ts = true → tcvTys ss E (erase_all Ts) = true →
      ∀ {vs : List Value}, List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts → ∀ v ∈ vs, NoColl v
  | [], _, _, _, .nil => by simp
  | T :: Ts, h, ht, _, .cons h1 hr => by
    simp only [argLs, Bool.and_eq_true] at h
    simp only [erase_all, tcvTys, Bool.and_eq_true] at ht
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact noColl_decTy hS T h.1 ht.1 h1
    · exact noColls_decTy hS Ts h.2 ht.2 hr v hv
termination_by Ts => 2 * sizeOf Ts - 1
decreasing_by all_goals argL_dec
end

/-- The values that Inox types, at a type whose values keep no sets or maps, are of it for
`OfTy`. -/
theorem ofTy_of_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {vars : List Binding} {T : Ty} (hT : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
    {v : Value} (h : O.has_type P (.Env [] vars) v T = true) : OfTy (pCs P) (pSs P) T v := by
  have hd := hTW.true_detC (.has_type P (.Env [] vars) v T) (by simp [Question.IsExt]) h
  have ho : openAns O (.has_type P (.Env [] vars) v T) = true := by
    simp only [openAns, decide_eq_true_eq]
    intro hf
    cases hTW.detC_functional hd hf
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have := tcv_of_typed hO hTW v [] T vars (by rw [QEquiv.resolveT_nil]; exact hT)
    (open_type hTW ho)
  rw [QEquiv.resolveT_nil] at this
  exact ofTy_of_tcv this

mutual
/-- The lowering of a value of the type `T` has the SMT value of one that is of the sort `parSort` of
the type, whose values that are the same SMT value are the same. -/
theorem low_hasV {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) {D : List Data}
    {Q : List Id} (hQ : Q.all (plainData D Q) = true) {M : List (Ty × Id)} {K : CMap}
    (hM : dataMapOk cs ss K D M = true) (hP : PlCtors S K.kinds) {C : Codes} {CT : DCodes} :
    ∀ (T : Ty) {B : Ty}, argL S A τ ds fo T = true → parSort D Q M τ T = some B →
      ∀ {v v' : Value}, OfTy cs ss T v → VK K C (valK τ ds T) v v' CT →
        (∃ w, trV D w = trV D v' ∧ canonD w = canonD v' ∧ HasV D w B) ∧ FragTy D B ∧
          plainQField Q B = true
  | .RefinementType _ T _, B, h, hB, v, v', hv, hk => by
    simp only [argL] at h
    simp only [parSort] at hB
    simp only [valK] at hk
    cases hv with
    | refine hv => exact low_hasV hS hQ hM hP T h hB hv hk
  | .TupleType Ts, B, h, hB, v, v', hv, hk => by
    simp only [argL] at h
    simp only [parSort] at hB
    simp only [valK] at hk
    split at hB
    · next As hAs =>
      split at hB
      · next hf =>
        cases hB
        cases hv with
        | tuple hv =>
          obtain ⟨vs', rfl, hks⟩ := vk_tuple_inv hk
          obtain ⟨⟨ws, h0, hw, h1⟩, h2, h3⟩ := lows_hasV hS hQ hM hP Ts h hAs (forall_of_ofTys hv) hks
          have hF : FragTy D (.TupleType As) := by simp only [FragTy]; exact ⟨h2, hf⟩
          exact ⟨⟨.TupleV ws, trV_tuple_congr h0, by simp only [canonD, hw],
            by simp only [HasV]; exact ⟨hF, h1⟩⟩, hF, by simpa only [plainQField] using h3⟩
      · cases hB
    · cases hB
  | .SigmaType ps U, B, h, hB, v, v', hv, hk => by
    have hB := parSort_sigma hB
    simp only [parSort] at hB
    rw [valK_sigma] at hk
    split at hB
    · next As hAs =>
      split at hB
      · next hf =>
        cases hB
        obtain ⟨vs, rfl⟩ : ∃ vs, v = .TupleV vs := by cases hv; exact ⟨_, rfl⟩
        obtain ⟨vs', rfl, hks⟩ := vk_tuple_inv hk
        obtain ⟨⟨ws, h0, hw, h1⟩, h2, h3⟩ :=
          lows_hasV hS hQ hM hP _ (argL_sigma h) hAs (ofTy_sigma.mp hv) hks
        have hF : FragTy D (.TupleType As) := by simp only [FragTy]; exact ⟨h2, hf⟩
        exact ⟨⟨.TupleV ws, trV_tuple_congr h0, by simp only [canonD, hw],
          by simp only [HasV]; exact ⟨hF, h1⟩⟩, hF, by simpa only [plainQField] using h3⟩
      · cases hB
    · cases hB
  | .ADTType s Us, B, h, hB, v, v', hv, hk => by
    simp only [parSort] at hB
    split at hB
    · next U s' hf =>
      split at hB
      · next hs =>
        cases hB
        have hU := List.find?_some hf
        have hft : fieldTyOk M (.ADTType s Us) (.ADTType s' []) = true := by
          simp only [fieldTyOk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact ⟨_, List.mem_of_find?_eq_some hf, hU, rfl⟩
        simp only [valK] at hk
        have hvr : VR K C v v' := vr_of_plK hP
          (by
            have h' := h
            simp only [argL, Bool.and_eq_true] at h'
            simpa only [plK] using h'.1) hk
        have hcf := cloFree_plain hS hv (by simpa only [plainField, argL] using h)
        obtain ⟨h1, h2⟩ := lower_ty (C := fun _ => some fun _ => True) (cd := fun _ => 0) hM
          (fun v => ⟨_, rfl, trivial⟩) hv hft
        obtain ⟨e, hvr'⟩ := vr_cloFree (D := D) hcf hvr h1
        refine ⟨⟨_, e.symm, hvr'.symm, h2⟩, ?_, by simpa only [plainQField] using hs⟩
        have := List.all_eq_true.mp hQ s' (by simpa using hs)
        simp only [plainData] at this
        simp only [FragTy]
        split at this
        · next hd => simp [hd]
        · cases this
      · cases hB
    · cases hB
  | .TypeParameter a, B, h, hB, v, v', hv, hk => by
    simp only [parSort] at hB
    split at hB
    · next c hc =>
      split at hB
      · next d i fs hd =>
        split at hB
        · next hw =>
          cases hB
          simp only [Bool.and_eq_true] at hw
          simp only [valK, hc, VK] at hk
          obtain ⟨i, tps, rfl, rfl⟩ := hk
          have hV := wrapOk_hasV hw.1 i
          refine ⟨⟨.ADTV c [] [.IntV i], trV_adt_congr rfl, by simp only [canonD], hV⟩, ?_, by
            simpa only [plainQField] using hw.2⟩
          · have := List.all_eq_true.mp hQ d.name (by simpa using hw.2)
            simp only [plainData] at this
            simp only [FragTy]
            split at this
            · next hd => simp [hd]
            · cases this
        · cases hB
      · cases hB
    · cases hB
  | .IntegerType, B, _, hB, v, v', hv, hk => by
    simp only [parSort, scalarSort, plainQField, ite_true, Option.some.injEq] at hB
    subst hB; cases hv; obtain ⟨-, rfl⟩ := hk; exact ⟨⟨_, rfl, rfl, trivial⟩, trivial, rfl⟩
  | .BooleanType, B, _, hB, v, v', hv, hk => by
    simp only [parSort, scalarSort, plainQField, ite_true, Option.some.injEq] at hB
    subst hB; cases hv; obtain ⟨-, rfl⟩ := hk; exact ⟨⟨_, rfl, rfl, trivial⟩, trivial, rfl⟩
  | .RealType, B, _, hB, v, v', hv, hk => by
    simp only [parSort, scalarSort, plainQField, ite_true, Option.some.injEq] at hB
    subst hB; cases hv with | real h => obtain ⟨-, rfl⟩ := hk; exact ⟨⟨_, rfl, rfl, h⟩, trivial, rfl⟩
  | .StringType, B, _, hB, v, v', hv, hk => by
    simp only [parSort, scalarSort, plainQField, ite_true, Option.some.injEq] at hB
    subst hB; cases hv with | str h => obtain ⟨-, rfl⟩ := hk; exact ⟨⟨_, rfl, rfl, h⟩, trivial, rfl⟩
  | .UnitType, _, _, hB, _, _, _, _ => by simp [parSort, scalarSort] at hB
  | .BVType sg w, B, _, hB, v, v', hv, hk => by
    cases hv with
    | bv h =>
    simp only [parSort, scalarSort, plainQField, h.1, decide_true, ite_true,
      Option.some.injEq] at hB
    subst hB
    obtain rfl : v' = .BVV false w _ := by
      cases sg
      · exact hk.2
      · obtain ⟨_, he, rfl, -⟩ := hk; cases he; rfl
    exact ⟨⟨_, rfl, rfl, rfl, rfl, h⟩, h.1, by simp [plainQField, h.1]⟩
  | .CharType, B, _, hB, v, v', hv, hk => by
    cases hv with
    | char h =>
    simp only [parSort, scalarSort, plainQField, show decide ((0 : Int) < 16) = true from rfl,
      ite_true, Option.some.injEq] at hB
    subst hB
    obtain ⟨_, he, rfl, -⟩ := hk
    cases he
    exact ⟨⟨_, rfl, rfl, rfl, rfl, by decide, h.1, h.2⟩, by simp [FragTy], rfl⟩
  | .FPType e s, B, _, hB, v, v', hv, hk => by
    cases hv with
    | fp h hc hw =>
    have hp : 0 < e + s := by omega
    simp only [parSort, scalarSort, hp, plainQField, decide_true, ite_true,
      Option.some.injEq] at hB
    subst hB
    obtain ⟨_, he, rfl, -⟩ := hk
    cases he
    exact ⟨⟨_, rfl, rfl, rfl, rfl, hp, h⟩, hp, by simp [plainQField, hp]⟩
  | .RoundingModeType, B, _, hB, v, v', hv, hk => by
    simp only [parSort, scalarSort, plainQField, show decide ((0 : Int) < 3) = true from rfl,
      ite_true, Option.some.injEq] at hB
    subst hB
    obtain ⟨m, he, rfl⟩ := hk
    have h : 0 ≤ rmCode m ∧ rmCode m < 2 ^ (3 : Int).toNat := by cases m <;> decide
    exact ⟨⟨_, rfl, rfl, rfl, rfl, by decide, h⟩, by simp [FragTy], rfl⟩
  | .SetType _, _, _, hB, _, _, _, _ | .MapType _ _, _, _, hB, _, _, _, _
  | .BagType _, _, _, hB, _, _, _, _ | .FunctionType _ _, _, _, hB, _, _, _, _
  | .PropType, _, _, hB, _, _, _, _ | .PiType _ _, _, _, hB, _, _, _, _ => by
    simp [parSort, scalarSort] at hB
termination_by T => 2 * sizeOf T
decreasing_by all_goals argL_dec
/-- `low_hasV` position by position. -/
theorem lows_hasV {A : Id → List Ty} (hS : S.all (plainSort cs ss S A) = true) {D : List Data}
    {Q : List Id} (hQ : Q.all (plainData D Q) = true) {M : List (Ty × Id)} {K : CMap}
    (hM : dataMapOk cs ss K D M = true) (hP : PlCtors S K.kinds) {C : Codes} {CT : DCodes} :
    ∀ (Ts : List Ty) {Bs : List Ty}, argLs S A τ ds fo Ts = true → parSorts D Q M τ Ts = some Bs →
      ∀ {vs vs' : List Value}, List.Forall₂ (fun v T => OfTy cs ss T v) vs Ts →
        VKs K C (valKs τ ds Ts) vs vs' CT →
        (∃ ws, ws.map (trV D) = vs'.map (trV D) ∧ canonDs ws = canonDs vs' ∧
          HasVs D ws Bs) ∧ FragTys D Bs ∧ plainQFields Q Bs = true
  | [], Bs, _, hB, _, vs', .nil, hk => by
    simp only [parSorts, Option.some.injEq] at hB
    subst hB
    cases vs' <;> simp only [valKs, VKs] at hk
    exact ⟨⟨[], rfl, rfl, trivial⟩, trivial, rfl⟩
  | T :: Ts, Bs, h, hB, _, vs', .cons h1 hr, hk => by
    simp only [argLs, Bool.and_eq_true] at h
    simp only [parSorts] at hB
    split at hB
    · next B Bs' hb hbs =>
      cases hB
      cases vs' <;> simp only [valKs, VKs] at hk
      obtain ⟨⟨w, a0, aw, a1⟩, a2, a3⟩ := low_hasV hS hQ hM hP T h.1 hb h1 hk.1
      obtain ⟨⟨ws, b0, bw, b1⟩, b2, b3⟩ := lows_hasV hS hQ hM hP Ts h.2 hbs hr hk.2
      exact ⟨⟨w :: ws, by simp only [List.map_cons, a0, b0], by
        simp only [canonDs, aw, bw], a1, b1⟩, ⟨a2, b2⟩, by simp only [plainQFields, a3, b3, Bool.and_self]⟩
    · cases hB
termination_by Ts => 2 * sizeOf Ts - 1
decreasing_by all_goals argL_dec
end

/-- Values of a type of `argL` without sets and maps that are lowered to one SMT value are the
same. -/
theorem low_inj {O : Oracle} {P : Program} {A : Id → List Ty}
    (hS : S.all (plainSort (pCs P) (pSs P) S A) = true) {D : List Data} (hD : DataOk D) {Q : List Id}
    (hQ : Q.all (plainData D Q) = true) {M : List (Ty × Id)} {K : CMap}
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) (hE : FoCtors (S.contains ·) K.kinds)
    (hM : dataMapOk (pCs P) (pSs P) K D M = true) (hP : PlCtors S K.kinds)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) {C : Codes} {CT CT' : DCodes} {T B : Ty} {E : List Id}
    (hT : argL S A τ ds fo T = true) (hTt : tcvTy (pSs P) E (erase T) = true)
    (hB : parSort D Q M τ T = some B) {u v u' v' : Value} (hu : OfTy (pCs P) (pSs P) T u)
    (hv : OfTy (pCs P) (pSs P) T v) (h1 : VK K C (valK τ ds T) u u' CT)
    (h2 : VK K C (valK τ ds T) v v' CT') (h : trV D u' = trV D v') : u = v := by
  obtain ⟨⟨a, a0, ac, a1⟩, -, hq⟩ := low_hasV hS hQ hM hP T hT hB hu h1
  obtain ⟨⟨b, b0, bc, b1⟩, -, -⟩ := low_hasV hS hQ hM hP T hT hB hv h2
  obtain rfl := trV_inj_plain hD hQ a b B hq a1 b1 (a0.trans (h.trans b0.symm))
  have fu := argL_tcv (O := O) hS hfo T hT hu
  have fv := argL_tcv (O := O) hS hfo T hT hv
  exact eq_of_canonD_noColl u v (erase T) (noColl_decTy hS T hT hTt hu)
    (tr_valTy (tcv_tr fu.1)) (tr_valTy (tcv_tr fv.1))
    ((vk_canonD hK hE (argL_foK hT) h1 h2 fu.2 fv.2).mpr (ac.symm.trans bc))

/-- The typing symbol of a type of `argL` without sets and maps, at the lowering of a value of the
type without its refinements, says that the value is of the type. -/
theorem param_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {A : Id → List Ty} (hS : S.all (plainSort (pCs P) (pSs P) S A) = true) {D : List Data}
    (hD : DataOk D) {Q : List Id} (hQ : Q.all (plainData D Q) = true) {M : List (Ty × Id)}
    {K : CMap} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hE : FoCtors (S.contains ·) K.kinds) (hM : dataMapOk (pCs P) (pSs P) K D M = true)
    (hP : PlCtors S K.kinds) (hfo : ∀ T, fo T = true → FoTy P (erase T)) {C : Codes} {CT : DCodes}
    {T B : Ty}
    (hT : argL S A τ ds fo T = true) (hTt : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
    (hB : parSort D Q M τ T = some B) {vars : List Binding} {v v' : Value}
    (hv : OfTy (pCs P) (pSs P) T v) (hk : VK K C (valK τ ds T) v v' CT)
    (h : typingGS D O P K C (.Env [] vars) (valK τ ds T) T [v'] = .Ok (.BoolV true)) :
    O.has_type P (.Env [] vars) v T = true := by
  obtain ⟨u', he, k', hl, u, hu, huk⟩ := typingGS_true (argL_isFnTy hT) h
  obtain rfl := like_eq (noFn_foK (argL_foK hT)) hl
  exact low_inj (O := O) hS hD hQ hK hE hM hP hfo hT hTt hB (ofTy_of_typed hO hTW hTt hu) hv huk
    hk he ▸ hu

end Args

end Inox.Joined
