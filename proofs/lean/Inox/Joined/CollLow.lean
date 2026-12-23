/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Down
import Inox.Joined.ClassLower
import Inox.Joined.ExtTy
import Inox.Joined.Codes
import Inox.Lowered.RepK

/-!
# Lowering the results of function values

`lowerR` lowers the results of function values in their normal form for the equality of the
semantics (`canonD`), so that equal results are one value of Logos. The results of the types that
`resOk` accepts are related to what they are lowered to by the kind of their type (`resKind`), at
every nesting of tuples, sets and maps: a set by its members, a map by its lookups; and results of
one class are lowered to one value (`resOk_csame`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys lookup_ctor_mem)
open Inox.Encoded (IsPrim)

variable {cd : Ty → Value → Int}

theorem forall_of_ofTys {cs : List Constructor} {ss : List ADTSort} :
    ∀ {vs : List Value} {Ts : List Ty}, OfTys cs ss (Ts.map (Param.Param "")) vs →
      List.Forall₂ (fun x T => OfTy cs ss T x) vs Ts
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by
    cases h with
    | cons h hs => exact .cons h (forall_of_ofTys hs)

theorem any_contains_function_false : ∀ {vs : List Value}, (∀ x ∈ vs, contains_function x = false) →
    any_contains_function vs = false
  | [], _ => by simp [any_contains_function]
  | x :: xs, h => by
    simp only [any_contains_function, Bool.or_eq_false_iff]
    exact ⟨h x (by simp), any_contains_function_false fun y hy => h y (by simp [hy])⟩

mutual
/-- Values of the types that data maps lower hold no collections outside closures. -/
theorem noColl_fieldTy {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : CMap} (hM : dataMapOk cs ss K D M = true) :
    ∀ {T : Ty} {v : Value} {T' : Ty}, OfTy cs ss T v → fieldTyOk M T T' = true → NoColl v
  | _, _, _, .int _, _ | _, _, _, .bool _, _ | _, _, _, .real _, _ => by simp [NoColl]
  | _, _, T', .bv _, h | _, _, T', .char _, h | _, _, T', .unit, h | _, _, T', .fp _ _ _, h
  | _, _, T', .rm _, h | _, _, T', .str _, h | _, _, T', .tparam _ _, h | _, _, T', .fn, h | _, _, T', .pi, h | _, _, T', .sigma _, h
  | _, _, T', .set _ _ _, h | _, _, T', .map _ _ _ _ _ _, h => by
    cases T' <;> first | (simp [fieldTyOk] at h; done) | simp [NoColl]
  | _, _, T', .refine hv, h => noColl_fieldTy hM hv (by rw [fieldTyOk] at h; exact h)
  | _, _, T', @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs vtps he, h => by
    obtain ⟨s', rfl, hm⟩ := fieldTyOk_adt h
    have hd := List.all_eq_true.mp hM _ hm
    simp only [hs] at hd
    have hk := List.all_eq_true.mp hd _ (lookup_ctor_mem hc).1
    simp only [bne_self_eq_false, Bool.false_or] at hk
    split at hk
    · split at hk
      · simp only [Bool.and_eq_true] at hk
        simp only [NoColl]
        exact noColls_fieldsMatch hM hvs hk.2.1
      · cases hk
    · cases hk
/-- `noColl_fieldTy` of each field. -/
theorem noColls_fieldsMatch {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : CMap} (hM : dataMapOk cs ss K D M = true) :
    ∀ {fs : List Param} {vs : List Value} {fs' : List (Id × Ty)}, OfTys cs ss fs vs →
      fieldsMatch M fs fs' = true → NoColls vs
  | _, _, _, .nil, _ => by simp [NoColls]
  | _, _, [], .cons _ _, h => by simp [fieldsMatch] at h
  | _, _, (_, _) :: _, @OfTys.cons _ _ _ T _ _ _ hv hr, h => by
    simp only [fieldsMatch, Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨?_, noColls_fieldsMatch hM hr h.2⟩
    rcases h.1 with h1 | ⟨h1, -⟩
    · exact noColl_fieldTy hM hv h1
    · cases T <;> simp [isArrow] at h1 <;> (cases hv; simp [NoColl])
end

mutual
/-- Values of the tuple types that data maps lower hold no collections outside closures. -/
theorem noColl_tupTy {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : CMap} (hM : dataMapOk cs ss K D M = true) :
    ∀ {T : Ty} {v : Value} {T' : Ty}, OfTy cs ss T v → tupTyOk D M T T' = true → NoColl v
  | _, _, _, @OfTy.tuple _ _ Ts vs h, hT => by
    obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup hT
    cases he
    rw [← map_paramTy Ts] at hts
    simp only [NoColl]
    exact noColls_tupTys hM h hts
  | _, _, _, .int .., hT | _, _, _, .bool .., hT | _, _, _, .real .., hT
  | _, _, _, .bv .., hT | _, _, _, .tparam .., hT | _, _, _, .refine .., hT
  | _, _, _, .fn .., hT | _, _, _, .pi .., hT | _, _, _, .sigma .., hT | _, _, _, .set .., hT | _, _, _, .map .., hT
  | _, _, _, .adt .., hT | _, _, _, .char .., hT | _, _, _, .unit, hT
  | _, _, _, .str .., hT | _, _, _, .fp .., hT | _, _, _, .rm .., hT => by
    simp [tupTyOk] at hT
/-- `noColl_tupTy` of each component. -/
theorem noColls_tupTys {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : CMap} (hM : dataMapOk cs ss K D M = true) :
    ∀ {fs : List Param} {vs : List Value} {Ts' : List Ty}, OfTys cs ss fs vs →
      tupTysOk D M (fs.map paramTy) Ts' = true → NoColls vs
  | _, _, _, .nil, _ => by simp [NoColls]
  | _, _, [], .cons _ _, h => by simp [tupTysOk] at h
  | _, _, _ :: _, .cons hv hr, h => by
    simp only [List.map_cons, paramTy, tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨?_, noColls_tupTys hM hr h.2⟩
    rcases h.1 with (h1 | h1) | ⟨h1, -⟩
    · exact noColl_fieldTy hM hv h1
    · exact noColl_tupTy hM hv h1
    · obtain ⟨_, _, _, rfl⟩ := ofTy_arrow_clo hv h1
      simp [NoColl]
end

mutual
/-- A value of a type of the input that is lowered to a type of Logos is of the type for the
semantics (`valTy`), without its refinements. -/
theorem valTy_fieldTy {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → List Ty → Option Id} (hM : dataMapOk cs ss K D M = true) :
    ∀ {T : Ty} {v : Value} {T' : Ty}, OfTy cs ss T v → fieldTyOk M T T' = true →
      valTy cs ss (erase T) v = true
  | _, _, _, .int _, _ | _, _, _, .bool _, _ => by simp [erase, valTy, baseV]
  | _, _, _, .real h, _ => by
    obtain ⟨q, rfl, rfl⟩ := h
    simpa [erase, valTy, baseV, value_in_range] using rat_canon q
  | _, _, _, .str h, _ => by simpa [erase, valTy, baseV, value_in_range] using (valid_chars_iff _).mpr h
  | _, _, _, .bv h, _ => by
    simpa [erase, valTy, baseV, value_in_range, pow2_eq (le_of_lt h.1)] using h
  | _, _, T', .char _, h | _, _, T', .unit, h | _, _, T', .fp _ _ _, h
  | _, _, T', .rm _, h | _, _, T', .tparam _ _, h | _, _, T', .fn, h | _, _, T', .pi, h | _, _, T', .sigma _, h
  | _, _, T', .set _ _ _, h | _, _, T', .map _ _ _ _ _ _, h => by cases T' <;> simp [fieldTyOk] at h
  | _, _, T', .refine hv, h => by
    rw [erase_refinement]; exact valTy_fieldTy hM hv (by rw [fieldTyOk] at h; exact h)
  | _, _, T', @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs hl hvs vtps he, h => by
    subst he
    obtain ⟨s', rfl, hm⟩ := fieldTyOk_adt h
    have hd := List.all_eq_true.mp hM _ hm
    simp only [hs] at hd
    have hk := List.all_eq_true.mp hd _ (lookup_ctor_mem hc).1
    simp only [bne_self_eq_false, Bool.false_or] at hk
    split at hk
    · split at hk
      · simp only [Bool.and_eq_true] at hk
        have hF : ctorTys cs ss s tps c =
            some ((param_types fs).map (esubst fun x => (tparams.zip tps).lookup x)) := by
          simp [ctorTys, hc, hs, hl]
        obtain ⟨Fs', hF', he'⟩ := ctorTys_erase hF
        simp only [erase, valTy, hF', he', decide_true, Bool.true_and]
        exact valTys_fieldsMatch hM hvs rfl hk.2.1 hk.2.2
      · cases hk
    · cases hk
/-- `valTy_fieldTy` of each field. -/
theorem valTys_fieldsMatch {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → List Ty → Option Id} (hM : dataMapOk cs ss K D M = true)
    {σ : List (Id × Ty)} : ∀ {gs : List Param} {vs : List Value} {fs : List Param}
      {fs' : List (Id × Ty)}, OfTys cs ss gs vs → gs = Inox.Simplified.substParams σ fs →
      fieldsMatch M gs fs' = true →
      (fs.all fun
        | .Param _ T => Inox.Lowered.tyEq 100 (erase (Inox.Simplified.substTy σ T))
            (erase (esubst (fun x => σ.lookup x) T))) = true →
      valTys cs ss (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) vs = true
  | _, _, [], _, .nil, _, _, _ => by simp [param_types, valTys]
  | _, _, .Param _ _ :: _, _, .nil, he, _, _ => by simp [Inox.Simplified.substParams] at he
  | _, _, [], _, .cons _ _, he, _, _ => by simp [Inox.Simplified.substParams] at he
  | _, _, _, [], .cons _ _, _, h, _ => by simp [fieldsMatch] at h
  | _, _, .Param f T :: fs, (_, _) :: _, .cons hv hr, he, h, hs => by
    simp only [Inox.Simplified.substParams, List.cons.injEq, Param.Param.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, hgs⟩ := he
    simp only [fieldsMatch, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true] at hs
    simp only [param_types, List.map_cons, erase_all, valTys, Bool.and_eq_true]
    refine ⟨?_, valTys_fieldsMatch hM hr hgs h.2 hs.2⟩
    rw [← Inox.Lowered.tyEq_eq _ _ _ hs.1]
    rcases h.1 with h1 | ⟨h1, -⟩
    · exact valTy_fieldTy hM hv h1
    · obtain ⟨_, _, _, rfl⟩ := ofTy_arrow_clo hv h1
      revert h1
      cases Inox.Simplified.substTy σ T <;> simp [isArrow, erase, valTy]
end

/-- A value of a type without collections is the one that `unCanon` gives of its normal form. -/
theorem unCanon_eq {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (hN : NoColl v) (hv : valTy cs ss (erase T) v = true) : unCanon cs ss T (canonD v) = v := by
  unfold unCanon
  have h : ∃ v', NoColl v' ∧ valTy cs ss (erase T) v' = true ∧ canonD v' = canonD v :=
    ⟨v, hN, hv, rfl⟩
  rw [dite_eq_left h]
  exact eq_of_canonD_noColl _ _ _ h.choose_spec.1 h.choose_spec.2.1 hv h.choose_spec.2.2

/-- A value of a type without collections is the one that `unCanon` gives of it. -/
theorem unCanon_self {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (hv : valTy cs ss (erase T) v = true) : unCanon cs ss T v = v := by
  unfold unCanon
  split
  · next h =>
    refine eq_of_canonD_noColl _ _ _ h.choose_spec.1 h.choose_spec.2.1 hv ?_
    conv_rhs => rw [← h.choose_spec.2.2]
    exact (canonD_idem _).symm
  · rfl

section Results
variable {D : List Data} {M : List (Ty × Id)} {cs : List Constructor} {ss : List ADTSort}
  {K : CMap} {Cd : Vals} {C : Codes} {CT : DCodes} {τ τs : List (Id × Id)}
  {ds : Insts} {fo : Ty → Bool} {cg : List (Ty × Id)} {cl : Id → List Ty → Option Id}
  {P : Ty → Value → Prop}

/-- A type of a datatype that `M` matches by its fields' types is none that values are lowered along
the types of the fields of. -/
theorem richIn_field {K : Id → List Ty → Option Id} (hM : dataMapOk cs ss K D M = true) {s : Id}
    {Us : List Ty} {T' : Ty} (h : fieldTyOk M (.ADTType s Us) T' = true) : richIn M s Us = false := by
  obtain ⟨s', rfl, hm⟩ := fieldTyOk_adt h
  cases hr : richIn M s Us with
  | false => rfl
  | true =>
    simp only [richIn, List.any_eq_true] at hr
    obtain ⟨⟨T, s1⟩, hm', he⟩ := hr
    have he := Inox.Lowered.tyEq_eq _ _ _ he
    simp only [richTy] at he
    subst he
    have := List.all_eq_true.mp hM _ hm'
    simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true', List.any_eq_false] at this
    exact absurd (Inox.Lowered.tyEq_refl _ _) (this _ hm)

/-- The values of the datatypes of `ds` and their normal forms are of their kinds, and lowered to
values of them, where the datatypes are lowered and hold no function values, or are so by `hR`. -/
theorem dataHas_of (hM : dataMapOk cs ss K D M = true) {P : Id → Bool}
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrp : C.Plain)
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → P s = true → ks.all (LK.plainIn P) = true)
    (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s []) []) = true)
    (hDp : ∀ s, ds s = true → P s = true)
    (hDk : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → Has K.kinds Cd (.data s) x)
    (hNC : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → contains_function x = false)
    (hR : ∀ s Us, ds.rich s Us = true →
      (∀ x, OfTy cs ss (.ADTType s Us) x → Has K.kinds Cd (.data (ds.name s (erase_all Us))) x) ∧
      ∀ y, Rep cs ss (.ADTType s Us) y → VK K C (.data (ds.name s (erase_all Us))) y
        (lowC cs ss cd K τ τs M (.ADTType s Us) y) CT) :
    DataHas cd Cd K C CT cs ss τ τs M ds := fun s Us e he => by
  simp only [ekOf] at he
  split at he
  · next hr => cases he; exact hR s Us hr
  · split at he <;> cases he
    next hs =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
    obtain ⟨rfl, hs⟩ := hs
    refine ⟨hDk s hs, fun y ⟨x, hx, hy⟩ => ?_⟩
    simp only [lowC, richIn_field hM (hDs s hs), Bool.false_eq_true, ite_false]
    rw [lowerIn_none (by rfl)]
    have h : VK K C (.data s) x (lowerT cs ss cd K (.ADTType s []) x) CT :=
      vk_of_vr_df hrp hT hCd (hDp s hs) (lower_tyL hM hC (ownReps_plain hrp) hx (hDs s hs) (lowerT_low _ _ _ _ _ _)).1
        (hDk s hs x hx) (.noClo (hNC s hs x hx))
    have hN := noColl_fieldTy hM hx (hDs s hs)
    have hv := valTy_fieldTy hM hx (hDs s hs)
    rcases hy with rfl | rfl
    · rw [unCanon_self hv]; exact h
    · rw [unCanon_eq hN hv]
      exact vk_leftD hrp _ _ _ _ h (canonD_idem x).symm

/-- The values of the datatypes of `ds` and their normal forms are lowered to values of the
datatypes that `M` matches with them. -/
theorem dataHasV_of (hM : dataMapOk cs ss K D M = true)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s []) []) = true)
    (hR : ∀ s Us, ds.rich s Us = true → ∀ y, Rep cs ss (.ADTType s Us) y →
      HasV D (lowC cs ss cd K τ τs M (.ADTType s Us) y) (lowTy τs M (.ADTType s Us))) :
    DataHasV cd K cs ss D τ τs M ds := by
  intro s Us e he
  simp only [ekOf] at he
  split at he
  · next hr => exact hR s Us hr
  · split at he <;> cases he
    next hs =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
    obtain ⟨rfl, hs⟩ := hs
    rintro y ⟨x, hx, hy⟩
    simp only [lowC, richIn_field hM (hDs s hs), Bool.false_eq_true, ite_false, lowTy]
    rw [lowerIn_none (by rfl)]
    have h := (lower_tyL (C := { code := fun _ => some fun _ => True }) hM
        (fun _ _ => ⟨_, rfl, trivial⟩) (ownReps_plain rfl) hx
      (hDs s hs) (lowerT_low cs ss cd K (.ADTType s []) x)).2
    have hN := noColl_fieldTy hM hx (hDs s hs)
    have hv := valTy_fieldTy hM hx (hDs s hs)
    rcases hy with rfl | rfl
    · rw [unCanon_self hv]; exact h
    · rw [unCanon_eq hN hv]; exact h

/-- A function value is lowered to a code of it. -/
theorem clo_vr (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (U : Ty) {ps : List Param} {b : Expr}
    {e : Env} (hU : wrapTy τ U = none) :
    ∃ i, lowerIn cs ss cd K τ U (.ClosureV ps b e) = .IntV i ∧ VR K C (.ClosureV ps b e) (.IntV i) := by
  rw [lowerIn_none hU]
  have h := lowerT_low cs ss cd K U (.ClosureV ps b e)
  generalize lowerT cs ss cd K U (.ClosureV ps b e) = w at h
  cases h with
  | clo T =>
    obtain ⟨B, h1, h2⟩ := hC T (.ClosureV ps b e)
    exact ⟨_, rfl, .code h1 h2⟩
  | other hc => exact absurd rfl (hc _ _ _)

/-- What the results of function values satisfy (`P`), at the types of their components: those of
tuples satisfy it, the function values of a type that `cg` gives a graph are of `Cd`, of codes that the
graph takes, and the values of the datatypes of `cl` are of their kinds, and are related by them to what
they are lowered to. -/
structure ResTyped (cd : Ty → Value → Int) (Cd : Vals) (K : CMap) (C : Codes)
    (CT : DCodes) (cs : List Constructor) (ss : List ADTSort) (cg : List (Ty × Id))
    (cl : Id → List Ty → Option Id) (P : Ty → Value → Prop) : Prop where
  tup : ∀ {Ts vs}, P (.TupleType Ts) (.TupleV vs) → List.Forall₂ (fun v T => P T v) vs Ts
  ref : ∀ {x T p v}, P (.RefinementType x T p) v → P T v
  fn : ∀ {T g ps b e}, isArrow T = true → fnTyGraph cg T = some g → P T (.ClosureV ps b e) →
    Cd g (.ClosureV ps b e) ∧ ∃ B, codesAt CT g C (cd T (.ClosureV ps b e)) = some B ∧
      B (.ClosureV ps b e)
  dat : ∀ {s Us i v}, cl s Us = some i → OfTy cs ss (.ADTType s Us) v → P (.ADTType s Us) v →
    Has K.kinds Cd (.data i) v ∧ (VR K C v (lowerT cs ss cd K (.ADTType s Us) v) →
      VK K C (.data i) v (lowerT cs ss cd K (.ADTType s Us) v) CT)

theorem resKind_adt (s : Id) (Us : List Ty) :
    resKind τ ds cg cl (.ADTType s Us) = (ekOf τ ds (.ADTType s Us)).getD
      (match cl s Us with | some i => .data i | none => .any) := by
  simp only [resKind, ekOf]
  split
  · rfl
  · split <;> rfl

mutual
/-- A result of a type that `resOk` accepts, or a component of one, is related by the kind of its
type to what it is lowered to. -/
theorem resTy_vk (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrp : C.Plain)
    (hP : ResTyped cd Cd K C CT cs ss cg cl P)
    (hD : DataHas cd Cd K C CT cs ss τ τs M ds) (hE : DataFo τ ds K.kinds)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) :
    ∀ (U T' : Ty) {r : Value}, resTyOk D M τ τs ds fo U T' = true → OfTy cs ss U r → P U r →
      VK K C (resKind τ ds cg cl U) r (lowC cs ss cd K τ τs M U (canonD r)) CT
  | .SetType _, T', r, h, hr, hp | .MapType _ _, T', r, h, hr, hp => by
    simp only [resTyOk, Bool.and_eq_true] at h
    obtain ⟨k, hk, -, -⟩ := smTyOk_spec h.1
    simp only [resKind, valK, smKind_ek hk, Option.getD_some]
    exact ek_vk_canon hrp hD hE hK (smKind_ek hk) hr
  | .TupleType Ts, T', r, h, hr, hp => by
    cases T' <;> simp only [resTyOk, Bool.false_eq_true, Bool.and_eq_true] at h
    cases hr with
    | tuple hv =>
    simp only [resKind, canonD, lowC, VK]
    exact resTys_vks hM hC hrp hP hD hE hK Ts _ h.1 (forall_of_ofTys hv) (hP.tup hp)
  | .RefinementType x T p, T', r, h, hr, hp => by
    simp only [resTyOk] at h
    cases hr with
    | refine hv =>
    simp only [resKind, lowC]
    exact resTy_vk hM hC hrp hP hD hE hK T T' h hv (hP.ref hp)
  | .ADTType s Us, T', r, h, hr, hp => by
    simp only [resTyOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rw [resKind_adt]
    cases he : ekOf τ ds (.ADTType s Us) with
    | some e => exact ek_vk_canon hrp hD hE hK he hr
    | none =>
    rcases h with h | ⟨h, -⟩
    · simp only [lowC, richIn_field hM h, Bool.false_eq_true, ite_false, Option.getD_none]
      rw [unCanon_eq (noColl_fieldTy hM hr h) (valTy_fieldTy hM hr h),
        lowerIn_none (by simp [wrapTy])]
      split
      · next hc => exact (hP.dat hc hr hp).2 (lower_tyL hM hC (ownReps_plain hrp) hr h (lowerT_low _ _ _ _ _ _)).1
      · exact vk_any_of_vr (lower_tyL hM hC (ownReps_plain hrp) hr h (lowerT_low _ _ _ _ _ _)).1
    · obtain ⟨k, hk, -, -⟩ := smTyOk_spec h
      rw [smKind_ek hk] at he
      cases he
  | .TypeParameter a, T', r, h, hr, hp => by
    simp only [resTyOk] at h
    split at h
    · next c hc =>
      cases hr
      simp only [resKind, valK, hc, lowC, canonD, lowerIn, wrapTy, VK]
      exact ⟨_, [], rfl, rfl⟩
    · cases h
  | .FunctionType As B, T', r, h, hr, hp => by
    obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hr rfl
    simp only [resKind, lowC, canonD, lowerIn, wrapTy, lowerT]
    split
    · next g hg =>
      obtain ⟨-, B, hB, hb⟩ := hP.fn rfl hg hp
      exact vk_code_of hB hb
    · obtain ⟨B, h1, h2⟩ := hC (.FunctionType As B) (.ClosureV ps b e)
      exact vk_any_of_vr (.code h1 h2)
  | .PiType As B, T', r, h, hr, hp => by
    obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hr rfl
    simp only [resKind, lowC, canonD, lowerIn, wrapTy, lowerT, lowerV]
    split
    · next g hg =>
      obtain ⟨-, B, hB, hb⟩ := hP.fn rfl hg hp
      exact vk_code_of hB hb
    · obtain ⟨B, h1, h2⟩ := hC (.PiType As B) (.ClosureV ps b e)
      exact vk_any_of_vr (.code h1 h2)
  | .IntegerType, T', r, h, hr, hp | .BooleanType, T', r, h, hr, hp => by
    cases hr
    simp only [resKind, valK, lowC, canonD, lowerIn, wrapTy, lowerT, lowerV]
    exact ⟨⟨_, rfl⟩, rfl⟩
  | .StringType, T', r, h, hr, hp => by
    cases hr with
    | str hr =>
      simp only [resKind, valK, lowC, canonD, lowerIn, wrapTy, lowerT, lowerV]
      exact ⟨⟨_, rfl, hr⟩, rfl⟩
  | .RealType, T', r, h, hr, hp => by
    cases hr with
    | real hr =>
      obtain ⟨q, rfl, rfl⟩ := hr
      simp only [resKind, valK, lowC, canonD, lowerIn, wrapTy, lowerT, lowerV]
      exact ⟨⟨_, _, rfl, rat_canon q⟩, rfl⟩
  | .BVType sg w, T', r, h, hr, hp => by
    cases hr with | bv hr =>
    cases sg <;>
      simp only [resKind, valK, lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, VK, ↓reduceIte,
        Bool.false_eq_true]
    · exact ⟨⟨_, rfl, hr⟩, trivial⟩
    · exact ⟨_, rfl, rfl, hr⟩
  | .CharType, T', r, h, hr, hp => by
    cases hr with
    | char hr =>
      simp only [resKind, valK, lowC, canonD, lowerIn, wrapTy, lowerT, lowerV]
      exact ⟨_, rfl, rfl, by decide, hr.1, hr.2⟩
  | .FPType _ _, T', r, h, hr, hp => by
    cases hr with
    | fp hr hc =>
      simp only [resKind, valK, lowC, canonD, lowerIn, wrapTy, lowerT, lowerV]
      exact ⟨_, rfl, rfl, hr, hc⟩
  | .UnitType, T', r, h, hr, hp | .RoundingModeType, T', r, h, hr, hp => by
    cases hr
    simp [resKind, valK, lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, VK]
  | .BagType _, T', r, h, _, _ | .PropType, T', r, h, _, _ | .SigmaType _ _, T', r, h, _, _ => by
    simp [resTyOk, isConvTy] at h
/-- `resTy_vk` position by position. -/
theorem resTys_vks (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrp : C.Plain)
    (hP : ResTyped cd Cd K C CT cs ss cg cl P)
    (hD : DataHas cd Cd K C CT cs ss τ τs M ds) (hE : DataFo τ ds K.kinds)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) :
    ∀ (Us Ts' : List Ty) {rs : List Value}, resTysOk D M τ τs ds fo Us Ts' = true →
      List.Forall₂ (fun v T => OfTy cs ss T v) rs Us → List.Forall₂ (fun v T => P T v) rs Us →
      VKs K C (resKinds τ ds cg cl Us) rs (lowCs cs ss cd K τ τs M Us (canonDs rs)) CT
  | [], _, _, _, .nil, _ => by simp [resKinds, canonDs, lowCs, lowerVs, VKs]
  | _ :: _, [], _, h, _, _ => by simp [resTysOk] at h
  | U :: Us, T' :: Ts', _, h, .cons h1 hr, .cons p1 pr => by
    simp only [resTysOk, Bool.and_eq_true] at h
    simp only [resKinds, canonDs, lowCs, VKs]
    exact ⟨resTy_vk hM hC hrp hP hD hE hK U T' h.1 h1 p1, resTys_vks hM hC hrp hP hD hE hK Us Ts' h.2 hr pr⟩
end

mutual
/-- A result of a type that `resOk` accepts, or a component of one, is of the kind of its type. -/
theorem resTy_has (hP : ResTyped cd Cd K C CT cs ss cg cl P)
    (hD : DataHas cd Cd K C CT cs ss τ τs M ds) :
    ∀ (U T' : Ty) {r : Value}, resTyOk D M τ τs ds fo U T' = true → OfTy cs ss U r → P U r →
      Has K.kinds Cd (resKind τ ds cg cl U) r
  | .SetType _, T', r, h, hr, hp | .MapType _ _, T', r, h, hr, hp => by
    simp only [resTyOk, Bool.and_eq_true] at h
    obtain ⟨k, hk, -, -⟩ := smTyOk_spec h.1
    simp only [resKind, valK, smKind_ek hk, Option.getD_some]
    exact ek_has hD (smKind_ek hk) hr
  | .TupleType Ts, T', r, h, hr, hp => by
    cases T' <;> simp only [resTyOk, Bool.false_eq_true, Bool.and_eq_true] at h
    cases hr with
    | tuple hv =>
    simp only [resKind]
    exact resTys_has hP hD Ts _ h.1 (forall_of_ofTys hv) (hP.tup hp)
  | .RefinementType x U p, T', r, h, hr, hp => by
    simp only [resTyOk] at h
    cases hr with
    | refine hv => simp only [resKind]; exact resTy_has hP hD U T' h hv (hP.ref hp)
  | .ADTType s Us, T', r, h, hr, hp => by
    rw [resKind_adt]
    cases he : ekOf τ ds (.ADTType s Us) with
    | some e => exact ek_has hD he hr
    | none =>
      simp only [Option.getD_none]
      split
      · next hc => exact (hP.dat hc hr hp).1
      · exact .any _
  | .TypeParameter a, T', r, h, hr, hp => by
    simp only [resTyOk] at h
    split at h
    · next c hc => cases hr; simp only [resKind, valK, hc]; exact .wrap _
    · cases h
  | .FunctionType As B, T', r, h, hr, hp | .PiType As B, T', r, h, hr, hp => by
    obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hr rfl
    simp only [resKind]
    split
    · next g hg => exact .code (hP.fn rfl hg hp).1
    · exact .any _
  | .IntegerType, T', r, h, hr, hp => by cases hr; exact .int _
  | .BooleanType, T', r, h, hr, hp => by cases hr; exact .bool _
  | .RealType, T', r, h, hr, hp => by
    cases hr with
    | real h => obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | .StringType, T', r, h, hr, hp => by cases hr with | str h => exact .str h
  | .BVType sg w, T', r, h, hr, hp => by
    cases sg <;> cases hr with
    | bv h => first | exact .bv h | exact .sbv h
  | .CharType, T', r, h, hr, hp => by cases hr with | char h => exact .char h
  | .UnitType, T', r, h, hr, hp => by cases hr; exact .unit
  | .FPType _ _, T', r, h, hr, hp => by cases hr with | fp h h' => exact .fp h h'
  | .RoundingModeType, T', r, h, hr, hp => by cases hr; exact .rm _
  | .BagType _, T', r, h, _, _ | .PropType, T', r, h, _, _ | .SigmaType _ _, T', r, h, _, _ => by
    simp [resTyOk, isConvTy] at h
/-- `resTy_has` position by position. -/
theorem resTys_has (hP : ResTyped cd Cd K C CT cs ss cg cl P)
    (hD : DataHas cd Cd K C CT cs ss τ τs M ds) :
    ∀ (Us Ts' : List Ty) {rs : List Value}, resTysOk D M τ τs ds fo Us Ts' = true →
      List.Forall₂ (fun v T => OfTy cs ss T v) rs Us → List.Forall₂ (fun v T => P T v) rs Us → Has K.kinds Cd (.tuple (resKinds τ ds cg cl Us)) (.TupleV rs)
  | [], _, _, _, .nil, _ => .tupleNil
  | _ :: _, [], _, h, _, _ => by simp [resTysOk] at h
  | U :: Us, T' :: Ts', _, h, .cons h1 hr, .cons p1 pr => by
    simp only [resTysOk, Bool.and_eq_true] at h
    exact .tupleCons (resTy_has hP hD U T' h.1 h1 p1) (resTys_has hP hD Us Ts' h.2 hr pr)
end

mutual
/-- A result of the type `U` that `resOk` takes to `T'`, or a component of one, is lowered to a
value of `T'`. -/
theorem resTy_hasV (hM : dataMapOk cs ss K D M = true) (hF : FoData D)
    (hDV : DataHasV cd K cs ss D τ τs M ds) :
    ∀ (U T' : Ty) {r : Value}, resTyOk D M τ τs ds fo U T' = true → OfTy cs ss U r →
      HasV D (lowC cs ss cd K τ τs M U (canonD r)) T'
  | .SetType _, T', r, h, hr | .MapType _ _, T', r, h, hr => by
    simp only [resTyOk, Bool.and_eq_true] at h
    obtain ⟨k, hk, rfl, hok⟩ := smTyOk_spec h.1
    exact ek_hasV hF hDV (smKind_ek hk) hok (rep_canon hr)
  | .TupleType Ts, T', r, h, hr => by
    cases T' <;> simp only [resTyOk, Bool.false_eq_true, Bool.and_eq_true] at h
    cases hr with
    | tuple hv =>
    have := resTys_hasV hM hF hDV Ts _ h.1 (forall_of_ofTys hv)
    simp only [canonD, lowC, HasV, FragTy]
    exact ⟨⟨hasVs_fragTys this, h.2⟩, this⟩
  | .RefinementType x T p, T', r, h, hr => by
    simp only [resTyOk] at h
    cases hr with
    | refine hv => simp only [lowC]; exact resTy_hasV hM hF hDV T T' h hv
  | .ADTType s Us, T', r, h, hr => by
    simp only [resTyOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, -⟩
    · simp only [lowC, richIn_field hM h, Bool.false_eq_true, ite_false]
      rw [unCanon_eq (noColl_fieldTy hM hr h) (valTy_fieldTy hM hr h),
        lowerIn_none (by simp [wrapTy])]
      exact (lower_tyL (C := { code := fun _ => some fun _ => True }) hM
        (fun _ _ => ⟨_, rfl, trivial⟩) (ownReps_plain rfl) hr h
        (lowerT_low _ _ _ _ _ _)).2
    · obtain ⟨k, hk, rfl, hok⟩ := smTyOk_spec h
      exact ek_hasV hF hDV (smKind_ek hk) hok (rep_canon hr)
  | .TypeParameter a, T', r, h, hr => by
    simp only [resTyOk] at h
    split at h
    · next c hc =>
      split at h
      · cases hr with
        | tparam _ i =>
        simp only [lowC, canonD, lowerIn, wrapTy, hc]
        exact wrapOk_hasV h i
      · cases h
    · cases h
  | .FunctionType As B, T', r, h, hr => by
    simp only [resTyOk] at h
    cases intTy_of h
    obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hr rfl
    obtain ⟨i, h1, -⟩ := clo_vr (cs := cs) (ss := ss) (K := K) (τ := τ) (cd := cd)
      (C := { code := fun _ => some fun _ => True }) (fun _ _ => ⟨_, rfl, trivial⟩) (.FunctionType As B)
      (ps := ps) (b := b) (e := e) rfl
    simp only [lowC, canonD, h1, HasV]
  | .PiType As B, T', r, h, hr => by
    simp only [resTyOk] at h
    cases intTy_of h
    obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hr rfl
    obtain ⟨i, h1, -⟩ := clo_vr (cs := cs) (ss := ss) (K := K) (τ := τ) (cd := cd)
      (C := { code := fun _ => some fun _ => True }) (fun _ _ => ⟨_, rfl, trivial⟩) (.PiType As B)
      (ps := ps) (b := b) (e := e) rfl
    simp only [lowC, canonD, h1, HasV]
  | .IntegerType, T', r, h, hr | .BooleanType, T', r, h, hr | .RealType, T', r, h, hr
  | .StringType, T', r, h, hr => by
    simp only [resTyOk, isConvTy, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    cases Inox.Lowered.tyEq_eq _ _ _ h.1
    cases hr; simp_all [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV]
  | .BVType sg w, T', r, h, hr => by
    cases sg <;> simp only [resTyOk, Bool.false_eq_true, ↓reduceIte] at h
    · cases Inox.Lowered.tyEq_eq _ _ _ h
      cases hr with
      | bv h => simpa [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV] using h
    · cases hr with
      | bv hb =>
      cases T' <;> simp [sbvEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV]; omega
  | .CharType, T', r, h, hr => by
    simp only [resTyOk, isConvTy, ↓reduceIte] at h
    cases hr with
    | char hc =>
    cases T' <;> simp [convEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV]; omega
  | .UnitType, T', r, h, hr => by
    simp only [resTyOk, isConvTy, ↓reduceIte, convEq] at h
    cases hr
    cases T' <;> simp [tupTyOk] at h
    rename_i Ts'
    cases Ts' <;> simp [tupTysOk] at h
    simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV, HasVs, FragTy, FragTys, h]
  | .FPType _ _, T', r, h, hr => by
    simp only [resTyOk, isConvTy, ↓reduceIte] at h
    cases hr with
    | fp hx _ =>
    cases T' <;> simp [convEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, hw⟩
    simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV]; omega
  | .RoundingModeType, T', r, h, hr => by
    simp only [resTyOk, isConvTy, ↓reduceIte] at h
    cases hr with
    | rm m =>
    cases T' <;> simp [convEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV]; cases m <;> decide
  | .BagType _, T', r, h, _ | .PropType, T', r, h, _ | .SigmaType _ _, T', r, h, _ => by
    simp [resTyOk, isConvTy] at h
/-- `resTy_hasV` position by position. -/
theorem resTys_hasV (hM : dataMapOk cs ss K D M = true) (hF : FoData D)
    (hDV : DataHasV cd K cs ss D τ τs M ds) :
    ∀ (Us Ts' : List Ty) {rs : List Value}, resTysOk D M τ τs ds fo Us Ts' = true →
      List.Forall₂ (fun v T => OfTy cs ss T v) rs Us →
      HasVs D (lowCs cs ss cd K τ τs M Us (canonDs rs)) Ts'
  | [], [], _, _, .nil => by simp [canonDs, lowCs, lowerVs, HasVs]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [resTysOk] at h
  | U :: Us, T' :: Ts', _, h, .cons h1 hr => by
    simp only [resTysOk, Bool.and_eq_true] at h
    simp only [canonDs, lowCs, HasVs]
    exact ⟨resTy_hasV hM hF hDV U T' h.1 h1, resTys_hasV hM hF hDV Us Ts' h.2 hr⟩
end

/-- The result of an application of a function value is lowered to a value of the type that `resOk`
takes the result type to. -/
theorem resOk_lower (hM : dataMapOk cs ss K D M = true) (hF : FoData D)
    (hDV : DataHasV cd K cs ss D τ τs M ds)
    {U T' : Ty} (h : resOk D M τ τs ds fo U T' = true) {r : Value} (hr : OfTy cs ss U r) :
    HasV D (lowerR cs ss cd K τ τs M U r) T' := by
  simp only [resOk, Bool.and_eq_true] at h
  exact resTy_hasV hM hF hDV U T' h.2 hr

/-- The result of an application of a function value is of the kind of the result of its type,
and is related by it to its lowering. -/
theorem resOk_vk (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v)
    (hP : ResTyped cd Cd K C CT cs ss cg cl P) (hrp : C.Plain) (hD : DataHas cd Cd K C CT cs ss τ τs M ds)
    (hE : DataFo τ ds K.kinds) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    {U T' : Ty} (h : resOk D M τ τs ds fo U T' = true) {r : Value} (hr : OfTy cs ss U r)
    (hp : P U r) :
    Has K.kinds Cd (resKind τ ds cg cl U) r ∧
      VK K C (resKind τ ds cg cl U) r (lowerR cs ss cd K τ τs M U r) CT := by
  simp only [resOk, Bool.and_eq_true] at h
  exact ⟨resTy_has hP hD U T' h.2 hr hp, resTy_vk hM hC hrp hP hD hE hK U T' h.2 hr hp⟩

end Results

/-! ## Results of one class are lowered alike -/

section Class
variable {O : Oracle} {P : Program}

theorem ev_tuple_iff {xs ys : List Value} :
    Inox.Equivalent.EV (.TupleV xs) (.TupleV ys) ↔ Inox.Equivalent.EVs xs ys := by
  rw [Inox.Equivalent.EV, Inox.Equivalent.eqv_iff]
  exact ⟨fun ⟨_, he, h⟩ => by cases he; exact h, fun h => ⟨_, rfl, h⟩⟩

theorem relTs_of_stepLW {Ws : Oracle → Prop} (hm : Ws O) : ∀ {Ts : List Ty} {xs ys : List Value},
    StepLW Ws P Ts xs ys → RelTs (SameW Ws P) Ts xs ys
  | [], _, _, ⟨h1, h2, _⟩ => by
    cases h1 O hm; cases h2 O hm; trivial
  | T :: Ts, xs, ys, ⟨h1, h2, h⟩ => by
    match xs, ys, h1 O hm, h2 O hm with
    | x :: xs, y :: ys, _, _ =>
      have t1 := fun W hW => trl_inv (h1 W hW)
      have t2 := fun W hW => trl_inv (h2 W hW)
      rcases h with h | h
      · have t := fun W hW => trl_inv (h W hW).1
        have t' := fun W hW => trl_inv (h W hW).2
        exact ⟨.step ⟨fun W hW => (t1 W hW).1, fun W hW => (t2 W hW).1,
            .inl fun W hW => ⟨(t W hW).1, (t' W hW).1⟩⟩,
          relTs_of_stepLW hm ⟨fun W hW => (t1 W hW).2, fun W hW => (t2 W hW).2,
            .inl fun W hW => ⟨(t W hW).2, (t' W hW).2⟩⟩⟩
      · simp only [Inox.Equivalent.EVs, equiv_values, Bool.and_eq_true] at h
        exact ⟨.step ⟨fun W hW => (t1 W hW).1, fun W hW => (t2 W hW).1, .inr h.1⟩,
          relTs_of_stepLW hm ⟨fun W hW => (t1 W hW).2, fun W hW => (t2 W hW).2, .inr h.2⟩⟩

theorem relTs_symm {Ws : Oracle → Prop} : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (SameW Ws P) Ts xs ys →
    RelTs (SameW Ws P) Ts ys xs
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => ⟨.symm h, relTs_symm t⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem relTs_trans {Ws : Oracle → Prop} : ∀ {Ts : List Ty} {xs ys zs : List Value}, RelTs (SameW Ws P) Ts xs ys →
    RelTs (SameW Ws P) Ts ys zs → RelTs (SameW Ws P) Ts xs zs
  | [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h, t⟩, ⟨h', t'⟩ => ⟨.trans h h', relTs_trans t t'⟩
  | [], _ :: _, _, _, h, _ | [], [], _ :: _, _, h, _ | _ :: _, [], _, _, h, _
  | _ :: _, _ :: _, [], _, h, _ | [], _, [], _ :: _, _, h | _ :: _, _, _ :: _, [], _, h => h.elim

/-- A map that keeps the steps of a relation keeps its chains. -/
theorem gen_map {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (h : ∀ a b, R a b → S (f a) (f b)) {a b : α} (hg : Inox.Classes.Gen R a b) :
    Inox.Classes.Gen S (f a) (f b) := by
  induction hg with
  | step h1 => exact .step (h _ _ h1)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Values of a constructor of a sort without an equality of its own, whose fields are of one
class position by position at their types, are of one class. -/
theorem csame_adt {s c : Id} {tps Fs : List Ty} (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (heq : sortEq (pSs P) s = false) {xs ys : List Value}
    (h : RelTs (CSame O P) (erase_all Fs) xs ys) :
    CSame O P (.ADTType s tps) (.ADTV c tps xs) (.ADTV c tps ys) := by
  have ha : ∀ {W as bs}, TRL W P (erase_all Fs) as bs →
      TR W P (.ADTType s tps) (.ADTV c tps as) (.ADTV c tps bs) := fun h =>
    .adt hF h (by simp [heq]) rfl
  refine gen_map (R := StepLW (World O P) P (erase_all Fs)) (S := CStep O P (.ADTType s tps)) (Value.ADTV c tps) ?_ (gen_of_relTs h)
  rintro as bs ⟨h1, h2, h3⟩
  refine ⟨fun W hW => ha (h1 W hW), fun W hW => ha (h2 W hW),
    h3.imp (fun h W hW => ⟨ha (h W hW).1, ha (h W hW).2⟩) fun h => ?_⟩
  rw [Inox.Equivalent.EV, Inox.Equivalent.eqv_iff]
  exact ⟨bs, rfl, h⟩

/-- Tuples of components of one class position by position are of one class. -/
theorem csame_tuple {Ts : List Ty} {xs ys : List Value} (h : RelTs (CSame O P) Ts xs ys) :
    CSame O P (.TupleType Ts) (.TupleV xs) (.TupleV ys) := by
  refine gen_map (R := StepLW (World O P) P Ts) (S := CStep O P (.TupleType Ts)) Value.TupleV ?_ (gen_of_relTs h)
  rintro as bs ⟨h1, h2, h3⟩
  exact ⟨fun W hW => .tuple (h1 W hW), fun W hW => .tuple (h2 W hW),
    h3.imp (fun h W hW => ⟨.tuple (h W hW).1, .tuple (h W hW).2⟩) ev_tuple_iff.mpr⟩

/-- Tuples of one class are of one class component by component. -/
theorem sameW_tuple_inv {Ws : Oracle → Prop} (hm : Ws O) {Ts : List Ty} {a b : Value} (h : SameW Ws P (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelTs (SameW Ws P) Ts xs ys := by
  induction h with
  | step h =>
    obtain ⟨h1, h2, h⟩ := h
    obtain ⟨xs, xs', rfl, he, -⟩ := tr_tuple_cases (h1 O hm)
    cases he
    obtain ⟨ys, ys', rfl, he, -⟩ := tr_tuple_cases (h2 O hm)
    cases he
    refine ⟨xs, ys, rfl, rfl, relTs_of_stepLW hm ⟨fun W hW => tr_tuple_inv (h1 W hW),
      fun W hW => tr_tuple_inv (h2 W hW), ?_⟩⟩
    exact h.imp (fun h W hW => ⟨tr_tuple_inv (h W hW).1, tr_tuple_inv (h W hW).2⟩) ev_tuple_iff.mp
  | symm _ ih =>
    obtain ⟨xs, ys, rfl, rfl, h⟩ := ih
    exact ⟨ys, xs, rfl, rfl, relTs_symm h⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨xs, ys, rfl, rfl, h⟩ := ih1
    obtain ⟨ys', zs, he, rfl, h'⟩ := ih2
    cases he
    exact ⟨xs, zs, rfl, rfl, relTs_trans h h'⟩

theorem csame_tuple_inv {Ts : List Ty} {a b : Value} (h : CSame O P (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelTs (CSame O P) Ts xs ys :=
  sameW_tuple_inv world_self h

variable {D : List Data} {M : List (Ty × Id)} {K : CMap} {τ τs : List (Id × Id)}
  {ds : Insts} {fo : Ty → Bool}

/-- Function values of one class are lowered to one code. -/
theorem lowerR_clo (hC : ClassCd O P cd) {U : Ty} (hU : isArrow U = true) {r : Value} {ps : List Param}
    {b : Expr} {e : Env} (hc : CSame O P (erase U) r (.ClosureV ps b e)) :
    lowerR (pCs P) (pSs P) cd K τ τs M U r = lowerR (pCs P) (pSs P) cd K τ τs M U (.ClosureV ps b e) := by
  have hN : NoColl (.ClosureV ps b e) := by simp [NoColl]
  have hr : canonD r = r := by
    have h1 := (noColl_csame hc).mpr hN
    have h2 := tr_valTy ((csame_self hc).1 O world_self)
    cases r <;> simp only [NoColl] at h1
    all_goals cases U <;> simp_all [isArrow, erase, valTy, baseV, canonD]
  cases U <;> simp only [isArrow, Bool.false_eq_true] at hU <;>
    simp only [lowerR, lowC] <;>
    rw [hr, show canonD (.ClosureV ps b e) = .ClosureV ps b e by simp [canonD], lowerIn_csame_cd hC hc hN]

mutual
/-- Results of one class of a type that `resOk` accepts, or components of ones, are lowered to one
value: function values by codes that give those of one class one code, first-order values by their
normal form. -/
theorem resTy_csame (hC : ClassCd O P cd) (hM : dataMapOk (pCs P) (pSs P) K D M = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) :
    ∀ (U T' : Ty) {r r0 : Value}, resTyOk D M τ τs ds fo U T' = true →
      OfTy (pCs P) (pSs P) U r0 → CSame O P (erase U) r r0 →
      lowerR (pCs P) (pSs P) cd K τ τs M U r = lowerR (pCs P) (pSs P) cd K τ τs M U r0
  | .SetType E, T', r, r0, h, _, hc | .MapType A B, T', r, r0, h, _, hc => by
    simp only [resTyOk, Bool.and_eq_true] at h
    simp only [lowerR, csame_fo (hfo _ h.2) hc]
  | .TupleType Ts, T', r, r0, h, hr, hc => by
    cases T' <;> simp only [resTyOk, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [erase] at hc
    obtain ⟨xs, ys, rfl, rfl, hcs⟩ := csame_tuple_inv hc
    cases hr with
    | tuple hr =>
    simp only [lowerR, canonD, lowC, resTys_csame hC hM hfo Ts _ h.1 (forall_of_ofTys hr) hcs]
  | .RefinementType x T p, T', r, r0, h, hr, hc => by
    simp only [resTyOk] at h
    rw [erase_refinement] at hc
    cases hr with
    | refine hr =>
      have := resTy_csame hC hM hfo T T' h hr hc
      simpa only [lowerR, lowC] using this
  | .ADTType s Us, T', r, r0, h, hr, hc => by
    simp only [resTyOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    swap
    · simp only [lowerR, csame_fo (hfo _ h.2) hc]
    have hN := noColl_fieldTy hM hr h
    simp only [lowerR, lowC, richIn_field hM h, Bool.false_eq_true, ite_false]
    rw [unCanon_eq hN (valTy_fieldTy hM hr h),
      unCanon_eq ((noColl_csame hc).mpr hN) (tr_valTy ((csame_self hc).1 O world_self)), lowerIn_csame_cd hC hc hN]
  | .FunctionType As B, T', r, r0, h, hr, hc | .PiType As B, T', r, r0, h, hr, hc => by
    obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hr rfl
    exact lowerR_clo hC rfl hc
  | .IntegerType, _, r, r0, _, _, hc | .BooleanType, _, r, r0, _, _, hc
  | .RealType, _, r, r0, _, _, hc | .StringType, _, r, r0, _, _, hc
  | .CharType, _, r, r0, _, _, hc | .UnitType, _, r, r0, _, _, hc
  | .FPType _ _, _, r, r0, _, _, hc | .RoundingModeType, _, r, r0, _, _, hc
  | .BVType _ _, _, r, r0, _, _, hc | .TypeParameter _, _, r, r0, _, _, hc => by
    simp only [lowerR, csame_fo (by simp [FoTy, erase, foTy]) hc]
  | .BagType _, T', r, r0, h, _, _ | .PropType, T', r, r0, h, _, _
  | .SigmaType _ _, T', r, r0, h, _, _ => by
    simp [resTyOk, isConvTy] at h
/-- `resTy_csame` position by position. -/
theorem resTys_csame (hC : ClassCd O P cd) (hM : dataMapOk (pCs P) (pSs P) K D M = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) :
    ∀ (Us Ts' : List Ty) {rs rs0 : List Value}, resTysOk D M τ τs ds fo Us Ts' = true →
      List.Forall₂ (fun v T => OfTy (pCs P) (pSs P) T v) rs0 Us →
      RelTs (CSame O P) (erase_all Us) rs rs0 →
      lowCs (pCs P) (pSs P) cd K τ τs M Us (canonDs rs) =
        lowCs (pCs P) (pSs P) cd K τ τs M Us (canonDs rs0)
  | [], _, rs, _, _, .nil, h => by
    cases rs with
    | nil => rfl
    | cons _ _ => simp [erase_all, RelTs] at h
  | _ :: _, [], _, _, h, _, _ => by simp [resTysOk] at h
  | U :: Us, T' :: Ts', rs, _, h, .cons h1 hr, hc => by
    simp only [resTysOk, Bool.and_eq_true] at h
    cases rs with
    | nil => simp [erase_all, RelTs] at hc
    | cons r rs =>
      simp only [erase_all, RelTs] at hc
      have := resTy_csame hC hM hfo U T' h.1 h1 hc.1
      simp only [lowerR] at this
      simp only [canonDs, lowCs, this, resTys_csame hC hM hfo Us Ts' h.2 hr hc.2]
end

/-- Results of one class of a type that `resOk` accepts are lowered to one value. -/
theorem resOk_csame (hC : ClassCd O P cd) (hM : dataMapOk (pCs P) (pSs P) K D M = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) {U T' : Ty}
    (h : resOk D M τ τs ds fo U T' = true) {r r0 : Value} (hr : OfTy (pCs P) (pSs P) U r0)
    (hc : CSame O P (erase U) r r0) :
    lowerR (pCs P) (pSs P) cd K τ τs M U r = lowerR (pCs P) (pSs P) cd K τ τs M U r0 := by
  simp only [resOk, Bool.and_eq_true] at h
  exact resTy_csame hC hM hfo U T' h.2 hr hc

end Class

end Inox.Joined
