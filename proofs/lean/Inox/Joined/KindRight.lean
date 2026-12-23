/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.GuardRight

/-!
# The values of datatypes with fields of any type of elements

The values of a datatype at type arguments whose constructors have fields of kinds of elements
(`KindsA`), such as sets and maps, are lowered along the types of these fields. What `GuardRight` and
`KeyUp` need of the datatypes in a type holds of such datatypes, by induction on the size of the
values: the values that Inox types are of `OfTy` (`kind_ofTy`), the values of the query are what
values are lowered to (`kind_up`), where the constructors of the query are those of the input, what
keys are lowered to is told apart by the SMT values (`kind_key`), and a value of the query with the
SMT value of what a value is lowered to is what the value is lowered to (`kind_right`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy OfTys substParams)

/-- The instances `dom` of datatypes, all lowered along the types of their fields, of the names that
`nm` gives. -/
def kindInsts (dom : Id → List Ty → Bool) (nm : Id → List Ty → Id) : Insts :=
  { rich := dom, name := nm }

mutual
/-- The kinds of `kA`, of types without functions, are those of `ekOf`. -/
theorem ekOf_kindInsts (τ : List (Id × Id)) (dom : Id → List Ty → Bool) (nm : Id → List Ty → Id) :
    ∀ A : Ty, ekOf τ (kindInsts dom nm) A =
      kA τ dom (fun s tps => nm s (erase_all tps)) (fun _ => none) A
  | .ADTType s Us => by simp [ekOf, kA, kindInsts]
  | .RefinementType _ T _ => by simp only [ekOf, kA, ekOf_kindInsts τ dom nm T]
  | .TupleType Ts => by simp only [ekOf, kA, ekOfs_kindInsts τ dom nm Ts]
  | .SetType A => by simp only [ekOf, kA, ekOf_kindInsts τ dom nm A]
  | .MapType A B => by simp only [ekOf, kA, ekOf_kindInsts τ dom nm A, ekOf_kindInsts τ dom nm B]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _ | .FunctionType _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [ekOf, kA]
/-- `ekOf_kindInsts` of each type. -/
theorem ekOfs_kindInsts (τ : List (Id × Id)) (dom : Id → List Ty → Bool) (nm : Id → List Ty → Id) :
    ∀ As : List Ty, ekOfs τ (kindInsts dom nm) As =
      kAs τ dom (fun s tps => nm s (erase_all tps)) (fun _ => none) As
  | [] => rfl
  | A :: As => by simp only [ekOfs, kAs, ekOf_kindInsts τ dom nm A, ekOfs_kindInsts τ dom nm As]
end

theorem ekOf_kind {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {s : Id}
    {Us : List Ty} {e : LK} (h : ekOf τ (kindInsts dom nm) (.ADTType s Us) = some e) :
    dom s Us = true ∧ e = .data (nm s (erase_all Us)) := by
  simp only [ekOf, kindInsts, Bool.and_false, Bool.false_eq_true, ite_false] at h
  split at h <;> cases h
  next h => exact ⟨h, rfl⟩

/-- The fields of a constructor of the query are of their types, without their refinements. -/
theorem paramsTyped_plain {O : Oracle} (hO : O.Sound) {PW P : Program} (hTW : O.TypingWF PW)
    {Rf : List Refinement} {c : Id} : ∀ {fs : List (Id × Ty)} {ws : List Value} {E : Env},
      ParamsTyped O P E ws (refineParams Rf c fs) →
        List.Forall₂ (fun w T => ∃ env, O.has_type P env w T = true) ws (fs.map Prod.snd)
  | [], [], _, _ => .nil
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim
  | (f, T) :: fs, w :: ws, E, ⟨h, hs⟩ => by
    refine .cons ⟨E, ?_⟩ (paramsTyped_plain hO hTW (fs := fs) hs)
    simp only [refineTy] at h
    split at h
    · exact ((has_type_ref hO hTW).mp h).1
    · exact h

variable [FunTyping] [FunCodes]

section
variable {D : List Data} {K : CMap} {C : Codes} {CT : DCodes} {O : Oracle}
  {τ τs : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
  {dk md : Id → List Ty → Bool} {M : List (Ty × Id)} {cs : List Constructor} {ss : List ADTSort}

/-- The values that Inox gives a datatype of `dom` are of it for `OfTy`. -/
theorem kind_ofTy {P : Program} (hO : O.Sound) (hTW : O.TypingWF P)
    (hA : KindsA (pCs P) (pSs P) K.kinds τ dom (fun s tps => nm s (erase_all tps)) (fun _ => none)) :
    ∀ (n : Nat) (s : Id) (args : List Ty) (E : Env) (v : Value),
      dom s (O.resolve_all (env_types E) args) = true → sizeOf v < n →
        O.has_type P E v (.ADTType s args) = true →
          OfTy (pCs P) (pSs P) (.ADTType s (O.resolve_all (env_types E) args)) v
  | 0, _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, s, args, E, v, hd, hs, hv => by
    obtain ⟨fns, cs, ss, is, fe, ft⟩ := P
    obtain ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hlc, hls, htps, hpv, -⟩ :=
      (Inox.Lowered.has_type_adt hO hTW).mp hv
    obtain ⟨tparams', _, _, hls', hlen⟩ := hA.srt s _ hd
    have hls1 : lookup_sort ss s = _ := hls'
    rw [hls] at hls1; cases hls1
    obtain rfl := (Inox.Simplified.lookup_ctor_mem hlc).2
    obtain ⟨ks, hks, -⟩ := hA.fwd s _ hd c fields hlc
    rw [← ekOfs_kindInsts] at hks
    subst htps
    refine .adt hlc hls hlen ?_
    have hsz : ∀ x ∈ vs, sizeOf x < n := fun x hx => by
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.ADTV.sizeOf_spec] at hs
      omega
    simp only [fieldsAt, show lookup_ctor (pCs (.Program fns cs ss is fe ft)) c = _ from hlc,
      show lookup_sort (pSs (.Program fns cs ss is fe ft)) s = _ from hls] at hks
    have key : ∀ (fs : List Param) (vs : List Value) (E' : Env) (ks : List LK),
        env_types E' = bind_types tparams args (env_types E) → (∀ x ∈ vs, sizeOf x < n) →
        ParamsTyped O (.Program fns cs ss is fe ft) E' vs fs →
        ekOfs τ (kindInsts dom nm)
          ((substParams (tparams.zip (O.resolve_all (env_types E) args)) fs).map paramTy) = some ks →
        OfTys cs ss (substParams (tparams.zip (O.resolve_all (env_types E) args)) fs) vs := by
      intro fs
      induction fs with
      | nil => intro vs _ _ _ _ h _; cases vs with | nil => exact .nil | cons => exact h.elim
      | cons p fs ih =>
        obtain ⟨f, T⟩ := p
        intro vs E' ks hE hsz h hks
        cases vs with
        | nil => exact h.elim
        | cons v vs =>
        obtain ⟨hv, hvs⟩ := h
        simp only [substParams, List.map_cons, paramTy, ekOfs] at hks
        split at hks <;> cases hks
        next hk1 hks =>
        rw [← resolve_inst hO tparams args (env_types E) T, ← hE] at hk1
        have h1 := ek_ofTyE (n := n) (Q := fun _ => True) hO hTW (fun _ _ _ _ _ _ _ _ => trivial)
          (fun s args E e _ he v hv ht => kind_ofTy hO hTW hA n s args E v (ekOf_kind he).1 hv ht)
          _ T E' v (Nat.lt_succ_self _) (hsz v (.head _)) trivial hv hk1
        rw [hE, resolve_inst hO tparams args (env_types E) T] at h1
        exact .cons h1 (ih vs (env_bind E' f v) _ (by rw [Inox.Simplified.env_types_bind]; exact hE)
          (fun x hx => hsz x (.tail _ hx)) hvs hks)
    exact key fields vs _ ks rfl hsz hpv hks

/-- The constructor of the input and the fields that `KindsA` gives a construction of the kind of a
datatype of `dom`. -/
theorem kind_ctor
    (hA : KindsA cs ss K.kinds τ dom (fun s tps => nm s (erase_all tps)) (fun _ => none))
    (hDA : DataTyA cs ss D K.name τ τs M dom) {s : Id} {Us : List Ty} (hd : dom s Us = true)
    {c c' : Id} {tps : List Ty} {ks : List LK} (hc : K c tps = some c')
    (hk : K.kinds c tps = some (nm s (erase_all Us), ks)) :
    ∃ fs d i fs', lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      ekOfs τ (kindInsts dom nm) (fieldsAt cs ss s Us c) = some ks ∧
      findCtor D c' = some (d, i, fs') ∧ d.name = lowData M s Us ∧
      fs'.map Prod.snd = lowTys τs M (fieldsAt cs ss s Us c) ∧
      ekTysOk D τ τs M (fieldsAt cs ss s Us c) = true := by
  obtain ⟨rfl, fs, hlc⟩ := hA.bwd s Us hd c tps ks hk
  obtain ⟨ks', hks, hk'⟩ := hA.fwd s Us hd c fs hlc
  rw [hk] at hk'; cases hk'
  obtain ⟨d, i, fs', hf, hn, hfs, hok⟩ := hDA s Us hd c fs hlc
  have hc0 : K.name c (erase_all Us) = some c' := hc
  rw [hc0] at hf
  exact ⟨fs, d, i, fs', hlc, by rw [ekOfs_kindInsts]; exact hks, hf, hn, hfs, hok⟩

/-- What the keys of the datatypes of `dk`, whose fields are of types of keys, are lowered to is told
apart by its SMT value. -/
theorem kind_key (hD : DataOk D) (hF : FoData D)
    (hA : KindsA cs ss K.kinds τ dom (fun s tps => nm s (erase_all tps)) (fun _ => none))
    (hDA : DataTyA cs ss D K.name τ τs M dom)
    (hdk : ∀ s Us, dom s Us = true → dk s Us = true → ∀ c fs,
      lookup_ctor cs c = .Ok (.Constructor c s fs) → keyTysOk τs dk (fieldsAt cs ss s Us c) = true) :
    ∀ n, DataKey D K C CT τ (kindInsts dom nm) dk M n
  | 0 => fun _ _ _ _ _ _ _ h _ => absurd h (Nat.not_lt_zero _)
  | n + 1 => fun s Us e he hk x b hs hx => by
    obtain ⟨hd, rfl⟩ := ekOf_kind he
    cases vk_data.mp hx with
    | @mk c c' tps tps' tps0 ks xs bs hc hks hr =>
    obtain ⟨fs, d, i, fs', hlc, hek, hf, hn, hfs, hok⟩ := kind_ctor hA hDA hd hc hks
    obtain ⟨h1, h2⟩ := keys_right hD hF (kind_key hD hF hA hDA hdk n) hek hok (hdk s Us hd hk c fs hlc)
      (fun y hy => by
        have := List.sizeOf_lt_of_mem hy
        simp only [Value.ADTV.sizeOf_spec] at hs
        omega) (vks_rels.mpr hr)
    refine ⟨.adt h1, fun a ha ht => ?_⟩
    cases a <;> simp only [HasV] at ha
    rename_i c2 tps2 as
    obtain ⟨rfl, d2, i2, fs2, hf2, hn2, has⟩ := ha
    obtain ⟨rfl, hl⟩ := trV_adt_ctor hD hf2 ht
    rw [hf] at hf2; cases hf2
    rw [hfs] at has
    have has := hasVs_iff.mp has
    have hlen : bs.length = as.length := by
      rw [has.length_eq, lowTys_length, ← (Inox.Lowered.vks_length (vks_rels.mpr hr)).1,
        ← (Inox.Lowered.vks_length (vks_rels.mpr hr)).2, ekOfs_length hek]
    simp only [canonD, h2 as has (hl hlen)]

/-- The values of the query of the datatypes of `dk`, whose constructors are those that the
constructors of the input are lowered to, with fields of types of `upTy`, are what values of the
input are lowered to. -/
theorem kind_up {PW : Program} (hO : O.Sound) (hTW : O.TypingWF PW) {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hA : KindsA cs ss K.kinds τ dom (fun s tps => nm s (erase_all tps)) (fun _ => none))
    (hDA : DataTyA cs ss D K.name τ τs M dom)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {E : Id → Bool}
    (hE : FoCtors E K.kinds)
    (hdE : ∀ s Us e, ekOf τ (kindInsts dom nm) (.ADTType s Us) = some e → foK E e = true)
    (hdk : ∀ s Us, dom s Us = true → dk s Us = true →
      (∀ c' d i fs', findCtor D c' = some (d, i, fs') → d.name = lowData M s Us →
        ∃ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) ∧ K c (erase_all Us) = some c') ∧
      ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
        upTys τs dk (fieldsAt cs ss s Us c) = true)
    (hwrap : ∀ a c s, τ.lookup a = some c → τs.lookup a = some s → ∀ E w,
      O.has_type (programWithR D Rf eqs extra fe) E w (.ADTType s []) = true →
        ∃ i tps, w = .ADTV c tps [.IntV i]) :
    ∀ n, DataUp O (programWithR D Rf eqs extra fe) K C CT τ τs (kindInsts dom nm) dk M n
  | 0 => ⟨fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _), hwrap⟩
  | n + 1 => ⟨fun s Us e he hk E' w hs hw => by
    obtain ⟨hd, rfl⟩ := ekOf_kind he
    obtain ⟨c', tps, ws, c0, fields, s0, tparams, inv, eq, rfl, hlc', hls, -, hpv, -⟩ :=
      (Inox.Lowered.has_type_adt hO hTW).mp hw
    obtain rfl := (Inox.Simplified.lookup_ctor_mem hlc').2
    obtain ⟨d, i, fs', hf⟩ := findCtor_of_lookupR Rf hlc'
    have hlc2 := lookup_ctor_ofR Rf hf
    rw [show lookup_ctor _ c' = _ from hlc'] at hlc2; cases hlc2
    obtain ⟨hon, hup⟩ := hdk s Us hd hk
    obtain ⟨c, fs, hlc, hc⟩ := hon _ _ _ _ hf rfl
    obtain ⟨ks, hks, hkk⟩ := hA.fwd s Us hd c fs hlc
    obtain ⟨_, _, _, _, _, hek, hf', _, hfs, _⟩ := kind_ctor hA hDA hd hc hkk
    rw [hf] at hf'; cases hf'
    have ht := paramsTyped_plain hO hTW hpv
    rw [hfs] at ht
    obtain ⟨xs, hx, hv⟩ := eks_up hO hTW (kind_up hO hTW hA hDA hK hE hdE hdk hwrap n) hK hE hdE hek
      (hup c fs hlc) (fun y hy => by
        have := List.sizeOf_lt_of_mem hy
        simp only [Value.ADTV.sizeOf_spec] at hs
        omega) ht
    exact ⟨.ADTV c (erase_all Us) xs, .adt hx, vk_data.mpr (.mk hc hkk (vks_rels.mp hv))⟩, hwrap⟩

/-- The values of the query of the datatypes of `md`, whose fields have maps of keys of `keyTyOk`,
with the SMT value of what a value of the input is lowered to, are what this value is lowered to. -/
theorem kind_right {PW : Program} (hO : O.Sound) (hTW : O.TypingWF PW) (hD : DataOk D) (hF : FoData D)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hA : KindsA cs ss K.kinds τ dom (fun s tps => nm s (erase_all tps)) (fun _ => none))
    (hDA : DataTyA cs ss D K.name τ τs M dom)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {E : Id → Bool}
    (hE : ElCtors E K.kinds)
    (hdE : ∀ s Us e, ekOf τ (kindInsts dom nm) (.ADTType s Us) = some e → elK E e = true)
    (hne : ∀ c, sort_equality (programWithR D Rf eqs extra fe) c = none)
    (hL : ElLow D K C CT cs ss τ τs (kindInsts dom nm) M)
    (hkey : ∀ n, DataKey D K C CT τ (kindInsts dom nm) dk M n)
    (hup : ∀ n, DataUp O (programWithR D Rf eqs extra fe) K C CT τ τs (kindInsts dom nm) dk M n)
    (hmd : ∀ s Us, dom s Us = true → md s Us = true → ∀ c fs,
      lookup_ctor cs c = .Ok (.Constructor c s fs) →
        mapsKeysOk τs dk md (fieldsAt cs ss s Us c) = true) :
    ∀ n, DataRight D K C CT O (programWithR D Rf eqs extra fe) cs ss τ (kindInsts dom nm) md M n
  | 0 => fun _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | n + 1 => fun s Us e he hm v v' w E' hs hv hk ht hw hwt => by
    obtain ⟨hd, rfl⟩ := ekOf_kind he
    obtain ⟨c1, ys, fs1, _, _, _, rfl, hc1, -, hys⟩ := ofTy_adt hv
    cases vk_data.mp hk with
    | @mk _ c' _ tps' tps0 ks _ vs' hc hks hr =>
    obtain ⟨fs, d, i, fs', hlc, hek, hf, hn, hfs, hok⟩ := kind_ctor hA hDA hd hc hks
    obtain ⟨c2, tps2, ws, c0, fields, s0, tparams, inv, eq, rfl, hlc', -, -, hpv, -⟩ :=
      (Inox.Lowered.has_type_adt hO hTW).mp hwt
    simp only [HasV] at hw
    obtain ⟨rfl, d2, i2, fs2, hf2, hn2, hws⟩ := hw
    obtain ⟨rfl, hl⟩ := trV_adt_ctor hD hf2 ht
    rw [hf] at hf2; cases hf2
    have hlc2 := lookup_ctor_ofR Rf hf
    rw [show lookup_ctor _ c' = _ from hlc'] at hlc2; cases hlc2
    have hts := paramsTyped_plain hO hTW hpv
    rw [hfs] at hts hws
    have hws := hasVs_iff.mp hws
    have hlen : vs'.length = ws.length := by
      rw [hws.length_eq, lowTys_length, ← (Inox.Lowered.vks_length (vks_rels.mpr hr)).1,
        ← (Inox.Lowered.vks_length (vks_rels.mpr hr)).2, ekOfs_length hek]
    exact vk_data.mpr (.mk hc hks (vks_rels.mp (eks_right hO hTW hD hF
      (kind_right hO hTW hD hF hA hDA hK hE hdE hne hL hkey hup hmd n) hkey (hup n) hE hdE hK hne
      hL hek hok (hmd s Us hd hm c1 fs hlc) (fun y hy => by
        have := List.sizeOf_lt_of_mem hy
        simp only [Value.ADTV.sizeOf_spec] at hs
        omega) hys (vks_rels.mpr hr) (hl hlen) hws hts)))

end

end Inox.Joined
