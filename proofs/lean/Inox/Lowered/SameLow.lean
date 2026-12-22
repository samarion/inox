/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.KindLike

/-!
# Values that are lowered alike are equal for the semantics

First-order values of a kind have the same normal form (`canonD`) exactly when the values that they
are lowered to have the same normal form (`vk_canonD`): the lowering keeps the equality of the
semantics, at every kind but that of closures, whatever the program of Logos, and whether it reads
sets and maps position by position or by their members and lookups.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Classical

/-- A first-order value: without closures and propositions in it, also in sets and maps. -/
inductive FoV : Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : FoV v
  | tuple {vs : List Value} (h : ∀ x ∈ vs, FoV x) : FoV (.TupleV vs)
  | adt {c : Id} {tps : List Ty} {vs : List Value} (h : ∀ x ∈ vs, FoV x) : FoV (.ADTV c tps vs)
  | set {A : Ty} {xs : List Value} (h : ∀ x ∈ xs, FoV x) : FoV (.SetV A xs)
  | map {A B : Ty} {es : List MapEntry} {d : Value} (hd : FoV d)
      (hk : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV a)
      (hw : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV b) : FoV (.MapV A B es d)

theorem foV_tuple {vs : List Value} (h : FoV (.TupleV vs)) : ∀ x ∈ vs, FoV x := by
  cases h with
  | prim h => simp [IsPrim] at h
  | tuple h => exact h

theorem foV_adt {c : Id} {tps : List Ty} {vs : List Value} (h : FoV (.ADTV c tps vs)) :
    ∀ x ∈ vs, FoV x := by
  cases h with
  | prim h => simp [IsPrim] at h
  | adt h => exact h

theorem foV_set {A : Ty} {xs : List Value} (h : FoV (.SetV A xs)) : ∀ x ∈ xs, FoV x := by
  cases h with
  | prim h => simp [IsPrim] at h
  | set h => exact h

theorem foV_map {A B : Ty} {es : List MapEntry} {d : Value} (h : FoV (.MapV A B es d)) :
    FoV d ∧ ∀ a b, MapEntry.MapEntry a b ∈ es → FoV a ∧ FoV b := by
  cases h with
  | prim h => simp [IsPrim] at h
  | map hd hk hw => exact ⟨hd, fun a b h => ⟨hk a b h, hw a b h⟩⟩

theorem canonD_prim {v : Value} (h : IsPrim v = true) : canonD v = v := by
  cases v <;> simp_all [IsPrim, canonD]

/-! ## Normal forms of maps by the classes of their keys -/

/-- A lookup in normal forms finds the first entry of the class of the key. -/
theorem lookupC_cls (v d : Value) : ∀ es : List MapEntry,
    lookupC (canonDE es) v (canonD d) = canonD (clsVal d (keyCls v es))
  | [] => rfl
  | .MapEntry k b :: es => by
    simp only [canonDE, lookupC, lookupC_cls v d es]
    by_cases h : canonD k = v <;> simp [h, keyCls, entryKey, entryVal, clsVal]

/-- Maps have the same normal form exactly when their defaults and their lookups of each class of
keys have. -/
theorem canonD_map_cls {A B A' B' : Ty} {xs ys : List MapEntry} {d e : Value} :
    canonD (.MapV A B xs d) = canonD (.MapV A' B' ys e) ↔ canonD d = canonD e ∧
      ∀ v, canonD (clsVal d (keyCls v xs)) = canonD (clsVal e (keyCls v ys)) := by
  have hn : ∀ es δ, ((firstKeys (canonDE es)).filter fun e => entryVal e ≠ δ) =
      mapNF (canonDE es) δ := fun _ _ => rfl
  simp only [canonD, Value.MapV.injEq, true_and, hn, ← lookupC_cls]
  constructor
  · rintro ⟨hs, hd⟩
    rw [← hd] at hs ⊢
    exact ⟨rfl, sortE_mapNF_eq.mp hs⟩
  · rintro ⟨hd, h⟩
    rw [← hd] at h ⊢
    exact ⟨sortE_mapNF_eq.mpr h, rfl⟩

theorem keyCls_nil {v : Value} {es : List MapEntry}
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → canonD a ≠ v) : keyCls v es = [] := by
  simp only [keyCls, List.filter_eq_nil_iff, decide_eq_true_eq]
  rintro ⟨a, b⟩ hm
  exact h a b hm

/-- Related entries have related first entries of classes of keys that are related. -/
theorem clsVal_pwe {Rk Rw : Value → Value → Prop} {d d' v v' : Value} (hd : Rw d d') :
    ∀ {xs xs' : List MapEntry}, PwE Rk Rw xs xs' →
      (∀ a a', Rk a a' → (canonD a = v ↔ canonD a' = v')) →
      Rw (clsVal d (keyCls v xs)) (clsVal d' (keyCls v' xs'))
  | [], [], _, _ => hd
  | .MapEntry a b :: _, .MapEntry a' b' :: _, ⟨h1, h2, h3⟩, hk => by
    have := clsVal_pwe hd h3 hk
    by_cases h : canonD a = v
    · simpa [keyCls, entryKey, entryVal, h, (hk a a' h1).mp h, clsVal] using h2
    · have h' : canonD a' ≠ v' := fun e => h ((hk a a' h1).mpr e)
      simpa [keyCls, entryKey, h, h'] using this
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [PwE] at h

theorem pwe_mem_left {Rk Rw : Value → Value → Prop} : ∀ {xs xs' : List MapEntry},
    PwE Rk Rw xs xs' → ∀ a b, MapEntry.MapEntry a b ∈ xs → ∃ a', Rk a a'
  | .MapEntry _ _ :: _, .MapEntry a' _ :: _, ⟨h1, _, h3⟩, a, b, hm => by
    rcases List.mem_cons.mp hm with h | h
    · cases h; exact ⟨a', h1⟩
    · exact pwe_mem_left h3 a b h
  | [], [], _, _, _, hm => by simp at hm
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp [PwE] at h

theorem pwe_flip {Rk Rw : Value → Value → Prop} : ∀ {xs xs' : List MapEntry},
    PwE Rk Rw xs xs' → PwE (fun a b => Rk b a) (fun a b => Rw b a) xs' xs
  | [], [], _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨h1, h2, h3⟩ => ⟨h1, h2, pwe_flip h3⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [PwE] at h

/-- `R` relates values with the same normal form to values with the same normal form, and back. -/
def KeepsD (R : Value → Value → Prop) : Prop :=
  ∀ a a' b b', R a a' → R b b' → (canonD a = canonD b ↔ canonD a' = canonD b')

theorem KeepsD.flip {R : Value → Value → Prop} (h : KeepsD R) : KeepsD fun a b => R b a :=
  fun a a' b b' h1 h2 => (h a' a b' b h1 h2).symm

private theorem map_keepsD_mp {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (hw : KeepsD Rw)
    {A B A' B' A2 B2 A2' B2' : Ty} {xs xs' ys ys' : List MapEntry} {d d' e e' : Value}
    (hx : PwE Rk Rw xs xs') (hd : Rw d d') (hy : PwE Rk Rw ys ys') (he : Rw e e')
    (h : canonD (.MapV A' B' xs' d') = canonD (.MapV A2' B2' ys' e')) :
    canonD (.MapV A B xs d) = canonD (.MapV A2 B2 ys e) := by
  obtain ⟨hde, hl⟩ := canonD_map_cls.mp h
  have hde' := (hw _ _ _ _ hd he).mpr hde
  refine canonD_map_cls.mpr ⟨hde', fun v => ?_⟩
  have key : (∃ a a', Rk a a' ∧ canonD a = v) →
      canonD (clsVal d (keyCls v xs)) = canonD (clsVal e (keyCls v ys)) := by
    rintro ⟨a, a', ha, rfl⟩
    exact (hw _ _ _ _
      (clsVal_pwe hd hx fun b b' hb => hk b b' a a' hb ha)
      (clsVal_pwe he hy fun b b' hb => hk b b' a a' hb ha)).mpr (hl (canonD a'))
  by_cases h1 : ∃ a b, MapEntry.MapEntry a b ∈ xs ∧ canonD a = v
  · obtain ⟨a, b, hm, hv⟩ := h1
    obtain ⟨a', ha⟩ := pwe_mem_left hx a b hm
    exact key ⟨a, a', ha, hv⟩
  by_cases h2 : ∃ a b, MapEntry.MapEntry a b ∈ ys ∧ canonD a = v
  · obtain ⟨a, b, hm, hv⟩ := h2
    obtain ⟨a', ha⟩ := pwe_mem_left hy a b hm
    exact key ⟨a, a', ha, hv⟩
  rw [keyCls_nil fun a b hm hv => h1 ⟨a, b, hm, hv⟩, keyCls_nil fun a b hm hv => h2 ⟨a, b, hm, hv⟩]
  exact hde'

/-- Maps related entry by entry have the same normal form exactly when those that they are related to
have. -/
theorem map_keepsD {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (hw : KeepsD Rw)
    {A B A' B' A2 B2 A2' B2' : Ty} {xs xs' ys ys' : List MapEntry} {d d' e e' : Value}
    (hx : PwE Rk Rw xs xs') (hd : Rw d d') (hy : PwE Rk Rw ys ys') (he : Rw e e') :
    canonD (.MapV A B xs d) = canonD (.MapV A2 B2 ys e) ↔
      canonD (.MapV A' B' xs' d') = canonD (.MapV A2' B2' ys' e') :=
  ⟨map_keepsD_mp hk.flip hw.flip (pwe_flip hx) hd (pwe_flip hy) he, map_keepsD_mp hk hw hx hd hy he⟩

private theorem set_keepsD_mp {R : Value → Value → Prop} (hR : KeepsD R) {A B A' B' : Ty}
    {xs xs' ys ys' : List Value} (hx : Pm R xs xs') (hy : Pm R ys ys')
    (h : canonD (.SetV A' xs') = canonD (.SetV B' ys')) :
    canonD (.SetV A xs) = canonD (.SetV B ys) := by
  obtain ⟨h1, h2⟩ := canonD_set_eq.mp h
  refine canonD_set_eq.mpr ⟨fun x hm => ?_, fun y hm => ?_⟩
  · obtain ⟨x', hx', hr⟩ := hx.1 x hm
    obtain ⟨y', hy', e⟩ := h1 x' hx'
    obtain ⟨y, hy, hr'⟩ := hy.2 y' hy'
    exact ⟨y, hy, (hR _ _ _ _ hr' hr).mpr e⟩
  · obtain ⟨y', hy', hr⟩ := hy.1 y hm
    obtain ⟨x', hx', e⟩ := h2 y' hy'
    obtain ⟨x, hx, hr'⟩ := hx.2 x' hx'
    exact ⟨x, hx, (hR _ _ _ _ hr' hr).mpr e⟩

/-- Sets related member by member have the same normal form exactly when those that they are related
to have. -/
theorem set_keepsD {R : Value → Value → Prop} (hR : KeepsD R) {A B A' B' : Ty}
    {xs xs' ys ys' : List Value} (hx : Pm R xs xs') (hy : Pm R ys ys') :
    canonD (.SetV A xs) = canonD (.SetV B ys) ↔
      canonD (.SetV A' xs') = canonD (.SetV B' ys') :=
  ⟨set_keepsD_mp hR.flip ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩, set_keepsD_mp hR hx hy⟩

theorem pm_and {R : Value → Value → Prop} {F : Value → Prop} {xs xs' : List Value}
    (h : Pm R xs xs') (hF : ∀ x ∈ xs, F x) : Pm (fun a b => F a ∧ R a b) xs xs' :=
  ⟨fun x hx => let ⟨x', hx', r⟩ := h.1 x hx; ⟨x', hx', hF x hx, r⟩,
    fun x' hx' => let ⟨x, hx, r⟩ := h.2 x' hx'; ⟨x, hx, hF x hx, r⟩⟩

theorem pwe_and {Rk Rw : Value → Value → Prop} {F G : Value → Prop} :
    ∀ {xs xs' : List MapEntry}, PwE Rk Rw xs xs' →
      (∀ a b, MapEntry.MapEntry a b ∈ xs → F a ∧ G b) →
      PwE (fun a b => F a ∧ Rk a b) (fun a b => G a ∧ Rw a b) xs xs'
  | [], [], _, _ => trivial
  | .MapEntry a b :: _, .MapEntry _ _ :: _, ⟨h1, h2, h3⟩, hF =>
    ⟨⟨(hF a b (.head _)).1, h1⟩, ⟨(hF a b (.head _)).2, h2⟩,
      pwe_and h3 fun a b hm => hF a b (.tail _ hm)⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [PwE] at h

/-! ## The lowering keeps normal forms -/

mutual
/-- A first-order value of the type `T`, as far as `T` says the type arguments of the datatype
values in it, where the fields of a constructor at its type arguments are of the types of `F`. -/
inductive TyV (F : Id → List Ty → List Ty) : Ty → Value → Prop where
  | prim {T : Ty} {v : Value} (h : IsPrim v = true) : TyV F T v
  | tuple {Ts : List Ty} {vs : List Value} (h : TyVs F Ts vs) : TyV F (.TupleType Ts) (.TupleV vs)
  | adt {s c : Id} {tps : List Ty} {vs : List Value} (h : TyVs F (F c tps) vs) :
      TyV F (.ADTType s tps) (.ADTV c tps vs)
  | set {T A : Ty} {xs : List Value} (h : ∀ x ∈ xs, TyV F T x) : TyV F (.SetType T) (.SetV A xs)
  | map {T U A B : Ty} {es : List MapEntry} {d : Value} (hd : TyV F U d)
      (hk : ∀ a b, MapEntry.MapEntry a b ∈ es → TyV F T a)
      (hw : ∀ a b, MapEntry.MapEntry a b ∈ es → TyV F U b) :
      TyV F (.MapType T U) (.MapV A B es d)
/-- `TyV` position by position. -/
inductive TyVs (F : Id → List Ty → List Ty) : List Ty → List Value → Prop where
  | nil : TyVs F [] []
  | cons {T : Ty} {Ts : List Ty} {v : Value} {vs : List Value} (h : TyV F T v) (hs : TyVs F Ts vs) :
      TyVs F (T :: Ts) (v :: vs)
end

theorem tyV_tuple {F : Id → List Ty → List Ty} {T : Ty} {vs : List Value}
    (h : TyV F T (.TupleV vs)) : ∃ Ts, T = .TupleType Ts ∧ TyVs F Ts vs := by
  cases h with
  | prim h => simp [IsPrim] at h
  | tuple h => exact ⟨_, rfl, h⟩

theorem tyV_adt {F : Id → List Ty → List Ty} {T : Ty} {c : Id} {tps : List Ty} {vs : List Value}
    (h : TyV F T (.ADTV c tps vs)) : ∃ s, T = .ADTType s tps ∧ TyVs F (F c tps) vs := by
  cases h with
  | prim h => simp [IsPrim] at h
  | adt h => exact ⟨_, rfl, h⟩

theorem tyV_set {F : Id → List Ty → List Ty} {T A : Ty} {xs : List Value}
    (h : TyV F T (.SetV A xs)) : ∃ U, T = .SetType U ∧ ∀ x ∈ xs, TyV F U x := by
  cases h with
  | prim h => simp [IsPrim] at h
  | set h => exact ⟨_, rfl, h⟩

theorem tyV_map {F : Id → List Ty → List Ty} {T A B : Ty} {es : List MapEntry} {d : Value}
    (h : TyV F T (.MapV A B es d)) : ∃ U W, T = .MapType U W ∧ TyV F W d ∧
      ∀ a b, MapEntry.MapEntry a b ∈ es → TyV F U a ∧ TyV F W b := by
  cases h with
  | prim h => simp [IsPrim] at h
  | map hd hk hw => exact ⟨_, _, rfl, hd, fun a b h => ⟨hk a b h, hw a b h⟩⟩

section Low
variable {K : Id → List Ty → Option Id} {C : Codes} {F : Id → List Ty → List Ty}

mutual
/-- First-order values of a type related by `VR` have the same normal form exactly when the values of Logos
have. -/
theorem vr_canonD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hrp : C.Plain) :
    ∀ {T : Ty} {x a y b : Value}, VR K C x a → VR K C y b → TyV F T x → TyV F T y →
      (canonD x = canonD y ↔ canonD a = canonD b)
  | _, _, _, _, _, .prim hp, h2, _, fy => by
    cases h2 with
    | prim _ => exact Iff.rfl
    | adt _ _ | tuple _ => rw [canonD_prim hp]; constructor <;> rintro rfl <;> simp [canonD, IsPrim] at hp
    | code _ _ | prop _ _ _ _ => cases fy; simp_all [IsPrim]
    | set _ _ | map _ _ _ _ => simp [canonD]
  | _, _, _, _, _, .adt hc hs, h2, fx, fy => by
    cases h2 with
    | prim hp => cases ‹Value› <;> simp_all [IsPrim, canonD]
    | adt hc' hs' =>
      obtain ⟨s, rfl, gx⟩ := tyV_adt fx
      obtain ⟨s', e, gy⟩ := tyV_adt fy
      cases e
      rw [hrp.1] at hs hs'
      simp only [canonD, Value.ADTV.injEq, true_and]
      refine ⟨fun ⟨e, h⟩ => ?_, fun ⟨e, h⟩ => ?_⟩
      · subst e; exact ⟨Option.some.inj (hc.symm.trans hc'), (vrs_canonDs hK hrp hs hs' gx gy).mp h⟩
      · subst e; obtain rfl := hK _ _ _ _ _ hc hc'; exact ⟨rfl, (vrs_canonDs hK hrp hs hs' gx gy).mpr h⟩
    | tuple _ | set _ _ | map _ _ _ _ => simp [canonD]
    | code _ _ | prop _ _ _ _ => cases fy; simp_all [IsPrim]
  | _, _, _, _, _, .tuple hs, h2, fx, fy => by
    cases h2 with
    | prim hp => cases ‹Value› <;> simp_all [IsPrim, canonD]
    | tuple hs' =>
      obtain ⟨Ts, rfl, gx⟩ := tyV_tuple fx
      obtain ⟨_, e, gy⟩ := tyV_tuple fy
      cases e
      simpa only [canonD, Value.TupleV.injEq] using vrs_canonDs hK hrp hs hs' gx gy
    | adt _ _ | set _ _ | map _ _ _ _ => simp [canonD]
    | code _ _ | prop _ _ _ _ => cases fy; simp_all [IsPrim]
  | _, _, _, _, _, .code _ _, _, fx, _ => by cases fx; simp_all [IsPrim]
  | _, _, _, _, _, .prop _ _ _ _, _, fx, _ => by cases fx; simp_all [IsPrim]
  | _, _, _, _, _, .set _ _, h2, _, fy => by
    cases h2 with
    | prim hp => simp [canonD]
    | adt _ _ | tuple _ | set _ _ | map _ _ _ _ => simp [canonD]
    | code _ _ | prop _ _ _ _ => cases fy; simp_all [IsPrim]
  | _, _, _, _, _, .map _ _ _ _, h2, _, fy => by
    cases h2 with
    | prim hp => simp [canonD]
    | adt _ _ | tuple _ | set _ _ | map _ _ _ _ => simp [canonD]
    | code _ _ | prop _ _ _ _ => cases fy; simp_all [IsPrim]

theorem vrs_canonDs (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hrp : C.Plain) :
    ∀ {Ts : List Ty} {xs as ys bs : List Value}, VRs K C xs as → VRs K C ys bs →
      TyVs F Ts xs → TyVs F Ts ys → (canonDs xs = canonDs ys ↔ canonDs as = canonDs bs)
  | _, _, _, _, _, .nil, h2, _, _ => by cases h2 <;> simp [canonDs]
  | _, _, _, _, _, .cons h hs, h2, fx, fy => by
    cases h2 with
    | nil => simp [canonDs]
    | cons h' hs' =>
      cases fx with
      | cons f1 f2 =>
      cases fy with
      | cons g1 g2 =>
      simp only [canonDs, List.cons.injEq]
      exact and_congr (vr_canonD hK hrp h h' f1 g1) (vrs_canonDs hK hrp hs hs' f2 g2)
end

/-- First-order values of a type of a kind of elements have the same normal form exactly when the values that
they are lowered to have. -/
theorem ve_keepsD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hrp : C.Plain) (e : EK) (T : Ty) :
    KeepsD fun a b => TyV F T a ∧ VE K C e a b := by
  induction e generalizing T with
  | prim p => rintro a a' b b' ⟨-, -, rfl⟩ ⟨-, -, rfl⟩; exact Iff.rfl
  | wrap c =>
    rintro a a' b b' ⟨-, i, _, rfl, rfl⟩ ⟨-, j, _, rfl, rfl⟩
    simp [canonD, canonDs]
  | data s => rintro a a' b b' ⟨fa, ha⟩ ⟨fb, hb⟩; exact vr_canonD hK hrp ha hb fa fb
  | set e ih =>
    rintro a a' b b' ⟨fa, ha⟩ ⟨fb, hb⟩
    cases a <;> cases a' <;> simp only [VE] at ha
    cases b <;> cases b' <;> simp only [VE] at hb
    obtain ⟨U, rfl, ga⟩ := tyV_set fa
    obtain ⟨_, e, gb⟩ := tyV_set fb
    cases e
    exact set_keepsD (ih U) (pm_and ha ga) (pm_and hb gb)

theorem tyV_clsVal {U W : Ty} {d v : Value} {es : List MapEntry} (hd : TyV F W d)
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → TyV F U a ∧ TyV F W b) :
    TyV F W (clsVal d (keyCls v es)) := by
  simp only [clsVal]
  cases hc : (keyCls v es).head? with
  | none => exact hd
  | some e =>
    obtain ⟨a, b⟩ := e
    exact (h a b (mem_keyCls.mp (List.mem_of_mem_head? hc)).1).2

/-- A map has the normal form of the entries that it is lowered to. -/
theorem canonD_keyStableD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hrp : C.Plain) {CT : DCodes}
    {k w : EK} {A B A' B' : Ty} {xs ys xs' : List MapEntry} {d d' : Value} (hsub : ys ⊆ xs)
    (hs : KeyStableD (EntUp K C CT w) d ys xs) (he : VEntries K C k w ys xs') (hd : VE K C w d d')
    {T : Ty} (hf : TyV F T (.MapV A B xs d)) :
    canonD (.MapV A B xs d) = canonD (.MapV A' B' ys d) := by
  obtain ⟨U, W, rfl, fd, fe⟩ := tyV_map hf
  refine canonD_map_cls.mpr ⟨rfl, fun v => ?_⟩
  have hr : ∃ r, VE K C w (clsVal d (keyCls v ys)) r := by
    clear hs hsub
    induction ys generalizing xs' with
    | nil => exact ⟨d', hd⟩
    | cons e ys ih =>
      cases xs' with
      | nil => simp [PwE] at he
      | cons e' xs' =>
        obtain ⟨a, b⟩ := e
        obtain ⟨a', b'⟩ := e'
        obtain ⟨-, h2, h3⟩ := he
        obtain ⟨r, hr⟩ := ih h3
        by_cases h : canonD a = v
        · exact ⟨b', by simpa [keyCls, entryKey, entryVal, h, clsVal] using h2⟩
        · exact ⟨r, by simpa [keyCls, entryKey, h] using hr⟩
  obtain ⟨r, hr⟩ := hr
  exact (ve_keepsD hK hrp w W _ r _ r ⟨tyV_clsVal fd fe, (hs v).1.1 r hr⟩
    ⟨tyV_clsVal fd fun a b hm => fe a b (hsub hm), hr⟩).mpr rfl

theorem bif_left {c : Bool} {p q : Prop} (h : bif c then p else p ∧ q) : p := by
  cases c
  · exact h.1
  · exact h

theorem rmCode_inj {m m' : RoundingMode} (h : rmCode m = rmCode m') : m = m' := by
  cases m <;> cases m' <;> simp_all [rmCode]

mutual
/-- First-order values of a type of a kind have the same normal form exactly when the values that they are
lowered to have: values that are lowered to one value, up to the order of the elements of sets and
of the entries of maps, are equal for the semantics, and equal values are lowered to equal ones. -/
theorem vk_canonD (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hrp : C.Plain) {CT CT' : DCodes} :
    ∀ {k : LK} {T : Ty} {x a y b : Value}, k.noFn = true → VK K C k x a CT → VK K C k y b CT' →
      TyV F T x → TyV F T y → (canonD x = canonD y ↔ canonD a = canonD b)
  | .int, _, _, _, _, _, _, h1, h2, fx, fy | .prim, _, _, _, _, _, _, h1, h2, fx, fy
  | .any, _, _, _, _, _, _, h1, h2, fx, fy | .bool, _, _, _, _, _, _, h1, h2, fx, fy
  | .bv _ _, _, _, _, _, _, _, h1, h2, fx, fy | .real, _, _, _, _, _, _, h1, h2, fx, fy
  | .str, _, _, _, _, _, _, h1, h2, fx, fy => by
    simp only [VK] at h1 h2; exact vr_canonD hK hrp h1 h2 fx fy
  | .data _, _, _, _, _, _, _, h1, h2, fx, fy | .code _, _, _, _, _, _, _, h1, h2, fx, fy => by
    simp only [VK] at h1 h2
    exact vr_canonD hK hrp (bif_left h1) (bif_left h2) fx fy
  | .wrap c, _, _, _, _, _, _, h1, h2, _, _ => by
    simp only [VK] at h1 h2
    obtain ⟨i, _, rfl, rfl⟩ := h1
    obtain ⟨j, _, rfl, rfl⟩ := h2
    simp [canonD, canonDs]
  | .char, _, _, _, _, _, _, h1, h2, _, _ => by
    simp only [VK] at h1 h2
    obtain ⟨i, rfl, rfl⟩ := h1
    obtain ⟨j, rfl, rfl⟩ := h2
    simp [canonD]
  | .unit, _, _, _, _, _, _, h1, h2, _, _ => by
    simp only [VK] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    simp
  | .sbv _, _, _, _, _, _, _, h1, h2, _, _ => by
    simp only [VK] at h1 h2
    obtain ⟨i, rfl, rfl⟩ := h1
    obtain ⟨j, rfl, rfl⟩ := h2
    simp [canonD]
  | .fp _ _, _, _, _, _, _, _, h1, h2, _, _ => by
    simp only [VK] at h1 h2
    obtain ⟨i, rfl, rfl⟩ := h1
    obtain ⟨j, rfl, rfl⟩ := h2
    simp [canonD]
  | .rm, _, _, _, _, _, _, h1, h2, _, _ => by
    simp only [VK] at h1 h2
    obtain ⟨i, rfl, rfl⟩ := h1
    obtain ⟨j, rfl, rfl⟩ := h2
    simp only [canonD, Value.RoundingModeV.injEq, Value.BVV.injEq, true_and]
    exact ⟨fun h => by rw [h], rmCode_inj⟩
  | .fn _ _, _, _, _, _, _, hk, _, _, _, _ => by simp [LK.noFn] at hk
  | .tuple ks, T, x, a, y, b, hk, h1, h2, fx, fy => by
    cases x <;> cases a <;> simp only [VK] at h1
    cases y <;> cases b <;> simp only [VK] at h2
    obtain ⟨Ts, rfl, gx⟩ := tyV_tuple fx
    obtain ⟨_, e, gy⟩ := tyV_tuple fy
    cases e
    simpa only [canonD, Value.TupleV.injEq] using
      vks_canonDs hK hrp (by simpa only [LK.noFn] using hk) h1 h2 gx gy
  | .tupd c ks, T, x, a, y, b, hk, h1, h2, fx, fy => by
    cases x <;> cases a <;> simp only [VK] at h1
    cases y <;> cases b <;> simp only [VK] at h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    obtain ⟨Ts, rfl, gx⟩ := tyV_tuple fx
    obtain ⟨_, e, gy⟩ := tyV_tuple fy
    cases e
    simpa only [canonD, Value.TupleV.injEq, Value.ADTV.injEq, true_and] using
      vks_canonDs hK hrp (by simpa only [LK.noFn] using hk) h1 h2 gx gy
  | .set e, T, x, a, y, b, _, h1, h2, fx, fy => by
    cases x <;> cases a <;> simp only [VK] at h1
    cases y <;> cases b <;> simp only [VK] at h2
    obtain ⟨U, rfl, gx⟩ := tyV_set fx
    obtain ⟨_, e', gy⟩ := tyV_set fy
    cases e'
    exact set_keepsD (ve_keepsD hK hrp e U) (pm_and (pw_pm h1) gx) (pm_and (pw_pm h2) gy)
  | .mset e, T, x, a, y, b, _, h1, h2, fx, fy => by
    cases x <;> cases a <;> simp only [VK] at h1
    cases y <;> cases b <;> simp only [VK] at h2
    obtain ⟨U, rfl, gx⟩ := tyV_set fx
    obtain ⟨_, e', gy⟩ := tyV_set fy
    cases e'
    exact set_keepsD (ve_keepsD hK hrp e U) (pm_and h1 gx) (pm_and h2 gy)
  | .map k w, T, x, a, y, b, _, h1, h2, fx, fy => by
    cases x <;> cases a <;> simp only [VK] at h1
    cases y <;> cases b <;> simp only [VK] at h2
    obtain ⟨U, W, rfl, fd, fe⟩ := tyV_map fx
    obtain ⟨_, _, e', fd', fe'⟩ := tyV_map fy
    cases e'
    replace h1 := bif_left h1
    replace h2 := bif_left h2
    exact map_keepsD (ve_keepsD hK hrp k U) (ve_keepsD hK hrp w W) (pwe_and h1.1 fe) ⟨fd, h1.2⟩
      (pwe_and h2.1 fe') ⟨fd', h2.2⟩
  | .mmap k w, T, x, a, y, b, _, h1, h2, fx, fy => by
    cases x <;> cases a <;> simp only [VK] at h1
    cases y <;> cases b <;> simp only [VK] at h2
    obtain ⟨U, W, rfl, fd, fe⟩ := tyV_map fx
    obtain ⟨_, _, e', fd', fe'⟩ := tyV_map fy
    cases e'
    obtain ⟨hd, xr, hsx, hkx, hex, -⟩ := h1
    obtain ⟨hd', yr, hsy, hky, hey, -⟩ := h2
    rw [hrp.2] at hkx hky
    rw [canonD_keyStableD (A' := .UnitType) (B' := .UnitType) hK hrp hsx hkx hex hd fx,
      canonD_keyStableD (A' := .UnitType) (B' := .UnitType) hK hrp hsy hky hey hd' fy]
    exact map_keepsD (ve_keepsD hK hrp k U) (ve_keepsD hK hrp w W)
      (pwe_and hex fun a b hm => fe a b (hsx hm)) ⟨fd, hd⟩
      (pwe_and hey fun a b hm => fe' a b (hsy hm)) ⟨fd', hd'⟩

/-- `vk_canonD` position by position. -/
theorem vks_canonDs (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hrp : C.Plain) {CT CT' : DCodes} :
    ∀ {ks : List LK} {Ts : List Ty} {xs as ys bs : List Value}, LK.noFns ks = true →
      VKs K C ks xs as CT → VKs K C ks ys bs CT' → TyVs F Ts xs → TyVs F Ts ys →
      (canonDs xs = canonDs ys ↔ canonDs as = canonDs bs)
  | [], _, xs, as, ys, bs, _, h1, h2, _, _ => by
    cases xs <;> cases as <;> simp only [VKs] at h1
    cases ys <;> cases bs <;> simp only [VKs] at h2
    simp
  | k :: ks, _, xs, as, ys, bs, hk, h1, h2, fx, fy => by
    cases xs <;> cases as <;> simp only [VKs] at h1
    cases ys <;> cases bs <;> simp only [VKs] at h2
    simp only [LK.noFns, Bool.and_eq_true] at hk
    simp only [canonDs, List.cons.injEq]
    cases fx with
    | cons f1 f2 =>
    cases fy with
    | cons g1 g2 =>
    exact and_congr (vk_canonD hK hrp hk.1 h1.1 h2.1 f1 g1) (vks_canonDs hK hrp hk.2 h1.2 h2.2 f2 g2)
end

end Low

end Inox.Lowered
