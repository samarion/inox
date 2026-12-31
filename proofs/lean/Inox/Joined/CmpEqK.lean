/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CmpEq
public import Inox.NormalFormK
public import Inox.ValueCount
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The equality compares values by their key-aware normal forms

The semantics compares two maps whose keys are Booleans or bit-vectors key by key once their keys
cover the type, whatever their defaults. The normal form `canonK` keeps of such a map only the value
that it gives each key of the type (`NormalFormK`). At the types of `CmpTyK`, which are those of
`CmpTy` whose maps may also have such keys, the equality of the semantics compares two values
without closures by `canonK` (`value_eq_cmpK`): no comparison sees the default of a map whose keys
cover their type, and so, as the operations on maps only look up keys, no evaluation does.

The values must hold no closures: a closure in the default of a map is seen by `contains_function`,
and so by the operations on sets, even where the default is never looked up.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Inox.KeyCount (keyCard finKey)
open Classical

/-! ## Counting the classes of keys -/

section Keys
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

/-- The classes of the keys of entries. -/
noncomputable def keySet (es : List MapEntry) : Finset Int := (es.map fun e => eqKey (entryKey e)).toFinset

omit hO in
theorem mem_keySet {κ : Int} {es : List MapEntry} : κ ∈ keySet es ↔ clsE κ es ≠ [] := by
  simp [keySet, clsE, List.filter_eq_nil_iff]

omit hO in
/-- Entries with the same classes of keys have the same classes of keys. -/
theorem keySet_eq {xs xs' : List MapEntry} (h : ∀ κ, clsE κ xs = [] ↔ clsE κ xs' = []) :
    keySet xs = keySet xs' := by
  ext κ; rw [mem_keySet, mem_keySet]; exact not_congr (h κ)

omit hO in
theorem append_entries_eq : ∀ {xs ys : List MapEntry}, append_entries xs ys = xs ++ ys
  | [], _ => by simp [append_entries]
  | _ :: xs, _ => by simp [append_entries, append_entries_eq (xs := xs)]

/-- At keys that the equality compares by their normal forms, the count of the distinct keys of
entries is that of their classes of keys, outside of those of the values seen. -/
theorem distinct_keys_cls {K : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hKc : FoKeys P K) : ∀ {es : List MapEntry} {acc : List Value},
    (∀ e ∈ es, valTy (pCs P) (pSs P) K (entryKey e) = true) →
    (∀ x ∈ acc, valTy (pCs P) (pSs P) K x = true) →
    distinct_keys O P n acc es = .Ok ((keySet es \ (acc.map eqKey).toFinset).card : Int)
  | [], _, _, _ => by rw [distinct_keys]; simp [keySet]
  | .MapEntry k v :: es, acc, he, ha => by
    have hk : valTy (pCs P) (pSs P) K k = true := he _ List.mem_cons_self
    have he' : ∀ e ∈ es, valTy (pCs P) (pSs P) K (entryKey e) = true :=
      fun e h => he e (List.mem_cons_of_mem _ h)
    have hcls : keySet (.MapEntry k v :: es) = insert (eqKey k) (keySet es) := by
      simp [keySet, entryKey]
    rw [distinct_keys, set_contains_fo hO hK hKc ha hk]
    dsimp only
    by_cases hin : ∃ x ∈ acc, canonD x = canonD k
    · simp only [hin, decide_true, dite_true]
      rw [distinct_keys_cls hK hKc he' ha, hcls,
        Finset.insert_sdiff_of_mem]
      obtain ⟨x, hx, hxk⟩ := hin
      simp only [List.mem_toFinset, List.mem_map]
      exact ⟨x, hx, eqKey_eq_iff.mpr hxk⟩
    · simp only [hin, decide_false, Bool.false_eq_true, dite_false]
      rw [distinct_keys_cls hK hKc he' (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hk) (ha x))]
      dsimp only
      have hnot : eqKey k ∉ (acc.map eqKey).toFinset := by
        simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
        exact fun x hx hxk => hin ⟨x, hx, eqKey_eq_iff.mp hxk⟩
      rw [hcls, List.map_cons, List.toFinset_cons, Finset.insert_sdiff_of_notMem _ hnot, Finset.sdiff_insert]
      have hc : ∀ (a : Int) (X : Finset Int), (insert a X).card = (X.erase a).card + 1 := fun a X => by
        rw [← Finset.card_insert_of_notMem (Finset.notMem_erase a X)]; simp
      rw [hc]; push_cast; rfl

end Keys

/-! ## Types of values compared by their key-aware normal forms -/

/-- `CmpStep`, where the keys of maps may also be Booleans or bit-vectors (`finTag`). -/
def CmpStepK (cs : List Constructor) (ss : List ADTSort) (S : Ty → Prop) : Ty → Prop
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .FunctionType _ _ => True
  | .TupleType Ts => ∀ T ∈ Ts, S T
  | .SetType T => S T
  | .MapType K W => foTy ss (foSorts cs ss) K = true ∧ KeyTy cs ss K ∧
      (countless K = true ∨ finTag (erase K) = true) ∧ S W
  | .ADTType s tps => sortEq ss s = false ∧
    ∀ c Fs, ctorTys cs ss s tps c = some Fs → ∀ F ∈ erase_all Fs, S F
  | .RefinementType _ T _ => S T
  | _ => False

/-- Types whose values without closures the semantics compares with any value of the type by their
key-aware normal forms (`canonK`): those of `CmpTy`, whose maps may also have keys of Booleans or
bit-vectors. The greatest such set of types. -/
def CmpTyK (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Prop :=
  ∃ S : Ty → Prop, S T ∧ ∀ U, S U → CmpStepK cs ss S U

section Ty
variable {cs : List Constructor} {ss : List ADTSort}

theorem cmpStepK_mono {S S' : Ty → Prop} (h : ∀ T, S T → S' T) : ∀ {T : Ty},
    CmpStepK cs ss S T → CmpStepK cs ss S' T := by
  intro T hT
  cases T <;> simp only [CmpStepK] at hT ⊢
  case TupleType Ts => exact fun U hU => h _ (hT U hU)
  case SetType U => exact h _ hT
  case MapType K W => exact ⟨hT.1, hT.2.1, hT.2.2.1, h _ hT.2.2.2⟩
  case ADTType s tps => exact ⟨hT.1, fun c Fs hF F hm => h _ (hT.2 c Fs hF F hm)⟩
  case RefinementType x U p => exact h _ hT

theorem CmpTyK.step {T : Ty} : CmpTyK cs ss T → CmpStepK cs ss (CmpTyK cs ss) T :=
  fun ⟨S, hT, hS⟩ => cmpStepK_mono (fun _ hU => ⟨S, hU, hS⟩) (hS T hT)

theorem cmpTyK_of_step {T : Ty} (h : CmpStepK cs ss (CmpTyK cs ss) T) : CmpTyK cs ss T := by
  refine ⟨fun U => U = T ∨ CmpTyK cs ss U, .inl rfl, fun U hU => ?_⟩
  rcases hU with rfl | hU
  · exact cmpStepK_mono (fun _ => .inr) h
  · exact cmpStepK_mono (fun _ => .inr) hU.step

/-- The types of `CmpTy` are of `CmpTyK`. -/
theorem cmpTyK_of_cmpTy {T : Ty} (h : CmpTy cs ss T) : CmpTyK cs ss T := by
  refine ⟨CmpTy cs ss, h, fun U hU => ?_⟩
  have hs := hU.step
  cases U <;> simp only [CmpStep] at hs <;> simp only [CmpStepK]
  case MapType K W => exact ⟨hs.1, hs.2.1.mapK, .inl hs.2.1.countless, hs.2.2⟩
  all_goals exact hs

end Ty

/-- `CmpTyK` for the constructors and sorts of the program. -/
abbrev CmpPK (P : Program) (T : Ty) : Prop := CmpTyK (pCs P) (pSs P) T

/-! ## Keys -/

theorem countless_of_finTag : ∀ {K : Ty}, finTag (erase K) = true → countless K = false
  | .BooleanType, _ | .BVType _ _, _ => rfl
  | .RefinementType _ T _, h => by
    simp only [erase] at h; simp only [countless]; exact countless_of_finTag h
  | .IntegerType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .FunctionType _ _, h
  | .TupleType _, h | .SetType _, h | .MapType _ _, h | .ADTType _ _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [erase, finTag] at h

section NoFin
variable {cs : List Constructor} {ss : List ADTSort}

theorem noFins_of {s : Nat} (IH : ∀ T v, sizeOf v < s → KeyTy cs ss T → valTy cs ss T v = true →
    noFin v = true) : ∀ {Ts : List Ty} {xs : List Value}, (∀ x ∈ xs, sizeOf x < s) →
    (∀ T ∈ Ts, KeyTy cs ss T) → valTys cs ss Ts xs = true → noFins xs = true
  | [], [], _, _, _ => rfl
  | T :: Ts, x :: xs, hs, hT, hv => by
    simp only [valTys, Bool.and_eq_true] at hv
    simp only [noFins, Bool.and_eq_true]
    exact ⟨IH T x (hs x List.mem_cons_self) (hT T List.mem_cons_self) hv.1,
      noFins_of IH (fun z hz => hs z (List.mem_cons_of_mem _ hz))
        (fun U hU => hT U (List.mem_cons_of_mem _ hU)) hv.2⟩
  | [], _ :: _, _, _, hv | _ :: _, [], _, _, hv => by simp [valTys] at hv

theorem noFin_step {s : Nat} (IH : ∀ T v, sizeOf v < s → KeyTy cs ss T → valTy cs ss T v = true →
    noFin v = true) : ∀ T v, sizeOf v < s + 1 → KeyTy cs ss T → valTy cs ss T v = true →
    noFin v = true
  | .RefinementType _ U _, v, hs, hT, hv => by
    rw [valTy_refine] at hv; exact noFin_step IH U v hs hT.refine hv
  | .TupleType Ts, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    rename_i xs
    simp only [Value.TupleV.sizeOf_spec] at hs
    simp only [noFin]
    exact noFins_of IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT.tuple hv
  | .ADTType sn tps, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    rename_i c t xs
    simp only [Value.ADTV.sizeOf_spec] at hs
    simp only [noFin]
    split at hv
    · rename_i Fs hF
      simp only [Bool.and_eq_true] at hv
      exact noFins_of IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (hT.ctorTys hF) hv.2
    · simp at hv
  | .SetType U, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    rename_i t xs
    simp only [Value.SetV.sizeOf_spec] at hs
    simp only [noFin]
    have h := valAll_iff.mp hv.1
    clear hv
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [noFins, Bool.and_eq_true]
      simp only [List.cons.sizeOf_spec] at hs
      exact ⟨IH U x (by omega) hT.set (h x List.mem_cons_self),
        ih (by omega) fun z hz => h z (List.mem_cons_of_mem _ hz)⟩
  | .MapType K W, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    rename_i k t es d
    have hkK : erase k = erase K := by
      have h := hv.1.2; simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    simp only [Value.MapV.sizeOf_spec] at hs
    have hfin : finTag (erase k) = false := by
      rw [hkK]; cases h : finTag (erase K)
      · rfl
      · have := hT.countless; rw [countless_of_finTag h] at this; cases this
    have he := valMap_iff.mp hv.1.1.1
    simp only [noFin, hfin, Bool.not_false, Bool.true_and, Bool.and_eq_true]
    refine ⟨?_, IH W d (by omega) hT.mapV hv.1.1.2⟩
    clear hv
    induction es with
    | nil => rfl
    | cons x es ih =>
      obtain ⟨a, b⟩ := x
      simp only [noFinE, Bool.and_eq_true]
      simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at hs
      have h0 := he _ List.mem_cons_self
      simp only [entryKey, entryVal] at h0
      exact ⟨⟨IH K a (by omega) hT.mapK h0.1, IH W b (by omega) hT.mapV h0.2⟩,
        ih (by omega) fun z hz => he z (List.mem_cons_of_mem _ hz)⟩
  | .IntegerType, v, _, _, hv | .BooleanType, v, _, _, hv | .UnitType, v, _, _, hv
  | .CharType, v, _, _, hv | .RealType, v, _, _, hv | .StringType, v, _, _, hv
  | .BVType _ _, v, _, _, hv | .FPType _ _, v, _, _, hv | .RoundingModeType, v, _, _, hv
  | .TypeParameter _, v, _, _, hv | .FunctionType _ _, v, _, _, hv | .BagType _, v, _, _, hv
  | .PropType, v, _, _, hv | .PiType _ _, v, _, _, hv | .SigmaType _ _, v, _, _, hv => by
    cases v <;> simp_all [valTy, baseV, noFin]

/-- The values of a type whose maps have keys that the program counts as infinite have no maps
over Booleans or bit-vectors. -/
theorem noFin_of_keyTy {T : Ty} {v : Value} (hT : KeyTy cs ss T) (hv : valTy cs ss T v = true) :
    noFin v = true := by
  suffices h : ∀ s T v, sizeOf v < s → KeyTy cs ss T → valTy cs ss T v = true → noFin v = true from
    h _ T v (Nat.lt_succ_self _) hT hv
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih => exact noFin_step ih

end NoFin

/-! ## Maps by their lookups -/

/-- The keys of the type of a map over Booleans or bit-vectors. -/
theorem tagKeys_prim {A : Ty} {τ : Value} (h : τ ∈ tagKeys A) : canonK τ = τ ∧ canonD τ = τ ∧
    noFin τ = true := by
  cases A <;> simp only [tagKeys, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range] at h
  case BooleanType => rcases h with rfl | rfl <;> simp [canonK, canonD, noFin]
  case BVType s w => obtain ⟨i, -, rfl⟩ := h; simp [canonK, canonD, noFin]

/-- A lookup in key-aware normal forms finds the first entry of the key's class, where the keys
have no maps over Booleans or bit-vectors. -/
theorem lookupC_canonKE {κ : Value} (hκ : noFin κ = true) (d : Value) : ∀ {es : List MapEntry},
    (∀ x ∈ es, noFin (entryKey x) = true) →
    lookupC (canonKE es) (canonK κ) (canonK d) = canonK (lookupK (eqKey κ) es d)
  | [], _ => rfl
  | .MapEntry k v :: es, h => by
    rw [lookupK_cons]
    have hk : noFin k = true := h _ List.mem_cons_self
    have ih := lookupC_canonKE hκ d fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [canonK_eq_canonD hκ] at ih ⊢
    simp only [canonKE, lookupC, entryKey, entryVal, eqKey_eq_iff, canonK_eq_canonD hk, ih]
    split <;> rfl

/-- Maps over keys that are not compared key by key, and without maps over Booleans or bit-vectors
in their keys, have the same key-aware normal form exactly when they have the same default and
their lookups find the same values in each class of keys. -/
theorem canonK_map_iff {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : finTag (erase k) = false) (hk' : finTag (erase k') = false)
    (hx : ∀ x ∈ xs, noFin (entryKey x) = true) (hy : ∀ y ∈ ys, noFin (entryKey y) = true) :
    canonK (.MapV k t xs d) = canonK (.MapV k' t' ys e) ↔ canonK d = canonK e ∧
      ∀ κ, canonK (lookupK κ xs d) = canonK (lookupK κ ys e) := by
  rw [canonK_map_inf hk hk']
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun κ => ?_⟩
    by_cases hcx : clsE κ xs = []
    · by_cases hcy : clsE κ ys = []
      · rw [lookupK_nil hcx, lookupK_nil hcy, hd]
      · obtain ⟨y, hm, rfl⟩ := exists_of_clsE hcy
        have := h (canonK (entryKey y))
        rwa [lookupC_canonKE (hy y hm) d hx, lookupC_canonKE (hy y hm) e hy] at this
    · obtain ⟨x, hm, rfl⟩ := exists_of_clsE hcx
      have := h (canonK (entryKey x))
      rwa [lookupC_canonKE (hx x hm) d hx, lookupC_canonKE (hx x hm) e hy] at this
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun v => ?_⟩
    by_cases hvx : v ∈ (canonKE xs).map entryKey
    · rw [canonKE_keys] at hvx
      obtain ⟨_, hz, rfl⟩ := List.mem_map.mp hvx
      obtain ⟨x, hm, rfl⟩ := List.mem_map.mp hz
      rw [lookupC_canonKE (hx x hm) d hx, lookupC_canonKE (hx x hm) e hy]; exact h _
    · by_cases hvy : v ∈ (canonKE ys).map entryKey
      · rw [canonKE_keys] at hvy
        obtain ⟨_, hz, rfl⟩ := List.mem_map.mp hvy
        obtain ⟨y, hm, rfl⟩ := List.mem_map.mp hz
        rw [lookupC_canonKE (hy y hm) d hx, lookupC_canonKE (hy y hm) e hy]; exact h _
      · rw [lookupC_not_mem hvx, lookupC_not_mem hvy, hd]

/-- Maps over Booleans or bit-vectors have the same key-aware normal form exactly when their
lookups find the same values at each key of the type, where their keys have no maps over Booleans
or bit-vectors. -/
theorem canonK_map_iff_fin {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : finTag (erase k) = true) (he : erase k' = erase k)
    (hx : ∀ x ∈ xs, noFin (entryKey x) = true) (hy : ∀ y ∈ ys, noFin (entryKey y) = true) :
    canonK (.MapV k t xs d) = canonK (.MapV k' t' ys e) ↔
      ∀ τ ∈ tagKeys (erase k), canonK (lookupK (eqKey τ) xs d) = canonK (lookupK (eqKey τ) ys e) := by
  rw [canonK_map_fin hk he]
  refine forall_congr' fun τ => imp_congr_right fun hτ => ?_
  have h := tagKeys_prim hτ
  have e1 := lookupC_canonKE h.2.2 d hx
  have e2 := lookupC_canonKE h.2.2 e hy
  rw [h.1] at e1 e2
  rw [e1, e2]

/-- The typed values of a type of `finTag` are among its keys. -/
theorem mem_tagKeys {cs : List Constructor} {ss : List ADTSort} : ∀ {K : Ty} {v : Value},
    finTag (erase K) = true → valTy cs ss K v = true → v ∈ tagKeys (erase K)
  | .RefinementType _ T _, v, h, hv => by
    simp only [erase] at h ⊢; rw [valTy_refine] at hv; exact mem_tagKeys h hv
  | .BooleanType, v, _, hv => by
    cases v <;> simp [valTy, baseV] at hv
    rename_i b; cases b <;> simp [tagKeys, erase]
  | .BVType s w, v, _, hv => by
    cases v <;> simp [valTy, baseV] at hv
    rename_i s' w' x
    obtain ⟨⟨rfl, rfl⟩, hr⟩ := hv
    simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [erase, tagKeys, List.mem_map, List.mem_range, Value.BVV.injEq, true_and]
    have h3 : x < (2 : Int) ^ w.toNat := Inox.ValueCount.pow2_toNat w ▸ hr.2.2
    refine ⟨x.toNat, ?_, by simp; omega⟩
    have h4 : ((x.toNat : Nat) : Int) < ((2 ^ w.toNat : Nat) : Int) := by push_cast; omega
    exact_mod_cast h4
  | .IntegerType, _, h, _ | .UnitType, _, h, _ | .CharType, _, h, _ | .RealType, _, h, _
  | .StringType, _, h, _ | .FPType _ _, _, h, _ | .RoundingModeType, _, h, _
  | .TypeParameter _, _, h, _ | .FunctionType _ _, _, h, _ | .TupleType _, _, h, _
  | .SetType _, _, h, _ | .MapType _ _, _, h, _ | .ADTType _ _, _, h, _ | .BagType _, _, h, _
  | .PropType, _, h, _ | .PiType _ _, _, h, _ | .SigmaType _ _, _, h, _ => by
    simp [erase, finTag] at h

/-- The keys of a type of `finTag` are distinct, of distinct classes, as many as the program counts. -/
theorem tagKeys_card {A : Ty} (h : finTag A = true) :
    ((tagKeys A).map eqKey).toFinset.card = keyCard A ∧ finKey A = true := by
  have hinj : ∀ a ∈ tagKeys A, ∀ b ∈ tagKeys A, eqKey a = eqKey b → a = b := fun a ha b hb he => by
    have := eqKey_eq_iff.mp he; rwa [(tagKeys_prim ha).2.1, (tagKeys_prim hb).2.1] at this
  have hnd : ((tagKeys A).map eqKey).Nodup := by
    refine List.Nodup.map_on hinj ?_
    cases A <;> simp [finTag] at h
    · simp [tagKeys]
    · simp only [tagKeys]
      refine List.Nodup.map (fun i j hij => ?_) List.nodup_range
      injection hij with _ _ h3; exact Int.ofNat.inj h3
  rw [List.toFinset_card_of_nodup hnd, List.length_map]
  cases A <;> simp [finTag] at h
  · simp [tagKeys, keyCard, finKey]
  · rename_i s w
    simp only [tagKeys, List.length_map, List.length_range, keyCard, finKey, and_true]
    rw [Inox.ValueCount.pow2_toNat]; push_cast; rfl

section Cover
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

/-- Maps over Booleans or bit-vectors cover their type of keys exactly when their keys hold each key
of the type. -/
theorem keys_cover_fin {K k : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hKc : FoKeys P K) (hf : finTag (erase K) = true) (hkK : erase k = erase K)
    {xs ys : List MapEntry}
    (hx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (hy : ∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true) :
    keys_cover O P n k xs ys =
      .Ok (decide (∀ τ ∈ tagKeys (erase K), eqKey τ ∈ keySet (xs ++ ys))) := by
  have hm : ∀ e ∈ append_entries xs ys, valTy (pCs P) (pSs P) K (entryKey e) = true := fun e he => by
    rw [append_entries_eq] at he; exact (List.mem_append.mp he).elim (hx e) (hy e)
  have hd := distinct_keys_cls hO (n := n) hK hKc (acc := []) hm (by simp)
  simp only [List.map_nil, List.toFinset_nil, Finset.sdiff_empty, append_entries_eq] at hd
  obtain ⟨hcard, hfk⟩ := tagKeys_card hf
  have hsub : keySet (xs ++ ys) ⊆ ((tagKeys (erase K)).map eqKey).toFinset := fun κ hκ => by
    simp only [keySet, List.mem_toFinset, List.mem_map] at hκ ⊢
    obtain ⟨e, he, rfl⟩ := hκ
    exact ⟨entryKey e, mem_tagKeys hf ((List.mem_append.mp he).elim (hx e) (hy e)), rfl⟩
  have hle := Finset.card_le_card hsub
  have hiff : (∀ τ ∈ tagKeys (erase K), eqKey τ ∈ keySet (xs ++ ys)) ↔
      keyCard (erase K) ≤ ((keySet (xs ++ ys)).card : Int) := by
    rw [← hcard]
    constructor
    · intro h
      have : ((tagKeys (erase K)).map eqKey).toFinset ⊆ keySet (xs ++ ys) := fun κ hκ => by
        simp only [List.mem_toFinset, List.mem_map] at hκ
        obtain ⟨τ, hτ, rfl⟩ := hκ; exact h τ hτ
      exact_mod_cast Finset.card_le_card this
    · intro h τ hτ
      have heq := Finset.eq_of_subset_of_card_le hsub (by exact_mod_cast h)
      rw [heq]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨τ, hτ, rfl⟩
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [keys_cover]
  rw [hkK, KeyCount.bounded_count_finKey hfk (by omega)]
  dsimp only
  rw [append_entries_eq, hd]
  dsimp only
  rw [KeyCount.bounded_count_finKey hfk (by omega)]
  dsimp only
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hiff]
  unfold Semantics.min
  split <;> omega

end Cover

theorem lookupK_mem (κ : Int) (xs : List MapEntry) (d : Value) :
    lookupK κ xs d = d ∨ ∃ x ∈ xs, lookupK κ xs d = entryVal x := by
  unfold lookupK
  cases h : (clsE κ xs).head? with
  | none => exact .inl rfl
  | some x => exact .inr ⟨x, (List.mem_filter.mp (List.mem_of_mem_head? h)).1, rfl⟩

/-! ## Comparisons by a normal form -/

section ByForm
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} (f : Value → Value)
include hO

theorem set_contains_f {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, O.value_eq P n x v = .Ok (decide (f x = f v))) →
    O.set_contains P n xs v = .Ok (decide (∃ x ∈ xs, f x = f v))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: xs, h => by
    rw [hO.set_contains]; dsimp only
    rw [h x List.mem_cons_self]
    by_cases hx : f x = f v
    · simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      rw [set_contains_f fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp [hx]

theorem subset_f {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (f y = f x))) →
    O.subset P n xs ys = .Ok (decide (∀ x ∈ xs, ∃ y ∈ ys, f y = f x))
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    rw [hO.subset]; dsimp only
    rw [set_contains_f hO f (h x List.mem_cons_self)]
    by_cases hx : ∃ y ∈ ys, f y = f x
    · simp only [hx, decide_true, dite_true]
      rw [subset_f fun z hz => h z (List.mem_cons_of_mem _ hz)]
      simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      simp [hx]

theorem values_eq_f : ∀ {xs ys : List Value},
    List.Forall₂ (fun x y => O.value_eq P n x y = .Ok (decide (f x = f y))) xs ys →
    O.values_eq P n xs ys = .Ok (decide (xs.map f = ys.map f))
  | [], [], .nil => by rw [hO.values_eq]; simp
  | x :: xs, y :: ys, .cons h t => by
    rw [hO.values_eq]; dsimp only; rw [h]
    by_cases hc : f x = f y
    · simp only [hc, decide_true, dite_true]; rw [values_eq_f t]; simp [hc]
    · simp [hc]

end ByForm

/-! ## The equality decides comparisons with values without closures -/

section Eq
variable {O : Oracle} {P : Program} {n : Int}
variable (hO : O.SoundRest)
include hO

theorem ve_cmpK_step {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s → CmpPK P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (contains_function a = false ∨ contains_function b = false) →
      O.value_eq P n a b = .Ok (decide (canonK a = canonK b))) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 → CmpPK P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (contains_function a = false ∨ contains_function b = false) →
      O.value_eq P n a b = .Ok (decide (canonK a = canonK b))
  | .RefinementType _ U _, a, b, hs, hT, ha, hb, hc => by
    rw [valTy_refine] at ha hb
    exact ve_cmpK_step IH U a b hs hT.step ha hb hc
  | .IntegerType, a, b, _, _, ha, hb, _ | .BooleanType, a, b, _, _, ha, hb, _
  | .UnitType, a, b, _, _, ha, hb, _ | .CharType, a, b, _, _, ha, hb, _
  | .RealType, a, b, _, _, ha, hb, _ | .StringType, a, b, _, _, ha, hb, _
  | .BVType _ _, a, b, _, _, ha, hb, _ | .FPType _ _, a, b, _, _, ha, hb, _
  | .RoundingModeType, a, b, _, _, ha, hb, _ | .TypeParameter _, a, b, _, _, ha, hb, _ => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb;
      rw [hO.value_eq]; simp [canonK]
  | .FunctionType _ _, a, b, _, _, ha, hb, hc => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb
    rcases hc with hc | hc <;> simp [contains_function] at hc
  | .TupleType Ts, a, b, hs, hT, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i ys
    replace hT := hT.step
    simp only [CmpStepK] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    simp only [contains_function, any_no_closure_iff] at hc
    rw [hO.value_eq]; dsimp only
    rw [values_eq_f hO canonK (forall2_vals (P := P) (valTys_iff.mp ha) (valTys_iff.mp hb)
      fun T hm x hx y hy hvx hvy => IH T x y
        (by have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
        (hT T hm) hvx hvy (hc.imp (fun h => h x hx) (fun h => h y hy)))]
    simp [canonK, canonKs_eq_map]
  | .ADTType sn tps, a, b, hs, hT, ha, hb, hc => by
    replace hT := hT.step
    simp only [CmpStepK] at hT
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i c t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i d t' ys
    simp only [contains_function, any_no_closure_iff] at hc
    split at ha
    · rename_i Fs hF
      split at hb
      · rename_i Fs' hF'
        simp only [Value.ADTV.sizeOf_spec, max_lt_iff] at hs
        rw [hO.value_eq]; dsimp only
        rw [sort_equality_none_of_cmp hF hT.1]; dsimp only
        by_cases hcd : c = d
        · subst hcd
          rw [dite_eq_left rfl]
          rw [hF] at hF'; cases hF'
          simp only [Bool.and_eq_true] at ha hb
          rw [values_eq_f hO canonK (forall2_vals (P := P) (valTys_iff.mp ha.2) (valTys_iff.mp hb.2)
            fun T hm x hx y hy hvx hvy => IH T x y
              (by have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
              (hT.2 _ _ hF T hm) hvx hvy (hc.imp (fun h => h x hx) (fun h => h y hy)))]
          simp [canonK, canonKs_eq_map]
        · rw [dite_eq_right hcd]; simp [canonK, hcd]
      · simp at hb
    · simp at ha
  | .SetType U, a, b, hs, hT, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i t' ys
    replace ha := valAll_iff.mp ha.1
    replace hb := valAll_iff.mp hb.1
    replace hT := hT.step
    simp only [CmpStepK] at hT
    simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hs
    simp only [contains_function, any_no_closure_iff] at hc
    have hxy : ∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (canonK y = canonK x)) ∧
        O.value_eq P n x y = .Ok (decide (canonK x = canonK y)) := fun x hx y hy => by
      have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
      have hc := hc.imp (fun h => h x hx) (fun h => h y hy)
      exact ⟨IH U y x (by omega) hT (hb y hy) (ha x hx) hc.symm,
        IH U x y (by omega) hT (ha x hx) (hb y hy) hc⟩
    rw [hO.value_eq]; dsimp only
    rw [subset_f hO canonK fun x hx y hy => (hxy x hx y hy).1]
    dsimp only
    by_cases h1 : ∀ x ∈ xs, ∃ y ∈ ys, canonK y = canonK x
    · rw [dite_eq_left (decide_eq_true h1)]
      rw [subset_f hO canonK fun y hy x hx => (hxy x hx y hy).2]
      congr 1; rw [decide_eq_decide, canonK_set_eq]
      exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h1)]
      congr 1; rw [eq_comm, decide_eq_false_iff_not, canonK_set_eq]; simp [h1]
  | .MapType K V, a, b, hs, hT, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i k t xs d
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i k' t' ys e
    have hkK : erase k = erase K := by
      have h := ha.1.2; simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    have hkK' : erase k' = erase K := by
      have h := hb.1.2; simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    replace ha := ha.1.1
    replace hb := hb.1.1
    replace hT := hT.step
    simp only [CmpStepK] at hT
    obtain ⟨hKf, hKc, hKk, hT2⟩ := hT
    simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hs
    rw [valMap_iff] at ha hb
    have kx := fun x hx => (ha.1 x hx).1
    have ky := fun y hy => (hb.1 y hy).1
    have nx : ∀ x ∈ xs, noFin (entryKey x) = true := fun x hx => noFin_of_keyTy hKc (kx x hx)
    have ny : ∀ y ∈ ys, noFin (entryKey y) = true := fun y hy => noFin_of_keyTy hKc (ky y hy)
    simp only [contains_function, Bool.or_eq_false_iff, any_no_closure_map_iff] at hc
    have cl : ∀ κ, (contains_function (lookupK κ xs d) = false ∨
        contains_function (lookupK κ ys e) = false) := fun κ => hc.imp
      (fun h => (lookupK_mem κ xs d).elim (fun h' => by rw [h']; exact h.2)
        fun ⟨⟨_, _⟩, hm, h'⟩ => by rw [h']; exact (h.1 _ _ hm).2)
      (fun h => (lookupK_mem κ ys e).elim (fun h' => by rw [h']; exact h.2)
        fun ⟨⟨_, _⟩, hm, h'⟩ => by rw [h']; exact (h.1 _ _ hm).2)
    have lx := look_ok (P := P) (V := V) (es := xs) (δ := d) (s := s) (by omega) (by omega)
      (fun x hx => (ha.1 x hx).2) ha.2
    have ly := look_ok (P := P) (V := V) (es := ys) (δ := e) (s := s) (by omega) (by omega)
      (fun x hx => (hb.1 x hx).2) hb.2
    have hB : ∀ κ, O.value_eq P n (lookupK κ xs d) (lookupK κ ys e) =
        .Ok (decide (canonK (lookupK κ xs d) = canonK (lookupK κ ys e))) := fun κ =>
      IH V _ _ (max_lt (lx κ).1 (ly κ).1) hT2 (lx κ).2 (ly κ).2 (cl κ)
    rw [hO.value_eq]; dsimp only
    rw [IH V d e (by omega) hT2 ha.2 hb.2 (hc.imp And.right And.right)]
    dsimp only
    have hse := fun (ks : List MapEntry) hk =>
      se_of hO hKf hKc (B := fun κ => decide (canonK (lookupK κ xs d) = canonK (lookupK κ ys e)))
        kx ky (ks := ks) hk fun k _ => hB _
    rw [hse xs kx, hse ys ky]
    dsimp only
    -- the entries of both maps: their lookups agree at each class of keys of either
    have hall : ((xs.all fun k => decide (canonK (lookupK (eqKey (entryKey k)) xs d) =
          canonK (lookupK (eqKey (entryKey k)) ys e))) = true ∧
        (ys.all fun k => decide (canonK (lookupK (eqKey (entryKey k)) xs d) =
          canonK (lookupK (eqKey (entryKey k)) ys e))) = true) ↔
        ∀ κ, κ ∈ keySet (xs ++ ys) → canonK (lookupK κ xs d) = canonK (lookupK κ ys e) := by
      simp only [List.all_eq_true, decide_eq_true_eq, keySet, List.mem_toFinset, List.mem_map,
        List.mem_append]
      constructor
      · rintro ⟨h1, h2⟩ κ ⟨x, hx, rfl⟩
        exact hx.elim (h1 x) (h2 x)
      · intro h
        exact ⟨fun x hx => h _ ⟨x, .inl hx, rfl⟩, fun y hy => h _ ⟨y, .inr hy, rfl⟩⟩
    have hout : ∀ κ, κ ∉ keySet (xs ++ ys) → lookupK κ xs d = d ∧ lookupK κ ys e = e := by
      intro κ hκ
      simp only [keySet, List.mem_toFinset, List.mem_map, List.mem_append, not_exists, not_and]
        at hκ
      refine ⟨lookupK_nil ?_ d, lookupK_nil ?_ e⟩ <;>
        simp only [clsE, List.filter_eq_nil_iff, decide_eq_true_eq] <;> intro x hx hk
      · exact hκ x (.inl hx) hk
      · exact hκ x (.inr hx) hk
    -- the result of the comparison of the entries
    have hent : ∀ (Q : Prop) [Decidable Q],
        (Q ↔ ∀ κ, κ ∈ keySet (xs ++ ys) → canonK (lookupK κ xs d) = canonK (lookupK κ ys e)) →
        (if _h : (xs.all fun k => decide (canonK (lookupK (eqKey (entryKey k)) xs d) =
          canonK (lookupK (eqKey (entryKey k)) ys e))) = true then
          Result.Ok (ys.all fun k => decide (canonK (lookupK (eqKey (entryKey k)) xs d) =
            canonK (lookupK (eqKey (entryKey k)) ys e)))
        else Result.Ok false) = Result.Ok (decide Q) := by
      intro Q _ hQ
      by_cases h1 : (xs.all fun k => decide (canonK (lookupK (eqKey (entryKey k)) xs d) =
          canonK (lookupK (eqKey (entryKey k)) ys e))) = true
      · rw [dite_eq_left h1]; congr 1
        rw [Bool.eq_iff_iff, decide_eq_true_eq, hQ, ← hall]; exact ⟨fun h => ⟨h1, h⟩, And.right⟩
      · rw [dite_eq_right h1]; congr 1
        rw [eq_comm, decide_eq_false_iff_not, hQ, ← hall]; exact fun h => h1 h.1
    rcases hKk with hcl | hfin
    · -- keys that the program counts as infinite: the defaults are compared
      have hfk : finTag (erase k) = false := by
        rw [hkK]; cases h : finTag (erase K)
        · rfl
        · rw [countless_of_finTag h] at hcl; cases hcl
      have hfk' : finTag (erase k') = false := by rw [hkK', ← hkK]; exact hfk
      have hk : keysInf P k = true := by rw [keysInf_erase hkK]; exact keysInf_countless hcl
      have hiff := canonK_map_iff (t := t) (t' := t') hfk hfk' nx ny (d := d) (e := e)
      by_cases hd : canonK d = canonK e
      · rw [dite_eq_left (decide_eq_true hd)]
        refine hent _ (hiff.trans ⟨fun h κ _ => h.2 κ, fun h => ⟨hd, fun κ => ?_⟩⟩)
        by_cases hκ : κ ∈ keySet (xs ++ ys)
        · exact h κ hκ
        · rw [(hout κ hκ).1, (hout κ hκ).2, hd]
      · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd), keys_cover_keysInf hk]
        simp only [Bool.false_eq_true, dite_false]
        congr 1; rw [eq_comm, decide_eq_false_iff_not, hiff]
        exact fun h => hd h.1
    · -- keys of Booleans or bit-vectors: their lookups at each key of the type are compared
      have hfk : finTag (erase k) = true := by rw [hkK]; exact hfin
      have hiff := canonK_map_iff_fin (t := t) (t' := t') hfk (hkK'.trans hkK.symm) nx ny
        (d := d) (e := e)
      rw [hkK] at hiff
      have hcov := keys_cover_fin hO (n := n) hKf hKc hfin hkK kx ky
      have hin : ∀ κ ∈ keySet (xs ++ ys), ∃ τ ∈ tagKeys (erase K), eqKey τ = κ := by
        intro κ hκ
        simp only [keySet, List.mem_toFinset, List.mem_map] at hκ
        obtain ⟨x, hx, rfl⟩ := hκ
        exact ⟨entryKey x, mem_tagKeys hfin ((List.mem_append.mp hx).elim (kx x) (ky x)), rfl⟩
      by_cases hd : canonK d = canonK e
      · rw [dite_eq_left (decide_eq_true hd)]
        refine hent _ (hiff.trans ⟨fun h κ hκ => ?_, fun h τ _ => ?_⟩)
        · obtain ⟨τ, hτ, rfl⟩ := hin κ hκ; exact h τ hτ
        · by_cases hκ : eqKey τ ∈ keySet (xs ++ ys)
          · exact h _ hκ
          · rw [(hout _ hκ).1, (hout _ hκ).2, hd]
      · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd), hcov]
        dsimp only
        by_cases hc : ∀ τ ∈ tagKeys (erase K), eqKey τ ∈ keySet (xs ++ ys)
        · rw [dite_eq_left (decide_eq_true hc)]
          refine hent _ (hiff.trans ⟨fun h κ hκ => ?_, fun h τ hτ => h _ (hc τ hτ)⟩)
          obtain ⟨τ, hτ, rfl⟩ := hin κ hκ; exact h τ hτ
        · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hc)]
          congr 1; rw [eq_comm, decide_eq_false_iff_not, hiff]
          intro h
          push Not at hc
          obtain ⟨τ, hτ, hn⟩ := hc
          have := h τ hτ
          rw [(hout _ hn).1, (hout _ hn).2] at this
          exact hd this
  | .BagType _, _, _, _, hT, _, _, _ | .PropType, _, _, _, hT, _, _, _
  | .PiType _ _, _, _, _, hT, _, _, _ | .SigmaType _ _, _, _, _, hT, _, _, _ => by
    have := hT.step; simp [CmpStepK] at this

/-- At the types of `CmpTyK`, the semantics compares two values, one of which holds no closures, by
their key-aware normal forms: it never sees the defaults of maps over Booleans or bit-vectors whose
keys cover their type. -/
theorem value_eq_cmpK {T : Ty} {a b : Value} (hT : CmpPK P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
    (hc : contains_function a = false ∨ contains_function b = false) :
    O.value_eq P n a b = .Ok (decide (canonK a = canonK b)) := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s → CmpPK P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (contains_function a = false ∨ contains_function b = false) →
      O.value_eq P n a b = .Ok (decide (canonK a = canonK b)) from
    h _ T a b (Nat.lt_succ_self _) hT ha hb hc
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih => exact ve_cmpK_step hO ih

end Eq

end Inox.Joined
