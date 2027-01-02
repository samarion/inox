/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Typings
public import Inox.Lowered.CanonK
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

/-! # Lookups of maps of keys of kinds

What a lookup of a key finds in maps whose keys are of a kind that the lowering keeps: the facts that
the guards need to read lookups of map fields (`map_get_mget`). -/

@[expose] public section

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Encoded (IsPrim)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A value of a kind that the lowering keeps is lowered to itself. -/
theorem vk_eq_kind {K : CMap} {C : Codes} {CT : DCodes} {e : ValK} (hs : keptK e = true) :
    ∀ {k : LK} {a b : Value}, VK K C k a b CT → e.has a → b = a := by
  have he := keptK_ne hs
  intro k a b h ha
  cases k
  case any =>
    cases vk_any.mp h with
    | prim _ => rfl
    | @kind k' _ _ hk _ r =>
      cases k' <;> simp only [LK.coll, Bool.false_eq_true] at hk
      case data s => cases vk_data.mp r; cases e <;> first | exact absurd rfl he | simp [ValK.has] at ha
      all_goals cases e <;> first | exact absurd rfl he | skip
      all_goals first
        | (obtain ⟨_, rfl⟩ := ha; simp [VK] at r)
        | (obtain ⟨_, _, rfl, _⟩ := ha; simp [VK] at r)
    | _ => cases e <;> first | exact absurd rfl he | simp [ValK.has] at ha
  case data s => cases vk_data.mp h; cases e <;> first | exact absurd rfl he | simp [ValK.has] at ha
  all_goals cases e <;> first | exact absurd rfl he | skip
  all_goals first
    | (obtain ⟨_, rfl⟩ := ha)
    | (obtain ⟨_, _, rfl, _⟩ := ha)
  all_goals simp [VK] at h
  all_goals first
    | exact h.2
    | (obtain ⟨_, h⟩ := h; exact h)
    | (subst h; rfl)
    | (cases h; done)
    | (obtain ⟨_, _, h, _⟩ := h; cases h; done)
    | (obtain ⟨_, h, _⟩ := h; cases h; done)
    | simp_all [keptK]

/-- A set of values of a kind that the lowering keeps reads as the value it is lowered to at no kind of
its own. -/
theorem collSame_of_vk {O : Oracle} (hO : O.Sound) {K : CMap} {C : Codes} {CT : DCodes} {e : ValK}
    (hs : keptK e = true) {u w : Value} (hu : (CollK.set e).has u)
    (hv : VK K C .any u w CT) : (CollK.set e).shape w ∧ CollSame O (.set e) u w := by
  have he := keptK_ne hs
  have hpm : ∃ e' B ys, w = .SetV B ys ∧ Pm (fun x x' => VK K C e' x x' CT) (set_elems u) ys := by
    cases vk_any.mp hv with
    | prim h => obtain ⟨_, _, rfl, _⟩ := hu; simp [IsPrim] at h
    | @kind k' _ _ hk _ r =>
      cases k' <;> simp only [LK.coll, Bool.false_eq_true] at hk
      case data s => cases vk_data.mp r; obtain ⟨_, _, h, _⟩ := hu; cases h
      case mset =>
        obtain ⟨_, _, rfl, _⟩ := hu
        cases w <;> simp only [VK] at r
        exact ⟨_, _, _, rfl, r⟩
      obtain ⟨_, _, rfl, _⟩ := hu; simp [VK] at r
    | _ => obtain ⟨_, _, h, _⟩ := hu; cases h
  obtain ⟨_, xs, rfl, hxs⟩ := hu
  obtain ⟨e', B, ys, rfl, hpm⟩ := hpm
  simp only [set_elems] at hpm
  have hys : ∀ y ∈ ys, y ∈ xs := fun y hy => by
    obtain ⟨x, hx, r⟩ := hpm.2 y hy
    rw [vk_eq_kind hs r (hxs x hx)]; exact hx
  refine ⟨⟨B, ys, rfl⟩, collSame_set hO he ⟨_, xs, rfl, hxs⟩ ⟨B, ys, rfl, fun y hy => hxs y (hys y hy)⟩
    fun x _ => ?_⟩
  simp only [set_elems]
  refine ⟨fun hm => ?_, hys x⟩
  obtain ⟨y, hy, r⟩ := hpm.1 x hm
  rwa [vk_eq_kind hs r (hxs x hm)] at hy


/-- A lookup of a key that no key of the entries has the normal form of finds the default. -/
theorem mget_noCls {xs : List MapEntry} {d a : Value}
    (h : ∀ e ∈ xs, canonD (entryKey e) ≠ canonD a) : mget xs d a = d := by
  have : keyCls (canonD a) xs = [] := List.filter_eq_nil_iff.mpr fun e he => by simpa using h e he
  simp [mget, this, clsVal]

/-- What a lookup finds is the default or the value of an entry. -/
theorem mget_cases (xs : List MapEntry) (d a : Value) :
    mget xs d a = d ∨ ∃ k, MapEntry.MapEntry k (mget xs d a) ∈ xs := by
  unfold mget clsVal
  cases hc : keyCls (canonD a) xs with
  | nil => simp
  | cons e es =>
    right
    have he : e ∈ keyCls (canonD a) xs := by rw [hc]; simp
    obtain ⟨hm, -⟩ := mem_keyCls.mp he
    obtain ⟨k, v⟩ := e
    exact ⟨k, by simpa [entryVal] using hm⟩

/-- A lookup, by `map_get`, of a key of a kind in entries whose keys are of that kind finds what `mget`
does. -/
theorem map_get_mget {O : Oracle} (hO : O.Sound) {k : ValK} (hk : k ≠ .other) {x d : Value}
    (hx : k.has x) (P : Program) (fuel : Int) :
    ∀ {es : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ es → k.has a) →
      O.map_get P fuel es x d = .Ok (mget es d x)
  | [], _ => by rw [hO.map_get]; simp [mget, keyCls, clsVal]
  | .MapEntry a b :: es, h => by
    have ha := h a b (.head _)
    have ih := map_get_mget hO hk (d := d) hx P fuel (es := es) fun a' b' hm => h a' b' (.tail _ hm)
    rw [hO.map_get]
    simp only
    rw [value_eq_kinds_dec hO hk ha hx]
    have hpa := isPrim_of_has hk ha
    have hpx := isPrim_of_has hk hx
    by_cases hax : a = x
    · subst hax; simp [mget, keyCls, clsVal, entryKey, entryVal]
    · have hne : canonD a ≠ canonD x := fun h => hax (canonD_prim_inj hpx h)
      simp only [hax, decide_false, Bool.false_eq_true, dite_false, ih]
      simp [mget, keyCls, clsVal, entryKey, hne]

/-- A lookup of a key not of the kind of the keys of the entries finds the default. -/
theorem mget_offKind {k : ValK} (hk : k ≠ .other) {xs : List MapEntry} {d a : Value}
    (hxs : ∀ a' b, MapEntry.MapEntry a' b ∈ xs → k.has a') (ha : ¬ k.has a) : mget xs d a = d :=
  mget_noCls fun e he => by
    obtain ⟨a', b⟩ := e
    have h' := hxs a' b he
    intro hc
    exact ha (canonD_prim_inj (isPrim_of_has hk h') hc.symm ▸ h')

/-- A lookup of a key that is no key of the entries finds the default. -/
theorem mget_noKey {xs : List MapEntry} {d a : Value} (hp : IsPrim a = true)
    (ha : a ∉ entryKeys xs) : mget xs d a = d :=
  mget_noCls fun e he => by
    obtain ⟨a', b⟩ := e
    intro hc
    exact ha (canonD_prim_inj hp hc ▸ mem_entryKeys he)

/-- What a lookup finds in entries whose values are of a kind, with a default of it, is of it. -/
theorem mget_has {v : ValK} {xs : List MapEntry} {d : Value} (hd : v.has d)
    (hxs : ∀ a b, MapEntry.MapEntry a b ∈ xs → v.has b) (a : Value) : v.has (mget xs d a) := by
  rcases mget_cases xs d a with h | ⟨k, h⟩
  · rw [h]; exact hd
  · exact hxs _ _ h

/-- **Maps related by their lookups (`LookRel`) have the same lookups of the keys of a kind**, where their
keys are of it, their values of another, and the relations of keys and of values are identities on the
values of these kinds. -/
theorem lookRel_mgetK {e v : ValK} (he : e ≠ .other) (hv : v ≠ .other)
    {Rk Rw : Value → Value → Prop} (hRk : ∀ a a', Rk a a' → e.has a → a' = a)
    (hRw : ∀ b b', Rw b b' → v.has b → b' = b)
    {xs xs' : List MapEntry} {d d' : Value}
    (hxs : ∀ a b, MapEntry.MapEntry a b ∈ xs → e.has a ∧ v.has b) (hd : v.has d)
    (h : LookRel Rk Rw xs d xs' d') {x : Value} (hx : e.has x) : mget xs' d' x = mget xs d x := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have hvx := mget_has hd (fun a b hm => (hxs a b hm).2) x
  have hpx := isPrim_of_has he hx
  by_cases hA : x ∈ entryKeys xs ∧ canonD (mget xs d x) ≠ canonD d
  · obtain ⟨a', r, r'⟩ := h2 x hA.1 hA.2
    rw [hRk _ _ r hx] at r'
    exact hRw _ _ r' hvx
  have hdx : mget xs d x = d := by
    by_cases hk : x ∈ entryKeys xs
    · have hc : canonD (mget xs d x) = canonD d := by
        by_contra hc; exact hA ⟨hk, hc⟩
      exact canonD_prim_inj (isPrim_of_has hv hd) hc
    · exact mget_noKey hpx hk
  rw [hdx]
  by_cases hB : x ∈ entryKeys xs'
  · obtain ⟨a, -, r, r'⟩ := h3 x hB
    by_cases ha : e.has a
    · have := hRk _ _ r ha
      subst this
      rw [hdx] at r'
      exact hRw _ _ r' hd
    · rw [mget_offKind he (fun a b hm => (hxs a b hm).1) ha] at r'
      exact hRw _ _ r' hd
  · rw [mget_noKey hpx hB]
    exact hRw _ _ h1 hd

/-! ## Sets and maps lowered at any kind -/

/-- A set is lowered, at any kind, to a set whose members are related to its own at some kind. -/
theorem set_pm_of_vk {K : CMap} {C : Codes} {CT : DCodes} :
    ∀ {k : LK} {B : Ty} {xs : List Value} {w : Value}, VK K C k (.SetV B xs) w CT →
      ∃ e' B' ys, w = .SetV B' ys ∧ Pm (fun x x' => VK K C e' x x' CT) xs ys
  | .any, _, _, w, hv => by
    cases vk_any.mp hv with
    | prim h => simp [IsPrim] at h
    | @kind k' _ _ hk _ r =>
      cases k' <;> simp only [LK.coll, Bool.false_eq_true] at hk
      case data s => cases vk_data.mp r
      case mset => cases w <;> simp only [VK] at r; exact ⟨_, _, _, rfl, r⟩
      case mmap => simp [VK] at r
  | .data _, _, _, _, hv => by cases vk_data.mp hv
  | .mset _ _, _, _, w, hv => by cases w <;> simp only [VK] at hv; exact ⟨_, _, _, rfl, hv⟩
  | .int, _, _, _, hv | .prim, _, _, _, hv | .bool, _, _, _, hv | .bv _ _, _, _, _, hv
  | .real, _, _, _, hv | .str, _, _, _, hv | .code _, _, _, _, hv | .wrap _, _, _, _, hv
  | .tuple _, _, _, _, hv | .tupd _ _, _, _, _, hv | .mmap _ _ _ _, _, _, _, hv | .char, _, _, _, hv
  | .unit, _, _, _, hv | .sbv _, _, _, _, hv | .fn _ _, _, _, _, hv | .fp _ _, _, _, _, hv
  | .rm, _, _, _, hv | .truth, _, _, _, hv => by
    first | (cases hv; done) | (obtain ⟨_, _, hv, _⟩ := hv; cases hv; done) | simp [VK, IsPrim] at hv

theorem repVE_prim {rep : Id → List Ty → List Value → List Value} :
    ∀ {xs ys : List MapEntry}, RepVE rep xs ys →
      (∀ a b, MapEntry.MapEntry a b ∈ xs → IsPrim a = true ∧ IsPrim b = true) → ys = xs
  | _, _, .nil, _ => rfl
  | _, _, .cons ha hb hs, h => by
    rw [repV_prim ha (h _ _ (.head _)).1, repV_prim hb (h _ _ (.head _)).2,
      repVE_prim hs (fun a b hm => h a b (.tail _ hm))]

/-- A map of primitive keys and values is lowered, at a kind of maps without tables, to a map of the
same lookups (`LookRel`), where keys and values are related at some kinds. -/
theorem map_look_of_mmap {K : CMap} {C : Codes} {CT : DCodes} {A0 B0 : Option Ty} {kk vk : LK}
    {A B : Ty} {xs : List MapEntry} {d w : Value} (ht : tabAtB A0 kk = false)
    (hp : ∀ a b, MapEntry.MapEntry a b ∈ xs → IsPrim a = true ∧ IsPrim b = true) (hd : IsPrim d = true)
    (hv : VK K C (.mmap A0 B0 kk vk) (.MapV A B xs d) w CT) :
    ∃ A' B' xs' d', w = .MapV A' B' xs' d' ∧
      LookRel (fun x x' => Own.VK K C kk x x' CT) (fun x x' => Own.VK K C vk x x' CT) xs d xs' d' := by
  cases w <;> simp only [VK] at hv
  obtain ⟨u, r, hv⟩ := hv
  cases r with
  | leaf hl => simp [isLeaf] at hl
  | map hs hde =>
    rw [repVE_prim hs hp, repV_prim hde hd] at hv
    simp only [Own.VK] at hv
    have hn : tabAt A0 kk = none := by simp [tabAt, ht]
    exact ⟨_, _, _, _, rfl, (mapLooks_none hn).mp hv.2⟩

/-- A map of primitive keys and values is lowered, at a kind without tables, to a map of the same
lookups (`LookRel`), where keys and values are related at some kinds. -/
theorem map_look_of_vk {K : CMap} {C : Codes} {CT : DCodes} {k : LK} {A B : Ty} {xs : List MapEntry}
    {d w : Value} (hk : k.tabFree = true)
    (hp : ∀ a b, MapEntry.MapEntry a b ∈ xs → IsPrim a = true ∧ IsPrim b = true) (hd : IsPrim d = true)
    (hv : VK K C k (.MapV A B xs d) w CT) :
    ∃ kk vk A' B' xs' d', w = .MapV A' B' xs' d' ∧
      LookRel (fun x x' => Own.VK K C kk x x' CT) (fun x x' => Own.VK K C vk x x' CT) xs d xs' d' := by
  cases k
  case any =>
    cases vk_any.mp hv with
    | prim h => simp [IsPrim] at h
    | @kind k' _ _ hk' ht r =>
      cases k' <;> simp only [LK.coll, Bool.false_eq_true] at hk'
      case data s => cases vk_data.mp r
      case mset => simp [VK] at r
      case mmap A0 B0 kk vk =>
        simp only [LK.tabFree, Bool.and_eq_true, Bool.not_eq_true'] at ht
        exact ⟨kk, vk, map_look_of_mmap ht.1.1 hp hd r⟩
  case mmap A0 B0 kk vk =>
    simp only [LK.tabFree, Bool.and_eq_true, Bool.not_eq_true'] at hk
    exact ⟨kk, vk, map_look_of_mmap hk.1.1 hp hd hv⟩
  case data s => cases vk_data.mp hv
  all_goals first | (cases hv; done) | (obtain ⟨_, _, hv, _⟩ := hv; cases hv; done) | simp [VK, IsPrim] at hv

theorem vks_nth {K : CMap} {C : Codes} {CT : DCodes} :
    ∀ {ks : List LK} {vs vs' : List Value} {i : Int} {a b : Value}, VKs K C ks vs vs' CT →
      nth vs i = .Ok a → nth vs' i = .Ok b → ∃ k ∈ ks, VK K C k a b CT
  | [], [], [], _, _, _, _, ha, _ => by simp [nth] at ha
  | k :: ks, v :: vs, v' :: vs', i, a, b, h, ha, hb => by
    simp only [VKs] at h
    unfold nth at ha hb
    by_cases hi : i = 1
    · simp only [hi, dite_true, Result.Ok.injEq] at ha hb
      subst ha hb
      exact ⟨k, .head _, h.1⟩
    · simp only [hi, dite_false] at ha hb
      obtain ⟨k', hk', r⟩ := vks_nth h.2 ha hb
      exact ⟨k', .tail _ hk', r⟩
  | [], _ :: _, _, _, _, _, h, _, _ | [], [], _ :: _, _, _, _, h, _, _
  | _ :: _, [], _, _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, h, _, _ => by simp [VKs] at h

theorem anyRs_nth {K : CMap} {C : Codes} {R : LK → Value → Value → Prop} :
    ∀ {vs vs' : List Value} {i : Int} {a b : Value}, AnyRs K C R vs vs' →
      nth vs i = .Ok a → nth vs' i = .Ok b → AnyR K C R a b
  | [], [], _, _, _, _, ha, _ => by simp [nth] at ha
  | v :: vs, v' :: vs', i, a, b, .cons h hs, ha, hb => by
    unfold nth at ha hb
    by_cases hi : i = 1
    · simp only [hi, dite_true, Result.Ok.injEq] at ha hb
      subst ha hb
      exact h
    · simp only [hi, dite_false] at ha hb
      exact anyRs_nth hs ha hb

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The components at the positions `ix` of nested tuples of a value and of what it is lowered to at
a kind without tables are lowered to one another at a kind without tables. -/
theorem vk_tupSel {K : CMap} {C : Codes} {CT : DCodes} :
    ∀ (ix : List Int) {k : LK} {u w u' w' : Value}, k.tabFree = true → VK K C k u w CT →
      tupSelV u ix = .Ok u' → tupSelV w ix = .Ok w' → ∃ k', k'.tabFree = true ∧ VK K C k' u' w' CT
  | [], k, _, _, _, _, hk, hv, hu, hw => by
    simp only [tupSelV, Result.Ok.injEq] at hu hw
    subst hu hw
    exact ⟨k, hk, hv⟩
  | i :: ix, k, u, w, u', w', hk, hv, hu, hw => by
    cases u <;> simp only [tupSelV, reduceCtorEq] at hu
    cases w <;> simp only [tupSelV, reduceCtorEq] at hw
    rename_i vs vs'
    cases ha : nth vs i <;> simp only [ha, reduceCtorEq] at hu
    rename_i a
    cases hb : nth vs' i <;> simp only [hb, reduceCtorEq] at hw
    rename_i b
    obtain ⟨k1, hk1, r⟩ : ∃ k1 : LK, k1.tabFree = true ∧ VK K C k1 a b CT := by
      cases k with
      | any =>
        cases vk_any.mp hv with
        | prim h => simp [IsPrim] at h
        | tuple hs => exact ⟨.any, rfl, vk_any.mpr (anyRs_nth hs ha hb)⟩
        | @kind k' _ _ hk' _ r =>
          cases k' <;> simp only [LK.coll, Bool.false_eq_true] at hk'
          case data s => cases vk_data.mp r
          all_goals simp [VK] at r
      | tuple ks =>
        simp only [VK] at hv
        obtain ⟨k1, hm, r⟩ := vks_nth hv ha hb
        simp only [LK.tabFree] at hk
        exact ⟨k1, LK.tabFrees_iff.mp hk _ hm, r⟩
      | data s => cases vk_data.mp hv
      | _ => first | (cases hv; done) | (obtain ⟨_, _, hv, _⟩ := hv; cases hv; done) | simp [VK, IsPrim] at hv
    exact vk_tupSel ix hk1 r hu hw

/-- The kinds of collections that the guards read at any kind of their fields: sets of values of
`keptK`, and maps of keys of `lookKeyK` to values of `keptK`. -/
def CollK.kept : CollK → Bool
  | .set e => keptK e
  | .map e v => lookKeyK e && keptK v

theorem collKOfM_kept : ∀ {T : Ty} {k : CollK}, collKOfM T = some k → k.kept = true
  | .MapType A B, k, h => by
    simp only [collKOfM] at h
    split at h
    · next h' => cases h; simpa [CollK.kept] using h'
    · cases h
  | .SetType A, k, h => by
    simp only [collKOfM, collKOf] at h
    split at h
    · cases h; simpa [CollK.kept] using ‹_›
    · cases h
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .TupleType _, _, h | .BagType _, _, h | .FunctionType _ _, _, h
  | .ADTType _ _, _, h | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h
  | .RefinementType _ _ _, _, h => by simp [collKOfM, collKOf] at h

/-- A value of a type of sets or maps of `collKOfM` is of its kind. -/
theorem collKOfM_has {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env}
    {v : Value} {T : Ty} {k : CollK} (hk : collKOfM T = some k) (h : O.has_type P E v T = true) :
    k.has v := by
  cases T
  case MapType A B =>
    simp only [collKOfM] at hk
    split at hk
    · cases hk
      obtain ⟨kt, vt, xs, d, rfl, -, -, hd, hxs, -⟩ := (Inox.Lowered.has_type_map hO hTW).1 h
      refine ⟨kt, vt, xs, d, rfl, valKOf_has hO hTW hd, fun e he => ?_⟩
      obtain ⟨a, b⟩ := e
      obtain ⟨ha, hb⟩ := hxs a b he
      exact ⟨a, b, rfl, valKOf_has hO hTW ha, valKOf_has hO hTW hb⟩
    · cases hk
  all_goals exact collKOf_has hO hTW (by simpa [collKOfM] using hk) h

/-- **A set or map of the input, of a kind of `CollK.kept`, reads as what it is lowered to at any kind
without tables**, where that is of the kind too. -/
theorem collSame_vk {O : Oracle} (hO : O.Sound) {K : CMap} {C : Codes} {CT : DCodes} {c : CollK}
    (hc : c.kept = true) {k : LK} (hk : k.tabFree = true) {u w : Value} (hu : c.has u) (hw : c.has w)
    (hv : VK K C k u w CT) : CollSame O c u w := by
  cases c with
  | set e =>
    have hs : keptK e = true := hc
    have he := keptK_ne hs
    obtain ⟨_, xs, rfl, hxs⟩ := hu
    obtain ⟨e', B, ys, rfl, hpm⟩ := set_pm_of_vk hv
    have hys : ∀ y ∈ ys, y ∈ xs := fun y hy => by
      obtain ⟨x, hx, r⟩ := hpm.2 y hy
      rw [vk_eq_kind hs r (hxs x hx)]; exact hx
    refine collSame_set hO he ⟨_, xs, rfl, hxs⟩ hw fun x _ => ?_
    simp only [set_elems]
    refine ⟨fun hm => ?_, hys x⟩
    obtain ⟨y, hy, r⟩ := hpm.1 x hm
    rwa [vk_eq_kind hs r (hxs x hm)] at hy
  | map e v =>
    simp only [CollK.kept, Bool.and_eq_true] at hc
    have hs := keptK_of_lookKeyK hc.1
    have he := keptK_ne hs
    have hv' := keptK_ne hc.2
    refine ⟨hu, fun x hx P fuel => ?_⟩
    obtain ⟨A, B, xs, d, rfl, hd, hxs⟩ := hu
    have hk1 : ∀ a b, MapEntry.MapEntry a b ∈ xs → e.has a ∧ v.has b := fun a b hm => by
      obtain ⟨a', b', he', ha, hb⟩ := hxs _ hm; cases he'; exact ⟨ha, hb⟩
    obtain ⟨kk, vk, A', B', xs', d', rfl, hl⟩ := map_look_of_vk hk
      (fun a b hm => ⟨isPrim_of_has he (hk1 a b hm).1, isPrim_of_has hv' (hk1 a b hm).2⟩)
      (isPrim_of_has hv' hd) hv
    obtain ⟨_, _, _, _, hw0, -, hxs'⟩ := hw
    cases hw0
    have hk2 : ∀ a b, MapEntry.MapEntry a b ∈ xs' → e.has a := fun a b hm => by
      obtain ⟨a', b', he', ha, -⟩ := hxs' _ hm; cases he'; exact ha
    simp only [mapValParts, Option.map_some, Option.some.injEq]
    rw [map_get_mget hO he hx P fuel (fun a b hm => (hk1 a b hm).1), map_get_mget hO he hx P fuel hk2,
      lookRel_mgetK he hv'
        (fun a a' r ha => vk_eq_kind hs (vk_rep.mpr ⟨a, .leaf (isLeaf_prim (isPrim_of_has he ha)), r⟩) ha)
        (fun b b' r hb => vk_eq_kind hc.2 (vk_rep.mpr ⟨b, .leaf (isLeaf_prim (isPrim_of_has hv' hb)), r⟩) hb)
        hk1 hd hl hx]

end Inox.Joined
