/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.MapOrder
import Inox.Joined.ForallTyped
import Inox.Joined.PathTy
import Inox.Joined.SameTrV
import Inox.Joined.SetGuard
import Inox.Joined.Read
import Inox.TypedTerms.PredKinds

/-!
# Guarded quantifiers over sets and maps

The parameter of a quantifier of the input may be of a type of sets of refined elements, or of maps
of refined values, which the query states at the sort of the sets or maps of the elements without
their refinements, guarded by the typing symbol of the type (`guardedColl`). Where the typing symbol
holds of a value `w` of the sort, `w` has the SMT value of a value of the type, so its elements are
those of that value, and `w` itself is a value of the type (`set_up`, `map_up`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim)
open Inox.Typing (ScalarV distinct_scalars)

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

theorem collPrim_spec {E : Ty} {p : PK} (h : collPrim E = some p) :
    QPrimTy E ∧ p.ty = E ∧ plainQField [] E = true := by
  unfold collPrim at h
  split at h
  · cases h; exact ⟨.inl rfl, rfl, rfl⟩
  · cases h; exact ⟨.inr (.inl rfl), rfl, rfl⟩
  · cases h; exact ⟨.inr (.inr (.inr rfl)), rfl, rfl⟩
  · split at h <;> cases h
    next hw => exact ⟨.inr (.inr (.inl ⟨_, _, rfl⟩)), rfl, by simpa [plainQField] using hw⟩
  · cases h

theorem collKey_spec {D : List Data} {E : Ty} {p : PK} (h : collKey E = some p) :
    collPrim E = some p ∧ stripRefs E = E ∧ KeyInf D E := by
  unfold collKey at h
  split at h
  · cases h; exact ⟨rfl, rfl, fun _ => by simp [trT, Smtm.__smtx_is_finite_type, Smtm.__smtx_type_bounded]⟩
  · cases h; exact ⟨rfl, rfl, fun _ => by simp [trT, Smtm.__smtx_is_finite_type, Smtm.__smtx_type_bounded]⟩
  · cases h

/-- The types of `collPrim` are types of the bridge. -/
theorem collPrim_frag {D : List Data} {E : Ty} {p : PK} (h : collPrim E = some p) :
    FragTy D E ∧ EqTy D E ∧ fieldTyN [] E = true := by
  unfold collPrim at h
  split at h
  · exact ⟨trivial, ⟨trivial, .inl trivial⟩, rfl⟩
  · exact ⟨trivial, ⟨trivial, .inl trivial⟩, rfl⟩
  · exact ⟨trivial, ⟨trivial, .inl trivial⟩, rfl⟩
  · split at h <;> cases h
    next hw => exact ⟨by simpa [FragTy] using hw, ⟨trivial, .inl trivial⟩, by simp [fieldTyN, hw]⟩
  · cases h

/-- The values of a type of `collPrim` are of its kind. -/
theorem collPrim_has {D : List Data} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Id → Value → Prop} {E : Ty} {p : PK} (h : collPrim E = some p) {v : Value}
    (hv : HasV D v E) : Has T Cd p.lk v ∧ p.ofV v := by
  unfold collPrim at h
  split at h
  · cases h; cases v <;> simp only [HasV] at hv
    exact ⟨.int _, _, rfl⟩
  · cases h; cases v <;> simp only [HasV] at hv
    exact ⟨.bool _, _, rfl⟩
  · cases h; cases v <;> simp only [HasV] at hv
    exact ⟨.str hv, _, rfl⟩
  · split at h <;> cases h
    cases v <;> simp only [HasV] at hv
    obtain ⟨rfl, rfl, h1⟩ := hv
    exact ⟨.bv h1, _, rfl⟩
  · cases h

/-- Values of a type of `collPrim` are those of the bridge, in any program. -/
theorem collPrim_hasV {O : Oracle} (hO : O.Sound) {D : List Data} {P : Program}
    {E : Ty} {p : PK} (h : collPrim E = some p) {env : Env} {v : Value}
    (hv : O.has_type P env v E = true) : HasV D v E := by
  unfold collPrim at h
  split at h
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv; cases v <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv; cases v <;> simp_all [HasV]
  · exact (str_has_type_iff hO).mp hv
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv
    split at h <;> cases h
    next hw =>
      cases v <;> simp_all [HasV]
      rw [← pow2_eq hw.le, ← hv.1.2]; exact hv.2.2
  · cases h

theorem PK.lk_primLike (p : PK) : p.lk.primLike = true := by cases p <;> rfl

/-- The lowerings at a primitive kind are the values of the kind themselves. -/
theorem vk_pk {K : CMap} {C : Codes} {CT : DCodes} {p : PK} {v v' : Value} :
    VK K C p.lk v v' CT ↔ p.ofV v ∧ v' = v := by
  cases p <;> simp only [PK.lk, VK, PK.ofV]

theorem isPrim_ofV {p : PK} {v : Value} (h : p.ofV v) : IsPrim v = true := by
  cases p with
  | real => obtain ⟨_, _, rfl⟩ := h; rfl
  | _ => obtain ⟨_, rfl⟩ := h; rfl

/-- The values of kinds of `LK.primLike` are primitive. -/
theorem isPrim_primLike {K : CMap} {C : Codes} {CT : DCodes} {k : LK} (hk : k.primLike = true)
    {v v' : Value} (h : VK K C k v v' CT) : IsPrim v = true := by
  cases k <;> simp only [LK.primLike, Bool.false_eq_true] at hk
  case prim => exact h.1
  case real => obtain ⟨⟨_, _, rfl⟩, -⟩ := h; rfl
  all_goals obtain ⟨⟨_, rfl⟩, -⟩ := h; rfl

/-- The kinds of `LK.primLike` have no function values. -/
theorem noFn_primLike {k : LK} (hk : k.primLike = true) : k.noFn = true := by
  cases k <;> simp_all [LK.primLike, LK.noFn]

/-- A lookup by SMT values finds the default, or what the lookup of an equal key of an entry finds,
where the keys are primitive. -/
theorem getE_mget_prim {D : List Data} {d k : Value} : ∀ {es : List MapEntry},
    (∀ a ∈ entryKeys es, IsPrim a = true) →
      getE D d k es = d ∨ ∃ a ∈ entryKeys es, trV D a = trV D k ∧ getE D d k es = mget es d a
  | [], _ => .inl rfl
  | .MapEntry a b :: es, h => by
    by_cases hk : trV D a = trV D k
    · refine .inr ⟨a, by simp [map_keys], hk, ?_⟩
      simp [getE, entKey, entVal, hk, mget, keyCls, entryKey, clsVal, entryVal]
    · simp only [getE, entKey, hk, ite_false]
      refine (getE_mget_prim fun a h' => h a (by simp [map_keys, h'])).imp id ?_
      rintro ⟨a0, ha, he, hg⟩
      refine ⟨a0, by simp [map_keys, ha], he, hg.trans ?_⟩
      have hne : canonD a ≠ canonD a0 := fun hc => hk (by
        rw [← canonD_prim_eq (h a (by simp [map_keys])) hc]; exact he)
      simp [mget, keyCls, entryKey, hne]

/-- Distinct values are distinct as the lowering checks sets and keys. -/
theorem prims_distinct_of_nodup {xs : List Value} (h : xs.Nodup) : prims_distinct xs = true :=
  (Inox.prims_distinct_iff xs).mpr
    ((List.nodup_iff_pairwise_ne.mp h).imp fun {a b} (hab : a ≠ b) (_ : eq_prim a = true) => hab)

section
open Classical
variable {O : Oracle} {P : Program} {fuel : Int}

/-- The equality of the semantics compares primitive values of one kind as values. -/
theorem value_eq_pk (hO : O.Sound) {p : PK} {a b : Value} (ha : p.ofV a) (hb : p.ofV b) :
    O.value_eq P fuel a b = .Ok (decide (a = b)) := by
  rw [hO.value_eq]
  cases p with
  | real => obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb; rfl
  | _ => obtain ⟨_, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb; rfl

theorem pk_noClo {p : PK} {v : Value} (h : p.ofV v) : contains_function v = false := by
  cases p with
  | real => obtain ⟨_, _, rfl⟩ := h; rfl
  | _ => obtain ⟨_, rfl⟩ := h; rfl

/-- The semantics finds primitive values of one kind distinct exactly where they are. -/
theorem distinct_values_pk (hO : O.Sound) {p : PK} {xs : List Value} (hx : ∀ x ∈ xs, p.ofV x) :
    distinct_values O P fuel xs = .Ok (decide xs.Nodup) := by
  rw [distinct_of_eq hO (κ := id) (fun a ha => pk_noClo (hx a ha))
    fun a ha b hb => value_eq_pk hO (hx a ha) (hx b hb), List.map_id]

theorem nodup_of_distinct_pk (hO : O.Sound) {p : PK} {xs : List Value} (hx : ∀ x ∈ xs, p.ofV x)
    (h : distinct_values O P fuel xs = .Ok true) : xs.Nodup := by
  simpa [distinct_values_pk hO hx] using h
end

/-- Values of a type of `collPrim` that are the same SMT values are the same. -/
theorem trV_inj_prim {D : List Data} {E : Ty} {p : PK} (h : collPrim E = some p) {v v' : Value}
    (h1 : HasV D v E) (h2 : HasV D v' E) (he : trV D v = trV D v') : v = v' := by
  unfold collPrim at h
  split at h
  · cases v <;> cases v' <;> simp_all [HasV, trV]
  · cases v <;> cases v' <;> simp_all [HasV, trV]
  · cases v <;> cases v' <;> simp [HasV] at h1 h2
    simp only [trV, Smtm.SmtValue.Seq.injEq] at he
    rw [pack_string_inj (fun c hc => (h1 c hc).1) (fun c hc => (h2 c hc).1) he]
  · cases v <;> cases v' <;> simp [HasV] at h1 h2
    simp only [trV] at he
    injection he with _ hx
    obtain ⟨rfl, rfl, -⟩ := h1
    obtain ⟨rfl, rfl, -⟩ := h2
    rw [hx]
  · cases h

/-- The values of a type of `collPrim` are compared alike in any program. -/
theorem collPrim_scalar {D : List Data} {E : Ty} {p : PK} (h : collPrim E = some p) {v : Value}
    (hv : HasV D v E) : ScalarV v := by
  have := (collPrim_has (T := fun _ _ => none) (Cd := fun _ _ => False) h hv).2
  cases p with
  | real => obtain ⟨_, _, rfl⟩ := this; trivial
  | _ => obtain ⟨_, rfl⟩ := this; trivial

/-- The value of the key of an entry of a map of distinct primitive keys is that of the entry. -/
theorem getE_entry {D : List Data} {A : Ty} {p : PK} (hA : collPrim A = some p) {d a b : Value} :
    ∀ {es : List MapEntry}, (∀ e ∈ es, HasV D (entKey e) A) → (map_keys es).Nodup →
      MapEntry.MapEntry a b ∈ es → getE D d a es = b
  | .MapEntry a' b' :: es, hes, hn, hm => by
    simp only [map_keys, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with he | hm
    · cases he; simp [getE, entKey, entVal]
    · have ha : a ∈ map_keys es := by
        rw [Inox.Bridge.map_keys_eq]
        exact List.mem_map.mpr ⟨_, hm, rfl⟩
      have hne : trV D a' ≠ trV D a := fun he => by
        have := trV_inj_prim hA (hes _ (.head _)) (hes _ (.tail _ hm)) he
        simp only [entKey] at this
        exact hn.1 (this ▸ ha)
      simp only [getE, entKey, hne, ↓reduceIte]
      exact getE_entry hA (fun e he => hes e (.tail _ he)) hn.2 hm

/-- A set of a sort of the query with the SMT value of a set of the type `A` of refined elements is
itself of the type, where its elements are distinct. -/
theorem set_up {O : Oracle} (hO : O.Sound) {Ps P : Program} (hTW : O.TypingWF Ps) {D : List Data}
    (hD : DataOk D) (hres : ∀ T, O.resolve [] T = T) {K : CMap} {C : Codes} {A : Ty}
    {p : PK} (hA : collPrim (stripRefs A) = some p) {A0 : Option Ty} {e : LK}
    (hq : e.primLike = true) {v v' : Value} {B : Ty} {xs : List Value}
    (hw : HasV D (.SetV B xs) (.SetType (stripRefs A)))
    (hdist : ∃ fuel, distinct_values O P fuel xs = .Ok true)
    (hv : O.has_type Ps (.Env [] []) v (.SetType A) = true) (hk : VK K C (.mset A0 e) v v')
    (ht : trV D v' = trV D (.SetV B xs)) :
    O.has_type Ps (.Env [] []) (.SetV B xs) (.SetType A) = true := by
  obtain ⟨hF, -, -⟩ := collPrim_frag (D := D) hA
  obtain ⟨_, _, he, hB, -, hxs⟩ := hasV_set hw
  cases he
  obtain ⟨b, ys0, rfl, -, hys0, -⟩ := (has_type_set hO hTW).mp hv
  cases v' <;> simp only [VK] at hk
  rename_i b' ys
  have hys : ∀ y ∈ ys, O.has_type Ps (.Env [] []) y A = true := fun y hy => by
    obtain ⟨x, hx, hr⟩ := hk.2 y hy
    rw [vk_primLike_eq hq hr]; exact hys0 x hx
  have hysV : ∀ y ∈ ys, HasV D y (stripRefs A) := fun y hy =>
    collPrim_hasV hO hA (has_type_stripRefs hO hTW (hys y hy))
  -- the two sets have the same sort of elements
  have hs : trT D (erase b') = trT D (erase B) := by
    simp only [trV, Smtm.SmtValue.Set.injEq] at ht
    have hl := congrArg Smtm.smt_map_default_leaf ht
    rw [setOf_leaf, setOf_leaf, Smtm.SmtMap.default.injEq] at hl
    exact hl.1
  have hm : ∀ w, w ∈ ys.map (trV D) ↔ w ∈ xs.map (trV D) := by
    refine (trV_set_eq hD hF hysV hxs).mp ?_
    simp only [trV, hs] at ht
    simpa only [trV, erase_frag hF, hB] using ht
  refine (has_type_set hO hTW).mpr ⟨B, xs, rfl, ?_, fun x hx => ?_, ?_⟩
  · simp only [env_types, hres]
    rw [hB, ← erase_stripRefs A, erase_frag hF]
  · obtain ⟨y, hy, hyx⟩ := List.mem_map.mp ((hm _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
    cases trV_inj_prim hA (hysV y hy) (hxs x hx) hyx
    exact hys _ hy
  · obtain ⟨fuel, hf⟩ := hdist
    exact ⟨fuel, (distinct_scalars hO fun x hx => collPrim_scalar hA (hxs x hx)).trans hf⟩

/-- A map of a sort of the query with the SMT value of a map of refined values is itself of the type
of that map, where its keys are distinct. -/
theorem map_up {O : Oracle} (hO : O.Sound) {Ps P : Program} (hTW : O.TypingWF Ps) {D : List Data}
    (hres : ∀ T, O.resolve [] T = T) {K : CMap} {C : Codes} {A B : Ty}
    {p q : PK} (hA : collPrim A = some p) (hB : collPrim (stripRefs B) = some q)
    {A0 B0 : Option Ty} {k1 k2 : LK} (h1 : k1.primLike = true) (h2 : k2.primLike = true)
    {v v' : Value} {A' B' : Ty} {es : List MapEntry} {d : Value}
    (hw : HasV D (.MapV A' B' es d) (.MapType A (stripRefs B)))
    (hdist : ∃ fuel, distinct_values O P fuel (map_keys es) = .Ok true)
    (hn : (map_keys es).Nodup)
    (hv : O.has_type Ps (.Env [] []) v (.MapType A B) = true)
    (hk : VK K C (.mmap A0 B0 k1 k2) v v')
    (ht : trV D v' = trV D (.MapV A' B' es d)) :
    O.has_type Ps (.Env [] []) (.MapV A' B' es d) (.MapType A B) = true := by
  obtain ⟨hFA, -, -⟩ := collPrim_frag (D := D) hA
  obtain ⟨hFB, -, -⟩ := collPrim_frag (D := D) hB
  obtain ⟨_, _, _, _, he, hA', hB', -, -, hKI, hd, hes⟩ := hasV_map hw
  cases he
  obtain ⟨a1, b1, ys, dv, rfl, -, -, hdv, hys, -⟩ := (has_type_map hO hTW).mp hv
  cases v' <;> simp only [VK] at hk
  rename_i a2 b2 ys' dv'
  obtain ⟨hkd, -, hk1, -⟩ := hk
  cases vk_primLike_eq h2 hkd
  have hdV : HasV D dv (stripRefs B) := collPrim_hasV hO hB (has_type_stripRefs hO hTW hdv)
  simp only [trV, Smtm.SmtValue.Map.injEq] at ht
  have hde : trV D dv = trV D d := by
    have hl := congrArg Smtm.smt_map_default_leaf ht
    rw [mapOf_leaf, mapOf_leaf, Smtm.SmtMap.default.injEq] at hl
    exact hl.2
  obtain rfl := trV_inj_prim hB hdV hd hde
  -- the two maps find the same SMT value at each key
  have hget : ∀ a, trV D (getE D dv a ys') = trV D (getE D dv a es) := fun a => by
    rw [trV_getE, trV_getE, ← mapOf_lookup_any, ← mapOf_lookup_any, ht]
  refine (has_type_map hO hTW).mpr ⟨A', B', es, dv, rfl, ?_, ?_, hdv, fun a b hab => ?_, ?_⟩
  · simp only [env_types, hres]
    rw [hA', erase_frag hFA]
  · simp only [env_types, hres]
    rw [hB', ← erase_stripRefs B, erase_frag hFB]
  · have ha := (hes _ hab).1
    refine ⟨has_type_of_hasV_prim hO (collPrim_spec hA).1 ha _, ?_⟩
    have hg := hget a
    rw [getE_entry hA (fun e he => (hes e he).1) hn hab] at hg
    -- what the other map finds is of the type of the values
    have hty : O.has_type Ps (.Env [] []) (getE D dv a ys') B = true := by
      rcases getE_mget_prim (D := D) (d := dv) (k := a) (es := ys') (fun a' ha' => by
          obtain ⟨a0, -, hr, -⟩ := hk1 a' ha'
          rw [vk_primLike_eq h1 hr]; exact isPrim_primLike h1 hr) with h | ⟨a0, ha0, -, h⟩
      · rw [h]; exact hdv
      · obtain ⟨a1, -, -, hr⟩ := hk1 a0 ha0
        rw [h, vk_primLike_eq h2 hr]
        rcases mget_mem ys dv a1 with h | ⟨b1, hm, -⟩
        · rw [h]; exact hdv
        · exact (hys _ _ hm).2
    have he : getE D dv a ys' = b :=
      trV_inj_prim hB (collPrim_hasV hO hB (has_type_stripRefs hO hTW hty)) (hes _ hab).2 hg
    exact he ▸ hty
  · obtain ⟨fuel, hf⟩ := hdist
    exact ⟨fuel, (distinct_scalars hO fun x hx =>
      collPrim_scalar hA (keys_hasV hes x hx)).trans hf⟩

/-- `GuardUp` of a parameter of a type `T` of sets or maps (`guardedColl`), where the graph answers
its typing symbol by `typingGS` at a kind of sets or maps of primitive values: the values of the
sort of the query at which the symbol is `true` are of the type `T` (`set_up`, `map_up`), and are
lowered to themselves. -/
theorem guardUp_coll {G : Graph} {O : Oracle} (hO : O.Sound) {Ps P : Program}
    (hTW : O.TypingWF Ps) {D : List Data} (hD : DataOk D) (hPD : ProgData D P)
    (hres : ∀ T, O.resolve [] T = T) {S : LSig} {C : Codes} {C' : Ty → Codes}
    {Cd : Id → Value → Prop} {CT : DCodes} {tys : List (Id × LK × Ty)} {g : Id} {T T' : Ty} {k : LK}
    (hG : ∀ g0 k1 T1, tys.find? (·.1 == g) = some (g0, k1, T1) →
      G g = some (typingGS D O Ps S.cmap (C' T1) (.Env [] []) k1 T1))
    (hg : collGuard tys T g = true) (hcl : closedIn 100 [] T = true)
    (hT : guardedColl T = some (T', k)) :
    GuardUp G O Ps P S C Cd CT (some g) T T' k := by
  unfold collGuard at hg
  split at hg
  case h_2 => cases hg
  case h_1 g1 k1 T1 hf =>
  rw [Bool.and_eq_true] at hg
  obtain ⟨hkc, hTT⟩ := hg
  cases Inox.Lowered.tyEq_eq _ _ _ hTT
  have hGg := hG _ _ _ hf
  -- the typing of a closed type reads no variables
  have hE : ∀ (v : Value) (E : Env), env_types E = [] →
      O.has_type Ps (.Env [] []) v T = true → O.has_type Ps E v T = true := by
    rintro v ⟨tys0, vars⟩ hE h
    simp only [env_types] at hE
    subst hE
    have := hTW.respecting _ _ (sq_has_type_closed (P := Ps) (v := v) (tys := [])
      (E := []) (E' := vars) hcl)
    simp only [Oracle.answer] at this
    rw [← this]; exact h
  intro E' w
  unfold guardedColl at hT
  split at hT
  · next A =>
    obtain ⟨p, hA, he⟩ := Option.map_eq_some_iff.mp hT
    cases he
    obtain ⟨hFA, hEA, hfA⟩ := collPrim_frag (D := D) hA
    have hwf : O.WF (.has_type P E' w (.SetType (stripRefs A))) :=
      wf_has_type_set (wf_all_have_type fun v => has_type_wf_prim (collPrim_spec hA).1 v) w
    refine ⟨hwf, fun hwt => ⟨_, ⟨_, hGg, rfl⟩, fun hb E hE0 => ?_⟩⟩
    have hw : HasV D w (.SetType (stripRefs A)) :=
      hasV_of_has_type_k (ns := []) hO hD (by simp [fieldDataN]) hPD (sizeOf w + 1) w _ E'
        (Nat.lt_succ_self _) (by simpa only [fieldTyN] using hfA) ⟨hFA, .inl hEA⟩ hwf hwt
    obtain ⟨B, xs, rfl, hB, -, hxs⟩ := hasV_set hw
    rw [hO.has_type _ _ _ _ hwf] at hwt
    simp only [Bool.and_eq_true] at hwt
    have hdist : ∃ fuel, distinct_values O P fuel xs = .Ok true := by simpa using hwt.2.2
    have hn : xs.Nodup := nodup_of_distinct_pk hO
      (fun x hx => (collPrim_has (T := S.kinds) (Cd := Cd) hA (hxs x hx)).2) hdist.choose_spec
    obtain ⟨v', htr, k2, hlk, v, ht, hvk⟩ :=
      typingGS_true (congrArg (fun b => Result.Ok (Value.BoolV b)) hb)
    have hk2 : ∃ A0 e, k2 = .mset A0 e ∧ e.primLike = true := by
      obtain ⟨b, ys, rfl, -⟩ := (has_type_set hO hTW).mp ht
      split at hkc
      · next A0 e => exact ⟨A0, e, like_eq (by simpa only [LK.noFn] using noFn_primLike hkc) hlk, hkc⟩
      · rw [Bool.and_eq_true] at hkc
        cases like_eq (by simp [LK.noFn, noFn_primLike hkc.1, noFn_primLike hkc.2]) hlk
        simp only [VK] at hvk
      · cases hkc
    obtain ⟨A0, e, rfl, he⟩ := hk2
    refine ⟨.SetV B xs, hE _ E hE0 (set_up hO hTW hD hres hA he hw hdist ht hvk htr),
      .mset (fun x hx => (collPrim_has hA (hxs x hx)).1) ?_ (prims_distinct_of_nodup hn), ?_⟩
    · rintro _ ⟨⟩
      exact hB
    · simp only [VK]
      have h := fun x hx => (collPrim_has (T := S.kinds) (Cd := Cd) hA (hxs x hx)).2
      exact ⟨fun x hx => ⟨x, hx, vk_pk.mpr ⟨h x hx, rfl⟩⟩, fun x hx => ⟨x, hx, vk_pk.mpr ⟨h x hx, rfl⟩⟩⟩
  · next A B =>
    split at hT
    case h_2 => cases hT
    case h_1 p q hAk hB =>
    cases hT
    obtain ⟨hA, -, hKI⟩ := collKey_spec (D := D) hAk
    obtain ⟨hFA, hEA, hfA⟩ := collPrim_frag (D := D) hA
    obtain ⟨hFB, hEB, hfB⟩ := collPrim_frag (D := D) hB
    have hwfA := fun v => has_type_wf_prim (O := O) (P := P) (env := E') (collPrim_spec hA).1 v
    have hwfB := fun v => has_type_wf_prim (O := O) (P := P) (env := E') (collPrim_spec hB).1 v
    have hwf : O.WF (.has_type P E' w (.MapType A (stripRefs B))) :=
      wf_has_type_map hwfB (wf_map_has_type hwfA hwfB) w
    refine ⟨hwf, fun hwt => ⟨_, ⟨_, hGg, rfl⟩, fun hb E hE0 => ?_⟩⟩
    have hw : HasV D w (.MapType A (stripRefs B)) :=
      hasV_of_has_type_k (ns := []) hO hD (by simp [fieldDataN]) hPD (sizeOf w + 1) w _ E'
        (Nat.lt_succ_self _) (by simp only [fieldTyN, hfA, hfB, Bool.and_self])
        ⟨hFA, hFB, hKI, hEA, hEB⟩ hwf hwt
    obtain ⟨A', B', es, d, rfl, hA', hB', -, -, -, hd, hes⟩ := hasV_map hw
    rw [hO.has_type _ _ _ _ hwf] at hwt
    simp only [Bool.and_eq_true] at hwt
    have hdist : ∃ fuel, distinct_values O P fuel (map_keys es) = .Ok true := by
      simpa using hwt.2.2.2
    have hks := keys_hasV hes
    have hn : (map_keys es).Nodup := nodup_of_distinct_pk hO
      (fun x hx => (collPrim_has (T := S.kinds) (Cd := Cd) hA (hks x hx)).2) hdist.choose_spec
    obtain ⟨v', htr, k2, hlk, v, ht, hvk⟩ :=
      typingGS_true (congrArg (fun b => Result.Ok (Value.BoolV b)) hb)
    have hk2 : ∃ A0 B0 a b, k2 = .mmap A0 B0 a b ∧ a.primLike = true ∧ b.primLike = true := by
      obtain ⟨a, b, ys, d', rfl, -⟩ := (has_type_map hO hTW).mp ht
      split at hkc
      · cases like_eq (by simpa only [LK.noFn] using noFn_primLike hkc) hlk
        simp only [VK] at hvk
      · next A0 B0 a b =>
        rw [Bool.and_eq_true] at hkc
        exact ⟨A0, B0, a, b, like_eq (by simp [LK.noFn, noFn_primLike hkc.1, noFn_primLike hkc.2]) hlk,
          hkc⟩
      · cases hkc
    obtain ⟨A0, B0, a0, b0, rfl, ha0, hb0⟩ := hk2
    have hae := fun a b hab => collPrim_has (T := S.kinds) (Cd := Cd) hA
      (hes (.MapEntry a b) hab).1
    have hbe := fun a b hab => collPrim_has (T := S.kinds) (Cd := Cd) hB
      (hes (.MapEntry a b) hab).2
    have hdk := collPrim_has (T := S.kinds) (Cd := Cd) hB hd
    refine ⟨.MapV A' B' es d, hE _ E hE0 (map_up hO hTW hres hA hB ha0 hb0 hw hdist hn ht hvk htr),
      .mmap (fun a b hab => (hae a b hab).1) (fun a b hab => (hbe a b hab).1) hdk.1 ?_ ?_
        (prims_distinct_of_nodup hn), ?_⟩
    · rintro _ ⟨⟩
      exact hA'
    · rintro _ ⟨⟩
      exact hB'
    · simp only [VK]
      have hm : ∀ a, q.ofV (mget es d a) := fun a => by
        rcases mget_mem es d a with h | ⟨_, hm, -⟩
        · rw [h]; exact hdk.2
        · exact (hbe _ _ hm).2
      have hk : ∀ a ∈ entryKeys es, p.ofV a := fun a ha => by
        obtain ⟨w, hm⟩ := entryKeys_mem ha
        exact (hae _ _ hm).2
      exact ⟨vk_pk.mpr ⟨hdk.2, rfl⟩,
        fun a ha _ => ⟨a, vk_pk.mpr ⟨hk a ha, rfl⟩, vk_pk.mpr ⟨hm a, rfl⟩⟩,
        fun a ha => ⟨a, .prim (isPrim_ofV (hk a ha)), vk_pk.mpr ⟨hk a ha, rfl⟩,
          vk_pk.mpr ⟨hm a, rfl⟩⟩,
        fun a b hab => ⟨b, vk_pk.mpr ⟨(hbe a b hab).2, rfl⟩⟩⟩
  · cases hT

end Inox.Joined
