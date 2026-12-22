/- Copyright 2009-2026 EPFL, Lausanne -/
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
    (hv : HasV D v E) : Has T Cd (EK.prim p).lk v ∧ p.ofV v := by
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

theorem veq_of_pw {K : Id → List Ty → Option Id} {C : Codes} {p : PK} : ∀ {xs xs' : List Value},
    VEs K C (.prim p) xs xs' → xs' = xs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, ⟨h, hs⟩ => by rw [h.2, veq_of_pw hs]

theorem veq_of_pwE {K : Id → List Ty → Option Id} {C : Codes} {p q : PK} : ∀ {xs xs' : List MapEntry},
    VEntries K C (.prim p) (.prim q) xs xs' → xs' = xs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [PwE] at h
  | .MapEntry _ _ :: _, [], h => by simp [PwE] at h
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨h1, h2, hs⟩ => by rw [h1.2, h2.2, veq_of_pwE hs]

theorem pw_self {K : Id → List Ty → Option Id} {C : Codes} {p : PK} : ∀ {xs : List Value},
    (∀ x ∈ xs, p.ofV x) → VEs K C (.prim p) xs xs
  | [], _ => trivial
  | _ :: _, h => ⟨⟨h _ (.head _), rfl⟩, pw_self fun x hx => h x (.tail _ hx)⟩

theorem pwE_self {K : Id → List Ty → Option Id} {C : Codes} {p q : PK} : ∀ {xs : List MapEntry},
    (∀ a b, MapEntry.MapEntry a b ∈ xs → p.ofV a ∧ q.ofV b) →
      VEntries K C (.prim p) (.prim q) xs xs
  | [], _ => trivial
  | .MapEntry _ _ :: _, h => ⟨⟨(h _ _ (.head _)).1, rfl⟩, ⟨(h _ _ (.head _)).2, rfl⟩,
      pwE_self fun a b hx => h a b (.tail _ hx)⟩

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
    (hD : DataOk D) (hres : ∀ T, O.resolve [] T = T) {K : Id → List Ty → Option Id} {C : Codes} {A : Ty}
    {p q : PK} (hA : collPrim (stripRefs A) = some p) {v v' : Value} {B : Ty} {xs : List Value}
    (hw : HasV D (.SetV B xs) (.SetType (stripRefs A)))
    (hdist : ∃ fuel, distinct_values O P fuel xs = .Ok true)
    (hv : O.has_type Ps (.Env [] []) v (.SetType A) = true) (hk : VK K C (.set (.prim q)) v v')
    (ht : trV D v' = trV D (.SetV B xs)) :
    O.has_type Ps (.Env [] []) (.SetV B xs) (.SetType A) = true := by
  obtain ⟨hF, -, -⟩ := collPrim_frag (D := D) hA
  obtain ⟨_, _, he, hB, -, hxs⟩ := hasV_set hw
  cases he
  obtain ⟨b, ys, rfl, -, hys, -⟩ := (has_type_set hO hTW).mp hv
  cases v' <;> simp only [VK] at hk
  rename_i b' ys'
  cases veq_of_pw hk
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
    (hD : DataOk D) (hres : ∀ T, O.resolve [] T = T) {K : Id → List Ty → Option Id} {C : Codes} {A B : Ty}
    {p q p' q' : PK} (hA : collPrim A = some p) (hB : collPrim (stripRefs B) = some q)
    {v v' : Value} {A' B' : Ty} {es : List MapEntry} {d : Value}
    (hw : HasV D (.MapV A' B' es d) (.MapType A (stripRefs B)))
    (hdist : ∃ fuel, distinct_values O P fuel (map_keys es) = .Ok true)
    (hn : (map_keys es).Nodup)
    (hv : O.has_type Ps (.Env [] []) v (.MapType A B) = true)
    (hk : VK K C (.map (.prim p') (.prim q')) v v')
    (ht : trV D v' = trV D (.MapV A' B' es d)) :
    O.has_type Ps (.Env [] []) (.MapV A' B' es d) (.MapType A B) = true := by
  obtain ⟨hFA, -, -⟩ := collPrim_frag (D := D) hA
  obtain ⟨hFB, -, -⟩ := collPrim_frag (D := D) hB
  obtain ⟨_, _, _, _, he, hA', hB', -, -, hKI, hd, hes⟩ := hasV_map hw
  cases he
  obtain ⟨a1, b1, ys, dv, rfl, -, -, hdv, hys, -⟩ := (has_type_map hO hTW).mp hv
  cases v' <;> simp only [VK, DCodes.all, Bool.cond_true] at hk
  rename_i a2 b2 ys' dv'
  obtain ⟨hk1, hk2⟩ := hk
  cases veq_of_pwE hk1
  cases (show dv' = dv from hk2.2)
  have hdV : HasV D dv (stripRefs B) := collPrim_hasV hO hB (has_type_stripRefs hO hTW hdv)
  have hysV : ∀ e ∈ ys, HasV D (entKey e) A ∧ HasV D (entVal e) (stripRefs B) := by
    rintro ⟨a, b⟩ he
    exact ⟨collPrim_hasV hO hA (hys a b he).1,
      collPrim_hasV hO hB (has_type_stripRefs hO hTW (hys a b he).2)⟩
  have hs : trT D (erase a2) = trT D (erase A') := by
    simp only [trV, Smtm.SmtValue.Map.injEq] at ht
    have hl := congrArg Smtm.smt_map_default_leaf ht
    rw [mapOf_leaf, mapOf_leaf, Smtm.SmtMap.default.injEq] at hl
    exact hl.1
  obtain ⟨hde, hget⟩ := (trV_map_eq hD hFA hKI hdV hd hysV hes).mp (by
    simp only [trV, hs] at ht
    simpa only [trV, erase_frag hFA, hA'] using ht)
  obtain rfl := trV_inj_prim hB hdV hd hde
  refine (has_type_map hO hTW).mpr ⟨A', B', es, dv, rfl, ?_, ?_, hdv, fun a b hab => ?_, ?_⟩
  · simp only [env_types, hres]
    rw [hA', erase_frag hFA]
  · simp only [env_types, hres]
    rw [hB', ← erase_stripRefs B, erase_frag hFB]
  · have ha := (hes _ hab).1
    refine ⟨has_type_of_hasV_prim hO (collPrim_spec hA).1 ha _, ?_⟩
    have hg := hget _ (List.mem_append_right _ hab)
    simp only [entKey] at hg
    rw [getE_entry hA (fun e he => (hes e he).1) hn hab] at hg
    rcases getE_mem D dv a ys with h | ⟨⟨a0, b0⟩, he0, h⟩
    · rw [h] at hg
      have he : dv = b := trV_inj_prim hB hdV (hes _ hab).2 hg
      exact he ▸ hdv
    · rw [h] at hg
      have he : b0 = b := trV_inj_prim hB (hysV _ he0).2 (hes _ hab).2 hg
      exact he ▸ (hys a0 b0 he0).2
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
      G g = some (typingGS D O Ps S.ctors (C' T1) (.Env [] []) k1 T1))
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
    have hk2 : ∃ q, k2 = .set (.prim q) := by
      obtain ⟨b, ys, rfl, -⟩ := (has_type_set hO hTW).mp ht
      split at hkc
      · next q => exact ⟨q, like_eq rfl hlk⟩
      · cases like_eq rfl hlk
        simp only [VK] at hvk
      · cases hkc
    obtain ⟨q, rfl⟩ := hk2
    refine ⟨.SetV B xs, hE _ E hE0 (set_up hO hTW hD hres hA hw hdist ht hvk htr),
      .set (fun x hx => (collPrim_has hA (hxs x hx)).1) ?_ hn, ?_⟩
    · simp only [EK.StoredOk]
      rw [hB, (collPrim_spec hA).2.1]
    · simp only [VK]
      exact pw_self fun x hx => (collPrim_has (T := S.kinds) (Cd := Cd) hA (hxs x hx)).2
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
    have hk2 : ∃ p' q', k2 = .map (.prim p') (.prim q') := by
      obtain ⟨a, b, ys, d', rfl, -⟩ := (has_type_map hO hTW).mp ht
      split at hkc
      · cases like_eq rfl hlk
        simp only [VK] at hvk
      · next p' q' => exact ⟨p', q', like_eq rfl hlk⟩
      · cases hkc
    obtain ⟨p', q', rfl⟩ := hk2
    have hae := fun a b hab => collPrim_has (T := S.kinds) (Cd := Cd) hA
      (hes (.MapEntry a b) hab).1
    have hbe := fun a b hab => collPrim_has (T := S.kinds) (Cd := Cd) hB
      (hes (.MapEntry a b) hab).2
    have hdk := collPrim_has (T := S.kinds) (Cd := Cd) hB hd
    refine ⟨.MapV A' B' es d, hE _ E hE0 (map_up hO hTW hD hres hA hB hw hdist hn ht hvk htr),
      .map (fun a b hab => (hae a b hab).1) (fun a b hab => (hbe a b hab).1) hdk.1 ?_ ?_ hn, ?_⟩
    · simp only [EK.StoredOk]
      rw [hA', (collPrim_spec hA).2.1]
    · simp only [EK.StoredOk]
      rw [hB', (collPrim_spec hB).2.1]
    · refine vk_map_iff.mpr ⟨⟨pwE_self fun a b hab => ⟨(hae a b hab).2, (hbe a b hab).2⟩,
        hdk.2, rfl⟩, .inr ⟨?_, Inox.TypedTerms.df_prim⟩⟩
      clear hvk htr ht hwf hw hes hks hn hdist hwt hae hbe hb
      induction es with
      | nil => trivial
      | cons e es ih => cases e; exact ⟨trivial, Inox.TypedTerms.df_prim, ih⟩
  · cases hT

end Inox.Joined
