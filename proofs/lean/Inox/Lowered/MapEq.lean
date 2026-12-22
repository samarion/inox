import Inox.Lowered.KeepsEq

/-! The equality of maps that are read member by member: the semantics compares the defaults and
the lookups of every key of either map, so maps related entry class by entry class, up to lone
entries of their default, compare as their lowerings do. -/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Quotient (Ev)
open Inox.Bridge (value_eq_mono_all)
open Classical

/-- The lookup of `k` in `l`, as the semantics does it where it compares keys by their `canonD`. -/
noncomputable def lkNF (nf : Value → Value) (l : List MapEntry) (k d : Value) : Value :=
  (l.find? (keyIs nf k)).elim d fun e => match e with | .MapEntry _ b => b

variable {nf : Value → Value}

theorem keyIs_congr {a b : Value} (h : nf a = nf b) : keyIs nf a = keyIs nf b := by
  funext e; simp [keyIs, h]

theorem lkNF_congr {l : List MapEntry} {a b d : Value} (h : nf a = nf b) :
    lkNF nf l a d = lkNF nf l b d := by
  simp only [lkNF, keyIs_congr h]

theorem lkNF_cls (l : List MapEntry) (a d : Value) : lkNF nf l a d = clsVal d (keyCls (nf a) l nf) := by
  simp only [lkNF, find_keyIs]; rfl

/-- Lookups find related values in maps with related lookups. -/
theorem lkNF_keyStableD {U : Value → Value → Prop} {xs ys : List MapEntry} {d : Value}
    (hs : KeyStableD U d ys xs nf) (a : Value) : U (lkNF nf ys a d) (lkNF nf xs a d) := by
  rw [lkNF_cls, lkNF_cls]
  exact (hs _).1

theorem lkNF_none {l : List MapEntry} {a d : Value} (h : ∀ e ∈ l, keyIs nf a e = false) :
    lkNF nf l a d = d := by
  simp only [lkNF]
  rw [List.find?_eq_none.mpr (fun e he => by simp [h e he])]
  rfl

theorem lkNF_mem {l : List MapEntry} {a d : Value} {P : Value → Prop} (hd : P d)
    (hl : ∀ k b, MapEntry.MapEntry k b ∈ l → P b) : P (lkNF nf l a d) := by
  simp only [lkNF]
  cases h : l.find? (keyIs nf a) with
  | none => exact hd
  | some e =>
    obtain ⟨k, b⟩ := e
    exact hl k b (List.mem_of_find?_eq_some h)

variable {O : Oracle} {fuel : Int}

theorem map_get_lkNF (hO : O.Sound) {Ps : Program} {a d : Value} {xs : List MapEntry}
    (h : ∀ k b, MapEntry.MapEntry k b ∈ xs →
      O.value_eq Ps fuel k a = .Ok (decide (nf k = nf a))) :
    O.map_get Ps fuel xs a d = .Ok (lkNF nf xs a d) := map_get_find hO h

/-- `same_entries` over the keys `l'`, related to `l`, where each lookup and comparison is
defined. -/
theorem same_entries_pwe (hO : O.Sound) {P : Program} {xs ys : List MapEntry} {d e : Value}
    {Rk Rw : Value → Value → Prop} (g : Value → Bool) :
    ∀ {l l' : List MapEntry}, PwE Rk Rw l l' →
      (∀ k b k' b', MapEntry.MapEntry k b ∈ l → MapEntry.MapEntry k' b' ∈ l' → Rk k k' →
        ∃ a c, O.map_get P fuel xs k' d = .Ok a ∧ O.map_get P fuel ys k' e = .Ok c ∧
          O.value_eq P fuel a c = .Ok (g k)) →
      O.same_entries P fuel l' xs d ys e = .Ok (l.all fun en => g (entryKey en))
  | [], [], _, _ => by rw [hO.same_entries]; rfl
  | .MapEntry k b :: l, .MapEntry k' b' :: l', ⟨hk, _, hr⟩, h => by
    rw [hO.same_entries]
    obtain ⟨a, c, e1, e2, e3⟩ := h k b k' b' (.head _) (.head _) hk
    have ih := same_entries_pwe hO g hr fun k b k' b' hm hm' hk =>
      h k b k' b' (.tail _ hm) (.tail _ hm') hk
    simp only [e1, e2, e3, ih, List.all_cons, entryKey]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [PwE] at h

theorem pwe_refl : ∀ l : List MapEntry, PwE (· = ·) (· = ·) l l
  | [] => trivial
  | .MapEntry _ _ :: l => ⟨rfl, rfl, pwe_refl l⟩

/-- The equality of two maps where the defaults compare as `gd` and the lookups of each key `k`
compare as `g k`. -/
theorem value_eq_mapV (hO : O.Sound) {P : Program} {A B A' B' : Ty} {xs ys : List MapEntry}
    {d e : Value} {gd bx bz : Bool} (hd : O.value_eq P fuel d e = .Ok gd)
    (hx : O.same_entries P fuel xs xs d ys e = .Ok bx)
    (hy : O.same_entries P fuel ys xs d ys e = .Ok bz) :
    O.value_eq P fuel (.MapV A B xs d) (.MapV A' B' ys e) = .Ok (gd && bx && bz) := by
  rw [hO.value_eq]
  simp only [hd, hx, hy]
  cases gd <;> cases bx <;> simp

/-- Values that are lowered to the same value have the same normal form, at the kinds whose equality
the lowering keeps. -/
theorem nf_eq_of_vh {Ps P : Program} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {E : Id → Bool} {K : Id → List Ty → Option Id} {C : Codes}
    (hEq : KeepsEq O Ps P T Cd K C E) {w : EK} (hw : w.ok E = true) {a b r : Value}
    (ha : VH T Cd K C w a r) (hb : VH T Cd K C w b r) : C.nf a = C.nf b := by
  have h1 := hEq.low hw ha ha 0
  rw [hEq.low hw ha hb 0] at h1
  simpa using h1

/-- Under equal defaults, the lookups of every key of two maps agree where those of the keys of
their entries kept up to lone entries of the default do. -/
theorem all_keyStableD {xs ys xr yr : List MapEntry} {d e : Value} (hde : nf d = nf e)
    (hxr : xr ⊆ xs) (hyr : yr ⊆ ys) :
    let g := fun k => decide (nf (lkNF nf xr k d) = nf (lkNF nf yr k e))
    ((xs.all fun en => g (entryKey en)) && (ys.all fun en => g (entryKey en))) =
      ((xr.all fun en => g (entryKey en)) && (yr.all fun en => g (entryKey en))) := by
  intro g
  have key : (xr.all fun en => g (entryKey en)) = true →
      (yr.all fun en => g (entryKey en)) = true → ∀ k, g k = true := by
    intro hx hy k
    by_cases h1 : ∃ en ∈ xr, keyIs nf k en = true
    · obtain ⟨en, hm, hk⟩ := h1
      have := List.all_eq_true.mp hx en hm
      simp only [keyIs, decide_eq_true_eq] at hk
      simp only [g, lkNF_congr (l := xr) hk.symm, lkNF_congr (l := yr) hk.symm] at this ⊢
      exact this
    · by_cases h2 : ∃ en ∈ yr, keyIs nf k en = true
      · obtain ⟨en, hm, hk⟩ := h2
        have := List.all_eq_true.mp hy en hm
        simp only [keyIs, decide_eq_true_eq] at hk
        simp only [g, lkNF_congr (l := xr) hk.symm, lkNF_congr (l := yr) hk.symm] at this ⊢
        exact this
      · simp only [not_exists, not_and, Bool.not_eq_true] at h1 h2
        simp only [g, lkNF_none h1, lkNF_none h2, hde, decide_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun en hm => h1 en (hxr hm), fun en hm => h2 en (hyr hm)⟩
  · rintro ⟨h1, h2⟩
    have := key (List.all_eq_true.mpr h1) (List.all_eq_true.mpr h2)
    exact ⟨fun en _ => this _, fun en _ => this _⟩

/-- Maps read member by member, of keys and values of kinds whose equality the lowering keeps,
compare as their lowerings do. -/
theorem mapeq_mmap (hO : O.Sound) {CT : DCodes} {Ps P : Program}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {E : Id → Bool}
    {K : Id → List Ty → Option Id} {C : Codes}
    (hEq : KeepsEq O Ps P T Cd K C E) {kk w : EK}
    (hk : kk.ok E = true) (hw : w.ok E = true)
    {xs ys xr yr xs' ys' : List MapEntry} {d e d' e' : Value} {A B A2 B2 A' B' A2' B2' : Ty}
    (hxh : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd kk.lk a ∧ Has T Cd w.lk b)
    (hyh : ∀ a b, MapEntry.MapEntry a b ∈ ys → Has T Cd kk.lk a ∧ Has T Cd w.lk b)
    (hdh : Has T Cd w.lk d) (heh : Has T Cd w.lk e)
    (hxr : xr ⊆ xs) (hxs : KeyStableD (EntUp K C CT w) d xr xs C.nf) (hyr : yr ⊆ ys) (hys : KeyStableD (EntUp K C CT w) e yr ys C.nf)
    (rx : VEntries K C kk w xr xs') (ry : VEntries K C kk w yr ys')
    (rd : VE K C w d d') (re : VE K C w e e') :
    ∃ r : Bool, Ev (fun n => O.value_eq Ps n (.MapV A B xs d) (.MapV A2 B2 ys e)) r ∧
      ∀ m, O.value_eq P m (.MapV A' B' xs' d') (.MapV A2' B2' ys' e') = .Ok r := by
  -- a fuel that is enough for the comparisons of the keys and of the values of the input
  let VL := d :: e :: (xs ++ ys).map entryVal
  obtain ⟨n1, -, hn1⟩ := hEq.at hk (entryKeys xs ++ entryKeys ys) 0
  obtain ⟨n, hn, hn2⟩ := hEq.at hw VL n1
  have mkey : ∀ {l : List MapEntry} {k b : Value}, MapEntry.MapEntry k b ∈ l → k ∈ entryKeys l :=
    fun {l k b} h => by rw [entryKeys_eq_map]; exact List.mem_map.mpr ⟨_, h, rfl⟩
  have mkx : ∀ {k b : Value}, MapEntry.MapEntry k b ∈ xs → k ∈ entryKeys xs ++ entryKeys ys :=
    fun h => List.mem_append.mpr (.inl (mkey h))
  have mky : ∀ {k b : Value}, MapEntry.MapEntry k b ∈ ys → k ∈ entryKeys xs ++ entryKeys ys :=
    fun h => List.mem_append.mpr (.inr (mkey h))
  have mvx : ∀ {k b : Value}, MapEntry.MapEntry k b ∈ xs → b ∈ VL := fun {k b} h =>
    .tail _ (.tail _ (List.mem_map.mpr ⟨_, List.mem_append.mpr (.inl h), rfl⟩))
  have mvy : ∀ {k b : Value}, MapEntry.MapEntry k b ∈ ys → b ∈ VL := fun {k b} h =>
    .tail _ (.tail _ (List.mem_map.mpr ⟨_, List.mem_append.mpr (.inr h), rfl⟩))
  -- the comparisons of the input, by normal forms
  have veqK : ∀ {a b : Value}, a ∈ entryKeys xs ++ entryKeys ys → b ∈ entryKeys xs ++ entryKeys ys →
      Has T Cd kk.lk a → Has T Cd kk.lk b →
      O.value_eq Ps n a b = .Ok (decide (C.nf a = C.nf b)) := fun ma mb ha hb =>
    (value_eq_mono_all hO hn _ _).ok (hn1 _ ma _ mb ha hb)
  have veqW : ∀ {a b : Value}, a ∈ VL → b ∈ VL → Has T Cd w.lk a → Has T Cd w.lk b →
      O.value_eq Ps n a b = .Ok (decide (C.nf a = C.nf b)) := fun ma mb ha hb =>
    hn2 _ ma _ mb ha hb
  have hasL : ∀ {l : List MapEntry} {a dd : Value},
      (∀ k b, MapEntry.MapEntry k b ∈ l → Has T Cd w.lk b) → Has T Cd w.lk dd →
      Has T Cd w.lk (lkNF C.nf l a dd) := fun hl hd => lkNF_mem hd hl
  have hxk : ∀ k b, MapEntry.MapEntry k b ∈ xs → Has T Cd kk.lk k := fun k b hm => (hxh k b hm).1
  have hyk : ∀ k b, MapEntry.MapEntry k b ∈ ys → Has T Cd kk.lk k := fun k b hm => (hyh k b hm).1
  have hxw : ∀ k b, MapEntry.MapEntry k b ∈ xs → Has T Cd w.lk b := fun k b hm => (hxh k b hm).2
  have hyw : ∀ k b, MapEntry.MapEntry k b ∈ ys → Has T Cd w.lk b := fun k b hm => (hyh k b hm).2
  have getX : ∀ {l : List MapEntry} {a dd : Value}, (l ⊆ xs ∨ l ⊆ ys) →
      a ∈ entryKeys xs ++ entryKeys ys → Has T Cd kk.lk a →
      O.map_get Ps n l a dd = .Ok (lkNF C.nf l a dd) := fun hl ma ha =>
    map_get_lkNF hO fun k b hm => hl.elim (fun h => veqK (mkx (h hm)) ma (hxk k b (h hm)) ha)
      fun h => veqK (mky (h hm)) ma (hyk k b (h hm)) ha
  let g := fun k => decide (C.nf (lkNF C.nf xr k d) = C.nf (lkNF C.nf yr k e))
  have hup : ∀ {l lr l' : List MapEntry} {dd dd' : Value},
      KeyStableD (EntUp K C CT w) dd lr l C.nf →
      lr ⊆ l → VEntries K C kk w lr l' → VE K C w dd dd' → Has T Cd w.lk dd →
      (∀ k b, MapEntry.MapEntry k b ∈ l → Has T Cd w.lk b) →
      ∀ k, C.nf (lkNF C.nf l k dd) = C.nf (lkNF C.nf lr k dd) := by
    intro l lr l' dd dd' hst hsub rl rdd hdd hl k
    have hu := lkNF_keyStableD hst k
    obtain ⟨r, hr⟩ := clsVal_vk (nf := C.nf) rl rdd (C.nf k)
    rw [← lkNF_cls] at hr
    exact nf_eq_of_vh hEq hw ⟨hasL hl hdd, hu.1 r hr⟩
      ⟨hasL (fun a b hm => hl a b (hsub hm)) hdd, hr⟩
  have hgS : ∀ k, decide (C.nf (lkNF C.nf xs k d) = C.nf (lkNF C.nf ys k e)) = g k := fun k => by
    simp only [g, hup hxs hxr rx rd hdh hxw k, hup hys hyr ry re heh hyw k]
  -- the comparison of the input
  have hS : ∀ {l : List MapEntry}, (l ⊆ xs ∨ l ⊆ ys) →
      O.same_entries Ps n l xs d ys e = .Ok (l.all fun en => g (entryKey en)) := by
    intro l hl
    refine same_entries_pwe hO g (pwe_refl l) fun k b k' b' hm _ hkk => ?_
    subst hkk
    have hmk : k ∈ entryKeys xs ++ entryKeys ys ∧ Has T Cd kk.lk k :=
      hl.elim (fun h => ⟨mkx (h hm), hxk k b (h hm)⟩) fun h => ⟨mky (h hm), hyk k b (h hm)⟩
    refine ⟨_, _, getX (.inl (List.Subset.refl _)) hmk.1 hmk.2,
      getX (.inr (List.Subset.refl _)) hmk.1 hmk.2, ?_⟩
    rw [veqW (lkNF_mem (.head _) fun _ _ h => mvx h) (lkNF_mem (.tail _ (.head _)) fun _ _ h => mvy h)
      (hasL hxw hdh) (hasL hyw heh), hgS]
  have e0 := value_eq_mapV hO (A := A) (B := B) (A' := A2) (B' := B2)
    (veqW (.head _) (.tail _ (.head _)) hdh heh)
    (hS (.inl (List.Subset.refl _))) (hS (.inr (List.Subset.refl _)))
  refine ⟨_, Inox.Quotient.ev_of_mono (f := fun n => O.value_eq Ps n _ _)
    (fun _ _ h => value_eq_mono_all hO h _ _) e0, fun m => ?_⟩
  -- the comparison of the lowering
  have hxrk : ∀ k b, MapEntry.MapEntry k b ∈ xr → Has T Cd kk.lk k ∧ Has T Cd w.lk b :=
    fun k b hm => hxh k b (hxr hm)
  have hyrk : ∀ k b, MapEntry.MapEntry k b ∈ yr → Has T Cd kk.lk k ∧ Has T Cd w.lk b :=
    fun k b hm => hyh k b (hyr hm)
  have px := pwe_vh hxrk rx
  have py := pwe_vh hyrk ry
  have hL : ∀ {k k' : Value}, k ∈ entryKeys xs ++ entryKeys ys → VH T Cd K C kk k k' →
      ∃ a c, O.map_get P m xs' k' d' = .Ok a ∧ O.map_get P m ys' k' e' = .Ok c ∧
        O.value_eq P m a c = .Ok (g k) := by
    intro k k' mk hkk
    obtain ⟨a, ha, ra⟩ := map_get_pw hO (hEq.eqOn hk) hkk (Rw := VH T Cd K C w) ⟨hdh, rd⟩ px
      (getX (.inl hxr) mk hkk.1)
    obtain ⟨c, hc, rc⟩ := map_get_pw hO (hEq.eqOn hk) hkk (Rw := VH T Cd K C w) ⟨heh, re⟩ py
      (getX (.inr hyr) mk hkk.1)
    exact ⟨a, c, ha, hc, hEq.low hw ra rc m⟩
  have hL' : ∀ {l l' : List MapEntry}, (∀ k b, MapEntry.MapEntry k b ∈ l →
      k ∈ entryKeys xs ++ entryKeys ys) → PwE (VH T Cd K C kk) (VH T Cd K C w) l l' →
      O.same_entries P m l' xs' d' ys' e' = .Ok (l.all fun en => g (entryKey en)) :=
    fun hl hp => same_entries_pwe hO g hp fun k b _ _ hm _ hkk => hL (hl k b hm) hkk
  rw [value_eq_mapV hO (hEq.low hw ⟨hdh, rd⟩ ⟨heh, re⟩ m)
    (hL' (fun _ _ hm => mkx (hxr hm)) px) (hL' (fun _ _ hm => mky (hyr hm)) py)]
  by_cases hde : C.nf d = C.nf e
  · simp only [hde, decide_true, Bool.true_and]
    rw [all_keyStableD hde hxr hyr]
  · simp [hde]

end Inox.Lowered
