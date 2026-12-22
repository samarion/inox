/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ExtFo
import Inox.Lowered.EqKinds

/-!
# Extensional equality at tuples and datatypes with function values

Extensional equality of two function values of a type of `extTy` is the equality of their codes
(`Inox/Joined/ClassKinds.lean`), and that of two values of a first-order type is the equality of the semantics
(`ext_canonD`), which the lowering keeps (`eqK_of`). A tuple, and a construction of a datatype
without an equality of its own, are extensionally equal to another where their components are.
So wherever a type is made of these (`xk`), two of its values are extensionally equal exactly
when the query finds the values that they are lowered to equal (`xk_ext`): the query compares
the codes of the function values in them.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

theorem dfs_noClo {CT : DCodes} : ∀ {ks : List LK} {vs vs' : List Value},
    any_has_closure vs = false → ks.length = vs.length → vs.length = vs'.length → DFs CT ks vs vs'
  | [], [], [], _, _, _ => .nil
  | k :: ks, v :: vs, v' :: vs', h, h1, h2 => by
    simp only [any_has_closure, Bool.or_eq_false_iff] at h
    exact .cons (.noClo h.1) (dfs_noClo h.2 (by simpa using h1) (by simpa using h2))
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp at h
  | [], [], _ :: _, _, _, h | _ :: _, _ :: _, [], _, _, h => by simp at h

theorem vrs_length {K : Id → List Ty → Option Id} {C : Codes} : ∀ {vs vs' : List Value}, VRs K C vs vs' →
    vs.length = vs'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [vrs_length h]

theorem vks_of_dfs {K : Id → List Ty → Option Id} {C : Codes} {CT : DCodes} :
    ∀ {ks : List LK} {vs vs' : List Value}, ks.all LK.plain = true → VRs K C vs vs' →
      DFs CT ks vs vs' → VKs K C ks vs vs' CT
  | [], _, _, _, .nil, _ => by simp [VKs]
  | k :: ks, _, _, hp, .cons h hs, .cons hd hds => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [VKs]
    exact ⟨vk_of_vr_df hp.1 h (.inr hd), vks_of_dfs hp.2 hs hds⟩

theorem has_tuple_length {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {ks : List LK} {vs : List Value}, Has T Cd (.tuple ks) (.TupleV vs) → ks.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, .tupleCons _ h => by simp [has_tuple_length h]

section
variable {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {P Q : Program} {E : Id → Bool}
  {Fn : Id → Ty → Bool} {D : Id → Id → List Ty → Bool} {T : Id → List Ty → Option (Id × List LK)}
  {Cd : Vals} {K : Id → List Ty → Option Id} {C : Codes} {CT : DCodes}
  (hD : ∀ i s tps, D i s tps = true → xSort P E Fn D T s tps = true)
  (hfk : ∀ c tps, CT.fk c tps = (T c tps).map (·.2)) (hp : CT.plain = false)
  (hrep : ∀ c, sort_equality P c = none → ∀ tps vs, C.rep c tps vs = vs ∧ CT.rep c tps vs = vs)
  (hInj : ∀ c d tps tps' c', K c tps = some c' → K d tps' = some c' → c = d)
  (hQe : ∀ c, sort_equality Q c = none)
  (hEq : ∀ k, eqLK E k = true → EqK O P Q T Cd K C CT k)
  (hFn : ∀ g U v w v' w', Fn g U = true → TCV O P U v → TCV O P U w →
    VK K C (.code g) v v' CT → VK K C (.code g) w w' CT →
    ∃ i j : Int, v' = .IntV i ∧ w' = .IntV j ∧ (O.ext_equal P v w = true ↔ i = j))
include hO hEC

/-- At first-order types, the equality of the semantics is the extensional one. -/
theorem ext_value_eq {U : Ty} {v w : Value} {m : Int} (hT : FoTy P U) (hv : TCV O P U v)
    (hw : TCV O P U w) : O.value_eq P m v w = .Ok (O.ext_equal P v w) := by
  have h1 := tr_valTy (tcv_tr hv)
  have h2 := tr_valTy (tcv_tr hw)
  rw [value_eq_canonD hO.toSoundRest hT h1 h2]
  have := ext_canonD hO hEC (max (sizeOf v) (sizeOf w) + 1) U v w (by omega) (by omega) hT h1 h2
  cases h : O.ext_equal P v w <;> simp_all

include hD hfk hp hrep hInj hQe hEq hFn

/-- Two values of kinds and types of `xk` are extensionally equal exactly when the values that they
are lowered to are equal in the query. -/
theorem xk_ext : ∀ (n : Nat) (k : LK) (U : Ty) (v w v' w' : Value) (m : Int), sizeOf v < n →
    xk (pCs P) (pSs P) E Fn D k U = true → TCV O P U v → TCV O P U w → Has T Cd k v →
    Has T Cd k w → VK K C k v v' CT → VK K C k w w' CT →
    O.value_eq Q m v' w' = .Ok (O.ext_equal P v w) := by
  intro n
  induction n with
  | zero => intro k U v w v' w' m h; omega
  | succ n ih =>
    have hl : ∀ (m : Int) (ks : List LK) (Us : List Ty) (vs ws vs' ws' : List Value),
        (∀ v ∈ vs, sizeOf v < n) → xks (pCs P) (pSs P) E Fn D ks Us = true →
        TCVL O P Us vs → TCVL O P Us ws → Has T Cd (.tuple ks) (.TupleV vs) →
        Has T Cd (.tuple ks) (.TupleV ws) → VKs K C ks vs vs' CT → VKs K C ks ws ws' CT →
        O.values_eq Q m vs' ws' = .Ok (all_ext_equal O P vs ws) := by
      intro m ks
      induction ks with
      | nil =>
        intro Us vs ws vs' ws' _ _ _ _ h1 h2 r1 r2
        cases h1; cases h2
        cases vs' <;> cases ws' <;> simp only [VKs] at r1 r2
        rw [hO.values_eq]; rfl
      | cons k ks ihs =>
        intro Us vs ws vs' ws' hs hx t1 t2 h1 h2 r1 r2
        cases h1 with
        | tupleCons h1 h1' =>
        cases h2 with
        | tupleCons h2 h2' =>
        cases t1 with
        | cons t1 t1' =>
        cases t2 with
        | cons t2 t2' =>
        cases vs' <;> simp only [VKs] at r1
        cases ws' <;> simp only [VKs] at r2
        simp only [xks, Bool.and_eq_true] at hx
        rw [hO.values_eq]
        simp only [ih _ _ _ _ _ _ m (hs _ (.head _)) hx.1 t1 t2 h1 h2 r1.1 r2.1, all_ext_equal]
        rw [ihs _ _ _ _ _ (fun v hv => hs v (.tail _ hv)) hx.2 t1' t2' h1' h2' r1.2 r2.2]
        cases O.ext_equal P _ _ <;> simp
    intro k U v w v' w' m hs hx tv tw hv hw rv rw'
    -- values of first-order types
    have hfo : ∀ {k U}, (eqLK E k && foTy (pSs P) (foSorts (pCs P) (pSs P)) U) = true →
        TCV O P U v → TCV O P U w → Has T Cd k v → Has T Cd k w → VK K C k v v' CT →
        VK K C k w w' CT → O.value_eq Q m v' w' = .Ok (O.ext_equal P v w) := by
      intro k U hx tv tw hv hw rv rw'
      simp only [Bool.and_eq_true] at hx
      exact hEq k hx.1 hv hw rv rw' (ext_value_eq hO hEC hx.2 tv tw)
    unfold xk at hx
    split at hx
    · obtain ⟨i, j, rfl, rfl, h⟩ := hFn _ _ _ _ _ _ hx tv tw rv rw'
      rw [hO.value_eq]
      cases he : O.ext_equal P v w <;> simp_all
    · next ks Ts =>
      obtain ⟨vs, rfl, tv'⟩ := tcv_tuple tv
      obtain ⟨ws, rfl, tw'⟩ := tcv_tuple tw
      cases v' <;> simp only [VK] at rv
      cases w' <;> simp only [VK] at rw'
      rw [hO.value_eq, ext_rhs hEC]
      simp only [Oracle.rhsWith, all_ext_equal_with_answer]
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact hl m ks Ts vs ws _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hx tv' tw'
        hv hw rv rw'
    · next i s tps =>
      simp only [Bool.or_eq_true] at hx
      rcases hx with hx | hx
      · -- the constructions of a datatype
        have hf : ∀ {x x' : Value}, TCV O P (.ADTType s tps) x → Has T Cd (.data i) x →
            VK K C (.data i) x x' CT → ∃ c c' tps' xs xs' ks Fs, x = .ADTV c tps xs ∧
              x' = .ADTV c' tps' xs' ∧ K c tps = some c' ∧ sort_equality P c = none ∧
              T c tps = some (i, ks) ∧ ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
              xks (pCs P) (pSs P) E Fn D ks (erase_all Fs) = true ∧ TCVL O P (erase_all Fs) xs ∧
              Has T Cd (.tuple ks) (.TupleV xs) ∧ VKs K C ks xs xs' CT := by
          intro x x' tx hx' rx
          obtain ⟨c, xs, Fs, rfl, hF, tx⟩ := tcv_adt tx
          cases hx' with
          | data hc hh _ =>
          rename_i ks _
          obtain ⟨rx, hdf⟩ := vk_data.mp rx
          have hdf := hdf.resolve_left (by simp [hp])
          have hsc := hD _ _ _ hx
          simp only [xSort, List.all_eq_true] at hsc
          obtain ⟨c0, fs, hlk⟩ : ∃ c0 fs, lookup_ctor (pCs P) c = .Ok (.Constructor c0 s fs) := by
            unfold ctorTys at hF
            split at hF
            · next _ s1 fs _ _ _ _ h1 _ =>
              split at hF
              · next h => simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨_, _, h.1 ▸ h1⟩
              · cases hF
            · cases hF
          obtain ⟨hm, s1, fs1, he⟩ := Inox.Simplified.lookup_ctor_mem hlk
          cases he
          have hsc := hsc _ hm
          simp only [bne_self_eq_false, Bool.false_or, hc, hF, Bool.and_eq_true,
            Option.isNone_iff_eq_none] at hsc
          obtain ⟨hq, hpl, hxs⟩ := hsc
          cases rx with
          | prim h => simp [Inox.Encoded.IsPrim] at h
          | @adt _ c' _ tps' _ xs' hK hvs =>
          rw [(hrep c hq tps xs).1] at hvs
          have hds : DFs CT ks xs xs' := by
            cases hdf with
            | data hc' h =>
              rw [hfk, hc] at hc'
              cases hc'
              rw [(hrep c hq tps xs).2] at h
              exact h
            | dataNo h => exact (h c tps xs _ _ _ rfl rfl).elim
            | other _ _ h => exact absurd rfl (h i)
            | noClo h =>
              simp only [has_closure] at h
              exact dfs_noClo h (has_tuple_length hh) (vrs_length hvs)
          exact ⟨_, _, _, _, _, _, _, rfl, rfl, hK, hq, hc, hF, hxs, tx, hh, vks_of_dfs hpl hvs hds⟩
        obtain ⟨c, c', tps1, vs, vs', ks, Fs, rfl, rfl, hK, hq, hc, hF, hxs, tv, hv, rv⟩ := hf tv hv rv
        obtain ⟨d, d', tps2, ws, ws', ks2, Fs2, rfl, rfl, hK2, hq2, hc2, hF2, hxs2, tw, hw, rw'⟩ :=
          hf tw hw rw'
        rw [hO.value_eq, ext_rhs hEC]
        simp only [Oracle.rhsWith, all_ext_equal_with_answer, hQe, hq]
        by_cases hcd : c = d
        · subst hcd
          rw [hK] at hK2; cases hK2
          rw [hc] at hc2; cases hc2
          rw [hF] at hF2; cases hF2
          simp only [Value.ADTV.sizeOf_spec] at hs
          simp only [dite_true, decide_true, Bool.true_and]
          exact hl m ks _ vs ws _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hxs tv
            tw hv hw rv rw'
        · have : c' ≠ d' := fun h => hcd (hInj _ _ _ _ _ hK (h ▸ hK2))
          simp [this, hcd]
      · exact hfo (by simpa using hx) tv tw hv hw rv rw'
    · exact hfo hx tv tw hv hw rv rw'

end

end Inox.Joined
