/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LinkRich
public import Inox.Joined.ParamGuards
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Function values inside data, sets and maps

The integers that an argument is lowered to at the kinds of a link stand for the function values in
it at the types of their places (`Coded`): the kind of each place is that of a dispatcher of
function values of its type (`coded_of_ck`). So do those of the arguments of the types that the link
applies function values to (`coded_of_argN`), those of data whose fields of function values each have
a dispatcher (`coded_of_clo`), and those of the lowering along a type (`coded_lowerT`).

With it, an argument of any type with contracts at any depth, with function values in tuples, data,
sets and maps, at whose lowering the typing symbol of the type is `true`, is of the type
(`param_typed_coded`, `param_typed_arg`, `param_typed_data`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Classes Inox.Encoded
open Inox.Simplified (OfTy OfTys)

set_option linter.unusedSectionVars false
variable {O : Oracle} {P : Program} {cd : Ty → Value → Int} {dt : Ty → Prop}

/-- Values position by position, lowered at any kinds, hold the codes of their function values where
those of smaller values do. -/
theorem codedL_of {K : CMap} {CT : DCodes} {n : Nat} {A : LK → Ty → Prop}
    (ih : ∀ {k T x a}, sizeOf x < n → A k T → TCV O P T x → Own.VK K (codesT O P cd) k x a CT →
      Coded O P cd K CT dt T x a) :
    ∀ {Ts : List Ty} {ks : List LK} {xs as : List Value}, (∀ x ∈ xs, sizeOf x < n) →
      List.Forall₂ A ks Ts → TCVL O P Ts xs → Own.VKs K (codesT O P cd) ks xs as CT →
      CodedL O P cd K CT dt Ts xs as
  | _, _, _, as, _, .nil, .nil, h => by cases as <;> simp only [Own.VKs] at h; exact .nil
  | _, _, _, as, hs, .cons hA hAs, .cons tx txs, h => by
    cases as <;> simp only [Own.VKs] at h
    exact .cons (ih (hs _ (.head _)) hA tx h.1)
      (codedL_of ih (fun v hv => hs v (.tail _ hv)) hAs txs h.2)

/-! ## The kinds of function values of the types of their places -/

theorem cks_forall {cs : List Constructor} {ss : List ADTSort} {G : Id → Bool} {Fn : LK → Ty → Bool}
    {D : Id → Id → List Ty → Bool} : ∀ {ks : List LK} {Ts : List Ty}, cks cs ss G Fn D ks Ts = true →
      List.Forall₂ (fun k T => ck cs ss G Fn D k T = true) ks Ts
  | [], [], _ => .nil
  | k :: ks, T :: Ts, h => by
    simp only [cks, Bool.and_eq_true] at h; exact .cons h.1 (cks_forall h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [cks] at h

/-- A value of a kind and a type of `ck` holds the codes of its function values at the types of their
places, where those of the kinds of `Fn` do. -/
theorem coded_of_ck {G : Id → Bool} {Fn : LK → Ty → Bool} {D : Id → Id → List Ty → Bool} {K : CMap}
    {CT : DCodes} (hD : ∀ i s tps, D i s tps = true → ckSort P G Fn D K.kinds i s tps = true)
    (hKF : KindsFn K.kinds)
    (hFn : ∀ {k Ts U x a}, Fn k (.FunctionType Ts U) = true → TCV O P (.FunctionType Ts U) x →
      Own.VK K (codesT O P cd) k x a CT → ∃ j, CarriesCode a j ∧ CodeAt O P cd dt (.FunctionType Ts U) x j) :
    ∀ (n : Nat) {k : LK} {U : Ty} {x a : Value}, sizeOf x < n →
      ck (pCs P) (pSs P) G Fn D k U = true → TCV O P U x → Own.VK K (codesT O P cd) k x a CT →
      Coded O P cd K CT dt U x a := by
  intro n
  induction n with
  | zero => intro k U x a h; omega
  | succ n ih =>
    intro k U x a hs hk tx h1
    unfold ck at hk
    split at hk
    · obtain ⟨xs, rfl, tl⟩ := tcv_tuple tx
      cases a <;> simp only [Own.VK] at h1
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact .tuple (.inl rfl) (codedL_of ih (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (cks_forall hk) tl h1)
    · next i s tps =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with hk | hk
      · obtain ⟨c, xs, Fs, rfl, hF, txs⟩ := tcv_adt tx
        cases Own.vk_data.mp h1 with | mk hc1 hk1 r1 =>
        have r1 := Own.vks_rels.mpr r1
        have hsc := hD _ _ _ hk
        obtain ⟨_, hk3, hks⟩ := ckSort_ctor hsc hF
        obtain rfl := hKF hk1 hk3
        rw [hk1] at hk3; cases hk3
        simp only [Value.ADTV.sizeOf_spec] at hs
        exact .adt hc1 (by simp only [ckSort, Bool.and_eq_true, Bool.not_eq_true'] at hsc; exact hsc.1) hF
          (codedL_of ih (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (cks_forall hks) txs r1)
      · exact .fo hk.2 h1
    · next A e T =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with hk | hk
      · obtain ⟨t, xs, rfl, tx, -⟩ := tcv_set tx
        cases a <;> simp only [Own.VK] at h1
        simp only [Value.SetV.sizeOf_spec] at hs
        refine .set (R := fun x a => x ∈ xs ∧ Own.VK K (codesT O P cd) e x a CT) (cmpTy_of_ck hD hk)
          (fun x a ⟨hx, r⟩ => ih (by have := List.sizeOf_lt_of_mem hx; omega) hk (tx x hx) r)
          ⟨fun x hx => ?_, fun a ha => ?_⟩
        · obtain ⟨a, ha, r⟩ := h1.1 x hx; exact ⟨a, ha, hx, r⟩
        · obtain ⟨x, hx, r⟩ := h1.2 a ha; exact ⟨x, hx, hx, r⟩
      · exact .fo hk.2 h1
    · next A B e w KT V =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with ⟨⟨-, hkt⟩, hk⟩ | hk
      · obtain ⟨k1, t1, xs, d, rfl, tx, td, -⟩ := tcv_map tx
        cases a <;> simp only [Own.VK] at h1
        exact .map hkt (cmpTy_of_ck hD hk)
          (fun x a ⟨hx, r⟩ => ih (sizeOf_valOf hs hx) hk (tcv_valOf tx td hx) r) (looks_of h1)
          fun x hx he => ⟨hx, (vk_own codesT_plain).mp (vk_leftD codesT_plain w _ _ _ ((vk_own codesT_plain).mpr h1.1) he.symm)⟩
      · exact .fo hk.2 h1
    · obtain ⟨j, hj, h⟩ := hFn hk tx h1
      exact .fn hj h
    · simp only [Bool.and_eq_true] at hk
      exact .fo hk.2 h1

/-! ## Types without function values that the link applies function values to -/

section Plain
variable {S : List Id} {A : Insts} {τ : List (Id × Id)} {ds : Insts} {fo : Ty → Bool}

theorem mem_fields {g : Ty → Ty} {F : Ty} : ∀ {fs : List Param},
    F ∈ erase_all ((param_types fs).map g) → ∃ f T, Param.Param f T ∈ fs ∧ F = erase (g T)
  | [], h => by simp [param_types] at h
  | .Param f T :: fs, h => by
    simp only [param_types, List.map_cons, erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨f, T, .head _, rfl⟩
    · obtain ⟨f, T, hm, e⟩ := mem_fields h; exact ⟨f, T, .tail _ hm, e⟩

/-- The types of the fields of plain sorts are of `ToldTy`, also those of sorts with an equality of
their own. -/
theorem sameTy_plain (hS : S.all (plainSort (pCs P) (pSs P) S A) = true) {T : Ty}
    (h : plainField S A T = true) : ToldTy P (erase T) := by
  refine ⟨fun U => ∃ T, plainField S A T = true ∧ U = erase T, ⟨T, h, rfl⟩, ?_⟩
  rintro _ ⟨T, h, rfl⟩
  exact step T h
where
  step : ∀ T : Ty, plainField S A T = true →
      ToldStep P (fun U => ∃ T, plainField S A T = true ∧ U = erase T) (erase T)
    | .RefinementType _ T _, h => by rw [erase_refinement]; exact step T h
    | .IntegerType, _ | .BooleanType, _ => rfl
    | .ADTType s Us, h => by
      simp only [plainField, Bool.and_eq_true, List.contains_iff_mem] at h
      obtain ⟨⟨hi, hsi⟩, hU⟩ := h
      have hU := tysEqB_eq hU
      simp only [beq_iff_eq] at hsi
      generalize A.name s Us = i at *
      subst hU hsi
      have hp := List.all_eq_true.mp hS i hi
      obtain ⟨tparams, inv, eq, hls, hlen, he, hcs, -⟩ := plainSort_spec hp
      simp only [erase, he]
      intro c Fs hF F hm
      unfold ctorTys at hF
      rw [hls] at hF
      split at hF
      · next _ s1 fs _ _ _ _ hl e =>
        cases e
        split at hF
        · next hss =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hss
          obtain ⟨hs1, -⟩ := hss
          subst hs1
          cases hF
          have hc := (Inox.Simplified.lookup_ctor_mem hl)
          obtain ⟨hc, _, _, e⟩ := hc
          cases e
          obtain ⟨f, T, hf, rfl⟩ := mem_fields hm
          refine ⟨Inox.Simplified.substTy (tparams.zip (A.targs i)) T, ?_, ?_⟩
          · exact List.all_eq_true.mp (hcs _ _ _ hc rfl) _ (substParams_mem hf)
          · exact (plainSort_erase hp hls hc hf).symm
        · cases hF
      · cases hF

mutual
/-- Values of the types of `argL` have no function values. -/
theorem coded_of_argL (hS : S.all (plainSort (pCs P) (pSs P) S A) = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) {K : CMap} {CT : DCodes} :
    ∀ (T : Ty), argL S A τ ds fo T = true → ∀ {k : LK} {x a : Value}, TCV O P (erase T) x →
      Own.VK K (codesT O P cd) k x a CT → Coded O P cd K CT dt (erase T) x a
  | .RefinementType _ T _, h, k, x, a, tx, h1 => by
    simp only [argL] at h
    rw [erase_refinement] at tx ⊢
    exact coded_of_argL hS hfo T h tx h1
  | .ADTType s Us, h, k, x, a, tx, h1 => by
    simp only [argL, Bool.or_eq_true, Bool.and_eq_true (ds.rich s Us)] at h
    rcases h with h | h
    · exact .same (sameTy_plain hS (T := .ADTType s Us) (by simpa only [plainField] using h)) h1
    · exact .fo (hfo _ h.2) h1
  | .TupleType Ts, h, k, x, a, tx, h1 => by
    simp only [argL] at h
    simp only [erase] at tx ⊢
    obtain ⟨xs, rfl, txs⟩ := tcv_tuple tx
    obtain ⟨ks, as, ha, h1⟩ := low_tuple h1
    exact .tuple ha (codedL_of_argL hS hfo Ts h txs h1)
  | .SigmaType ps U, h, k, x, a, tx, h1 => by
    rw [erase_sigma] at tx ⊢
    obtain ⟨xs, rfl, txs⟩ := tcv_tuple tx
    obtain ⟨ks, as, ha, h1⟩ := low_tuple h1
    exact .tuple ha (codedL_of_argL hS hfo _ (argL_sigma h) txs h1)
  | .IntegerType, h, k, x, a, tx, h1 | .BooleanType, h, k, x, a, tx, h1
  | .UnitType, h, k, x, a, tx, h1 | .CharType, h, k, x, a, tx, h1 | .RealType, h, k, x, a, tx, h1
  | .StringType, h, k, x, a, tx, h1 | .FPType _ _, h, k, x, a, tx, h1
  | .RoundingModeType, h, k, x, a, tx, h1 | .BVType _ _, h, k, x, a, tx, h1
  | .TypeParameter _, h, k, x, a, tx, h1 | .SetType _, h, k, x, a, tx, h1
  | .MapType _ _, h, k, x, a, tx, h1 | .BagType _, h, k, x, a, tx, h1
  | .FunctionType _ _, h, k, x, a, tx, h1 | .PropType, h, k, x, a, tx, h1
  | .PiType _ _, h, k, x, a, tx, h1 =>
    .fo (argL_fo hfo h (by simp) (by simp) (by simp) (by simp)) h1
termination_by T => 2 * sizeOf T
decreasing_by all_goals sigma_dec
/-- `coded_of_argL` position by position. -/
theorem codedL_of_argL (hS : S.all (plainSort (pCs P) (pSs P) S A) = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) {K : CMap} {CT : DCodes} :
    ∀ (Ts : List Ty), argLs S A τ ds fo Ts = true → ∀ {ks : List LK} {xs as : List Value},
      TCVL O P (erase_all Ts) xs → Own.VKs K (codesT O P cd) ks xs as CT →
      CodedL O P cd K CT dt (erase_all Ts) xs as
  | [], _, ks, _, as, tx, h1 => by
    simp only [erase_all] at tx ⊢
    cases tx
    cases ks <;> cases as <;> simp only [Own.VKs] at h1; exact .nil
  | T :: Ts, h, ks, _, as, tx, h1 => by
    simp only [argLs, Bool.and_eq_true] at h
    simp only [erase_all] at tx ⊢
    cases tx with | cons tx txs =>
    cases ks <;> cases as <;> simp only [Own.VKs] at h1
    exact .cons (coded_of_argL hS hfo T h.1 tx h1.1) (codedL_of_argL hS hfo Ts h.2 txs h1.2)
termination_by Ts => 2 * sizeOf Ts - 1
decreasing_by all_goals sigma_dec
end

end Plain

/-! ## The lowerings that hold the codes of the function values -/

section Lower
variable {G : Ty → Prop}

/-- The types of `G` are first-order or of `ToldTy`, or those of functions, or of tuples and of data,
without an equality of its own, whose components and fields are of types of `G`. -/
def Holds (P : Program) (G : Ty → Prop) : Prop :=
  ∀ T, G T → (FoTy P T ∨ ToldTy P T) ∨ match T with
    | .FunctionType _ _ => True
    | .TupleType Ts => ∀ U ∈ Ts, G U
    | .ADTType s tps => sortEq (pSs P) s = false ∧
      ∀ c Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ U ∈ erase_all Fs, G U
    | _ => False

theorem coded_leaf {K : CMap} {CT : DCodes} {T : Ty} {k : LK} {v v' : Value} (h : FoTy P T ∨ ToldTy P T)
    (h1 : Own.VK K (codesT O P cd) k v v' CT) : Coded O P cd K CT dt T v v' :=
  h.elim (.fo · h1) (.same · h1)

mutual
/-- Where the lowering of a value along its type (`lowerT`) is one at some kind, it holds the codes of
the function values at the types of their places. -/
theorem coded_lowerT (hG : Holds P G) (K : CMap) {CT : DCodes} : ∀ (T : Ty) (v : Value) {k : LK},
    G (erase T) → TCV O P (erase T) v →
    Own.VK K (codesT O P cd) k v (lowerT (pCs P) (pSs P) cd K T v) CT →
    Coded O P cd K CT dt (erase T) v (lowerT (pCs P) (pSs P) cd K T v)
  | .RefinementType x T p, v, _, hT, hv, h1 => by
    simp only [erase, lowerT] at hT hv h1 ⊢; exact coded_lowerT hG K T v hT hv h1
  | .FunctionType Ts U, v, _, _, hv, _ => by
    simp only [erase] at hv ⊢
    obtain ⟨ps, b, e, rfl⟩ := tcv_closure hv
    simp only [lowerT]
    exact .fn (.inl rfl) (.inl ⟨.FunctionType Ts U,
      by simp only [erase, erase_all_erase_all, erase_erase], rfl⟩)
  | .PiType ps U, v, _, _, hv, _ => by
    simp only [erase] at hv ⊢
    obtain ⟨qs, b, e, rfl⟩ := tcv_closure hv
    simp only [lowerT, lowerV]
    exact .fn (.inl rfl) (.inl ⟨.PiType ps U,
      by simp only [erase, erase_all_erase_params, erase_erase], rfl⟩)
  | .TupleType Ts, v, _, hT, hv, h1 => by
    simp only [erase] at hT hv ⊢
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple hv
    rcases hG _ hT with h | h
    · exact coded_leaf h h1
    · simp only [lowerT] at h1 ⊢
      obtain ⟨_, _, e | ⟨_, _, e⟩, h1⟩ := low_tuple h1 <;> cases e
      exact .tuple (.inl rfl) (codedL_lowerTs hG K Ts xs h hx h1)
  | .SigmaType ps U, v, _, hT, hv, h1 => by
    simp only [erase] at hT hv ⊢
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple hv
    rcases hG _ hT with h | h
    · exact coded_leaf h h1
    · simp only [lowerT] at h1 ⊢
      obtain ⟨_, _, e | ⟨_, _, e⟩, h1⟩ := low_tuple h1 <;> cases e
      have he : erase_all (append_types (erase_params ps) [erase U]) =
          append_types (erase_params ps) [erase U] := by
        rw [erase_all_append, erase_all_erase_params]; simp only [erase_all, erase_erase]
      have := codedL_lowerTs hG K (append_types (erase_params ps) [erase U]) xs (by rwa [he])
        (by rwa [he]) h1
      rw [he] at this
      exact .tuple (.inl rfl) this
  | .ADTType s tps, v, _, hT, hv, h1 => by
    simp only [erase] at hT hv ⊢
    obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt hv
    rcases hG _ hT with h | h
    · exact coded_leaf h h1
    · cases hc : ctorTys (pCs P) (pSs P) s tps c with
      | none => rw [ctorTys_erase_none hc] at hF; cases hF
      | some Fs0 =>
        obtain ⟨Fs1, h2, he⟩ := ctorTys_erase hc
        cases hF.symm.trans h2
        have hf := h.2 _ _ hF
        rw [he] at hx hf
        simp only [lowerT, hc] at h1 ⊢
        obtain ⟨_, _, _, _, e, ⟨_, hKc⟩, h1⟩ := low_adt h1
        cases e
        exact .adt hKc h.1 hF (by rw [he]; exact codedL_lowerTs hG K Fs0 xs hf hx h1)
  | .IntegerType, v, _, hT, _, h1 | .BooleanType, v, _, hT, _, h1 | .UnitType, v, _, hT, _, h1
  | .CharType, v, _, hT, _, h1 | .RealType, v, _, hT, _, h1 | .StringType, v, _, hT, _, h1
  | .BVType _ _, v, _, hT, _, h1 | .FPType _ _, v, _, hT, _, h1 | .RoundingModeType, v, _, hT, _, h1
  | .TypeParameter _, v, _, hT, _, h1 | .SetType _, v, _, hT, _, h1 | .BagType _, v, _, hT, _, h1
  | .MapType _ _, v, _, hT, _, h1 | .PropType, v, _, hT, _, h1 => by
    simp only [erase] at hT ⊢
    exact (hG _ hT).elim (coded_leaf · h1) False.elim
termination_by T v => (sizeOf v, sizeOf T)
/-- `coded_lowerT` position by position. -/
theorem codedL_lowerTs (hG : Holds P G) (K : CMap) {CT : DCodes} :
    ∀ (Ts : List Ty) (vs : List Value) {ks : List LK}, (∀ U ∈ erase_all Ts, G U) →
      TCVL O P (erase_all Ts) vs →
      Own.VKs K (codesT O P cd) ks vs (lowerTs (pCs P) (pSs P) cd K Ts vs) CT →
      CodedL O P cd K CT dt (erase_all Ts) vs (lowerTs (pCs P) (pSs P) cd K Ts vs)
  | [], _, _, _, h, _ => by
    simp only [erase_all] at h ⊢; cases h; simp only [lowerTs, lowerVs]; exact .nil
  | T :: Ts, _, ks, hT, h, h1 => by
    simp only [erase_all] at hT h ⊢
    cases h with | cons h hs =>
    simp only [lowerTs] at h1 ⊢
    cases ks <;> simp only [Own.VKs] at h1
    exact .cons (coded_lowerT hG K T _ (hT _ (.head _)) h h1.1)
      (codedL_lowerTs hG K Ts _ (fun U hU => hT U (.tail _ hU)) hs h1.2)
termination_by Ts vs => (sizeOf vs, sizeOf Ts)
end

end Lower

/-! ## The arguments of the link -/

section Link
variable {R : InputRead} {L : Link} {S : List Id}

/-- The fields of a constructor of `CloSorts` hold the codes of their function values, where smaller
data does. -/
theorem codeds_of_clo {n : Nat}
    (ih : ∀ (U : Ty) {x a : Value}, sizeOf x < n → plainField S (L.ins R) U = true →
      TCV O R.program (erase U) x →
      Own.VK (L.sig R).cmap (codesT O R.program cd) (fieldKindOfTy L.nm U) x a (linkCT O cd R L) →
      Coded O R.program cd (L.sig R).cmap (linkCT O cd R L) (L.qfTy · = true) (erase U) x a)
    (hnr : ∀ {U : Ty}, plainField S (L.ins R) U = true → L.notRich U) (i : Id) (hi : L.rich i = false)
    (σ : List (Id × Ty)) :
    ∀ (fs : List Param) {xs as : List Value}, (∀ x ∈ xs, sizeOf x < n) →
      (∀ f T, Param.Param f T ∈ fs → L.CloField R S i σ f T) →
      TCVL O R.program (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) xs →
      Own.VKs (L.sig R).cmap (codesT O R.program cd)
        ((Inox.Simplified.substParams σ fs).map (L.fieldKind R i)) xs as (linkCT O cd R L) →
      CodedL O R.program cd (L.sig R).cmap (linkCT O cd R L) (L.qfTy · = true)
        (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) xs as
  | [], _, as, _, _, tx, h1 => by
    simp only [param_types, List.map_nil, erase_all] at tx ⊢
    cases tx
    cases as <;> simp only [Inox.Simplified.substParams, List.map_nil, Own.VKs] at h1
    exact .nil
  | .Param f T :: fs, _, as, hs, hf, tx, h1 => by
    simp only [Inox.Simplified.substParams, param_types, List.map_cons, erase_all] at tx h1 ⊢
    cases tx with | cons tx txs =>
    cases as <;> simp only [Own.VKs] at h1
    refine .cons ?_ (codeds_of_clo ih hnr i hi σ fs (fun v hv => hs v (.tail _ hv))
      (fun g U hm => hf g U (.tail _ hm)) txs h1.2)
    have h1 := h1.1
    rcases hf f T (.head _) with ⟨hpf, he⟩ | ⟨harr, g, U, hg, hU, he⟩
    · rw [fieldKind_nfn L R hi (hnr hpf) (nfn_of_plainField hpf), fieldKindOf] at h1
      rw [← he] at tx ⊢
      exact ih _ (hs _ (.head _)) hpf tx h1
    · rw [hg] at h1
      have hdT : erase (L.dTy R g) = erase (esubst (fun x => σ.lookup x) T) := by
        rw [← he]; simp [Link.dTy, hU]
      obtain ⟨Ts, V, hA⟩ : ∃ Ts V, erase (esubst (fun x => σ.lookup x) T) = .FunctionType Ts V :=
        erase_of_isFnTy harr
      rw [hA] at tx hdT ⊢
      obtain ⟨ps, b, e, rfl⟩ := tcv_closure tx
      obtain ⟨j, hj, h⟩ := vk_standsFor (.inl rfl) ((vk_own codesT_plain).mpr h1)
      exact .fn (h.imp And.left fun ⟨qs, h⟩ => ⟨_, qs, h⟩)
        (standsFor_erase (by rw [hdT, ← hA, erase_erase]) hj)

/-- Data of the sorts `S` (`CloSorts`), with function values in its fields, that is lowered at the
codes of the link holds the codes of its function values at the types of their fields. -/
theorem coded_of_clo (hS : L.CloSorts R S) : ∀ (n : Nat) (U : Ty) {x a : Value}, sizeOf x < n →
    plainField S (L.ins R) U = true → TCV O R.program (erase U) x →
    Own.VK (L.sig R).cmap (codesT O R.program cd) (fieldKindOfTy L.nm U) x a (linkCT O cd R L) →
    Coded O R.program cd (L.sig R).cmap (linkCT O cd R L) (L.qfTy · = true) (erase U) x a
  | 0, _, _, _, h, _, _, _ => by omega
  | n + 1, .RefinementType _ T _, _, _, hs, hp, tx, h1 => by
    rw [erase_refinement] at tx ⊢
    exact coded_of_clo hS (n + 1) T hs hp tx h1
  | _ + 1, .IntegerType, _, _, _, _, _, h1 | _ + 1, .BooleanType, _, _, _, _, _, h1 => .fo rfl h1
  | n + 1, .ADTType s Us, x, a, hs, hp, tx, h1 => by
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨hm, hsi⟩, hU⟩ := hp
    simp only [Link.ins] at hm hsi hU
    simp only [fieldKindOfTy] at h1
    have hU := tysEqB_eq hU
    obtain ⟨tparams, inv, hsl, hlen, herase, hri, hcs⟩ := hS _ hm
    have hnm : L.nm s (erase_all Us) = L.nm s Us := by rw [hU, herase]
    rw [hnm] at h1
    generalize hi : L.nm s Us = i at *
    subst hsi hU
    simp only [erase, herase] at tx ⊢
    obtain ⟨c, xs, Fs, rfl, hF, txs⟩ := tcv_adt tx
    cases Own.vk_data.mp h1 with | mk hc hk hr =>
    have h2 := Own.vks_rels.mpr hr
    have hse : sortEq (pSs R.program) (L.srt i) = false :=
      show sortEq R.sorts (L.srt i) = false by simp [sortEq, hsl]
    refine .adt hc hse hF ?_
    have hF' : ctorTys R.ctors R.sorts (L.srt i) (L.instTargs R i) c = some Fs := hF
    obtain ⟨fs, hlc, -, -, rfl⟩ := link_kinds_inv hk
    simp only [ctorTys, hlc, hsl] at hF'
    split at hF'
    · cases hF'
      rw [instFields_eq, instFieldsA_of (A := L.ins R) hsl] at h2
      obtain ⟨hmem, _, _, e⟩ := Inox.Simplified.lookup_ctor_mem hlc
      cases e
      simp only [Value.ADTV.sizeOf_spec] at hs
      exact codeds_of_clo (coded_of_clo hS n) (clo_notRich hS) i hri _ _
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (hcs _ _ hmem) txs h2
    · cases hF'
  | _ + 1, .UnitType, _, _, _, hp, _, _ | _ + 1, .CharType, _, _, _, hp, _, _
  | _ + 1, .RealType, _, _, _, hp, _, _ | _ + 1, .StringType, _, _, _, hp, _, _
  | _ + 1, .BVType _ _, _, _, _, hp, _, _ | _ + 1, .FPType _ _, _, _, _, hp, _, _
  | _ + 1, .RoundingModeType, _, _, _, hp, _, _ | _ + 1, .TypeParameter _, _, _, _, hp, _, _
  | _ + 1, .TupleType _, _, _, _, hp, _, _ | _ + 1, .SetType _, _, _, _, hp, _, _
  | _ + 1, .BagType _, _, _, _, hp, _, _ | _ + 1, .MapType _ _, _, _, _, hp, _, _
  | _ + 1, .FunctionType _ _, _, _, _, hp, _, _ | _ + 1, .PropType, _, _, _, hp, _, _
  | _ + 1, .PiType _ _, _, _, _, hp, _, _ | _ + 1, .SigmaType _ _, _, _, _, hp, _, _ => by
    simp [plainField] at hp
termination_by n U => (n, sizeOf U)

/-- A value of a kind and a type of `Link.classOk` that is lowered at the codes of the link holds the
codes of its function values at the types of their places. -/
theorem coded_of_classOk {k : LK} {U : Ty} (hk : L.classOk R k U = true) {x a : Value}
    (tx : TCV O R.program U x)
    (h1 : Own.VK (L.sig R).cmap (codesT O R.program cd) k x a (linkCT O cd R L)) :
    Coded O R.program cd (L.sig R).cmap (linkCT O cd R L) (L.qfTy · = true) U x a := by
  refine coded_of_ck (fun _ _ _ => instAt_ok) (fun h1 h2 =>
      (link_kinds_inv h1).choose_spec.2.2.1.trans (link_kinds_inv h2).choose_spec.2.2.1.symm) (fun {k Ts U x a} hf tx h1 => ?_) _ (Nat.lt_succ_self _) hk
    tx h1
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure tx
  have key : ∀ {g : Id}, (k = .code g ∨ ∃ n, k = .fn g n) → (match L.appTy R g with
      | some T => Inox.Lowered.tyEq 100 (.FunctionType Ts U) (erase T)
      | none => false) = true →
      ∃ j, CarriesCode a j ∧ L.StandsFor O cd R (.FunctionType Ts U) (.ClosureV ps b e) j :=
    fun {g} hk hf => by
      split at hf
      · next T hT =>
        have hdT : .FunctionType Ts U = erase (L.dTy R g) := by
          rw [Inox.Lowered.tyEq_eq _ _ _ hf]; simp [Link.dTy, hT]
        obtain ⟨j, hj, h⟩ := vk_standsFor hk ((vk_own codesT_plain).mpr h1)
        exact ⟨j, h.imp And.left fun ⟨qs, h⟩ => ⟨_, qs, h⟩, standsFor_erase (by rw [hdT, erase_erase]) hj⟩
      · cases hf
  unfold Link.fnAt at hf
  split at hf
  · exact key (.inl rfl) hf
  · exact key (.inr ⟨_, rfl⟩) hf
  · cases hf

mutual
/-- An argument of a type that the link applies function values to (`Link.argN`), that is lowered at
the codes of the link, holds the codes of its function values at the types of their places. -/
theorem coded_of_argN
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true) :
    ∀ (T : Ty), L.argN R T = true → ∀ {x a : Value}, TCV O R.program (erase T) x →
      Own.VK (L.sig R).cmap (codesT O R.program cd) (argK L.τ (L.ds R) (L.cg R) T) x a
        (linkCT O cd R L) →
      Coded O R.program cd (L.sig R).cmap (linkCT O cd R L) (L.qfTy · = true) (erase T) x a
  | .FunctionType As B, hT, x, a, tx, h1 => by
    simp only [Link.argN, Option.isSome_iff_exists] at hT
    obtain ⟨g, hg⟩ := hT
    simp only [argK, hg] at h1
    obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
    simp only [erase] at tx ⊢
    obtain ⟨ps, b, e, rfl⟩ := tcv_closure tx
    obtain ⟨j, hj, h⟩ := vk_standsFor (.inl rfl) ((vk_own codesT_plain).mpr h1)
    refine .fn (h.imp And.left fun ⟨qs, h⟩ => ⟨_, qs, h⟩) (standsFor_erase ?_ hj)
    simp only [Link.dTy, hT', Option.getD_some, he]
    simp only [erase, erase_all_erase_all, erase_erase]
  | .PiType qs B, hT, x, a, tx, h1 => by
    simp only [Link.argN, Option.isSome_iff_exists] at hT
    obtain ⟨g, hg⟩ := hT
    simp only [argK, hg] at h1
    obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
    simp only [erase, Inox.QEquiv.erase_params_eq_all] at tx ⊢
    obtain ⟨ps, b, e, rfl⟩ := tcv_closure tx
    obtain ⟨j, hj, h⟩ := vk_standsFor (.inl rfl) ((vk_own codesT_plain).mpr h1)
    refine .fn (h.imp And.left fun ⟨qs, h⟩ => ⟨_, qs, h⟩) (standsFor_erase ?_ hj)
    simp only [Link.dTy, hT', Option.getD_some, he]
    simp only [erase, Inox.QEquiv.erase_params_eq_all, erase_all_erase_all, erase_erase]
  | .RefinementType _ T _, hT, x, a, tx, h1 => by
    simp only [Link.argN] at hT
    simp only [argK] at h1
    rw [erase_refinement] at tx ⊢
    exact coded_of_argN hS T hT tx h1
  | .TupleType Ts, hT, x, a, tx, h1 => by
    simp only [Link.argN] at hT
    simp only [argK] at h1
    simp only [erase] at tx ⊢
    obtain ⟨xs, rfl, txs⟩ := tcv_tuple tx
    cases a <;> simp only [Own.VK] at h1
    exact .tuple (.inl rfl) (codedL_of_argN hS Ts hT txs h1)
  | .SetType E, hT, x, a, tx, h1 => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hT
    rcases hT with hT | ⟨⟨he, -⟩, hk⟩
    · exact coded_of_argL (P := R.program) hS (fun _ h => h) _ hT tx h1
    simp only [argK, he, Option.getD_none] at h1
    simp only [erase] at tx ⊢
    exact coded_of_classOk (by simp only [Link.classOk, ck, Bool.or_eq_true]; exact .inl hk) tx h1
  | .MapType A B, hT, x, a, tx, h1 => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hT
    rcases hT with hT | ⟨⟨⟨⟨he, ha⟩, hkt⟩, -⟩, hk⟩
    · exact coded_of_argL (P := R.program) hS (fun _ h => h) _ hT tx h1
    simp only [argK, he, Option.getD_none] at h1
    simp only [erase] at tx ⊢
    refine coded_of_classOk ?_ tx h1
    simp only [Link.classOk, ck, Bool.or_eq_true, Bool.and_eq_true]
    have hfa := argL_foK (E := L.foE R) (dsIn_link L R) (fun i h => Bool.or_eq_true_iff.mpr (.inl h))
      (richIn_link L R (fo := R.fo) fun _ h => h).el (plainSorts_erased hS) ha
    exact .inl ⟨⟨by rw [argL_argK ha]; exact hfa, hkt⟩, hk⟩
  | .ADTType s Us, hT, x, a, tx, h1 => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true] at hT
    rcases hT with hT | ⟨-, hk⟩
    · exact coded_of_argL (P := R.program) hS (fun _ h => h) _ hT tx h1
    exact coded_of_classOk hk tx h1
  | .IntegerType, hT, x, a, tx, h1 | .BooleanType, hT, x, a, tx, h1 | .UnitType, hT, x, a, tx, h1
  | .CharType, hT, x, a, tx, h1 | .RealType, hT, x, a, tx, h1 | .StringType, hT, x, a, tx, h1
  | .FPType _ _, hT, x, a, tx, h1 | .RoundingModeType, hT, x, a, tx, h1
  | .BVType _ _, hT, x, a, tx, h1 | .TypeParameter _, hT, x, a, tx, h1
  | .BagType _, hT, x, a, tx, h1 | .PropType, hT, x, a, tx, h1
  | .SigmaType _ _, hT, x, a, tx, h1 => by
    simp only [Link.argN] at hT
    exact coded_of_argL (P := R.program) hS (fun _ h => h) _ hT tx h1
/-- `coded_of_argN` position by position. -/
theorem codedL_of_argN
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true) :
    ∀ (Ts : List Ty), L.argNs R Ts = true → ∀ {xs as : List Value},
      TCVL O R.program (erase_all Ts) xs →
      Own.VKs (L.sig R).cmap (codesT O R.program cd) (argKs L.τ (L.ds R) (L.cg R) Ts) xs as
        (linkCT O cd R L) →
      CodedL O R.program cd (L.sig R).cmap (linkCT O cd R L) (L.qfTy · = true) (erase_all Ts) xs as
  | [], _, _, as, tx, h1 => by
    simp only [erase_all] at tx ⊢
    cases tx
    cases as <;> simp only [argKs, Own.VKs] at h1
    exact .nil
  | T :: Ts, hT, _, as, tx, h1 => by
    simp only [Link.argNs, Bool.and_eq_true] at hT
    simp only [erase_all] at tx ⊢
    simp only [argKs] at h1
    cases tx with | cons tx txs =>
    cases as <;> simp only [Own.VKs] at h1
    exact .cons (coded_of_argN hS T hT.1 tx h1.1) (codedL_of_argN hS Ts hT.2 txs h1.2)
end

end Link

/-! ## Arguments of any type -/

section Param
variable [FunTyping]
attribute [local instance] FunCodes.classes

/-- The lowering of a value determines its typing at a type with contracts at any depth that isn't
itself one of functions, also where function values are in the components of its tuples and in the
fields of its data: the integers that `v` is lowered to stand for its function values at the types
of their places. The alternative is that one of them stands for the default function value of its
type, as the code of none. The lowerings of the values of the type are of a type `A` of the
query. -/
theorem lowDecides_coded [KeepsAdmitted O P] {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (foData D S) = true) (hO : O.Sound) (hTW : O.TypingWF P) {opn : Bool}
    (hX : opn = true → ¬IsExt P) (hC : ClassCodes O P cd) {K : CMap}
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {CT : DCodes}
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ W, EnvV W P Γ vars)
    {k : LK} {T A : Ty} (hT : CtOk P GT true opn true true Γ T)
    (htc : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true) (hA : qArg S A = true)
    (hlow : ∀ k' u u', k.like k' = true → O.has_type P (.Env [] vars) u T = true →
      VK K (codesT O P cd) k' u u' → HasV D u' A)
    {v v' : Value} (hv : O.has_type P (.Env [] vars) v (erase T) = true) (hv' : HasV D v' A)
    (hd : Coded O P cd K CT dt (erase T) v v') :
    LowDecides D O P K (codesT O P cd) (.Env [] vars) k T v v' ∨
      DfltIn O P cd dt (erase T) v v' := by
  refine Classical.or_iff_not_imp_right.mpr fun hn k' u u' hl hu he => ?_
  have tu := tcv_of_type hO hTW htc hu.1
  have tv := tcv_of_type hO hTW (T := erase T) (by rwa [erase_erase]) hv
  rw [erase_erase] at tv
  have hu' := hlow k' u u' hl hu.1 hu.2
  have hc := (trV_canonD hD hu' hv' (foV_qArg hD hS _ _ hA hu') (foV_qArg hD hS _ _ hA hv')).mp he
  have h := (coded_csame hO hC hK (erase_erase T) tu tv ((vk_own codesT_plain).mp hu.2) hd hc).resolve_right hn
  exact has_type_of_csame hO hTW hX hGT hE hT h tv hu.1 hv

/-- **What a type check says of an argument that holds function values.** An argument of a type
that no dispatcher of the link applies the values of, such as one of tuples or of data with function
values in it, at whose lowering the typing symbol of the type is `true`, is of the type, or one of
the function values in it is lowered to an integer that is the code of none. -/
theorem param_typed_coded {s : Mng} {R : InputRead}
    [KeepsAdmitted O R.program] {L : Link} {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (foData D S) = true) (hO : O.Sound) (hTW : O.TypingWF R.program) {opn : Bool}
    (hX : opn = true → ¬IsExt R.program) (hC : ClassCodes O R.program cd) {K : CMap}
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {CT : DCodes}
    {gt : List Inst} (hgt : instances_ok R.program gt gt = true) {vars : List Binding}
    {k : LK} {T A : Ty} (hT : ctOk R.ctors R.sorts (instL gt) (totalFns R.program) opn T = true)
    (hg : (fnTyGraph (L.cg R) T).isNone = true)
    (htc : tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase T) = true) (hA : qArg S A = true)
    (hlow : ∀ k' u u', k.like k' = true → O.has_type R.program (.Env [] vars) u T = true →
      VK K (codesT O R.program cd) k' u u' → HasV D u' A)
    {v v' : Value} (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hv' : HasV D v' A) (hd : Coded O R.program cd K CT dt (erase T) v v')
    (ho : s.opn = true → ¬ OpenNear D O R.program K (codesT O R.program cd) (.Env [] vars) k T v')
    (h : typingGB s D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k T
      [v'] = .Ok (.BoolV true)) :
    O.has_type R.program (.Env [] vars) v T = true ∨ DfltIn O R.program cd dt (erase T) v v' := by
  rw [fnCodes_none hg] at h
  exact (lowDecides_coded hD hS hO hTW hX hC hK (gtOk_of_instances_ok hgt) (Γ := [])
    (fun _ => envV_nil _) (ctOk_sound hT) htc hA hlow hv hv' hd).imp_left
      (typed_of_typingGB · ho h)

/-- `param_typed_coded` for data of the sorts of the link whose fields of function values each have a
dispatcher (`Link.cloArg`), at the codes of the link: they are those of the types of the fields. -/
theorem param_typed_data {s : Mng} {R : InputRead}
    [KeepsAdmitted O R.program] {L : Link} {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (foData D S) = true) (hO : O.Sound) (hTW : O.TypingWF R.program) {opn : Bool}
    (hX : opn = true → ¬IsExt R.program) (hC : ClassCodes O R.program cd)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hcl : L.CloSorts R (L.cloSorts R)) {gt : List Inst}
    (hgt : instances_ok R.program gt gt = true) {vars : List Binding} {T A : Ty}
    (hT : ctOk R.ctors R.sorts (instL gt) (totalFns R.program) opn T = true)
    (hg : (fnTyGraph (L.cg R) T).isNone = true) (hcA : L.cloArg R (erase T) = true)
    (htc : tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase T) = true) (hA : qArg S A = true)
    (hlow : ∀ k' u u', (fieldKindOfTy L.nm (erase T)).like k' = true →
      O.has_type R.program (.Env [] vars) u T = true →
        VK (L.sig R).cmap (codesT O R.program cd) k' u u' → HasV D u' A)
    {v v' : Value} (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hv' : HasV D v' A)
    (hvk : VK (L.sig R).cmap (codesT O R.program cd) (fieldKindOfTy L.nm (erase T)) v v'
      (linkCT O cd R L))
    (h : typingGB s D O R.program (L.sig R).cmap (L.fnCodes O cd R (codesT O R.program cd) T)
      (.Env [] vars) (fieldKindOfTy L.nm (erase T)) T [v'] = .Ok (.BoolV true)) :
    O.has_type R.program (.Env [] vars) v T = true ∨ DfltIn O R.program cd (L.qfTy · = true) (erase T) v v' := by
  obtain ⟨i, hTs, hm, he, hnm⟩ := cloArg_spec hcl hcA
  have hfn : isFnTy T = false := Bool.eq_false_iff.mpr fun h' => by
    have h' := isFnTy_erase h'
    rw [hTs] at h'; cases h'
  refine param_typed_coded (CT := linkCT O cd R L) hD hS hO hTW hX hC hK hgt hT hg htc hA hlow hv
    hv' ?_ (fun _ => not_openNear hfn v') h
  have tv := tcv_of_type hO hTW (T := erase T) (by rw [erase_erase]; exact htc) hv
  have hp : plainField (L.cloSorts R) (L.ins R) (erase T) = true := by
    rw [hTs] at hcA ⊢
    simpa only [plainField, Link.cloArg, Link.ins] using hcA
  have := coded_of_clo hcl _ (erase T) (Nat.lt_succ_self _) hp tv
    ((vk_own codesT_plain).mp hvk)
  rwa [erase_erase] at this

/-- `param_typed_coded` for the types that the link applies function values to (`Link.argN`), at the
codes of the link: tuples, data, sets and maps of function values that have a dispatcher each. -/
theorem param_typed_arg {s : Mng} {R : InputRead}
    [KeepsAdmitted O R.program] {L : Link} {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (foData D S) = true) (hO : O.Sound) (hTW : O.TypingWF R.program) {opn : Bool}
    (hX : opn = true → ¬IsExt R.program) (hC : ClassCodes O R.program cd)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hpl : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {gt : List Inst} (hgt : instances_ok R.program gt gt = true) {vars : List Binding} {T A : Ty}
    (hT : ctOk R.ctors R.sorts (instL gt) (totalFns R.program) opn T = true)
    (hg : (fnTyGraph (L.cg R) T).isNone = true) (hN : L.argN R T = true)
    (htc : tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase T) = true) (hA : qArg S A = true)
    (hlow : ∀ k' u u', (argK L.τ (L.ds R) (L.cg R) T).like k' = true →
      O.has_type R.program (.Env [] vars) u T = true →
        VK (L.sig R).cmap (codesT O R.program cd) k' u u' → HasV D u' A)
    {v v' : Value} (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hv' : HasV D v' A)
    (hvk : VK (L.sig R).cmap (codesT O R.program cd) (argK L.τ (L.ds R) (L.cg R) T) v v'
      (linkCT O cd R L))
    (ho : s.opn = true → ¬ OpenNear D O R.program (L.sig R).cmap (codesT O R.program cd) (.Env [] vars)
      (argK L.τ (L.ds R) (L.cg R) T) T v')
    (h : typingGB s D O R.program (L.sig R).cmap (L.fnCodes O cd R (codesT O R.program cd) T)
      (.Env [] vars) (argK L.τ (L.ds R) (L.cg R) T) T [v'] = .Ok (.BoolV true)) :
    O.has_type R.program (.Env [] vars) v T = true ∨ DfltIn O R.program cd (L.qfTy · = true) (erase T) v v' := by
  have tv := tcv_of_type hO hTW (T := erase T) (by rw [erase_erase]; exact htc) hv
  rw [erase_erase] at tv
  exact param_typed_coded hD hS hO hTW hX hC hK hgt hT hg htc hA hlow hv hv'
    (coded_of_argN hpl T hN tv ((vk_own codesT_plain).mp hvk)) ho h

end Param

end Inox.Joined
