/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Joined.ChainCodes
public import Inox.Joined.LeafTcv
public import Inox.Joined.Stored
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
# Lowering along types respects classes

With codes that give function values of one step of a class one code (`CStep`), `lowerT` lowers
the values of one class at a type to one value: through tuples and data values position by
position, at function types by the codes. The other types are left to a hypothesis, which holds
where their lowering codes what they hold by classes too.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {br : ByResults}

theorem tr_tuple_inv {Ts : List Ty} {xs ys : List Value}
    (h : TR Ws P (.TupleType Ts) (.TupleV xs) (.TupleV ys)) : TRL Ws P Ts xs ys := by
  obtain ⟨_, _, h1, h2, h⟩ := tr_tuple_cases h
  cases h1; cases h2; exact h

theorem tr_adt_inv {s : Id} {tps : List Ty} {c c' : Id} {t t' : List Ty} {xs ys : List Value}
    (h : TR Ws P (.ADTType s tps) (.ADTV c t xs) (.ADTV c' t' ys)) :
    c = c' ∧ t = t' ∧ ∃ Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ TRL Ws P (erase_all Fs) xs ys := by
  obtain ⟨_, _, _, _, Fs, h1, h2, hF, h, -⟩ := tr_adt_cases h
  cases h1; cases h2; exact ⟨rfl, rfl, Fs, hF, h⟩

theorem trl_inv {T : Ty} {Ts : List Ty} {x y : Value} {xs ys : List Value}
    (h : TRL Ws P (T :: Ts) (x :: xs) (y :: ys)) : TR Ws P T x y ∧ TRL Ws P Ts xs ys := by
  cases h with
  | cons h t => exact ⟨h, t⟩

theorem selfT_tuple {Ts : List Ty} {xs : List Value} (h : SelfT O P (.TupleType Ts) (.TupleV xs)) :
    SelfTs O P Ts xs := fun W hW => by
  refine ⟨?_, fun on => ?_⟩
  · obtain ⟨_, h1, h⟩ := tcv_tuple (h W hW).1
    cases h1; exact h
  · obtain ⟨_, _, e1, e2, h⟩ := perT_tuple.1 ((h W hW).2 on)
    cases e1; cases e2; exact h

theorem perL_self_fo {S : FnSpec O P} : ∀ {Ts : List Ty} {xs : List Value}, (∀ T ∈ Ts, FoTy P T) →
    TCVL O P Ts xs → PerL S Ts xs xs
  | _, _, _, .nil => by simp only [PerL]
  | _, _, hT, .cons h t => by
    simp only [PerL]
    exact ⟨perT_self_fo (hT _ (.head _)) h, perL_self_fo (fun T h => hT T (.tail _ h)) t⟩

theorem selfT_adt {s : Id} {tps Fs : List Ty} {c : Id} {t : List Ty} {xs : List Value}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : SelfT O P (.ADTType s tps) (.ADTV c t xs)) :
    SelfTs O P (erase_all Fs) xs := fun W hW => by
  obtain ⟨_, _, Fs', h1, hF', ht⟩ := tcv_adt (h W hW).1
  cases h1; rw [hF] at hF'; cases hF'
  refine ⟨ht, fun on => ?_⟩
  have h := (h W hW).2 on
  cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps)
  · obtain ⟨-, _, _, _, _, e, -, hF'', hl⟩ := (perT_adt hf).1 h
    simp only [Value.ADTV.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [hF] at hF''
    cases hF''
    exact perL_left hl
  · exact perL_self_fo (foTys_all.1 (ctorTys_foTys hF hf)) ht

theorem selfTs_cons {T : Ty} {Ts : List Ty} {x : Value} {xs : List Value}
    (h : SelfTs O P (T :: Ts) (x :: xs)) : SelfT O P T x ∧ SelfTs O P Ts xs :=
  selfsW_consE h

/-- `TCV` at a type is `TCV` at the type that its refinements refine. -/
theorem tcv_to_unref : ∀ {T : Ty} {v : Value}, TCV O P T v → TCV O P (unrefTy T) v
  | .RefinementType _ T _, v, h => by
    simp only [unrefTy]
    cases h with
    | base h => simp [baseV] at h
    | refine h => exact tcv_to_unref h
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType .., _, h | .FPType .., _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .TupleType _, _, h | .SetType _, _, h | .BagType _, _, h
  | .MapType .., _, h | .FunctionType .., _, h | .PropType, _, h | .PiType .., _, h
  | .SigmaType .., _, h | .ADTType .., _, h => by simpa only [unrefTy] using h

theorem foTy_unrefTy {ss : List ADTSort} {E : List Id} : ∀ {T : Ty}, foTy ss E T = true →
    foTy ss E (unrefTy T) = true
  | .RefinementType _ T _, h => by simp only [unrefTy]; exact foTy_unrefTy (by simpa only [foTy] using h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType .., h | .FPType .., h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h
  | .MapType .., h | .FunctionType .., h | .PropType, h | .PiType .., h
  | .SigmaType .., h | .ADTType .., h => by simpa only [unrefTy] using h

/-- A value of a class at a type is one at the type that its refinements refine. -/
theorem selfT_unref {T : Ty} {v : Value} (h : SelfT O P T v) : SelfT O P (unrefTy T) v :=
  fun W hW => ⟨tcv_to_unref (h W hW).1, fun on => by
    by_cases hr : ∃ x U p, T = .RefinementType x U p
    · obtain ⟨x, U, p, rfl⟩ := hr
      have hp := ((perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)).1 ((h W hW).2 on)).1
      exact perT_self_fo (foTy_unrefTy hp) (tcv_to_unref (h W hW).1)
    · have : unrefTy T = T := by
        cases T <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hr
      rw [this]; exact (h W hW).2 on⟩

theorem lowerT_unref {cd : Ty → Value → Int} {K : Id → List Ty → Option Id} : ∀ (T : Ty) (v : Value),
    lowerT (pCs P) (pSs P) cd K (unrefTy T) v = lowerT (pCs P) (pSs P) cd K T v
  | .RefinementType _ T _, v => by simp only [unrefTy, lowerT]; exact lowerT_unref T v
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType .., _ | .FPType .., _ | .RoundingModeType, _ | .TypeParameter _, _
  | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType .., _ | .FunctionType .., _
  | .PropType, _ | .PiType .., _ | .SigmaType .., _ | .ADTType .., _ => rfl

/-- A value related at a type of function values is a closure. -/
theorem clo_of_tr_fn {As : List Ty} {U : Ty} {a b : Value} (h : TR Ws P (.FunctionType As U) a b) :
    ∃ ps bd e, a = .ClosureV ps bd e := by
  cases h with
  | base h => cases a <;> simp [baseV] at h
  | fo _ _ _ _ _ _ _ _ _ hf _ => exact hf
  | clo => exact ⟨_, _, _, rfl⟩
  | perm hT => simp [foTy] at hT

/-! ## Lowering along erased types -/

/-- The type and value shapes along which `lowerT` does not lower as `lowerV` with the codes of
the type. -/
def lowSpec : Ty → Value → Bool
  | .TupleType _, .TupleV _ | .ADTType _ _, .ADTV _ _ _ | .FunctionType _ _, .ClosureV _ _ _
  | .RefinementType _ _ _, _ | .SigmaType _ _, .TupleV _ | .PiType _ _, .ClosureV _ _ _ => true
  | _, _ => false

theorem lowerT_dflt {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → List Ty → Option Id} {T : Ty} {v : Value} (h : lowSpec T v = false) :
    lowerT cs ss cd K T v = lowerV (cd T) K v := by
  cases T <;> cases v <;> simp_all [lowSpec, lowerT]

theorem lowSpec_erase {T : Ty} {v : Value} (h : lowSpec T v = false) : lowSpec (erase T) v = false := by
  cases T <;> cases v <;> simp_all [lowSpec, erase]

section
variable {cs : List Constructor} {ss : List ADTSort} {c : Ty → Value → Int} {K : Id → List Ty → Option Id}

theorem ctorTys_erase_none {s d : Id} {tps : List Ty} (h : ctorTys cs ss s tps d = none) :
    ctorTys cs ss s (erase_all tps) d = none := by
  unfold ctorTys at h ⊢
  split at h
  · split at h
    · cases h
    · simp_all [erase_all_len]
  · first | rfl

mutual
/-- With codes that read only the erased type, lowering along a type is lowering along its
erasure. -/
theorem lowerT_erase (T : Ty) (v : Value) :
    lowerT cs ss (fun T => c (erase T)) K T v = lowerT cs ss (fun T => c (erase T)) K (erase T) v := by
  by_cases hs : lowSpec T v = true
  · cases T
    case RefinementType x T p =>
      rw [show erase (Ty.RefinementType x T p) = erase T from rfl]
      simp only [lowerT]
      exact lowerT_erase T v
    all_goals cases v <;> simp [lowSpec] at hs
    case TupleType.TupleV Ts vs =>
      simp only [lowerT, erase]; rw [lowerTs_erase Ts vs]
    case SigmaType.TupleV ps U vs => simp only [lowerT, erase]
    case FunctionType.ClosureV Ts U ps b e => simp only [lowerT, erase, erase_erase, erase_all_erase_all]
    case PiType.ClosureV qs U ps b e => simp only [lowerT, erase, lowerV, erase_erase, erase_all_erase_params]
    case ADTType.ADTV s tps d t vs =>
      simp only [erase]
      cases h : ctorTys cs ss s tps d with
      | some Fs =>
        obtain ⟨Fs', h', he⟩ := ctorTys_erase h
        simp only [lowerT, h, h']
        rw [lowerTs_erase Fs vs, lowerTs_erase Fs' vs, he]
      | none =>
        simp only [lowerT, h, ctorTys_erase_none h, erase, erase_all_erase_all]
  · simp only [Bool.not_eq_true] at hs
    rw [lowerT_dflt hs, lowerT_dflt (lowSpec_erase hs)]
    simp only [erase_erase]
termination_by (sizeOf v, sizeOf T)
decreasing_by all_goals simp_wf; omega

theorem lowerTs_erase (Ts : List Ty) (vs : List Value) :
    lowerTs cs ss (fun T => c (erase T)) K Ts vs =
      lowerTs cs ss (fun T => c (erase T)) K (erase_all Ts) vs := by
  match Ts, vs with
  | T :: Ts, v :: vs =>
    simp only [erase_all_cons, lowerTs]; rw [lowerT_erase T v, lowerTs_erase Ts vs]
  | [], vs => rfl
  | _ :: _, [] => simp [lowerTs]
termination_by (sizeOf vs, 0)
decreasing_by all_goals simp_wf; omega
end

end

/-- Equivalent values of type-checked closures of a type are lowered alike at the type,
where function values of one step of a class have one code, and values of the types that are
neither of tuples, nor of data, nor of function values are lowered alike. `A` and `Q` are what is
known of the types and of the values, which their parts keep. -/
theorem lowerT_ev {c : Ty → Value → Int} {K : Id → List Ty → Option Id} {A : Ty → Prop} {Q : Value → Prop}
    (hAt : ∀ Ts, A (.TupleType Ts) → ∀ T ∈ Ts, A T)
    (hAd : ∀ s tps c Fs, A (.ADTType s tps) → ctorTys (pCs P) (pSs P) s tps c = some Fs →
      ∀ T ∈ erase_all Fs, A T)
    (hAr : ∀ T, A T → A (unrefTy T))
    (hQt : ∀ xs, Q (.TupleV xs) → ∀ x ∈ xs, Q x) (hQd : ∀ c t xs, Q (.ADTV c t xs) → ∀ x ∈ xs, Q x)
    (hF : ∀ Ts U a b, A (.FunctionType Ts U) → CStep O P (.FunctionType Ts U) a b →
      c (erase (.FunctionType Ts U)) a = c (erase (.FunctionType Ts U)) b)
    (hX : ∀ T a b, Q a → TR (World O P) P T a a → TR (World O P) P T b b → Inox.Equivalent.EV a b → (∀ Ts, T ≠ .TupleType Ts) →
      (∀ s tps, T ≠ .ADTType s tps) → (∀ Ts U, T ≠ .FunctionType Ts U) →
      (∀ x U p, T ≠ .RefinementType x U p) →
      lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a =
        lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b) :
    ∀ (s : Nat) (T : Ty) (a b : Value), sizeOf a < s → A T → Q a → SelfT O P T a → SelfT O P T b →
      Inox.Equivalent.EV a b →
      lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T a =
        lowerT (pCs P) (pSs P) (fun T => c (erase T)) K T b
  | 0, _, _, _, hs, _, _, _, _, _ => by omega
  | s + 1, T0, a, b, hs, hA, hQ, ha, hb, h => by
    have hLs : ∀ (Ts : List Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) →
        (∀ T ∈ Ts, A T) → (∀ x ∈ xs, Q x) → SelfTs O P Ts xs → SelfTs O P Ts ys →
        Inox.Equivalent.EVs xs ys →
        lowerTs (pCs P) (pSs P) (fun T => c (erase T)) K Ts xs =
          lowerTs (pCs P) (pSs P) (fun T => c (erase T)) K Ts ys := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ _ hx hy _; cases (hx O world_self).1; cases (hy O world_self).1; rfl
      | cons U Us ihs =>
        intro xs ys hsz hU hq hx hy he
        cases (hx O world_self).1 with | cons _ _ =>
        cases (hy O world_self).1 with | cons _ _ =>
        obtain ⟨h1, t1⟩ := selfTs_cons hx
        obtain ⟨h2, t2⟩ := selfTs_cons hy
        have he' : equiv_values _ _ = true := he
        unfold equiv_values at he'
        obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp he'
        simp only [lowerTs]
        rw [lowerT_ev hAt hAd hAr hQt hQd hF hX s U _ _ (hsz _ List.mem_cons_self)
            (hU _ List.mem_cons_self) (hq _ List.mem_cons_self) h1 h2 e1,
          ihs _ _ (fun z hz => hsz z (List.mem_cons_of_mem _ hz))
            (fun z hz => hU z (List.mem_cons_of_mem _ hz))
            (fun z hz => hq z (List.mem_cons_of_mem _ hz)) t1 t2 e2]
    have hsz : ∀ {xs : List Value}, sizeOf xs < s → ∀ x ∈ xs, sizeOf x < s := fun h x hx => by
      have := List.sizeOf_lt_of_mem hx; omega
    obtain ⟨-, -, hnr⟩ :=
      unref_fo_valTy (cs := pCs P) (ss := pSs P) (E := foSorts (pCs P) (pSs P)) T0 a
    rw [← lowerT_unref T0 a, ← lowerT_unref T0 b]
    replace ha : SelfT O P (unrefTy T0) a := selfT_unref ha
    replace hb : SelfT O P (unrefTy T0) b := selfT_unref hb
    replace hA := hAr _ hA
    generalize unrefTy T0 = T at ha hb hA hnr
    cases T with
    | TupleType Ts =>
      obtain ⟨xs, xs', e1, e2, -⟩ := tr_tuple_cases ha.tr
      obtain ⟨ys, ys', e3, e4, -⟩ := tr_tuple_cases hb.tr
      subst e1 e3
      cases e2; cases e4
      obtain ⟨zs, e, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      simp only [Value.TupleV.sizeOf_spec] at hs
      simp only [lowerT]
      rw [hLs Ts _ _ (hsz (by omega)) (hAt _ hA) (hQt _ hQ)
        (selfT_tuple ha) (selfT_tuple hb) he]
    | ADTType st tps =>
      obtain ⟨k, t, xs, xs', Fs, e1, e2, hF1, -, -⟩ := tr_adt_cases ha.tr
      obtain ⟨k', t', ys, ys', Fs', e3, e4, hF2, -, -⟩ := tr_adt_cases hb.tr
      subst e1 e3
      cases e2; cases e4
      obtain ⟨zs, e, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
      cases e
      rw [hF1] at hF2; cases hF2
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [lowerT, hF1]
      rw [lowerTs_erase Fs, lowerTs_erase Fs,
        hLs _ _ _ (hsz (by omega)) (hAd _ _ _ _ hA hF1) (hQd _ _ _ hQ)
          (selfT_adt hF1 ha) (selfT_adt hF1 hb) he]
    | FunctionType Ts U =>
      obtain ⟨ps, bd, e, rfl⟩ := clo_of_tr_fn ha.tr
      obtain ⟨ps', bd', e', rfl⟩ := clo_of_tr_fn hb.tr
      simp only [lowerT]
      rw [hF _ _ _ _ hA ⟨ha, hb, .inr h⟩]
    | RefinementType x U p => exact absurd rfl (hnr x U p)
    | _ => exact hX _ _ _ hQ ha.tr hb.tr h (by simp) (by simp) (by simp) hnr

/-! ## Codes by classes that tell their type -/

variable [br]

open Classical in
/-- The code of a value used at the type `T`, which tells `T`: odd from the class of the value
at `T` where it is a value of type-checked closures of `T`, even from the value otherwise, each with `T`. -/
noncomputable def chainCodeT (O : Oracle) (P : Program) (T : Ty) (v : Value) : Int :=
  if SelfT O P T v then 2 * Inox.Countable.valueCode (.SetV T [crep O P T v]) + 1
  else 2 * Inox.Countable.valueCode (.SetV T [v])

/-- Values of one class at `T` have one code at `T`. -/
theorem chainCodeT_eq {T : Ty} {v w : Value} (h : CSame O P T v w) :
    chainCodeT O P T v = chainCodeT O P T w := by
  unfold chainCodeT
  rw [ite_eq_left (csame_self h).1, ite_eq_left (csame_self h).2, crep_eq h]

/-- Values of one code, at any types, are at one type, and are the same value or of one class
at that type. -/
theorem chainCodeT_inv {T T' : Ty} {v w : Value} (h : chainCodeT O P T v = chainCodeT O P T' w) :
    T = T' ∧ (v = w ∨ CSame O P T v w) := by
  unfold chainCodeT at h
  by_cases hv : SelfT O P T v <;> by_cases hw : SelfT O P T' w
  · rw [ite_eq_left hv, ite_eq_left hw] at h
    have hr := Inox.Countable.valueCode_inj (show Inox.Countable.valueCode (.SetV T [crep O P T v])
      = Inox.Countable.valueCode (.SetV T' [crep O P T' w]) by omega)
    simp only [Value.SetV.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨rfl, hr⟩ := hr
    exact ⟨rfl, .inr (.trans (crep_same hv) (hr ▸ .symm (crep_same hw)))⟩
  · rw [ite_eq_left hv, ite_eq_right hw] at h; omega
  · rw [ite_eq_right hv, ite_eq_left hw] at h; omega
  · rw [ite_eq_right hv, ite_eq_right hw] at h
    have hr := Inox.Countable.valueCode_inj (show Inox.Countable.valueCode (.SetV T [v])
      = Inox.Countable.valueCode (.SetV T' [w]) by omega)
    simp only [Value.SetV.injEq, List.cons.injEq, and_true] at hr
    exact ⟨hr.1, .inl hr.2⟩

/-- Function values of one code at their type, applied to arguments of one class position by
position, have results of one class at the type of the results, the function value of the code
being type checked. -/
theorem chainCodeT_apply (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {Ts : List Ty} {U : Ty} {f g : Value}
    (hc : chainCodeT O P (.FunctionType Ts U) f = chainCodeT O P (.FunctionType Ts U) g)
    (hg : SelfT O P (.FunctionType Ts U) g) {xs ys : List Value} (hx : RelTs (CSame O P) Ts xs ys)
    {n m : Int} {a b : Value} (ha : apply O P true n f xs = .Ok a)
    (hb : apply O P true m g ys = .Ok b) : CSame O P U a b := by
  have hfg : CSame O P (.FunctionType Ts U) f g := by
    rcases (chainCodeT_inv hc).2 with rfl | h
    · exact .step (cstep_self hg)
    · exact h
  obtain ⟨m', b', hb', hab⟩ := csame_apply hO hTW hfg hx ha
  rw [apply_ok_unique hO hb' hb] at hab
  exact hab

/-- Codes that tell the erased type they were made at, and the class there of the values that
have them. -/
def ClassCodes (O : Oracle) (P : Program) (cd : Ty → Value → Int) : Prop :=
  ∀ {T T' : Ty} {u w : Value}, cd T u = cd T' w →
    erase T = erase T' ∧ (u = w ∨ CSame O P (erase T) u w)

/-- The codes by classes at the erased type. -/
theorem classCodes_chain : ClassCodes O P (fun T => chainCodeT O P (erase T)) :=
  fun h => chainCodeT_inv h

/-- Function values of one code made at the erased type of a function, the second a value of
type-checked closures there: of one class at that type. -/
theorem classCodes_csame {cd : Ty → Value → Int} (hC : ClassCodes O P cd) {T T' T'' : Ty}
    {u w : Value} (hu : cd T u = cd T'' w) (hT : erase T = erase T')
    (hw : SelfT O P (erase T') w) : CSame O P (erase T') u w := by
  obtain ⟨-, h | h⟩ := hC hu
  · subst h; exact .step (cstep_self hw)
  · exact hT ▸ h

/-- Two values whose codes are the code of `v` made at `T`: of one class at the erasure of `T`,
the first a value of type-checked closures there. -/
theorem classCodes_join {cd : Ty → Value → Int} (hC : ClassCodes O P cd) {T Tu Tw : Ty}
    {u w v : Value} (hu : cd Tu u = cd T v) (hw : cd Tw w = cd T v)
    (hself : SelfT O P (erase T) u) : CSame O P (erase T) u w := by
  obtain ⟨e1, h1⟩ := hC hu
  obtain ⟨e2, h2⟩ := hC hw
  rw [e1] at h1; rw [e2] at h2
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact .step (cstep_self hself)
  · exact .symm h2
  · exact h1
  · exact .trans h1 (.symm h2)

end Inox.Joined
