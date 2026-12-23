/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LeafTcv
import Inox.Joined.PerSorts
import Inox.Joined.SameTcv
import Inox.Joined.StepIn

/-!
# Functions that give the same results on the same arguments

`PerT T` relates the values of `T` that are the same as functions, of closures that are type checked and
admitted: two
functions are where they take arguments that are the same to results that are, at types of
functions of any order. It is a relation by recursion on the type, symmetric and transitive
(`perT_symm`, `perT_trans`), and a function that gives the same results on the same arguments is one
that it relates to itself.

Evaluation keeps it (`per_eval`): it is what the typed relation is where a leaf relation alone
relates closures (`trq_iff_per`). The closures of a lambda in related environments are related where
the evaluation of its body, with any fuel, keeps the relation; so the lambdas and the calls that
an evaluation comes to are of a level, and the bodies of its lambdas of the level below
(`Levels`). A function may call itself outside of the lambdas of its body, but not in them.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

/-- What the values of types of functions are besides functions that give the same results on the
same arguments: whether they are total, and which closures are admitted, all of them type checked. -/
structure FnSpec (O : Oracle) (P : Program) where
  tot : Prop
  adm : Ty → Value → Prop
  tcv : ∀ {T : Ty} {v : Value}, adm T v → TCV O P T v

variable {S : FnSpec O P}

/-- Function values at arguments: neither has a value, or both do, of `R`; where functions are
total, both do. -/
def Results {O : Oracle} {P : Program} (S : FnSpec O P) (R : Value → Value → Prop) (f g : Value)
    (xs ys : List Value) : Prop :=
  (S.tot → ∃ n r, apply O P true n f xs = .Ok r) ∧
  (∀ n r, apply O P true n f xs = .Ok r → ∃ m s, apply O P true m g ys = .Ok s ∧ R r s) ∧
  ∀ m s, apply O P true m g ys = .Ok s → ∃ n r, apply O P true n f xs = .Ok r ∧ R r s

mutual
/-- The types at which functions are related by their results: first-order ones, tuples, functions,
and datatypes of the sorts of `perSorts` at such type arguments. -/
def perTy (P : Program) : Ty → Bool
  | .FunctionType Ts U => perTys P Ts && perTy P U
  | .TupleType Ts => perTys P Ts
  | .ADTType s tps => foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps) ||
      (decide (s ∈ perSorts (pCs P) (pSs P)) && erasedBs tps && perTys P tps)
  | T => foTy (pSs P) (foSorts (pCs P) (pSs P)) T
/-- `perTy` of each type. -/
def perTys (P : Program) : List Ty → Bool
  | [] => true
  | T :: Ts => perTy P T && perTys P Ts
end

theorem perTys_iff : ∀ {Ts : List Ty}, perTys P Ts = true ↔ ∀ T ∈ Ts, perTy P T = true
  | [] => by simp [perTys]
  | T :: Ts => by simp [perTys, perTys_iff (Ts := Ts)]

mutual
theorem perTy_eq : ∀ (T : Ty), perTy P T = perTyIn (pCs P) (pSs P) (perSorts (pCs P) (pSs P)) T
  | .FunctionType Ts U => by simp only [perTy, perTyIn, perTys_eq Ts, perTy_eq U]
  | .TupleType Ts => by simp only [perTy, perTyIn, perTys_eq Ts]
  | .ADTType s tps => by simp only [perTy, perTyIn, perTys_eq tps]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .SetType _ | .BagType _ | .MapType _ _
  | .PropType | .PiType _ _ | .SigmaType _ _ | .RefinementType _ _ _ => by simp only [perTy, perTyIn]
theorem perTys_eq : ∀ (Ts : List Ty),
    perTys P Ts = perTysIn (pCs P) (pSs P) (perSorts (pCs P) (pSs P)) Ts
  | [] => by simp only [perTys, perTysIn]
  | T :: Ts => by simp only [perTys, perTysIn, perTy_eq T, perTys_eq Ts]
end

/-- The rank of a type: the level at which its functions are related. -/
def perRk (P : Program) (T : Ty) : Nat := rkT (sortRanks (pCs P) (pSs P)) T

/-- The values of a first-order type with one normal form. -/
def FoRel (P : Program) (T : Ty) (a b : Value) : Prop :=
  foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true ∧ valTy (pCs P) (pSs P) T a = true ∧
    valTy (pCs P) (pSs P) T b = true ∧ canonD a = canonD b

/-- One step of the relation: functions related by their results at `R`, given arguments related
at `A`; tuples and data values position by position at `R`; first-order values by their normal
forms. -/
def PerF {O : Oracle} {P : Program} (S : FnSpec O P) (A R : Ty → Value → Value → Prop) :
    Ty → Value → Value → Prop
  | .FunctionType Ts U, f, g => S.adm (.FunctionType Ts U) f ∧ S.adm (.FunctionType Ts U) g ∧
      ∀ xs ys, RelL A Ts xs ys → Results S (R U) f g xs ys
  | .TupleType Ts, a, b => ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelL R Ts xs ys
  | .ADTType s tps, a, b => FoRel P (.ADTType s tps) a b ∨
      (foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps) = false ∧
        ∃ c xs ys Fs, a = .ADTV c tps xs ∧ b = .ADTV c tps ys ∧
          ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ RelL R (erase_all Fs) xs ys)
  | T, a, b => FoRel P T a b

/-- The relation of the level `k`: the greatest relation that is kept by a step whose arguments are
related at the level below. -/
def Lev {O : Oracle} {P : Program} (S : FnSpec O P) : Nat → Ty → Value → Value → Prop
  | 0 => fun _ _ _ => False
  | k + 1 => fun T a b => ∃ R : Ty → Value → Value → Prop,
      (∀ T a b, R T a b → PerF S (Lev S k) R T a b) ∧ R T a b

/-- The values of admitted closures of the type that are the same as functions: at a type of
`perTy`, related at the level of its rank. -/
def PerT {O : Oracle} {P : Program} (S : FnSpec O P) (T : Ty) (a b : Value) : Prop :=
  perTy P T = true ∧ Lev S (perRk P T + 1) T a b

/-- `PerT` position by position. -/
def PerL {O : Oracle} {P : Program} (S : FnSpec O P) : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | T :: Ts, x :: xs, y :: ys => PerT S T x y ∧ PerL S Ts xs ys
  | _, _, _ => False

/-! ## The steps -/

theorem relL_imp {R R' : Ty → Value → Value → Prop} :
    ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, ∀ a b, R T a b → R' T a b) →
      RelL R Ts xs ys → RelL R' Ts xs ys
  | [], [], [], _, _ => trivial
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h => by simp [RelL] at h
  | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by simp [RelL] at h
  | _ :: _, _ :: _, _ :: _, hR, h =>
    ⟨hR _ (.head _) _ _ h.1, relL_imp (fun T hT => hR T (.tail _ hT)) h.2⟩

theorem relL_comp {R1 R2 : Ty → Value → Value → Prop} :
    ∀ {Ts : List Ty} {xs ys zs : List Value}, RelL R1 Ts xs ys → RelL R2 Ts ys zs →
      RelL (fun T a c => ∃ b, R1 T a b ∧ R2 T b c) Ts xs zs
  | [], [], [], [], _, _ => trivial
  | [], _ :: _, _, _, h, _ | [], [], _ :: _, _, h, _ => by simp [RelL] at h
  | _ :: _, [], _, _, h, _ | _ :: _, _ :: _, [], _, h, _ => by simp [RelL] at h
  | [], [], [], _ :: _, _, h => by simp [RelL] at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp [RelL] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, h1, h2 => ⟨⟨_, h1.1, h2.1⟩, relL_comp h1.2 h2.2⟩

theorem relL_flip {R : Ty → Value → Value → Prop} :
    ∀ {Ts : List Ty} {xs ys : List Value}, RelL R Ts xs ys → RelL (fun T a b => R T b a) Ts ys xs
  | [], [], [], _ => trivial
  | [], _ :: _, _, h | [], [], _ :: _, h => by simp [RelL] at h
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [RelL] at h
  | _ :: _, _ :: _, _ :: _, h => ⟨h.1, relL_flip h.2⟩

theorem perL_iff_relL : ∀ {Ts : List Ty} {xs ys : List Value},
    PerL S Ts xs ys ↔ RelL (PerT S) Ts xs ys
  | [], [], [] => by simp [PerL, RelL]
  | [], _ :: _, _ | [], [], _ :: _ => by simp [PerL, RelL]
  | _ :: _, [], _ | _ :: _, _ :: _, [] => by simp [PerL, RelL]
  | _ :: _, _ :: _, _ :: _ => by simp only [PerL, RelL, perL_iff_relL]

theorem Results.mono {R R' : Value → Value → Prop} (hR : ∀ a b, R a b → R' a b) {f g : Value}
    {xs ys : List Value} (h : Results S R f g xs ys) : Results S R' f g xs ys :=
  ⟨h.1, fun n r hr => let ⟨m, s, hs, h⟩ := h.2.1 n r hr; ⟨m, s, hs, hR _ _ h⟩,
    fun m s hs => let ⟨n, r, hr, h⟩ := h.2.2 m s hs; ⟨n, r, hr, hR _ _ h⟩⟩

theorem Results.symm {R R' : Value → Value → Prop} (hR : ∀ a b, R a b → R' b a) {f g : Value}
    {xs ys : List Value} (h : Results S R f g xs ys) : Results S R' g f ys xs :=
  ⟨fun ht => let ⟨n, r, hr⟩ := h.1 ht; let ⟨m, s, hs, _⟩ := h.2.1 n r hr; ⟨m, s, hs⟩,
    fun m s hs => let ⟨n, r, hr, h⟩ := h.2.2 m s hs; ⟨n, r, hr, hR _ _ h⟩,
    fun n r hr => let ⟨m, s, hs, h⟩ := h.2.1 n r hr; ⟨m, s, hs, hR _ _ h⟩⟩

theorem Results.comp {R1 R2 : Value → Value → Prop} {f g h : Value} {xs ys zs : List Value}
    (h1 : Results S R1 f g xs ys) (h2 : Results S R2 g h ys zs) :
    Results S (fun a c => ∃ b, R1 a b ∧ R2 b c) f h xs zs := by
  refine ⟨h1.1, fun n r hr => ?_, fun m s hs => ?_⟩
  · obtain ⟨m, s, hs, a⟩ := h1.2.1 n r hr
    obtain ⟨k, t, ht, b⟩ := h2.2.1 m s hs
    exact ⟨k, t, ht, _, a, b⟩
  · obtain ⟨k, t, ht, b⟩ := h2.2.2 m s hs
    obtain ⟨n, r, hr, a⟩ := h1.2.2 k t ht
    exact ⟨n, r, hr, _, a, b⟩

theorem Results.trans {R : Value → Value → Prop} (hR : ∀ a b c, R a b → R b c → R a c)
    {f g h : Value} {xs ys zs : List Value} (h1 : Results S R f g xs ys)
    (h2 : Results S R g h ys zs) : Results S R f h xs zs :=
  (h1.comp h2).mono fun _ _ ⟨_, a, b⟩ => hR _ _ _ a b

theorem FoRel.symm {T : Ty} {a b : Value} (h : FoRel P T a b) : FoRel P T b a :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩

theorem FoRel.trans {T : Ty} {a b c : Value} (h1 : FoRel P T a b) (h2 : FoRel P T b c) :
    FoRel P T a c :=
  ⟨h1.1, h1.2.1, h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem perF_mono {A R R' : Ty → Value → Value → Prop} (hR : ∀ T a b, R T a b → R' T a b) :
    ∀ {T : Ty} {a b : Value}, PerF S A R T a b → PerF S A R' T a b := by
  intro T a b h
  cases T
  case FunctionType Ts U =>
    simp only [PerF] at h ⊢
    exact ⟨h.1, h.2.1, fun xs ys hl => (h.2.2 xs ys hl).mono (hR U)⟩
  case TupleType Ts =>
    simp only [PerF] at h ⊢
    obtain ⟨xs, ys, ha, hb, h⟩ := h
    exact ⟨xs, ys, ha, hb, relL_imp (fun T _ => hR T) h⟩
  case ADTType s tps =>
    simp only [PerF] at h ⊢
    refine h.imp id fun h => ⟨h.1, ?_⟩
    obtain ⟨c, xs, ys, Fs, ha, hb, hF, h⟩ := h.2
    exact ⟨c, xs, ys, Fs, ha, hb, hF, relL_imp (fun T _ => hR T) h⟩
  all_goals simpa only [PerF] using h

theorem lev_coind {k : Nat} (R : Ty → Value → Value → Prop)
    (hR : ∀ T a b, R T a b → PerF S (Lev S k) R T a b) {T : Ty} {a b : Value} (h : R T a b) :
    Lev S (k + 1) T a b := ⟨R, hR, h⟩

theorem lev_unfold {k : Nat} {T : Ty} {a b : Value} :
    Lev S (k + 1) T a b ↔ PerF S (Lev S k) (Lev S (k + 1)) T a b := by
  constructor
  · rintro ⟨R, hR, h⟩
    exact perF_mono (fun T a b h => ⟨R, hR, h⟩) (hR T a b h)
  · intro h
    refine lev_coind (fun T a b => PerF S (Lev S k) (Lev S (k + 1)) T a b) (fun T a b h => ?_) h
    exact perF_mono (fun T a b h => by
      obtain ⟨R, hR, h⟩ := h
      exact perF_mono (fun T a b h => ⟨R, hR, h⟩) (hR T a b h)) h

/-! ## A symmetric and transitive relation -/

theorem lev_symm : ∀ (k : Nat) {T : Ty} {a b : Value}, Lev S k T a b → Lev S k T b a
  | 0, _, _, _, h => h.elim
  | k + 1, T, a, b, h => by
    refine lev_coind (fun T a b => Lev S (k + 1) T b a) (fun T a b h => ?_) h
    have h := lev_unfold.1 h
    cases T
    case FunctionType Ts U =>
      simp only [PerF] at h ⊢
      exact ⟨h.2.1, h.1, fun xs ys hl =>
        (h.2.2 ys xs (relL_symm (R := Lev S k) (fun _ _ _ h => lev_symm k h) hl)).symm fun _ _ h => h⟩
    case TupleType Ts =>
      simp only [PerF] at h ⊢
      obtain ⟨xs, ys, ha, hb, h⟩ := h
      exact ⟨ys, xs, hb, ha, relL_flip h⟩
    case ADTType s tps =>
      simp only [PerF] at h ⊢
      refine h.imp FoRel.symm fun h => ⟨h.1, ?_⟩
      obtain ⟨c, xs, ys, Fs, ha, hb, hF, h⟩ := h.2
      exact ⟨c, ys, xs, Fs, hb, ha, hF, relL_flip h⟩
    all_goals simp only [PerF] at h ⊢; exact h.symm

theorem lev_trans : ∀ (k : Nat) {T : Ty} {a b c : Value}, Lev S k T a b → Lev S k T b c →
    Lev S k T a c
  | 0, _, _, _, _, h, _ => h.elim
  | k + 1, T, a, b, c, h1, h2 => by
    refine lev_coind (fun T a c => ∃ b, Lev S (k + 1) T a b ∧ Lev S (k + 1) T b c)
      (fun T a c h => ?_) ⟨b, h1, h2⟩
    obtain ⟨b, h1, h2⟩ := h
    have u1 := lev_unfold.1 h1
    have u2 := lev_unfold.1 h2
    cases T
    case FunctionType Ts U =>
      simp only [PerF] at u1 u2 ⊢
      refine ⟨u1.1, u2.2.1, fun xs ys hl => (u1.2.2 xs ys hl).comp (u2.2.2 ys ys ?_)⟩
      exact relL_imp (R := fun T a c => ∃ b, Lev S k T a b ∧ Lev S k T b c)
        (fun _ _ _ _ h => let ⟨_, h1, h2⟩ := h; lev_trans k h1 h2)
        (relL_comp (relL_symm (R := Lev S k) (fun _ _ _ h => lev_symm k h) hl) hl)
    case TupleType Ts =>
      simp only [PerF] at u1 u2 ⊢
      obtain ⟨xs, ys, ha, hb, r1⟩ := u1
      obtain ⟨ys', zs, hb', hc, r2⟩ := u2
      cases hb.symm.trans hb'
      exact ⟨xs, zs, ha, hc, relL_comp r1 r2⟩
    case ADTType s tps =>
      simp only [PerF] at u1 u2 ⊢
      rcases u1 with u1 | ⟨hf, c, xs, ys, Fs, ha, hb, hF, r1⟩ <;>
        rcases u2 with u2 | ⟨hf', c', ys', zs, Fs', hb', hc, hF', r2⟩
      · exact .inl (u1.trans u2)
      · rw [u1.1] at hf'; cases hf'
      · rw [u2.1] at hf; cases hf
      · rw [hb] at hb'
        simp only [Value.ADTV.injEq] at hb'
        obtain ⟨rfl, -, rfl⟩ := hb'
        rw [hF] at hF'
        cases hF'
        exact .inr ⟨hf, c, xs, zs, Fs, ha, hc, hF, relL_comp r1 r2⟩
    all_goals simp only [PerF] at u1 u2 ⊢; exact u1.trans u2

theorem perTy_rk_fn {Ts : List Ty} {U : Ty} (h : perTy P (.FunctionType Ts U) = true) :
    (∀ T ∈ Ts, perTy P T = true ∧ perRk P T + 1 ≤ perRk P (.FunctionType Ts U)) ∧
      perTy P U = true ∧ perRk P U ≤ perRk P (.FunctionType Ts U) := by
  simp only [perTy, Bool.and_eq_true, perTys_iff] at h
  simp only [perRk, rkT]
  exact ⟨fun T hT => ⟨h.1 T hT, by have := rkT_le_rkTs (ρ := sortRanks (pCs P) (pSs P)) hT; omega⟩,
    h.2, by omega⟩

theorem perTy_rk_tuple {Ts : List Ty} (h : perTy P (.TupleType Ts) = true) :
    ∀ T ∈ Ts, perTy P T = true ∧ perRk P T ≤ perRk P (.TupleType Ts) := by
  simp only [perTy, perTys_iff] at h
  exact fun T hT => ⟨h T hT, by simp only [perRk, rkT]; exact rkT_le_rkTs hT⟩

theorem perTy_rk_adt {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (h : perTy P (.ADTType s tps) = true)
    (hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps) = false)
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∀ F ∈ erase_all Fs, perTy P F = true ∧ perRk P F ≤ perRk P (.ADTType s tps) := by
  simp only [perTy, hf, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  intro F hF'
  have := perSorts_fields h.1.1 h.1.2 (by rw [← perTys_eq]; exact h.2) hF F hF'
  exact ⟨by rw [perTy_eq]; exact this.1, this.2⟩

theorem perTy_adt_noEq {s : Id} {tps : List Ty} (h : perTy P (.ADTType s tps) = true)
    (hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps) = false) :
    sortEq (pSs P) s = false := by
  simp only [perTy, hf, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact perSorts_noEq h.1.1

/-- The relation at a type of `perTy` is the same at every level above its rank. -/
theorem lev_imp : ∀ (n k k' : Nat), k + k' ≤ n → ∀ {T : Ty} {a b : Value}, perTy P T = true →
    perRk P T < k → perRk P T < k' → Lev S k T a b → Lev S k' T a b
  | _, 0, _, _, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _, _ + 1, 0, _, _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ + 1, hn, _, _, _, _, _, _, _ => by omega
  | n + 1, k + 1, k' + 1, hn, T, a, b, hT, hk, hk', h => by
    refine lev_coind (fun T a b => perTy P T = true ∧ perRk P T < k + 1 ∧ perRk P T < k' + 1 ∧
      Lev S (k + 1) T a b) (fun T a b h => ?_) ⟨hT, hk, hk', h⟩
    obtain ⟨hT, hk, hk', h⟩ := h
    have u := lev_unfold.1 h
    cases T
    case FunctionType Ts U =>
      obtain ⟨hTs, hU, hrU⟩ := perTy_rk_fn hT
      simp only [PerF] at u ⊢
      refine ⟨u.1, u.2.1, fun xs ys hl => (u.2.2 xs ys (relL_imp (fun T hm a b h => ?_) hl)).mono
        fun r s h => ⟨hU, by omega, by omega, h⟩⟩
      have := hTs T hm
      exact lev_imp n k' k (by omega) this.1 (by omega) (by omega) h
    case TupleType Ts =>
      have hTs := perTy_rk_tuple hT
      simp only [PerF] at u ⊢
      obtain ⟨xs, ys, ha, hb, u⟩ := u
      exact ⟨xs, ys, ha, hb, relL_imp (fun T hm a b h =>
        ⟨(hTs T hm).1, by have := (hTs T hm).2; omega, by have := (hTs T hm).2; omega, h⟩) u⟩
    case ADTType s tps =>
      simp only [PerF] at u ⊢
      refine u.imp id fun u => ⟨u.1, ?_⟩
      obtain ⟨c, xs, ys, Fs, ha, hb, hF, u'⟩ := u.2
      have hFs := perTy_rk_adt hT u.1 hF
      exact ⟨c, xs, ys, Fs, ha, hb, hF, relL_imp (fun F hm a b h =>
        ⟨(hFs F hm).1, by have := (hFs F hm).2; omega, by have := (hFs F hm).2; omega, h⟩) u'⟩
    all_goals simpa only [PerF] using u
termination_by n => n

theorem lev_iff {k k' : Nat} {T : Ty} {a b : Value} (hT : perTy P T = true) (hk : perRk P T < k)
    (hk' : perRk P T < k') : Lev S k T a b ↔ Lev S k' T a b :=
  ⟨lev_imp _ k k' (Nat.le_refl _) hT hk hk', lev_imp _ k' k (Nat.le_refl _) hT hk' hk⟩

/-! ## What `PerT` says of each type -/

theorem perT_perTy {T : Ty} {a b : Value} (h : PerT S T a b) : perTy P T = true := h.1

theorem perT_lev {k : Nat} {T : Ty} {a b : Value} (h : PerT S T a b) (hk : perRk P T < k) :
    Lev S k T a b := (lev_iff h.1 (Nat.lt_succ_self _) hk).1 h.2

theorem perT_of_lev {k : Nat} {T : Ty} {a b : Value} (hT : perTy P T = true) (hk : perRk P T < k)
    (h : Lev S k T a b) : PerT S T a b := ⟨hT, (lev_iff hT hk (Nat.lt_succ_self _)).1 h⟩

theorem perL_perTys : ∀ {Ts : List Ty} {xs ys : List Value}, PerL S Ts xs ys → perTys P Ts = true
  | [], [], [], _ => rfl
  | [], _ :: _, _, h | [], [], _ :: _, h => by simp [PerL] at h
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [PerL] at h
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [perTys, Bool.and_eq_true]; exact ⟨h.1.1, perL_perTys h.2⟩

theorem relL_of_perL {k : Nat} {Ts : List Ty} (hk : ∀ T ∈ Ts, perRk P T < k) {xs ys : List Value}
    (h : PerL S Ts xs ys) : RelL (Lev S k) Ts xs ys :=
  relL_imp (fun T hT _ _ h => perT_lev h (hk T hT)) (perL_iff_relL.1 h)

theorem perL_of_relL {k : Nat} {Ts : List Ty} (hk : ∀ T ∈ Ts, perTy P T = true ∧ perRk P T < k)
    {xs ys : List Value} (h : RelL (Lev S k) Ts xs ys) : PerL S Ts xs ys :=
  perL_iff_relL.2 (relL_imp (fun T hT _ _ h => perT_of_lev (hk T hT).1 (hk T hT).2 h) h)

/-- Functions related at a type of functions: admitted, of related results at related
arguments. -/
theorem perT_fn {Ts : List Ty} {U : Ty} {f g : Value} (h : PerT S (.FunctionType Ts U) f g) :
    S.adm (.FunctionType Ts U) f ∧ S.adm (.FunctionType Ts U) g ∧
      ∀ xs ys, PerL S Ts xs ys → Results S (PerT S U) f g xs ys := by
  obtain ⟨hTs, hU, hrU⟩ := perTy_rk_fn h.1
  have u := lev_unfold.1 h.2
  simp only [PerF] at u
  exact ⟨u.1, u.2.1, fun xs ys hl =>
    (u.2.2 xs ys (relL_of_perL (fun T hT => by have := (hTs T hT).2; omega) hl)).mono
      fun r s h => perT_of_lev hU (by omega) h⟩

theorem perT_fn_intro {Ts : List Ty} {U : Ty} {f g : Value}
    (hT : perTy P (.FunctionType Ts U) = true) (hf : S.adm (.FunctionType Ts U) f)
    (hg : S.adm (.FunctionType Ts U) g)
    (h : ∀ xs ys, PerL S Ts xs ys → Results S (PerT S U) f g xs ys) :
    PerT S (.FunctionType Ts U) f g := by
  obtain ⟨hTs, hU, hrU⟩ := perTy_rk_fn hT
  refine ⟨hT, lev_unfold.2 ?_⟩
  simp only [PerF]
  exact ⟨hf, hg, fun xs ys hl =>
    (h xs ys (perL_of_relL (fun T hm => ⟨(hTs T hm).1, by have := (hTs T hm).2; omega⟩) hl)).mono
      fun r s h => perT_lev h (by omega)⟩

theorem perT_fn_iff {Ts : List Ty} {U : Ty} {f g : Value}
    (hT : perTy P (.FunctionType Ts U) = true) :
    PerT S (.FunctionType Ts U) f g ↔ S.adm (.FunctionType Ts U) f ∧ S.adm (.FunctionType Ts U) g ∧
      ∀ xs ys, PerL S Ts xs ys → Results S (PerT S U) f g xs ys :=
  ⟨perT_fn, fun h => perT_fn_intro hT h.1 h.2.1 h.2.2⟩

/-- Tuples related position by position. -/
theorem perT_tuple {Ts : List Ty} {a b : Value} :
    PerT S (.TupleType Ts) a b ↔ ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ PerL S Ts xs ys := by
  constructor
  · intro h
    have hTs := perTy_rk_tuple h.1
    have u := lev_unfold.1 h.2
    simp only [PerF] at u
    obtain ⟨xs, ys, ha, hb, u⟩ := u
    exact ⟨xs, ys, ha, hb, perL_of_relL (fun T hm =>
      ⟨(hTs T hm).1, by have := (hTs T hm).2; omega⟩) u⟩
  · rintro ⟨xs, ys, rfl, rfl, h⟩
    have hT : perTy P (.TupleType Ts) = true := by simp only [perTy]; exact perL_perTys h
    have hTs := perTy_rk_tuple hT
    refine ⟨hT, lev_unfold.2 ?_⟩
    simp only [PerF]
    exact ⟨xs, ys, rfl, rfl, relL_of_perL (fun T hm => by have := (hTs T hm).2; omega) h⟩

/-- Data values of a datatype that isn't first-order related field by field. -/
theorem perT_adt {s : Id} {tps : List Ty} {a b : Value}
    (hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps) = false) :
    PerT S (.ADTType s tps) a b ↔ perTy P (.ADTType s tps) = true ∧ ∃ c xs ys Fs,
      a = .ADTV c tps xs ∧ b = .ADTV c tps ys ∧ ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
        PerL S (erase_all Fs) xs ys := by
  constructor
  · intro h
    have u := lev_unfold.1 h.2
    simp only [PerF] at u
    rcases u with u | ⟨-, c, xs, ys, Fs, ha, hb, hF, u⟩
    · rw [u.1] at hf; cases hf
    have hFs := perTy_rk_adt h.1 hf hF
    exact ⟨h.1, c, xs, ys, Fs, ha, hb, hF, perL_of_relL (fun F hm =>
      ⟨(hFs F hm).1, by have := (hFs F hm).2; omega⟩) u⟩
  · rintro ⟨hT, c, xs, ys, Fs, rfl, rfl, hF, h⟩
    have hFs := perTy_rk_adt hT hf hF
    refine ⟨hT, lev_unfold.2 ?_⟩
    simp only [PerF]
    exact .inr ⟨hf, c, xs, ys, Fs, rfl, rfl, hF,
      relL_of_perL (fun F hm => by have := (hFs F hm).2; omega) h⟩

/-- Values of a first-order type that isn't a tuple related by their normal forms. -/
theorem perT_fo_iff {T : Ty} {a b : Value} (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
    (hn : ∀ Ts, T ≠ .TupleType Ts) :
    PerT S T a b ↔ valTy (pCs P) (pSs P) T a = true ∧ valTy (pCs P) (pSs P) T b = true ∧
      canonD a = canonD b := by
  have hp : perTy P T = true := by
    cases T <;> simp_all [perTy, foTy]
  constructor
  · intro h
    have u := lev_unfold.1 h.2
    cases T
    case FunctionType => simp [foTy] at hT
    case TupleType Ts => exact absurd rfl (hn Ts)
    case ADTType s tps =>
      simp only [PerF] at u
      rcases u with u | u
      · exact u.2
      · rw [hT] at u; cases u.1
    all_goals simp only [PerF] at u; exact u.2
  · intro h
    refine ⟨hp, lev_unfold.2 ?_⟩
    cases T
    case FunctionType => simp [foTy] at hT
    case TupleType Ts => exact absurd rfl (hn Ts)
    case ADTType s tps => simp only [PerF]; exact .inl ⟨hT, h⟩
    all_goals simp only [PerF]; exact ⟨hT, h⟩

/-- At the types that are neither functions, tuples nor datatypes, `PerT` relates first-order
values of one normal form. -/
theorem perT_base {T : Ty} {a b : Value} (hn : ∀ Ts U, T ≠ .FunctionType Ts U)
    (ht : ∀ Ts, T ≠ .TupleType Ts) (hd : ∀ s tps, T ≠ .ADTType s tps) :
    PerT S T a b ↔ FoRel P T a b := by
  constructor
  · intro h
    have u := lev_unfold.1 h.2
    cases T
    case FunctionType Ts U => exact absurd rfl (hn Ts U)
    case TupleType Ts => exact absurd rfl (ht Ts)
    case ADTType s tps => exact absurd rfl (hd s tps)
    all_goals simpa only [PerF] using u
  · intro h
    have hp : perTy P T = true := by
      cases T
      case FunctionType Ts U => exact absurd rfl (hn Ts U)
      case TupleType Ts => exact absurd rfl (ht Ts)
      case ADTType s tps => exact absurd rfl (hd s tps)
      all_goals simpa only [perTy] using h.1
    refine ⟨hp, lev_unfold.2 ?_⟩
    cases T
    case FunctionType Ts U => exact absurd rfl (hn Ts U)
    case TupleType Ts => exact absurd rfl (ht Ts)
    case ADTType s tps => exact absurd rfl (hd s tps)
    all_goals simpa only [PerF] using h

theorem perT_symm (T : Ty) (a b : Value) (h : PerT S T a b) : PerT S T b a :=
  ⟨h.1, lev_symm _ h.2⟩

theorem perT_trans (T : Ty) (a b c : Value) (h1 : PerT S T a b) (h2 : PerT S T b c) :
    PerT S T a c := ⟨h1.1, lev_trans _ h1.2 h2.2⟩

theorem perL_symm {Ts : List Ty} {xs ys : List Value} (h : PerL S Ts xs ys) :
    PerL S Ts ys xs :=
  perL_iff_relL.2 (relL_symm (fun T a b => perT_symm T a b) (perL_iff_relL.1 h))

theorem perL_trans {Ts : List Ty} {xs ys zs : List Value} (h1 : PerL S Ts xs ys)
    (h2 : PerL S Ts ys zs) : PerL S Ts xs zs :=
  perL_iff_relL.2 (relL_imp (fun T _ _ _ h => let ⟨_, h1, h2⟩ := h; perT_trans T _ _ _ h1 h2)
    (relL_comp (perL_iff_relL.1 h1) (perL_iff_relL.1 h2)))

/-- A relation of values of types of `perTy` that a step keeps, with arguments related by `PerT`,
relates values that `PerT` relates. -/
theorem perT_coind (C : Ty → Value → Value → Prop)
    (hC : ∀ T a b, C T a b → perTy P T = true ∧ PerF S (PerT S) C T a b) {T : Ty} {a b : Value}
    (h : C T a b) : PerT S T a b := by
  refine ⟨(hC _ _ _ h).1, lev_coind (fun T' a b => C T' a b ∧ perRk P T' < perRk P T + 1)
    (fun T a b h => ?_) ⟨h, Nat.lt_succ_self _⟩⟩
  obtain ⟨h, hk⟩ := h
  obtain ⟨hT, u⟩ := hC _ _ _ h
  cases T
  case FunctionType Ts U =>
    obtain ⟨hTs, hU, hrU⟩ := perTy_rk_fn hT
    simp only [PerF] at u ⊢
    exact ⟨u.1, u.2.1, fun xs ys hl => (u.2.2 xs ys (perL_iff_relL.1 (perL_of_relL (fun T hm =>
      ⟨(hTs T hm).1, by have := (hTs T hm).2; omega⟩) hl))).mono fun r s h => ⟨h, by omega⟩⟩
  case TupleType Ts =>
    have hTs := perTy_rk_tuple hT
    simp only [PerF] at u ⊢
    obtain ⟨xs, ys, ha, hb, u⟩ := u
    exact ⟨xs, ys, ha, hb, relL_imp (fun T hm _ _ h => ⟨h, by have := (hTs T hm).2; omega⟩) u⟩
  case ADTType s tps =>
    simp only [PerF] at u ⊢
    refine u.imp id fun u => ⟨u.1, ?_⟩
    obtain ⟨c, xs, ys, Fs, ha, hb, hF, u'⟩ := u.2
    have hFs := perTy_rk_adt hT u.1 hF
    exact ⟨c, xs, ys, Fs, ha, hb, hF,
      relL_imp (fun F hm _ _ h => ⟨h, by have := (hFs F hm).2; omega⟩) u'⟩
  all_goals simpa only [PerF] using u

/-- `PerT` is kept by its step. -/
theorem perT_unfold {T : Ty} {a b : Value} (h : PerT S T a b) : PerF S (PerT S) (PerT S) T a b := by
  cases T
  case FunctionType Ts U =>
    have h := perT_fn h
    simp only [PerF]
    exact ⟨h.1, h.2.1, fun xs ys hl => h.2.2 xs ys (perL_iff_relL.2 hl)⟩
  case TupleType Ts =>
    obtain ⟨xs, ys, ha, hb, h⟩ := perT_tuple.1 h
    simp only [PerF]
    exact ⟨xs, ys, ha, hb, perL_iff_relL.1 h⟩
  case ADTType s tps =>
    simp only [PerF]
    cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps)
    · obtain ⟨-, c, xs, ys, Fs, ha, hb, hF, h⟩ := (perT_adt hf).1 h
      exact .inr ⟨rfl, c, xs, ys, Fs, ha, hb, hF, perL_iff_relL.1 h⟩
    · exact .inl ⟨hf, (perT_fo_iff hf (fun _ h => by cases h)).1 h⟩
  all_goals simp only [PerF]; exact (perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ h => by cases h)).1 h

/-! ## The typed relation with a leaf relation alone -/

/-- `PerT` as the leaf relation, which alone relates closures. -/
def perLeaf {O : Oracle} {P : Program} (S : FnSpec O P) : LeafRel where
  rel Ts U a b := perTy P (.FunctionType Ts U) = true ∧ PerT S (.FunctionType Ts U) a b
  syn := False

/-- The typed relation with this leaf relation. -/
abbrev TRp {O : Oracle} {P : Program} (S : FnSpec O P) := TRq (· = O) P (some (perLeaf S))
/-- `TRp` position by position. -/
abbrev TRLp {O : Oracle} {P : Program} (S : FnSpec O P) := TRLq (· = O) P (some (perLeaf S))

theorem trlp_iff_of {Ts : List Ty} {xs : List Value}
    (h : ∀ T ∈ Ts, ∀ x ∈ xs, ∀ b, TRp S T x b ↔ PerT S T x b) :
    ∀ ys, TRLp S Ts xs ys ↔ PerL S Ts xs ys := by
  induction Ts generalizing xs with
  | nil =>
    intro ys
    constructor
    · intro hl; cases hl; simp [PerL]
    · intro hl; cases xs <;> cases ys <;> simp only [PerL] at hl; exact .nil
  | cons T Ts ih =>
    intro ys
    cases xs with
    | nil =>
      constructor
      · intro hl; cases hl
      · intro hl; cases ys <;> simp only [PerL] at hl
    | cons x xs =>
      have ih := ih (xs := xs) fun T hT y hy => h T (.tail _ hT) y (.tail _ hy)
      constructor
      · intro hl
        cases hl with | cons h1 h2 => exact ⟨(h T (.head _) x (.head _) _).1 h1, (ih _).1 h2⟩
      · intro hl
        cases ys <;> simp only [PerL] at hl
        exact .cons ((h T (.head _) x (.head _) _).2 hl.1) ((ih _).2 hl.2)

theorem trq_iff_per_aux : ∀ (n : Nat) (T : Ty) (a b : Value), sizeOf a < n → perTy P T = true →
    (TRp S T a b ↔ PerT S T a b)
  | 0, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, .FunctionType Ts U, f, g, _, hT => by
    constructor
    · intro h
      cases h with
      | base h => simp [baseV] at h
      | comp _ _ _ _ => exact (show False from ‹(perLeaf S).syn›).elim
      | sem h _ _ => exact h.2
      | perm hF => simp [foTy] at hF
      | clo => exact ((‹SideC (some (perLeaf S)) _›.out _ rfl).1).elim
    · intro h
      have h' := perT_fn h
      exact .sem (hs := id) ⟨hT, h⟩ (tcv_closure (S.tcv h'.1)) (tcv_closure (S.tcv h'.2.1))
  | n + 1, .TupleType Ts, a, b, hn, hT => by
    simp only [perTy, perTys_iff] at hT
    rw [perT_tuple]
    constructor
    · intro h
      obtain ⟨xs, ys, rfl, rfl, hl⟩ := tr_tuple_cases h
      simp only [Value.TupleV.sizeOf_spec] at hn
      exact ⟨xs, ys, rfl, rfl, (trlp_iff_of (fun T hm x hx b => trq_iff_per_aux n T x b
        (by have := List.sizeOf_lt_of_mem hx; omega) (hT T hm)) _).1 hl⟩
    · rintro ⟨xs, ys, rfl, rfl, h⟩
      simp only [Value.TupleV.sizeOf_spec] at hn
      exact .tuple ((trlp_iff_of (fun T hm x hx b => trq_iff_per_aux n T x b
        (by have := List.sizeOf_lt_of_mem hx; omega) (hT T hm)) _).2 h)
  | n + 1, .ADTType s tps, a, b, hn, hT => by
    cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps)
    · rw [perT_adt hf]
      constructor
      · intro h
        cases h with
        | base h => simp [baseV] at h
        | perm hF => rw [hF] at hf; cases hf
        | @adt _ _ _ _ c t xs ys Fs hF h heq hta =>
          cases hta
          simp only [Value.ADTV.sizeOf_spec] at hn
          exact ⟨hT, c, xs, ys, Fs, rfl, rfl, hF, (trlp_iff_of (fun F hm x hx b =>
            trq_iff_per_aux n F x b (by have := List.sizeOf_lt_of_mem hx; omega)
              (perTy_rk_adt hT hf hF F hm).1) _).1 h⟩
      · rintro ⟨-, c, xs, ys, Fs, rfl, rfl, hF, h⟩
        simp only [Value.ADTV.sizeOf_spec] at hn
        refine .adt hF ((trlp_iff_of (fun F hm x hx b =>
            trq_iff_per_aux n F x b (by have := List.sizeOf_lt_of_mem hx; omega)
              (perTy_rk_adt hT hf hF F hm).1) _).2 h) (fun hs => ?_) rfl
        rw [perTy_adt_noEq hT hf] at hs; cases hs
    · rw [perT_fo_iff hf (fun _ h => by cases h)]
      exact ⟨fun t => ⟨tr_valTy t, tr_valTy_r t, tr_fo t hf⟩,
        fun t => .perm hf t.1 t.2.1 t.2.2⟩
  | n + 1, .IntegerType, _, _, _, h | n + 1, .BooleanType, _, _, _, h
  | n + 1, .UnitType, _, _, _, h | n + 1, .CharType, _, _, _, h
  | n + 1, .RealType, _, _, _, h | n + 1, .StringType, _, _, _, h
  | n + 1, .BVType _ _, _, _, _, h | n + 1, .FPType _ _, _, _, _, h
  | n + 1, .RoundingModeType, _, _, _, h | n + 1, .TypeParameter _, _, _, _, h
  | n + 1, .SetType _, _, _, _, h | n + 1, .BagType _, _, _, _, h
  | n + 1, .MapType _ _, _, _, _, h | n + 1, .PropType, _, _, _, h
  | n + 1, .PiType _ _, _, _, _, h | n + 1, .SigmaType _ _, _, _, _, h
  | n + 1, .RefinementType _ _ _, _, _, _, h => by
    simp only [perTy] at h
    rw [perT_fo_iff h (fun _ h => by cases h)]
    exact ⟨fun t => ⟨tr_valTy t, tr_valTy_r t, tr_fo t h⟩,
      fun t => .perm h t.1 t.2.1 t.2.2⟩

/-- At the types of `perTy`, the typed relation is `PerT`. -/
theorem trq_iff_per (T : Ty) (hT : perTy P T = true) (a b : Value) :
    TRp S T a b ↔ PerT S T a b :=
  trq_iff_per_aux _ T a b (Nat.lt_succ_self _) hT

theorem trlq_iff_per {Ts : List Ty} (hT : perTys P Ts = true) (xs ys : List Value) :
    TRLp S Ts xs ys ↔ PerL S Ts xs ys :=
  trlp_iff_of (fun T hm x _ b => trq_iff_per T (perTys_iff.1 hT T hm) x b) ys

theorem mem2_symm {as bs xs ys : List Value} (h : Mem2 as bs xs ys) : Mem2 bs as ys xs := by
  have sw : ∀ {as bs : List Value} {x y : Value}, (x, y) ∈ as.zip bs → (y, x) ∈ bs.zip as := by
    intro as
    induction as with
    | nil => intro bs x y h; simp at h
    | cons a as ih =>
      intro bs x y h
      cases bs with
      | nil => simp at h
      | cons b bs =>
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
        exact h.imp And.symm ih
  exact ⟨fun y hy => (h.2 y hy).imp fun x hx => ⟨hx.1, hx.2.imp sw fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩,
    fun x hx => (h.1 x hx).imp fun y hy => ⟨hy.1, hy.2.imp sw fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩⟩

mutual
theorem trp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b →
    l = some (perLeaf S) → TRq Ws P l T b a
  | _, _, _, _, _, .base h, _ => .base h
  | _, _, _, _, _, .tuple h, e => .tuple (trlp_symm h e)
  | _, _, _, _, _, .adt hF h heq hta, e => .adt hF (trlp_symm h e) (fun hs => (heq hs).symm) hta
  | _, _, _, _, _, .fo .., e => by cases e
  | _, _, _, _, _, .comp (hs := hs) .., e => by cases e; exact hs.elim
  | _, _, _, _, _, .sem (hs := hs) h ha hb, e => by
    cases e; exact .sem (hs := hs) ⟨h.1, perT_symm _ _ _ h.2⟩ hb ha
  | _, _, _, _, _, .prop (hsd := hs) .., e => (hs.out _ e).1.elim
  | _, _, _, _, _, .clo (hsd := hs) .., e => (hs.out _ e).1.elim
  | _, _, _, _, _, .set h hok, e => .set (trep_symm h e) hok.symm
  | _, _, _, _, _, .bag (hsd := hs) h, e => .bag (hsd := hs) (trbp_symm h e)
  | _, _, _, _, _, .map h hd hok, e => .map (trmp_symm h e) (trp_symm hd e) ⟨hok.2.1, hok.1, hok.2.2⟩
  | _, _, _, _, _, .mapS hK h hd hok, e =>
    .mapS hK (fun κ => trcp_symm (h κ) e) (trp_symm hd e) ⟨hok.1.symm, hok.2.symm⟩
  | _, _, _, _, _, .setS hT hx hy h hm hok, e =>
    .setS hT hy hx (trep_symm h e) (mem2_symm hm) hok.symm
  | _, _, _, _, _, .refine h, e => .refine (trp_symm h e)
  | _, _, _, _, _, .perm hT ha hb h, _ => .perm hT hb ha h.symm

theorem trlp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    l = some (perLeaf S) → TRLq Ws P l Ts ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_symm h e) (trlp_symm t e)

theorem trep_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    l = some (perLeaf S) → TREq Ws P l T ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_symm h e) (trep_symm t e)

theorem trbp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    l = some (perLeaf S) → TRBq Ws P l T ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_symm h e) (trbp_symm t e)

theorem trmp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    l = some (perLeaf S) → TRMq Ws P l K V ys xs
  | _, _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, _, .cons h hv t, e => .cons (trp_symm h e) (trp_symm hv e) (trmp_symm t e)

theorem trcp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V d d' xs ys → l = some (perLeaf S) → TRCq Ws P l K V d' d ys xs
  | _, _, _, _, _, _, _, _, .same h, e => .same (trmp_symm h e)
  | _, _, _, _, _, _, _, _, .left hV hk h, e => .right hV hk (trp_symm h e)
  | _, _, _, _, _, _, _, _, .right hV hk h, e => .left hV hk (trp_symm h e)
end

/-- Environments related by `TRp`. -/
abbrev TEnvp {O : Oracle} {P : Program} (S : FnSpec O P) := TEnvq (· = O) P (some (perLeaf S))

theorem tenvp_symm {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnvp S Γ vs1 vs2) :
    TEnvp S Γ vs2 vs1 := by
  refine ⟨fun x T a hx ha hs => ?_, fun x T a a' hx ha ha' => trp_symm (h.2.1 x T a' a hx ha' ha) rfl,
    fun x T hx hs => ?_⟩
  · rw [h.2.2 x T hx hs] at ha; cases ha
  · rcases Inox.Canon.lookup_cases vs1 x with ⟨a, h1⟩ | h1
    · exact absurd hs (h.1 x T a hx h1)
    · exact h1

/-- Values that the relation relates are of type-checked closures. -/
theorem trp_tcv {T : Ty} {a b : Value} (h : TRp S T a b) : TCV O P T a ∧ TCV O P T b :=
  trq_tcv h ⟨_, rfl, fun Ts U b c h => by
    have h := perT_fn h.2
    exact ⟨S.tcv h.1, S.tcv h.2.1⟩⟩

/-! ## Evaluation keeps the relation -/

/-- The parts of the evaluations of each level, at each instance `σ` of the type parameters. The
functions that a level calls have bodies of the level. The lambdas of a level take and give values of
types of `perTy` and have bodies of the level below, which the level `0` hasn't; their closures are
admitted, and have values where functions are total. -/
structure Levels {O : Oracle} {P : Program} (S : FnSpec O P) (GT : List (Id × List Ty × List Ty × Ty))
    (Q : Nat → List (Id × Ty) → Parts) : Prop where
  prop : ∀ k σ, (Q k σ).prop = false
  ctor : ∀ k σ c g, (Q k σ).ctor c = true → ctorInv P c = some g → (Q k σ).call g = true
  call : ∀ k σ g, (Q k σ).call g = true → ∀ q ∈ GT, q.1 = g → ∀ {nm : Id} {tparams ids : List Id}
    {pts : List Ty} {r : Ty} {body : Expr},
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
    partsOk (Q k (tparams.zip q.2.1)) (tcE (pCs P) (pSs P) GT (tparams.zip q.2.1))
      (ids.zip q.2.2.1) body = true
  lam0 : ∀ σ Γ ps b, (Q 0 σ).lam Γ ps b = false
  lam : ∀ k σ Γ ps b U, (Q (k + 1) σ).lam Γ ps b = true →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
    perTys P (lamTys σ ps) = true ∧ perTy P (erase U) = true ∧
      partsOk (Q k σ) (tcE (pCs P) (pSs P) GT σ) ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true
  adm : ∀ k σ Γ ps b U, (Q (k + 1) σ).lam Γ ps b = true →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
    ∀ tys vs vs', TyAgree σ tys → TEnvp S Γ vs vs' → CtxBound Γ vs (.Lambda ps b) →
      S.adm (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs))
  term : S.tot → ∀ k σ Γ ps b U, (Q (k + 1) σ).lam Γ ps b = true →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
    ∀ tys vs vs', TyAgree σ tys → TEnvp S Γ vs vs' → CtxBound Γ vs (.Lambda ps b) →
    ∀ xs ys, PerL S (lamTys σ ps) xs ys →
      ∃ n r, apply O P true n (.ClosureV ps b (.Env tys vs)) xs = .Ok r

/-- Evaluation with the fuel `n` keeps the relation for expressions of the parts `Q`. -/
def PerEval {O : Oracle} {P : Program} (S : FnSpec O P) (GT : List (Id × List Ty × List Ty × Ty))
    (Q : List (Id × Ty) → Parts) (n : Int) : Prop :=
  ∀ σ Γ e T tys vs1 vs2, tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvp S Γ vs1 vs2 →
    TyAgree σ tys → (CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e) →
    partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) Γ e = true →
    ER (TRp S (erase T)) (eval O P true n (.Env tys vs1) e)
      (fun m => eval O P true m (.Env tys vs2) e)

/-- The closures of a lambda in related environments, applied to related arguments, have related
results, given that the evaluation of its body keeps the relation. -/
theorem per_apply_clo {GT : List (Id × List Ty × List Ty × Ty)} {Q : List (Id × Ty) → Parts}
    (hB : ∀ n, PerEval S GT Q n) {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    (hU : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U)
    (hTs : perTys P (lamTys σ ps) = true) (hU' : perTy P (erase U) = true)
    (hQ : partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true)
    {tys : List TypeBinding} (hag : TyAgree σ tys) {vs1 vs2 : List Binding}
    (hE : TEnvp S Γ vs1 vs2) (b1 : CtxBound Γ vs1 (.Lambda ps b))
    (b2 : CtxBound Γ vs2 (.Lambda ps b)) {xs ys : List Value}
    (hxy : PerL S (lamTys σ ps) xs ys) {n : Int} {r : Value}
    (hr : apply O P true n (.ClosureV ps b (.Env tys vs1)) xs = .Ok r) :
    ∃ m s, apply O P true m (.ClosureV ps b (.Env tys vs2)) ys = .Ok s ∧
      PerT S (erase U) r s := by
  rw [apply] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs hbs
    obtain ⟨bs', hbs', hE'⟩ := tenv_bind (Ts := lamTys σ ps) hE
      (by rw [erase_all_erase_all]; exact (trlq_iff_per hTs _ _).2 hxy) hbs
    have hlen : (param_ids ps).length = (lamTys σ ps).length := by
      simp [erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
    obtain ⟨N, r', hrr, hN⟩ := hB _ σ _ _ _ _ _ _ hU hE' hag
      ⟨.bind hlen hbs fun x hx hxb => b1 x (by simp [occurs_free, hx, hxb]),
        .bind hlen hbs' fun x hx hxb => b2 x (by simp [occurs_free, hx, hxb])⟩ hQ r hr
    refine ⟨max (N + 1) 1, r', ?_, (trq_iff_per _ hU' _ _).1 hrr⟩
    rw [apply, dite_eq_right (by omega), hbs']
    exact hN _ (by omega)
  · cases hr
  · cases hr

section
variable (hO : O.SoundRest) (hM : CallMono O P) (hA : ApplyMono O P)
  {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
  {Q : Nat → List (Id × Ty) → Parts} (hQ : Levels S GT Q)

include hA in
/-- Applications keep the relation. -/
theorem per_app {n : Int} {Ts : List Ty} {U : Ty} {f g : Value} {xs ys : List Value}
    (hf : TRp S (.FunctionType Ts U) f g) (hx : TRLp S Ts xs ys) :
    ER (TRp S U) (apply O P true n f xs) (fun m => apply O P true m g ys) := by
  intro r hr
  cases hf with
  | base h => simp [baseV] at h
  | comp _ _ _ _ => exact (show False from ‹(perLeaf S).syn›).elim
  | perm hF => simp [foTy] at hF
  | clo => exact ((‹SideC (some (perLeaf S)) _›.out _ rfl).1).elim
  | sem h _ _ =>
    obtain ⟨hT, h⟩ := h
    simp only [perTy, Bool.and_eq_true] at hT
    have h := perT_fn h
    obtain ⟨m, s, hs, hrs⟩ := (h.2.2 xs ys ((trlq_iff_per hT.1 _ _).1 hx)).2.1 n r hr
    exact ⟨m, s, (trq_iff_per U hT.2 _ _).2 hrs, fun m' hm => hA m m' hm _ _ _ hs⟩

include hO hM hA hGT hQ

/-- Evaluation of an expression of the parts of a level, with any fuel, keeps the relation. -/
theorem per_eval : ∀ (k : Nat) (n : Int), PerEval S GT (Q k) n := by
  intro k
  have hLam : ∀ {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
      {tys : List TypeBinding} {vs1 vs2 : List Binding}, (Q k σ).lam Γ ps b = true →
      tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
      TEnvp S Γ vs1 vs2 → TyAgree σ tys → CtxBound Γ vs1 (.Lambda ps b) →
      CtxBound Γ vs2 (.Lambda ps b) →
      TRp S (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs1))
        (.ClosureV ps b (.Env tys vs2)) := by
    intro σ Γ ps b U tys vs1 vs2 hq hU hE hag b1 b2
    cases k with
    | zero => rw [hQ.lam0] at hq; cases hq
    | succ k =>
      obtain ⟨hTs, hU', hb⟩ := hQ.lam k σ Γ ps b U hq hU
      have hFT : perTy P (.FunctionType (lamTys σ ps) (erase U)) = true := by
        simp only [perTy, hTs, hU', Bool.and_self]
      refine .sem (hs := id) ⟨hFT, ?_⟩ ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩
      refine perT_fn_intro hFT (hQ.adm k σ Γ ps b U hq hU tys vs1 vs2 hag hE b1)
        (hQ.adm k σ Γ ps b U hq hU tys vs2 vs1 hag (tenvp_symm hE) b2) fun xs ys hxy =>
        ⟨fun ht => hQ.term ht k σ Γ ps b U hq hU tys vs1 vs2 hag hE b1 xs ys hxy,
          fun n r hr => per_apply_clo (per_eval k) hU hTs hU' hb hag hE b1 b2 hxy hr,
          fun m s hs => ?_⟩
      obtain ⟨n, r, hr, h⟩ := per_apply_clo (per_eval k) hU hTs hU' hb hag (tenvp_symm hE) b2 b1
        (perL_symm hxy) hs
      exact ⟨n, r, hr, perT_symm _ _ _ h⟩
  have key : ∀ (N : Nat) (n : Int), n.toNat ≤ N → PerEval S GT (Q k) n := by
    intro N
    induction N with
    | zero =>
      intro n hn σ Γ e T tys vs1 vs2 hok hE hag hB hq
      exact tr_step_s hO hM
        { app := per_app hA
          call := fun hg => tr_call_body hGT (fun h => absurd h (by omega))
          ctor := hQ.ctor k σ _ _
          lam := fun h hU hE hag hB => hLam h hU hE hag (hB.out _ rfl).1 (hB.out _ rfl).2
          prop := fun h => by rw [hQ.prop] at h; cases h }
        _ e (Nat.lt_succ_self _) Γ T tys vs1 vs2 hok hE hag ⟨fun _ _ => hB⟩ hq
    | succ N ih =>
      intro n hn σ Γ e T tys vs1 vs2 hok hE hag hB hq
      exact tr_step_s hO hM
        { app := per_app hA
          call := fun hg => tr_call_body hGT fun _ q hm he _ _ _ _ _ _ hl _ _ _ hok hE hag hB =>
            ih (n - 1) (by omega) _ _ _ _ _ _ _ hok hE hag (hB.out _ rfl) (hQ.call k σ _ hg q hm he hl)
          ctor := hQ.ctor k σ _ _
          lam := fun h hU hE hag hB => hLam h hU hE hag (hB.out _ rfl).1 (hB.out _ rfl).2
          prop := fun h => by rw [hQ.prop] at h; cases h }
        _ e (Nat.lt_succ_self _) Γ T tys vs1 vs2 hok hE hag ⟨fun _ _ => hB⟩ hq
  exact fun n => key _ n (Nat.le_refl _)

end

end Inox.Joined
