/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassParts
public import Inox.Joined.ExtCanon
public import Inox.Joined.SameTcv
public import Inox.Lowered.TypingOf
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
# Extensional equality and classes, at types of functions of any order

Where the program compares functions by their values, two values of type-checked closures of a type
of `ExtT` are extensionally equal exactly when they are of one class at the type (`ext_iff_csame`).
These are the first-order types, tuples of types of `ExtT`, and the types of functions to such
types, curried ones included, whose parameters, which may be functions themselves, are of types
that the semantics gives exactly the values that the classes speak of (`ArgsVal`).

The class of a function is that of its results (`csame_iff_sameRes`), whatever its parameters are, at
the types of `ResultTy`. Having the same results is taken as the leaf relation of the typed relation
(`sameResLeaf`): applications keep it (`sameResLeaf_ok`), as functions with the same results give such results at
the arguments that a closure passes them, which are of type-checked closures.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program} {br : ByResults}

/-! ## Classes at first-order types -/

/-- Equivalent values of a first-order type have the same normal form. -/
theorem ev_fo : ∀ (s : Nat) (T : Ty) (a b : Value), sizeOf a < s → FoTy P T →
    valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
    Inox.Equivalent.EV a b → canonD a = canonD b := by
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) →
        foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
        valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
        Inox.Equivalent.EVs xs ys → canonDs xs = canonDs ys := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ h1 h2 _; cases xs <;> cases ys <;> simp_all [valTys]
      | cons U Us ihs =>
        intro xs ys hs hF h1 h2 he
        cases xs <;> cases ys <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at h1 h2
        rename_i x xs y ys
        replace he : equiv_values _ _ = true := he
        unfold equiv_values at he
        obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp he
        simp only [foTys, Bool.and_eq_true] at hF
        simp only [canonDs]
        rw [ih U x y (hs x List.mem_cons_self) hF.1 h1.1 h2.1 e1,
          ihs xs ys (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hF.2 h1.2 h2.2 e2]
    have ha : ∀ (U : Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) → FoTy P U →
        valAll (pCs P) (pSs P) U xs = true → valAll (pCs P) (pSs P) U ys = true →
        Inox.Equivalent.EVs xs ys → canonDs xs = canonDs ys := by
      intro U xs
      induction xs with
      | nil =>
        intro ys _ _ _ _ he
        cases ys with
        | nil => rfl
        | cons y ys => replace he : equiv_values _ _ = true := he; simp at he
      | cons x xs ihs =>
        intro ys hs hF h1 h2 he
        cases ys with
        | nil => replace he : equiv_values _ _ = true := he; simp at he
        | cons y ys =>
          simp only [valAll, Bool.and_eq_true] at h1 h2
          replace he : equiv_values _ _ = true := he
          unfold equiv_values at he
          obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp he
          simp only [canonDs]
          rw [ih U x y (hs x List.mem_cons_self) hF h1.1 h2.1 e1,
            ihs ys (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hF h1.2 h2.2 e2]
    have hm : ∀ (K V : Ty) (xs ys : List MapEntry), sizeOf xs < s → FoTy P K → FoTy P V →
        valMap (pCs P) (pSs P) K V xs = true → valMap (pCs P) (pSs P) K V ys = true →
        Inox.Equivalent.EM xs ys → canonDE xs = canonDE ys := by
      intro K V xs
      induction xs with
      | nil =>
        intro ys _ _ _ _ _ he
        cases ys with
        | nil => rfl
        | cons y ys => replace he : equiv_map _ _ = true := he; simp at he
      | cons x xs ihs =>
        intro ys hs hK hV h1 h2 he
        obtain ⟨k, v⟩ := x
        cases ys with
        | nil => replace he : equiv_map _ _ = true := he; simp at he
        | cons y ys =>
          obtain ⟨k', v'⟩ := y
          simp only [valMap, Bool.and_eq_true] at h1 h2
          replace he : equiv_map _ _ = true := he
          unfold equiv_map at he
          simp only [Bool.and_eq_true] at he
          simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at hs
          simp only [canonDE]
          rw [ih K k k' (by omega) hK h1.1.1 h2.1.1 he.1.1,
            ih V v v' (by omega) hV h1.1.2 h2.1.2 he.1.2, ihs ys (by omega) hK hV h1.2 h2.2 he.2]
    intro T0 a b hs hT0 h10 h20 he
    obtain ⟨hf, -, hnr⟩ := unref_fo_valTy (cs := pCs P) (ss := pSs P)
      (E := foSorts (pCs P) (pSs P)) T0 a
    have hT : FoTy P (unrefTy T0) := hf.trans hT0
    have h1 := (unref_fo_valTy (E := foSorts (pCs P) (pSs P)) T0 a).2.1.trans h10
    have h2 := (unref_fo_valTy (E := foSorts (pCs P) (pSs P)) T0 b).2.1.trans h20
    generalize unrefTy T0 = T at hT h1 h2 hnr
    clear hf h10 h20 hT0
    cases T
    case RefinementType x U p => exact absurd rfl (hnr x U p)
    case TupleType Ts =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      obtain ⟨ys, rfl, hq⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
      simp only [valTy] at h2
      simp only [FoTy, foTy] at hT
      simp only [Value.TupleV.sizeOf_spec] at hs
      simp only [canonD]
      rw [hl Ts _ ys (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h1 h2 hq]
    case ADTType sn tps =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      obtain ⟨ys, rfl, hq⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
      simp only [valTy] at h2
      split at h1
      · rename_i Fs hFs
        simp only [hFs, Bool.and_eq_true] at h1 h2
        simp only [Value.ADTV.sizeOf_spec] at hs
        simp only [canonD]
        rw [hl _ _ ys (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
          (ctorTys_foTys hFs hT) h1.2 h2.2 hq]
      · simp at h1
    case SetType U =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      obtain ⟨t', ys, rfl, hq⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
      simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      simp only [FoTy, foTy] at hT
      simp only [Value.SetV.sizeOf_spec] at hs
      simp only [canonD]
      rw [ha U _ ys (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h1.1 h2.1 hq.2]
    case MapType K V =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      obtain ⟨k', t', ys, d', rfl, hq⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
      simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      simp only [FoTy, foTy, Bool.and_eq_true] at hT
      simp only [Value.MapV.sizeOf_spec] at hs
      simp only [canonD]
      rw [hm K V _ ys (by omega) hT.1 hT.2 h1.1.1.1 h2.1.1.1 hq.2.2.1,
        ih V _ d' (by omega) hT.2 h1.1.1.2 h2.1.1.2 hq.2.2.2]
    all_goals first
      | (simp [FoTy, foTy] at hT; done)
      | (cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
         rw [(Inox.Equivalent.eqv_iff _ _).1 he])

/-- Values of one class at a first-order type have the same normal form. -/
theorem sameW_fo {Ws : Oracle → Prop} (hm : Ws O) {A : Ask} {T : Ty} (hT : FoTy P T)
    {a b : Value} (h : SameW Ws A P T a b) : canonD a = canonD b := by
  induction h with
  | step h =>
    obtain ⟨h1, h2, h | h⟩ := h
    · obtain ⟨l, h, -⟩ := h.trq hm
      exact tr_fo h hT
    · exact ev_fo _ T _ _ (Nat.lt_succ_self _) hT (tcv_valTy h1.1) (tcv_valTy h2.1) h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem csame_fo {T : Ty} (hT : FoTy P T) {a b : Value} (h : CSame O P T a b) :
    canonD a = canonD b := sameW_fo world_self hT h

/-! ## The types -/

theorem ext_fo (hO : O.Sound) (hEC : O.ExtCoherent) {T : Ty} (hT : FoTy P T) (hk : FoKeys P T) {a b : Value}
    (ha : TCV O P T a) (hb : TCV O P T b) : O.ext_equal P a b = true ↔ canonD a = canonD b :=
  ext_canonD hO hEC (max (sizeOf a) (sizeOf b) + 1) T a b (by omega) (by omega) hT hk (tcv_valTy ha)
    (tcv_valTy hb)

theorem ext_tuple (hEC : O.ExtCoherent) {xs ys : List Value} :
    O.ext_equal P (.TupleV xs) (.TupleV ys) = all_ext_equal O P xs ys := by
  rw [ext_rhs hEC]
  simp only [Oracle.rhsWith, all_ext_equal_with_answer]

theorem ext_adt (hEC : O.ExtCoherent) {c d : Id} {t t' : List Ty} {xs ys : List Value}
    (hse : sort_equality P c = none) :
    O.ext_equal P (.ADTV c t xs) (.ADTV d t' ys) = true ↔ d = c ∧ all_ext_equal O P xs ys = true := by
  rw [ext_rhs hEC]
  simp only [Oracle.rhsWith, hse, all_ext_equal_with_answer, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩

theorem all_ext_cons {x y : Value} {xs ys : List Value} :
    all_ext_equal O P (x :: xs) (y :: ys) = true ↔
      O.ext_equal P x y = true ∧ all_ext_equal O P xs ys = true := by
  simp only [all_ext_equal, Bool.and_eq_true]

variable [br]

/-- A value that the classes speak of: one of type-checked closures, the same as itself as a function
where the classes go by results. -/
def CVal (O : Oracle) (P : Program) (T : Ty) (v : Value) : Prop :=
  TCV O P T v ∧ (ByResults.on → PerS O P T v v)

/-- `CVal` position by position. -/
def CVals (O : Oracle) (P : Program) (Ts : List Ty) (vs : List Value) : Prop :=
  TCVL O P Ts vs ∧ (ByResults.on → PerL (fnSpec O P) Ts vs vs)

/-- Types that the semantics gives exactly the values that the classes speak of. -/
def ArgsVal (O : Oracle) (P : Program) (Ts : List Ty) : Prop :=
  ∀ xs, O.have_types P (.Env [] []) xs Ts = true ↔ CVals O P Ts xs

theorem argsVal_off (off : ¬ByResults.on) {Ts : List Ty} (h : ArgsTold (.admitted O P) O P Ts) : ArgsVal O P Ts :=
  fun xs => (h xs).trans ⟨fun h => ⟨h, fun on => (off on).elim⟩, And.left⟩

theorem vals_cons {T : Ty} {Ts : List Ty} {v : Value} {vs : List Value}
    (h : CVals O P (T :: Ts) (v :: vs)) : CVal O P T v ∧ CVals O P Ts vs := by
  obtain ⟨h1, h2⟩ := h
  cases h1 with | cons h t =>
  simp only [PerL] at h2
  exact ⟨⟨h, fun on => (h2 on).1⟩, t, fun on => (h2 on).2⟩

theorem val_tuple {Ts : List Ty} {v : Value} (h : CVal O P (.TupleType Ts) v) :
    ∃ xs, v = .TupleV xs ∧ CVals O P Ts xs := by
  obtain ⟨xs, rfl, hx⟩ := tcv_tuple h.1
  refine ⟨xs, rfl, hx, fun on => ?_⟩
  obtain ⟨_, _, e1, e2, h⟩ := perT_tuple.1 (h.2 on)
  cases e1; cases e2; exact h

/-- The classes don't go by results: what the typing symbols of types with contracts say is known
for these classes only. -/
class NotByResults [br : ByResults] : Prop where
  off : ¬br.on

/-- Then the classes speak of all values of type-checked closures. -/
theorem CVal.off [NotByResults] {T : Ty} {v : Value} (h : TCV O P T v) : CVal O P T v :=
  ⟨h, fun on => (NotByResults.off on).elim⟩

theorem CVals.off [NotByResults] {Ts : List Ty} {vs : List Value} (h : TCVL O P Ts vs) :
    CVals O P Ts vs := ⟨h, fun on => (NotByResults.off on).elim⟩

theorem val_fo {T : Ty} (hT : FoTy P T) (hk : FoKeysB P T) {v : Value} (h : TCV O P T v) :
    CVal O P T v :=
  ⟨h, fun _ => perT_self_fo hT hk h⟩

theorem SelfT.val {T : Ty} {v : Value} (h : SelfT O P T v) : CVal O P T v :=
  ⟨h.1, fun on => h.2 on O world_self⟩

/-- They are the values of a class. -/
theorem CVal.selfT {T : Ty} {v : Value} (h : CVal O P T v) : SelfT O P T v := selfT_of_tcv h.1 h.2

theorem CVals.selfTs {Ts : List Ty} {vs : List Value} (h : CVals O P Ts vs) : SelfTs O P Ts vs :=
  ⟨h.1, fun on _ hW => world_on on hW ▸ h.2 on⟩

theorem csame_val {T : Ty} {a b : Value} (h : CSame O P T a b) : CVal O P T a ∧ CVal O P T b :=
  ⟨(csame_self h).1.val, (csame_self h).2.val⟩

theorem vals_iff_forall₂ : ∀ {Ts : List Ty} {xs : List Value},
    CVals O P Ts xs ↔ List.Forall₂ (fun x T => CVal O P T x) xs Ts
  | [], [] => ⟨fun _ => .nil, fun _ => ⟨.nil, fun _ => by simp only [PerL]⟩⟩
  | T :: Ts, x :: xs => by
    rw [List.forall₂_cons, ← vals_iff_forall₂ (Ts := Ts)]
    refine ⟨vals_cons, fun ⟨h, t⟩ => ⟨.cons h.1 t.1, fun on => ?_⟩⟩
    simp only [PerL]
    exact ⟨h.2 on, t.2 on⟩
  | [], _ :: _ => ⟨fun h => (by cases h.1), fun h => (by cases h)⟩
  | _ :: _, [] => ⟨fun h => (by cases h.1), fun h => (by cases h)⟩

/-- The fields of data. -/
theorem val_adt {s : Id} {tps : List Ty} {v : Value} (h : CVal O P (.ADTType s tps) v) :
    ∃ c xs Fs, v = .ADTV c tps xs ∧ ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
      CVals O P (erase_all Fs) xs ∧ (ByResults.on → perTy P (.ADTType s tps) = true) := by
  obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt h.1
  refine ⟨c, xs, Fs, rfl, hF, ⟨hx, fun on => ?_⟩, fun on => perT_perTy (h.2 on)⟩
  rcases (em (foI P (.ADTType s tps))).symm with hf | hf
  · obtain ⟨-, _, _, _, _, e, -, hF', h⟩ := (perT_adt hf).1 (h.2 on)
    simp only [Value.ADTV.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [hF] at hF'
    cases hF'
    exact perL_left h
  · exact perL_self_foI (foTys_all.1 (ctorTys_foTys hF hf.1)) (FoKeys.ctorTys hF hf.2)
      (perTy_fields (perT_perTy (h.2 on)) hf.1 hF) hx

omit br in
/-- The elements of an admitted set are distinct. -/
theorem set_dist {T t : Ty} {xs : List Value} (h : TCV O P (.SetType T) (.SetV t xs)) : Dist O P xs := by
  obtain ⟨_, _, e, -, -, d⟩ := tcva_set h
  cases e; exact d

/-- The elements of sets, whose types are first-order where the classes go by results. -/
theorem val_set {T : Ty} {v : Value} (h : CVal O P (.SetType T) v) :
    ∃ t xs, v = .SetV t xs ∧ (∀ x ∈ xs, CVal O P T x) ∧ storedOk T t xs = true ∧
      (ByResults.on → FoTy P T ∧ FoKeysB P T) := by
  obtain ⟨t, xs, rfl, hx, ho⟩ := tcv_set h.1
  have hfk : ByResults.on → perFo P (.SetType T) = true := fun on =>
    ((perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)).1 (h.2 on)).2.1
  have hfo : ByResults.on → FoTy P T := fun on => by
    have h := perFo_fo (hfk on)
    simpa only [FoTy, foTy] using h
  exact ⟨t, xs, rfl, fun x hm => ⟨hx x hm, fun on => perT_self_fo (hfo on)
    (FoKeysB.set (perFo_keysB (hfk on))) (hx x hm)⟩, ho,
    fun on => ⟨hfo on, FoKeysB.set (perFo_keysB (hfk on))⟩⟩

/-- The entries of maps, at a type of `perTy` where the classes go by results. -/
theorem val_map {K V : Ty} {v : Value} (h : CVal O P (.MapType K V) v) :
    ∃ k t xs d, v = .MapV k t xs d ∧
      (∀ k w, MapEntry.MapEntry k w ∈ xs → CVal O P K k ∧ CVal O P V w) ∧ CVal O P V d ∧
      (storedOk K k (map_keys xs) = true ∧ erase t = erase V) ∧
      (ByResults.on → perTy P (.MapType K V) = true) := by
  obtain ⟨k, t, xs, d, rfl, hx, hd, ho⟩ := tcv_map h.1
  have hp : ByResults.on → perTy P (.MapType K V) = true := fun on => (h.2 on).1
  have hK : ByResults.on → perFo P K = true := fun on => perFo_mapK (hp on)
  have hs : ByResults.on → PerS O P V d d ∧ ∀ e ∈ xs, PerS O P V (entryVal e) (entryVal e) :=
    fun on => by
      rcases (em (foI P (.MapType K V))).symm with hf | hf
      · exact perT_map_self hf (h.2 on)
      · have hV : FoTy P V := by have h := hf.1; simp only [foTy, Bool.and_eq_true] at h; exact h.2
        have hpV := perTy_mapV (hp on) hV
        exact ⟨perT_of_foI _ _ _ hV hf.2.mapV hpV hd hd rfl,
          fun ⟨k, w⟩ hm => perT_of_foI _ _ _ hV hf.2.mapV hpV (hx k w hm).2 (hx k w hm).2 rfl⟩
  exact ⟨k, t, xs, d, rfl, fun k w hm => ⟨⟨(hx k w hm).1, fun on => perT_self_fo (perFo_fo (hK on))
    (perFo_keysB (hK on)) (hx k w hm).1⟩,
    (hx k w hm).2, fun on => (hs on).2 _ hm⟩, ⟨hd, fun on => (hs on).1⟩, ho, hp⟩

/-- The first-order types, tuples of types of `ExtT`, types of functions to such types whose
parameters are of types that the semantics gives exactly the values that the classes speak of, and
datatypes without an equality of their own whose fields are of such types. The datatypes come as a
family `G` closed under fields: a field is of a datatype of `G`, which the values of the fields
reach by getting smaller, or of a type of `ExtT`. A datatype that comes back to itself through the
result of a function is not of `ExtT`: its extensional equality needn't be determined. -/
inductive ExtT (O : Oracle) (P : Program) : Ty → Prop where
  | fo {T : Ty} (h : FoTy P T) (hk : FoKeysB P T) : ExtT O P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, ExtT O P T) : ExtT O P (.TupleType Ts)
  | fn {Ts : List Ty} {U : Ty} (hTs : ArgsVal O P Ts) (hU : ExtT O P U) :
      ExtT O P (.FunctionType Ts U)
  | adt (G : Ty → Prop) {T : Ty} (hT : G T)
      (hG : ∀ {U : Ty}, G U → ∃ s tps, U = .ADTType s tps ∧ sortEq (pSs P) s = false)
      (hF : ∀ {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} {F : Ty}, G (.ADTType s tps) →
        ctorTys (pCs P) (pSs P) s tps c = some Fs → F ∈ erase_all Fs → ¬G F → ExtT O P F) :
      ExtT O P T

/-- Every value of the types `Ts` is one that the classes speak of. Where functions are total, the types
of functions are such: the values that the semantics gives them always have results, which not all
type-checked closures do. -/
def ArgsIn (O : Oracle) (P : Program) (Ts : List Ty) : Prop :=
  ∀ xs, O.have_types P (.Env [] []) xs Ts = true → CVals O P Ts xs

/-- As `ExtT`, of function types whose parameters are of types of `ArgsIn`: values of one class at such a
type are extensionally equal (`ext_of_csame`), but extensionally equal ones may differ at arguments that
the semantics doesn't type. -/
inductive ExtIn (O : Oracle) (P : Program) : Ty → Prop where
  | fo {T : Ty} (h : FoTy P T) (hk : FoKeys P T) : ExtIn O P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, ExtIn O P T) : ExtIn O P (.TupleType Ts)
  | fn {Ts : List Ty} {U : Ty} (hTs : ArgsIn O P Ts) (hU : ExtIn O P U) :
      ExtIn O P (.FunctionType Ts U)
  | adt (G : Ty → Prop) {T : Ty} (hT : G T)
      (hG : ∀ {U : Ty}, G U → ∃ s tps, U = .ADTType s tps ∧ sortEq (pSs P) s = false)
      (hF : ∀ {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} {F : Ty}, G (.ADTType s tps) →
        ctorTys (pCs P) (pSs P) s tps c = some Fs → F ∈ erase_all Fs → ¬G F → ExtIn O P F) :
      ExtIn O P T

theorem ExtT.extIn {T : Ty} (h : ExtT O P T) : ExtIn O P T := by
  induction h with
  | fo h hk => exact .fo h hk.keys
  | tuple _ ih => exact .tuple ih
  | fn hTs _ ih => exact .fn (fun xs h => (hTs xs).1 h) ih
  | adt G hT hG _ ih => exact .adt G hT hG ih

/-- The types at which the class of a value is that of its results (`csame_iff_sameRes`): the
first-order types, tuples of such types, types of functions of any arguments to such types, and
datatypes of such fields, as in `ExtT`. -/
inductive ResultTy (P : Program) : Ty → Prop where
  | fo {T : Ty} (h : FoTy P T) (hk : FoKeys P T) : ResultTy P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, ResultTy P T) : ResultTy P (.TupleType Ts)
  | fn {Ts : List Ty} {U : Ty} (hU : ResultTy P U) : ResultTy P (.FunctionType Ts U)
  | adt (G : Ty → Prop) {T : Ty} (hT : G T)
      (hG : ∀ {U : Ty}, G U → ∃ s tps, U = .ADTType s tps ∧ sortEq (pSs P) s = false)
      (hF : ∀ {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} {F : Ty}, G (.ADTType s tps) →
        ctorTys (pCs P) (pSs P) s tps c = some Fs → F ∈ erase_all Fs → ¬G F → ResultTy P F) :
      ResultTy P T

theorem ExtIn.resultTy {T : Ty} (h : ExtIn O P T) : ResultTy P T := by
  induction h with
  | fo h hk => exact .fo h hk
  | tuple _ ih => exact .tuple ih
  | fn _ _ ih => exact .fn ih
  | adt G hT hG _ ih => exact .adt G hT hG ih

/-! ## Relations at tuples and datatypes -/

omit br in
theorem relTs_map {R M : Ty → Value → Value → Prop} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, ∀ {a b}, R T a b → M T a b) → RelTs R Ts xs ys → RelTs M Ts xs ys
  | [], [], [], _, _ => trivial
  | T :: _, _ :: _, _ :: _, h, ht => ⟨h T (.head _) ht.1, relTs_map (fun T hT => h T (.tail _ hT)) ht.2⟩
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => h.elim

omit br in
/-- A relation of data field by field, `R`, gives another, `M`, at the datatypes of a family closed
under fields as that of `ExtT`, where it does at the types of the other fields. -/
theorem adt_pairs {G : Ty → Prop} {R M : Ty → Value → Value → Prop}
    (hG : ∀ {U : Ty}, G U → ∃ s tps, U = .ADTType s tps ∧ sortEq (pSs P) s = false)
    (hR : ∀ {s : Id} {tps : List Ty} {a b : Value}, sortEq (pSs P) s = false → R (.ADTType s tps) a b →
      ∃ c xs ys Fs, a = .ADTV c tps xs ∧ b = .ADTV c tps ys ∧
        ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ RelTs R (erase_all Fs) xs ys)
    (hM : ∀ {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} {xs ys : List Value},
      sortEq (pSs P) s = false → R (.ADTType s tps) (.ADTV c tps xs) (.ADTV c tps ys) →
      ctorTys (pCs P) (pSs P) s tps c = some Fs → RelTs M (erase_all Fs) xs ys →
        M (.ADTType s tps) (.ADTV c tps xs) (.ADTV c tps ys))
    (hF : ∀ {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} {F : Ty}, G (.ADTType s tps) →
      ctorTys (pCs P) (pSs P) s tps c = some Fs → F ∈ erase_all Fs → ¬G F → ∀ {a b}, R F a b → M F a b)
    {T : Ty} (hT : G T) {a b : Value} (h : R T a b) : M T a b := by
  suffices key : ∀ n U a b, sizeOf a < n → G U → R U a b → M U a b from
    key _ _ _ _ (Nat.lt_succ_self _) hT h
  intro n
  induction n with
  | zero => intro _ _ _ hs; omega
  | succ n ihn =>
  intro U a b hs hU h
  obtain ⟨s, tps, rfl, heq⟩ := hG hU
  obtain ⟨c, xs, ys, Fs, rfl, rfl, hFs, hl⟩ := hR heq h
  refine hM heq h hFs ?_
  simp only [Value.ADTV.sizeOf_spec] at hs
  have key : ∀ (Us : List Ty), (∀ F ∈ Us, F ∈ erase_all Fs) → ∀ {xs ys : List Value},
      (∀ x ∈ xs, sizeOf x < n) → RelTs R Us xs ys → RelTs M Us xs ys := by
    intro Us
    induction Us with
    | nil => intro _ xs ys _ h; cases xs <;> cases ys <;> first | exact trivial | exact h.elim
    | cons F Us ihl =>
      intro hm xs ys hs h
      cases xs <;> cases ys <;> try exact h.elim
      refine ⟨?_, ihl (fun F h => hm F (.tail _ h)) (fun x h => hs x (.tail _ h)) h.2⟩
      by_cases hg : G F
      · exact ihn _ _ _ (hs _ (.head _)) hg h.1
      · exact hF hU hFs (hm F (.head _)) hg h.1
  exact key _ (fun _ h => h) (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hl

/-! ## Values with the same results -/

/-- Values of type-checked closures with the same results: of one normal form at a first-order
type, position by position at a tuple type, field by field at a datatype, and at a type of functions,
with the same results at every arguments of type-checked closures, or none. -/
inductive SameRes (O : Oracle) (P : Program) : Ty → Value → Value → Prop where
  | fo {T : Ty} {a b : Value} (hT : FoTy P T) (hk : FoKeys P T) (ha : TCV O P T a)
      (hb : TCV O P T b) (h : canonD a = canonD b) : SameRes O P T a b
  | nil : SameRes O P (.TupleType []) (.TupleV []) (.TupleV [])
  | cons {T : Ty} {Ts : List Ty} {a b : Value} {as bs : List Value} (h : SameRes O P T a b)
      (t : SameRes O P (.TupleType Ts) (.TupleV as) (.TupleV bs)) :
      SameRes O P (.TupleType (T :: Ts)) (.TupleV (a :: as)) (.TupleV (b :: bs))
  | fn {Ts : List Ty} {U : Ty} {f g : Value} (hU : ResultTy P U) (hf : TCV O P (.FunctionType Ts U) f)
      (hg : TCV O P (.FunctionType Ts U) g)
      (h1 : ∀ xs a, TCVL O P Ts xs → Has O P f xs a → ∃ b, Has O P g xs b)
      (h2 : ∀ xs b, TCVL O P Ts xs → Has O P g xs b → ∃ a, Has O P f xs a)
      (h : ∀ xs a b, TCVL O P Ts xs → Has O P f xs a → Has O P g xs b → SameRes O P U a b) :
      SameRes O P (.FunctionType Ts U) f g
  | adt {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} {xs ys : List Value}
      (heq : sortEq (pSs P) s = false) (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
      (h : SameRes O P (.TupleType (erase_all Fs)) (.TupleV xs) (.TupleV ys)) :
      SameRes O P (.ADTType s tps) (.ADTV c tps xs) (.ADTV c tps ys)

omit br in
theorem sameRes_tuple : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (SameRes O P) Ts xs ys →
    SameRes O P (.TupleType Ts) (.TupleV xs) (.TupleV ys)
  | [], [], [], _ => .nil
  | _ :: _, _ :: _, _ :: _, h => .cons h.1 (sameRes_tuple h.2)
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

omit br in
theorem SameRes.symm {T : Ty} {a b : Value} (h : SameRes O P T a b) : SameRes O P T b a := by
  induction h with
  | fo hT hk ha hb h => exact .fo hT hk hb ha h.symm
  | nil => exact .nil
  | cons _ _ h t => exact .cons h t
  | fn hU hf hg h1 h2 _ ih => exact .fn hU hg hf h2 h1 fun xs a b hx ha hb => ih xs b a hx hb ha
  | adt heq hF _ ih => exact .adt heq hF ih

omit br in
theorem SameRes.tcv {T : Ty} {a b : Value} (h : SameRes O P T a b) : TCV O P T a ∧ TCV O P T b := by
  induction h with
  | fo hT _ ha hb h => exact ⟨ha, hb⟩
  | nil => exact ⟨.tuple .nil, .tuple .nil⟩
  | cons _ _ h t =>
    obtain ⟨_, e, h1⟩ := tcv_tuple t.1
    cases e
    obtain ⟨_, e, h2⟩ := tcv_tuple t.2
    cases e
    exact ⟨.tuple (.cons h.1 h1), .tuple (.cons h.2 h2)⟩
  | fn _ hf hg => exact ⟨hf, hg⟩
  | adt heq hF _ ih =>
    obtain ⟨_, e, h1⟩ := tcv_tuple ih.1
    cases e
    obtain ⟨_, e, h2⟩ := tcv_tuple ih.2
    cases e
    exact ⟨.adt hF h1 (by simp [heq]) rfl, .adt hF h2 (by simp [heq]) rfl⟩

/-- Function values with the same results, as a leaf relation. -/
def sameResLeaf (O : Oracle) (P : Program) : LeafRel :=
  askLeaf (.admitted O P) P fun Ts U b c => SameRes O P (.FunctionType Ts U) b c

instance [KeepsAdmitted O P] : Takes (.admitted O P) P (some (sameResLeaf O P)) :=
  inferInstanceAs (Takes _ P (some (askLeaf (.admitted O P) P _)))

omit br in
theorem trq_sameResLeaf {T : Ty} {a b : Value} (h : TRq (· = O) P (some (sameResLeaf O P)) T a b) :
    TCW O P T a ∧ TCW O P T b :=
  trq_tcv h ⟨_, rfl, fun _ _ _ _ h => ⟨h.tcv.1.weak, h.tcv.2.weak⟩⟩

section
variable (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')

omit br in
/-- A value related to one with the results of another is related to that one. -/
theorem trq_sameRes {T : Ty} {b c : Value} (h : SameRes O P T b c) : ∀ {a : Value},
    TRq (· = O) P (some (sameResLeaf O P)) T a b → TRq (· = O) P (some (sameResLeaf O P)) T a c := by
  induction h with
  | fo hT hk hb hc he =>
    intro a h
    exact .perm hT hk (tr_valTy h) (tcv_valTy hc) ((tr_fo h hT).trans he)
  | nil => exact fun h => h
  | cons _ _ ih ihs =>
    intro a h
    obtain ⟨_, _, rfl, e, hl⟩ := tr_tuple_cases h
    cases e
    cases hl with | cons h t =>
    obtain ⟨_, _, e1, e2, t⟩ := tr_tuple_cases (ihs (.tuple t))
    cases e1; cases e2
    exact .tuple (.cons (ih h) t)
  | fn hU hf hg h1 h2 h3 _ =>
    intro a h
    exact .comp (hs := trivial) h (.fn hU hf hg h1 h2 h3) (tcv_closure (trq_sameResLeaf h).1) (tcv_closure hg)
  | @adt s tps c Fs xs ys heq hF _ ih =>
    intro a h
    obtain ⟨d, t, zs, ws, Fs', rfl, e, hFs, hl, -⟩ := tr_adt_cases h
    simp only [Value.ADTV.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rw [hF] at hFs
    cases hFs
    obtain ⟨_, _, e1, e2, t⟩ := tr_tuple_cases (ih (.tuple hl))
    cases e1; cases e2
    exact .adt hF t (by simp [heq]) rfl

variable [KeepsAdmitted O P]

include hO in
omit br in
/-- Function values with the same results give related results at related arguments. -/
theorem sameResLeaf_ok : LeafOk (· = O) P (some (sameResLeaf O P)) := by
  rintro L hL
  cases hL
  refine ⟨trivial, askLeaf_keeps (Ws := (· = O)) (by
    rintro _ rfl; exact ⟨hO.toSoundRest, callMono_of_sound hO, inferInstance⟩), ?_⟩
  rintro Ts U b c hbc xs ys hxy hy W hW n r hr
  cases hW
  have hy := leafAsksL_ask.1 hy
  cases hbc with
  | fo h _ => simp [FoTy, foTy] at h
  | fn _ hb hc h1 h2 h3 =>
    obtain ⟨r', hr'⟩ := h1 ys r hy ⟨n, hr⟩
    have hrr := h3 ys r r' hy ⟨n, hr⟩ hr'
    obtain ⟨N, hN⟩ := hr'
    exact ⟨N, r', fun m hm => (apply_mono_all hO hm c ys).ok hN, fun a ha => trq_sameRes hrr ha⟩

include hO hTW in
/-- The results of a function value that the classes speak of are such values. -/
theorem has_val {Ts : List Ty} {U : Ty} {f : Value} (hf : CVal O P (.FunctionType Ts U) f)
    {xs : List Value} (hx : CVals O P Ts xs) {a : Value} (ha : Has O P f xs a) : CVal O P U a := by
  obtain ⟨n, ha⟩ := ha
  exact SelfT.val (results_self (worlds_world hO hTW) hf.selfT hx.selfTs ha)

omit br in
include hO hTW in
theorem has_tcv {Ts : List Ty} {U : Ty} {f : Value} (hf : TCV O P (.FunctionType Ts U) f)
    {xs : List Value} (hx : TCVL O P Ts xs) {a : Value} (ha : Has O P f xs a) : TCV O P U a :=
  (has_val (br := ⟨false, [], []⟩) hO hTW ⟨hf, fun h => by cases h⟩ ⟨hx, fun h => by cases h⟩ ha).1

omit br [KeepsAdmitted O P] in
theorem relTs_trq {l : Leaf} : ∀ {Ts : List Ty} {xs ys : List Value}, TCVL O P Ts xs → TCVL O P Ts ys →
    TRLq (· = O) P l Ts xs ys → TRLq (· = O) P l Ts ys xs →
    RelTs (fun T a b => TCV O P T a ∧ TCV O P T b ∧ TRq (· = O) P l T a b ∧ TRq (· = O) P l T b a) Ts xs ys
  | [], _, _, .nil, .nil, _, _ => trivial
  | _ :: _, _, _, .cons h1 t1, .cons h2 t2, .cons h t, .cons h' t' =>
    ⟨⟨h1, h2, h, h'⟩, relTs_trq t1 t2 t t'⟩

include hO hTW in
omit br in
/-- Values related both ways with the leaf relation of the same results have the same results. -/
theorem sameRes_of_trq {T : Ty} (hT : ResultTy P T) : ∀ {a b : Value}, TCV O P T a ∧ TCV O P T b ∧
    TRq (· = O) P (some (sameResLeaf O P)) T a b ∧ TRq (· = O) P (some (sameResLeaf O P)) T b a →
      SameRes O P T a b := by
  have hR := runs_of_sound (P := P) hO hTW
  have hl := sameResLeaf_ok (P := P) hO
  induction hT with
  | fo hT hk => exact fun ⟨ha, hb, h, _⟩ => .fo hT hk ha hb (tr_fo h hT)
  | @tuple Ts hTs ih =>
    rintro a b ⟨ha, hb, h0, h0'⟩
    obtain ⟨xs, ys, rfl, rfl, h⟩ := tr_tuple_cases h0
    obtain ⟨_, _, e1, e2, h'⟩ := tr_tuple_cases h0'
    cases e1; cases e2
    obtain ⟨_, e1, hx⟩ := tcv_tuple ha
    obtain ⟨_, e2, hy⟩ := tcv_tuple hb
    cases e1; cases e2
    exact sameRes_tuple (relTs_map ih (relTs_trq hx hy h h'))
  | @fn Ts U hU ih =>
    rintro f g ⟨hf, hg, h, h'⟩
    refine .fn hU hf hg (fun xs a hx ⟨n, ha⟩ => ?_) (fun xs b hx ⟨n, hb⟩ => ?_) fun xs a b hx ha hb => ?_
    · have hxl := leafAsksL_ask (rel := (sameResLeaf O P).rel) |>.2 hx
      obtain ⟨m, r, hr, -⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl h (tcvl_tr hx) hxl hxl ha
      exact ⟨r, m, hr⟩
    · have hxl := leafAsksL_ask (rel := (sameResLeaf O P).rel) |>.2 hx
      obtain ⟨m, r, hr, -⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl h' (tcvl_tr hx) hxl hxl hb
      exact ⟨r, m, hr⟩
    · have hxl := leafAsksL_ask (rel := (sameResLeaf O P).rel) |>.2 hx
      have hta := has_tcv hO hTW hf hx ha
      have htb := has_tcv hO hTW hg hx hb
      obtain ⟨n, ha⟩ := ha
      obtain ⟨m, hb⟩ := hb
      obtain ⟨_, r, hr, hab⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl h (tcvl_tr hx) hxl hxl ha
      obtain ⟨_, a', ha', hba⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl h' (tcvl_tr hx) hxl hxl hb
      cases hR.uniq ha ha'
      cases hR.uniq hb hr
      exact ih ⟨hta, htb, hab, hba⟩
  | adt G hT hG _ ih =>
    refine fun {_ _} h => adt_pairs (M := SameRes O P) (R := fun T a b => TCV O P T a ∧ TCV O P T b ∧
      TRq (· = O) P (some (sameResLeaf O P)) T a b ∧ TRq (· = O) P (some (sameResLeaf O P)) T b a)
      hG ?_ (fun heq _ hF hl => .adt heq hF (sameRes_tuple hl)) ih hT h
    rintro s tps a b heq ⟨ha, hb, h, h'⟩
    obtain ⟨c, t, xs, ys, Fs, rfl, rfl, hFs, hl, -⟩ := tr_adt_cases h
    obtain ⟨_, _, _, _, Fs', e1, e2, hFs', hl', -⟩ := tr_adt_cases h'
    cases e1; cases e2
    rw [hFs] at hFs'
    cases hFs'
    obtain ⟨_, _, _, e1, hF1, hx⟩ := tcv_adt ha
    obtain ⟨_, _, _, e2, hF2, hy⟩ := tcv_adt hb
    cases e1; cases e2
    rw [hFs] at hF1 hF2
    cases hF1; cases hF2
    exact ⟨_, _, _, _, rfl, rfl, hFs, relTs_trq hx hy hl hl'⟩

include hO hTW in
/-- Values of one class have the same results. -/
theorem sameRes_of_csame (off : ¬ByResults.on) {T : Ty} (hT : ResultTy P T) : ∀ {a b : Value},
    CSame O P T a b → SameRes O P T a b := by
  induction hT with
  | fo hT hk =>
    intro a b hc
    exact .fo hT hk (csame_self hc).1.1 (csame_self hc).2.1 (csame_fo hT hc)
  | @tuple Ts hTs ih =>
    intro a b hc
    obtain ⟨xs, ys, rfl, rfl, h⟩ := csame_tuple_inv hc
    exact sameRes_tuple (relTs_map ih h)
  | @fn Ts U hU ih =>
    intro f g hc
    have self : ∀ {xs}, TCVL O P Ts xs → SelfTs O P Ts xs := fun h => ⟨h, fun on => (off on).elim⟩
    refine .fn hU (csame_self hc).1.1 (csame_self hc).2.1 (fun xs a hx ⟨n, ha⟩ => ?_)
      (fun xs b hx ⟨n, hb⟩ => ?_) fun xs a b hx ⟨n, ha⟩ ⟨m, hb⟩ => ?_
    · obtain ⟨m, r, hr, -⟩ := (csame_apply_fun hO hTW (self hx) hc).1 n a ha
      exact ⟨r, m, hr⟩
    · obtain ⟨m, r, hr, -⟩ := (csame_apply_fun hO hTW (self hx) hc).2 n b hb
      exact ⟨r, m, hr⟩
    · obtain ⟨m', r, hr, hab⟩ := (csame_apply_fun hO hTW (self hx) hc).1 n a ha
      cases (runs_of_sound (P := P) hO hTW).uniq hb hr
      exact ih hab
  | adt G hT hG _ ih =>
    exact fun h => adt_pairs (R := CSame O P) (M := SameRes O P) hG (fun _ h => csame_adt_inv h)
      (fun heq _ hF hl => .adt heq hF (sameRes_tuple hl)) ih hT h

include hO hTW in
omit br in
/-- The leaf relation of the same results relates values both ways. -/
theorem sameResLeaf_symm : LeafSymm (· = O) P (some (sameResLeaf O P)) := fun _ _ _ h =>
  trq_symm_of h (fun L hL => by
    cases hL
    refine ⟨fun Ts U a b c hab hba hbc => ?_, fun hs => absurd trivial hs⟩
    have hT : ResultTy P (.FunctionType Ts U) := by
      cases hbc with
      | fo h _ => simp [FoTy, foTy] at h
      | fn hU => exact .fn hU
    have ha := (trq_fn_asks (fun h => h.tcv) hab rfl rfl).1
    exact trq_sameRes (sameRes_of_trq hO hTW hT ⟨hbc.tcv.1, ha, hba, hab⟩)
      (trq_sameRes hbc.symm (tcv_tr hbc.tcv.2)))

include hO hTW in
/-- Where the program compares functions by their values, and the classes don't go by results, values of
type-checked closures are of one class exactly when they have the same results. -/
theorem csame_iff_sameRes (hE : IsExt P) (off : ¬ByResults.on) {T : Ty} (hT : ResultTy P T)
    {a b : Value} : CSame O P T a b ↔ SameRes O P T a b :=
  ⟨sameRes_of_csame hO hTW off hT, fun h => .step (cstep_ext hE ⟨h.tcv.1, fun on => (off on).elim⟩
    ⟨h.tcv.2, fun on => (off on).elim⟩
    (.tr _ (leafOks_one (sameResLeaf_ok hO) (sameResLeaf_symm hO hTW)) (trq_sameRes h (tcv_tr h.tcv.1))
      (trq_sameRes h.symm (tcv_tr h.tcv.2))))⟩

include hO hTW in
/-- A type-checked function value with the results of another at every argument is of its class. -/
theorem csame_of_results (hE : IsExt P) {T : Ty} (hT : ResultTy P T) {f g : Value} (hf : CVal O P T f)
    (hg : CVal O P T g) (hfc : ∃ ps b e, f = .ClosureV ps b e)
    (h : ∀ xs a, Has O P g xs a ↔ Has O P f xs a) : CSame O P T g f := by
  cases hT with
  | fo hT _ =>
    obtain ⟨ps, b, e, rfl⟩ := hfc
    exact absurd (fo_no_closure hT (tcv_valTy hf.1)) (by simp [contains_function])
  | tuple _ =>
    obtain ⟨ps, b, e, rfl⟩ := hfc
    obtain ⟨_, h, -⟩ := tcv_tuple hf.1
    cases h
  | adt G hT hG =>
    obtain ⟨_, _, rfl, -⟩ := hG hT
    obtain ⟨ps, b, e, rfl⟩ := hfc
    obtain ⟨_, _, _, h, -⟩ := tcv_adt hf.1
    cases h
  | @fn Ts U hU =>
    by_cases on : ByResults.on
    · refine (csame_iff_per on hO hTW).2 ?_
      have hg' := perT_fn (hg.2 on)
      refine perT_fn_intro (perT_perTy (hg.2 on)) hg'.1 (perT_fn (hf.2 on)).1 fun xs ys hxy => ?_
      obtain ⟨h0, h1, h2⟩ := hg'.2.2 xs ys hxy
      refine ⟨h0, fun n r hr => ?_, fun m r hr => ?_⟩
      · obtain ⟨m, s, hs, hrs⟩ := h1 n r hr
        obtain ⟨m', hs'⟩ := (h ys s).1 ⟨m, hs⟩
        exact ⟨m', s, hs', hrs⟩
      · obtain ⟨m', hr'⟩ := (h ys r).2 ⟨m, hr⟩
        exact h2 m' r hr'
    · rw [csame_iff_sameRes hO hTW hE on (.fn hU)]
      refine .fn hU hg.1 hf.1 (fun xs a _ ha => ⟨a, (h xs a).1 ha⟩) (fun xs a _ ha => ⟨a, (h xs a).2 ha⟩) ?_
      rintro xs a b hx ha ⟨m, hb⟩
      obtain ⟨n, ha'⟩ := (h xs a).1 ha
      cases (runs_of_sound (P := P) hO hTW).uniq ha' hb
      exact sameRes_of_csame hO hTW on hU (.step (stepW_self
        ⟨has_tcv hO hTW hf.1 hx ⟨n, ha'⟩, fun on' => (on on').elim⟩))

end

/-! ## Extensional equality -/

section
variable (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent) (hE : IsExt P)
include hO hE hEC

omit br in
/-- Extensional equality of function values of type-checked closures compares their results at the
arguments that the semantics types. -/
theorem ext_fn_typed {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : TCV O P (.FunctionType Ts U) f) (hg : TCV O P (.FunctionType Ts U) g) :
    O.ext_equal P f g = true ↔ ∀ xs, O.have_types P (.Env [] []) xs Ts = true →
      ((∀ a, ¬Has O P f xs a) ∧ ∀ a, ¬Has O P g xs a) ∨
      ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ O.ext_equal P a c = true := by
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure hf
  obtain ⟨qs, c, e', rfl⟩ := tcv_closure hg
  rw [ext_equal_closure hO hE (hEC P _ _), tcv_params hO.toSoundRest hf]

/-- `ext_fn_typed`, where the parameters are of types that the semantics gives exactly the values
that the classes speak of. -/
theorem ext_fn {Ts : List Ty} {U : Ty} (hTs : ArgsVal O P Ts) {f g : Value}
    (hf : TCV O P (.FunctionType Ts U) f) (hg : TCV O P (.FunctionType Ts U) g) :
    O.ext_equal P f g = true ↔ ∀ xs, CVals O P Ts xs →
      ((∀ a, ¬Has O P f xs a) ∧ ∀ a, ¬Has O P g xs a) ∨
      ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ O.ext_equal P a c = true := by
  rw [ext_fn_typed hO hEC hE hf hg]
  exact forall_congr' fun xs => imp_congr_left (hTs xs)

/-- Extensionally equal values that the classes speak of. -/
def ExtVals (O : Oracle) (P : Program) (T : Ty) (a b : Value) : Prop :=
  CVal O P T a ∧ CVal O P T b ∧ O.ext_equal P a b = true

omit hO hEC hE in
theorem relTs_ext : ∀ {Ts : List Ty} {xs ys : List Value}, CVals O P Ts xs → CVals O P Ts ys →
    all_ext_equal O P xs ys = true → RelTs (ExtVals O P) Ts xs ys
  | [], [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, hx, hy, h =>
    ⟨⟨(vals_cons hx).1, (vals_cons hy).1, (all_ext_cons.1 h).1⟩,
      relTs_ext (vals_cons hx).2 (vals_cons hy).2 (all_ext_cons.1 h).2⟩
  | [], _ :: _, _, h, _, _ | [], _, _ :: _, _, h, _ | _ :: _, [], _, h, _, _ | _ :: _, _, [], _, h, _ => by
    cases h.1

omit hO hEC hE in
omit br in
theorem all_ext_of_relTs : ∀ {Ts : List Ty} {xs ys : List Value},
    RelTs (fun _ a b => O.ext_equal P a b = true) Ts xs ys → all_ext_equal O P xs ys = true
  | [], [], [], _ => by simp only [all_ext_equal]
  | _ :: _, _ :: _, _ :: _, h => all_ext_cons.2 ⟨h.1, all_ext_of_relTs h.2⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

omit hO hE in
theorem extVals_tuple {Ts : List Ty} {a b : Value} (h : ExtVals O P (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelTs (ExtVals O P) Ts xs ys := by
  obtain ⟨ha, hb, he⟩ := h
  obtain ⟨xs, rfl, hx⟩ := val_tuple ha
  obtain ⟨ys, rfl, hy⟩ := val_tuple hb
  rw [ext_tuple hEC] at he
  exact ⟨xs, ys, rfl, rfl, relTs_ext hx hy he⟩

omit hO hE in
theorem extVals_adt {s : Id} {tps : List Ty} {a b : Value} (heq : sortEq (pSs P) s = false)
    (h : ExtVals O P (.ADTType s tps) a b) : ∃ c xs ys Fs, a = .ADTV c tps xs ∧ b = .ADTV c tps ys ∧
      ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ RelTs (ExtVals O P) (erase_all Fs) xs ys := by
  obtain ⟨ha, hb, he⟩ := h
  obtain ⟨c, xs, Fs, rfl, hFs, hx, -⟩ := val_adt ha
  obtain ⟨c', ys, Fs', rfl, hFs', hy, -⟩ := val_adt hb
  rw [ext_adt hEC (sort_equality_none_of_cmp hFs heq)] at he
  obtain ⟨rfl, he⟩ := he
  rw [hFs] at hFs'
  cases hFs'
  exact ⟨_, xs, ys, Fs, rfl, rfl, hFs, relTs_ext hx hy he⟩

variable [KeepsAdmitted O P]

include hTW in
/-- Extensional equality is symmetric. -/
theorem ext_symm {T : Ty} (hT : ExtIn O P T) {a b : Value} (ha : CVal O P T a) (hb : CVal O P T b)
    (h : O.ext_equal P a b = true) : O.ext_equal P b a = true := by
  suffices key : ∀ {a b}, ExtVals O P T a b → O.ext_equal P b a = true from key ⟨ha, hb, h⟩
  clear ha hb h
  have flip : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (fun _ a b => O.ext_equal P b a = true) Ts xs ys →
      all_ext_equal O P ys xs = true := by
    intro Ts
    induction Ts with
    | nil =>
      intro xs ys h
      cases xs <;> cases ys <;> first | (simp only [all_ext_equal]; done) | exact h.elim
    | cons T Ts ih =>
      intro xs ys h
      cases xs <;> cases ys <;> try exact h.elim
      exact all_ext_cons.2 ⟨h.1, ih h.2⟩
  induction hT with
  | fo hT hk =>
    rintro a b ⟨ha, hb, he⟩
    exact (ext_fo hO hEC hT hk hb.1 ha.1).2 ((ext_fo hO hEC hT hk ha.1 hb.1).1 he).symm
  | tuple _ ih =>
    intro a b h
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := extVals_tuple hEC h
    rw [ext_tuple hEC]
    exact flip (relTs_map ih hl)
  | @fn Ts U hTs _ ih =>
    rintro f g ⟨hf, hg, he⟩
    rw [ext_fn_typed hO hEC hE hf.1 hg.1] at he
    rw [ext_fn_typed hO hEC hE hg.1 hf.1]
    intro xs hxt
    have hx := hTs xs hxt
    rcases he xs hxt with h | ⟨a, c, ha, hc, h⟩
    · exact .inl h.symm
    · exact .inr ⟨c, a, hc, ha, ih ⟨has_val hO hTW hf hx ha, has_val hO hTW hg hx hc, h⟩⟩
  | adt G hT hG _ ih =>
    exact fun h => adt_pairs (R := ExtVals O P) (M := fun _ a b => O.ext_equal P b a = true) hG
      (fun heq h => extVals_adt hEC heq h)
      (fun heq _ hF hl => (ext_adt hEC (sort_equality_none_of_cmp hF heq)).2 ⟨rfl, flip hl⟩) ih hT h

include hTW in
/-- Values of one class are extensionally equal. -/
theorem ext_of_csame {T : Ty} (hT : ExtIn O P T) : ∀ {a b : Value}, CSame O P T a b →
    O.ext_equal P a b = true := by
  induction hT with
  | fo hT hk =>
    intro a b hc
    exact (ext_fo hO hEC hT hk (csame_self hc).1.1 (csame_self hc).2.1).2 (csame_fo hT hc)
  | tuple _ ih =>
    intro a b hc
    obtain ⟨xs, ys, rfl, rfl, h⟩ := csame_tuple_inv hc
    rw [ext_tuple hEC]
    exact all_ext_of_relTs (relTs_map ih h)
  | @fn Ts U hTs _ ih =>
    intro f g hc
    rw [ext_fn_typed hO hEC hE (csame_self hc).1.1 (csame_self hc).2.1]
    intro xs hxt
    obtain ⟨h1, h2⟩ := csame_apply_fun hO hTW (hTs xs hxt).selfTs hc
    by_cases hx : ∃ a, Has O P f xs a
    · obtain ⟨a, n, ha⟩ := hx
      obtain ⟨m, r, hr, hab⟩ := h1 n a ha
      exact .inr ⟨a, r, ⟨n, ha⟩, ⟨m, hr⟩, ih hab⟩
    · exact .inl ⟨fun a ha => hx ⟨a, ha⟩, fun r ⟨n, hr⟩ =>
        let ⟨m, a, ha, _⟩ := h2 n r hr; hx ⟨a, m, ha⟩⟩
  | adt G hT hG _ ih =>
    exact fun h => adt_pairs (R := CSame O P) (M := fun _ a b => O.ext_equal P a b = true) hG
      (fun _ h => csame_adt_inv h)
      (fun heq _ hF hl => (ext_adt hEC (sort_equality_none_of_cmp hF heq)).2 ⟨rfl, all_ext_of_relTs hl⟩)
      ih hT h

include hTW in
/-- Values of type-checked closures that are extensionally equal have the same results, where the
semantics types only values of type-checked closures at the types of the arguments. -/
theorem sameRes_of_ext (off : ¬ByResults.on) {T : Ty} (hT : ExtT O P T) : ∀ {a b : Value},
    ExtVals O P T a b → SameRes O P T a b := by
  induction hT with
  | fo hT hk => exact fun ⟨ha, hb, he⟩ => .fo hT hk.keys ha.1 hb.1 ((ext_fo hO hEC hT hk.keys ha.1 hb.1).1 he)
  | tuple _ ih =>
    intro a b h
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := extVals_tuple hEC h
    exact sameRes_tuple (relTs_map ih hl)
  | @fn Ts U hTs hU ih =>
    rintro f g ⟨hf, hg, he⟩
    rw [ext_fn hO hEC hE hTs hf.1 hg.1] at he
    replace he := fun xs (hx : TCVL O P Ts xs) => he xs ⟨hx, fun on => (off on).elim⟩
    refine .fn hU.extIn.resultTy hf.1 hg.1 (fun xs a hx ha => ?_) (fun xs b hx hb => ?_)
      fun xs a b hx ha hb => ?_
    all_goals rcases he xs hx with h | ⟨a', b', ha', hb', h⟩
    · exact absurd ha (h.1 a)
    · exact ⟨b', hb'⟩
    · exact absurd hb (h.2 b)
    · exact ⟨a', ha'⟩
    · exact absurd ha (h.1 a)
    · have hx : CVals O P Ts xs := ⟨hx, fun on => (off on).elim⟩
      have ta := has_val hO hTW hf hx ha
      have tb := has_val hO hTW hg hx hb
      obtain ⟨n, ha⟩ := ha
      obtain ⟨m, hb⟩ := hb
      obtain ⟨n', ha'⟩ := ha'
      obtain ⟨m', hb'⟩ := hb'
      cases (runs_of_sound (P := P) hO hTW).uniq ha ha'
      cases (runs_of_sound (P := P) hO hTW).uniq hb hb'
      exact ih ⟨ta, tb, h⟩
  | adt G hT hG _ ih =>
    exact fun h => adt_pairs (R := ExtVals O P) (M := SameRes O P) hG (fun heq h => extVals_adt hEC heq h)
      (fun heq _ hF hl => .adt heq hF (sameRes_tuple hl)) ih hT h

include hTW in
/-- Where the classes go by results, extensionally equal values are the same as functions. -/
theorem per_of_ext (on : ByResults.on) {T : Ty} (hT : ExtT O P T) : ∀ {a b : Value},
    ExtVals O P T a b → PerS O P T a b := by
  have perL : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (PerS O P) Ts xs ys →
      PerL (fnSpec O P) Ts xs ys := by
    intro Ts
    induction Ts with
    | nil =>
      intro xs ys h
      cases xs <;> cases ys <;> first | (simp only [PerL]; done) | exact h.elim
    | cons T Ts ih =>
      intro xs ys h
      cases xs <;> cases ys <;> try exact h.elim
      simp only [PerL]
      exact ⟨h.1, ih h.2⟩
  induction hT with
  | fo hT hk =>
    rintro a b ⟨ha, hb, he⟩
    exact perT_of_fo _ _ _ hT hk ha.1 hb.1 ((ext_fo hO hEC hT hk.keys ha.1 hb.1).1 he)
  | tuple _ ih =>
    intro a b h
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := extVals_tuple hEC h
    exact perT_tuple.2 ⟨xs, ys, rfl, rfl, perL (relTs_map ih hl)⟩
  | @fn Ts U hTs _ ih =>
    rintro f g ⟨hf, hg, he⟩
    rw [ext_fn hO hEC hE hTs hf.1 hg.1] at he
    have hf' := perT_fn (hf.2 on)
    have hg' := perT_fn (hg.2 on)
    refine perT_fn_intro (perT_perTy (hf.2 on)) hf'.1 hg'.1
      fun xs ys hxy => (hf'.2.2 xs ys hxy).trans (perT_trans U) ?_
    have hy : CVals O P Ts ys := ⟨perL_tcvl (perL_symm hxy), fun _ => perL_right hxy⟩
    refine ⟨(hf'.2.2 ys ys (perL_right hxy)).1, fun n r hr => ?_, fun m r hr => ?_⟩ <;>
      rcases he ys hy with h | ⟨a, c, ha, hc, h⟩
    · exact absurd ⟨n, hr⟩ (h.1 r)
    · have hp := ih ⟨has_val hO hTW hf hy ha, has_val hO hTW hg hy hc, h⟩
      obtain ⟨_, ha⟩ := ha
      obtain ⟨m, hc⟩ := hc
      cases apply_ok_unique hO hr ha
      exact ⟨m, c, hc, hp⟩
    · exact absurd ⟨m, hr⟩ (h.2 r)
    · have hp := ih ⟨has_val hO hTW hf hy ha, has_val hO hTW hg hy hc, h⟩
      obtain ⟨n, ha⟩ := ha
      obtain ⟨_, hc⟩ := hc
      cases apply_ok_unique hO hr hc
      exact ⟨n, a, ha, hp⟩
  | adt G hT hG _ ih =>
    exact fun h => adt_pairs (R := ExtVals O P) (M := PerS O P) hG (fun heq h => extVals_adt hEC heq h)
      (fun _ h hF hl => perT_adt_intro (perT_perTy (h.1.2 on)) hF h.1.1 (perL hl)) ih hT h

include hTW in
/-- Where the program compares functions by their values, values that the classes speak of are
extensionally equal exactly when they are of one class. -/
theorem ext_iff_csame {T : Ty} (hT : ExtT O P T) {a b : Value} (ha : CVal O P T a)
    (hb : CVal O P T b) : O.ext_equal P a b = true ↔ CSame O P T a b := by
  refine ⟨fun h => ?_, ext_of_csame hO hTW hEC hE hT.extIn⟩
  by_cases on : ByResults.on
  · exact (csame_iff_per on hO hTW).2 (per_of_ext hO hTW hEC hE on hT ⟨ha, hb, h⟩)
  · exact (csame_iff_sameRes hO hTW hE on hT.extIn.resultTy).2
      (sameRes_of_ext hO hTW hEC hE on hT ⟨ha, hb, h⟩)

end

end Inox.Joined
