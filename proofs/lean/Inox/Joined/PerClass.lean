/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ByResults
public import Inox.Joined.ChainRuns
public import Inox.Joined.Per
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
# Classes of functions by their results

Where functions are total and take functions, the classes of the codes relate functions by their
results (`PerT`), if `ByResults` says so: a function value that Inox gives such a type needn't take
arguments that Inox doesn't type to results. The steps of the other classes, the typed relation
both ways and equivalence, are steps of these ones between values that are related to themselves
(`per_of_both`, `per_of_ev`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

/-- Whether the functions of the program are total. -/
def TotalFns : Program → Prop
  | .Program _ _ _ _ _ ft => ft = .TotalFunctions

/-- The values of types of functions that Inox gives: the admitted ones, total where functions
are. Only the types of `perTy` have any, whose parts are all types that `PerT` tells the values of. -/
def fnSpec (O : Oracle) (P : Program) : FnSpec O P where
  tot := TotalFns P
  adm T v := erase T = T ∧ perTy P T = true ∧ admitted O P T v = true ∧ TCV O P T v
  tcv h := h.2.2.2

/-- Values of a type that are the same as functions. -/
abbrev PerS (O : Oracle) (P : Program) : Ty → Value → Value → Prop := PerT (fnSpec O P)

variable {S : FnSpec O P}

/-! ## What the relation gives -/

theorem perL_tcvl_of {Ts : List Ty} (h : ∀ T ∈ Ts, ∀ a b, PerT S T a b → TCV O P T a) :
    ∀ xs ys, PerL S Ts xs ys → TCVL O P Ts xs := by
  induction Ts with
  | nil => intro xs ys hl; cases xs <;> cases ys <;> simp only [PerL] at hl; exact .nil
  | cons T Ts ih =>
    intro xs ys hl
    cases xs <;> cases ys <;> simp only [PerL] at hl
    exact .cons (h T (.head _) _ _ hl.1) (ih (fun U hU => h U (.tail _ hU)) _ _ hl.2)

/-- Related values are of type-checked closures. -/
theorem perT_tcv : ∀ (T : Ty) (a b : Value), PerT S T a b → TCV O P T a
  | .FunctionType Ts U, f, g, h => by simp only [PerT] at h; exact S.tcv h.1
  | .TupleType Ts, a, b, h => by
    simp only [PerT] at h
    obtain ⟨xs, ys, rfl, -, h⟩ := h
    exact .tuple (perL_tcvl_of (fun T hT =>
      have := List.sizeOf_lt_of_mem hT; perT_tcv T) _ _ h)
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .RealType, _, _, h | .StringType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h
  | .RoundingModeType, _, _, h | .TypeParameter _, _, _, h | .SetType _, _, _, h
  | .BagType _, _, _, h | .MapType _ _, _, _, h | .ADTType _ _, _, _, h | .PropType, _, _, h
  | .PiType _ _, _, _, h | .SigmaType _ _, _, _, h | .RefinementType _ _ _, _, _, h => by
    simp only [PerT] at h; exact tcv_of_valTy _ _ _ (Nat.lt_succ_self _) h.1 h.2.1
termination_by T => sizeOf T

theorem perL_tcvl {Ts : List Ty} {xs ys : List Value} (h : PerL S Ts xs ys) : TCVL O P Ts xs :=
  perL_tcvl_of (fun T _ => perT_tcv T) _ _ h

theorem perT_left {T : Ty} {a b : Value} (h : PerT S T a b) : PerT S T a a :=
  perT_trans _ _ _ _ h (perT_symm _ _ _ h)

theorem perT_right {T : Ty} {a b : Value} (h : PerT S T a b) : PerT S T b b :=
  perT_trans _ _ _ _ (perT_symm _ _ _ h) h

theorem perL_left {Ts : List Ty} {xs ys : List Value} (h : PerL S Ts xs ys) : PerL S Ts xs xs :=
  perL_trans h (perL_symm h)

theorem perL_right {Ts : List Ty} {xs ys : List Value} (h : PerL S Ts xs ys) : PerL S Ts ys ys :=
  perL_trans (perL_symm h) h

/-! ## First-order values -/

/-- First-order values of one normal form are related, at tuples too. -/
theorem perT_of_fo : ∀ (T : Ty) (a b : Value), FoTy P T → valTy (pCs P) (pSs P) T a = true →
    valTy (pCs P) (pSs P) T b = true → canonD a = canonD b → PerT S T a b
  | .FunctionType Ts U, _, _, h, _, _, _ => by simp [FoTy, foTy] at h
  | .TupleType Ts, a, b, h, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i xs ys
    simp only [canonD, Value.TupleV.injEq] at hc
    simp only [PerT]
    refine ⟨xs, ys, rfl, rfl, ?_⟩
    simp only [FoTy, foTy, foTys_all] at h
    have key : ∀ (Us : List Ty), (∀ T ∈ Us, T ∈ Ts) → ∀ xs ys : List Value,
        valTys (pCs P) (pSs P) Us xs = true → valTys (pCs P) (pSs P) Us ys = true →
          canonDs xs = canonDs ys → PerL S Us xs ys := by
      intro Us
      induction Us with
      | nil => intro _ xs ys h1 h2 _; cases xs <;> cases ys <;> simp_all [PerL, valTys]
      | cons U Us ih =>
        intro hm xs ys h1 h2 h3
        cases xs <;> cases ys <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at h1 h2
        simp only [canonDs, List.cons.injEq] at h3
        have hU := hm U (.head _)
        have := List.sizeOf_lt_of_mem hU
        simp only [PerL]
        exact ⟨perT_of_fo U _ _ (h U hU) h1.1 h2.1 h3.1,
          ih (fun T hT => hm T (.tail _ hT)) _ _ h1.2 h2.2 h3.2⟩
    exact key Ts (fun _ h => h) xs ys ha hb hc
  | .IntegerType, _, _, h, h1, h2, h3 | .BooleanType, _, _, h, h1, h2, h3 | .UnitType, _, _, h, h1, h2, h3
  | .CharType, _, _, h, h1, h2, h3 | .RealType, _, _, h, h1, h2, h3 | .StringType, _, _, h, h1, h2, h3
  | .BVType _ _, _, _, h, h1, h2, h3 | .FPType _ _, _, _, h, h1, h2, h3
  | .RoundingModeType, _, _, h, h1, h2, h3 | .TypeParameter _, _, _, h, h1, h2, h3
  | .SetType _, _, _, h, h1, h2, h3 | .BagType _, _, _, h, h1, h2, h3
  | .MapType _ _, _, _, h, h1, h2, h3 | .ADTType _ _, _, _, h, h1, h2, h3
  | .PropType, _, _, h, h1, h2, h3 | .PiType _ _, _, _, h, h1, h2, h3
  | .SigmaType _ _, _, _, h, h1, h2, h3 | .RefinementType _ _ _, _, _, h, h1, h2, h3 => by
    simp only [PerT]; exact ⟨h, h1, h2, h3⟩
termination_by T => sizeOf T

/-- Values related at a first-order type have one normal form. -/
theorem perT_fo : ∀ (T : Ty) (a b : Value), FoTy P T → PerT S T a b →
    valTy (pCs P) (pSs P) T a = true ∧ valTy (pCs P) (pSs P) T b = true ∧ canonD a = canonD b
  | .FunctionType Ts U, _, _, h, _ => by simp [FoTy, foTy] at h
  | .TupleType Ts, a, b, h, hp => by
    simp only [PerT] at hp
    obtain ⟨xs, ys, rfl, rfl, hp⟩ := hp
    simp only [FoTy, foTy, foTys_all] at h
    simp only [valTy, canonD, Value.TupleV.injEq]
    have key : ∀ (Us : List Ty), (∀ T ∈ Us, T ∈ Ts) → ∀ xs ys : List Value, PerL S Us xs ys →
        valTys (pCs P) (pSs P) Us xs = true ∧ valTys (pCs P) (pSs P) Us ys = true ∧
          canonDs xs = canonDs ys := by
      intro Us
      induction Us with
      | nil => intro _ xs ys h; cases xs <;> cases ys <;> simp_all [PerL, valTys]
      | cons U Us ih =>
        intro hm xs ys h1
        cases xs <;> cases ys <;> simp only [PerL] at h1
        have hU := hm U (.head _)
        have := List.sizeOf_lt_of_mem hU
        obtain ⟨a1, a2, a3⟩ := perT_fo U _ _ (h U hU) h1.1
        obtain ⟨b1, b2, b3⟩ := ih (fun T hT => hm T (.tail _ hT)) _ _ h1.2
        simp only [valTys, canonDs, a1, a2, a3, b1, b2, b3, Bool.and_self, and_self]
    exact key Ts (fun _ h => h) xs ys hp
  | .IntegerType, _, _, _, h | .BooleanType, _, _, _, h | .UnitType, _, _, _, h
  | .CharType, _, _, _, h | .RealType, _, _, _, h | .StringType, _, _, _, h
  | .BVType _ _, _, _, _, h | .FPType _ _, _, _, _, h
  | .RoundingModeType, _, _, _, h | .TypeParameter _, _, _, _, h
  | .SetType _, _, _, _, h | .BagType _, _, _, _, h
  | .MapType _ _, _, _, _, h | .ADTType _ _, _, _, _, h
  | .PropType, _, _, _, h | .PiType _ _, _, _, _, h
  | .SigmaType _ _, _, _, _, h | .RefinementType _ _ _, _, _, _, h => by
    simp only [PerT] at h; exact h.2
termination_by T => sizeOf T

theorem perL_fo {Ts : List Ty} (hT : ∀ T ∈ Ts, FoTy P T) : ∀ {xs ys : List Value}, PerL S Ts xs ys →
    canonDs xs = canonDs ys := by
  induction Ts with
  | nil => intro xs ys h; cases xs <;> cases ys <;> simp_all [PerL]
  | cons T Ts ih =>
    intro xs ys h
    cases xs <;> cases ys <;> simp only [PerL] at h
    simp only [canonDs, (perT_fo T _ _ (hT T (.head _)) h.1).2.2, ih (fun U hU => hT U (.tail _ hU)) h.2]

/-- First-order values of a type are related to themselves. -/
theorem perT_self_fo {T : Ty} {a : Value} (hT : FoTy P T) (h : TCV O P T a) : PerT S T a a :=
  perT_of_fo T a a hT (tcv_valTy h) (tcv_valTy h) rfl

/-- Values are only related at types of `perTy`. -/
theorem perS_perTy : ∀ (T : Ty) (a b : Value), PerS O P T a b → perTy P T = true
  | .FunctionType Ts U, _, _, h => by simp only [PerT] at h; exact h.1.2.1
  | .TupleType Ts, a, b, h => by
    simp only [PerT] at h
    obtain ⟨xs, ys, -, -, h⟩ := h
    simp only [perTy, perTys_iff]
    have key : ∀ (Us : List Ty), (∀ T ∈ Us, T ∈ Ts) → ∀ xs ys : List Value,
        PerL (fnSpec O P) Us xs ys → ∀ T ∈ Us, perTy P T = true := by
      intro Us
      induction Us with
      | nil => intro _ _ _ _ T hT; cases hT
      | cons U Us ih =>
        intro hm xs ys h T hT
        cases xs <;> cases ys <;> simp only [PerL] at h
        have hU := hm U (.head _)
        have := List.sizeOf_lt_of_mem hU
        rcases List.mem_cons.mp hT with rfl | hT
        · exact perS_perTy _ _ _ h.1
        · exact ih (fun T hT => hm T (.tail _ hT)) _ _ h.2 T hT
    exact key Ts (fun _ h => h) xs ys h
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .RealType, _, _, h | .StringType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h
  | .RoundingModeType, _, _, h | .TypeParameter _, _, _, h | .SetType _, _, _, h
  | .BagType _, _, _, h | .MapType _ _, _, _, h | .ADTType _ _, _, _, h | .PropType, _, _, h
  | .PiType _ _, _, _, h | .SigmaType _ _, _, _, h | .RefinementType _ _ _, _, _, h => by
    simp only [PerT] at h; simp only [perTy]; exact h.1
termination_by T => sizeOf T

/-- Values that are the same as functions are related by the typed relation, with that relation of
closures as its leaves. -/
theorem trq_of_perS {T : Ty} {a b : Value} (h : PerS O P T a b) :
    TRq (· = O) P (some (perLeaf (fnSpec O P))) T a b := (trq_iff_per T (perS_perTy _ _ _ h) a b).2 h

/-! ## Steps between values related to themselves -/

/-- What a relation of values at types needs to relate values as functions, where each is related
to itself: it is symmetric, relates the parts of tuples and first-order values of one normal
form, and applications keep it, at arguments that are related to themselves. -/
structure Steps (S : FnSpec O P) (R : Ty → Value → Value → Prop) : Prop where
  symm : ∀ {T a b}, R T a b → R T b a
  tuple : ∀ {Ts xs ys}, R (.TupleType Ts) (.TupleV xs) (.TupleV ys) →
    List.Forall₂ (fun T (p : Value × Value) => R T p.1 p.2) Ts (xs.zip ys)
  fo : ∀ {T a b}, FoTy P T → valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
    R T a b → canonD a = canonD b
  app : ∀ {Ts U f g xs n r}, R (.FunctionType Ts U) f g → TCVL O P Ts xs →
    apply O P true n f xs = .Ok r → ∃ m s, apply O P true m g xs = .Ok s ∧ R U r s

theorem perL_of_steps {R : Ty → Value → Value → Prop} {Ts : List Ty}
    (h : ∀ T ∈ Ts, ∀ a b, PerT S T a a → PerT S T b b → R T a b → PerT S T a b) :
    ∀ xs ys, PerL S Ts xs xs → PerL S Ts ys ys →
      List.Forall₂ (fun T (p : Value × Value) => R T p.1 p.2) Ts (xs.zip ys) → PerL S Ts xs ys := by
  induction Ts with
  | nil => intro xs ys h1 h2 _; cases xs <;> cases ys <;> simp_all [PerL]
  | cons T Ts ih =>
    intro xs ys h1 h2 hr
    cases xs <;> cases ys <;> simp only [PerL] at h1 h2 ⊢
    simp only [List.zip_cons_cons, List.forall₂_cons] at hr
    exact ⟨h T (.head _) _ _ h1.1 h2.1 hr.1, ih (fun U hU => h U (.tail _ hU)) _ _ h1.2 h2.2 hr.2⟩

theorem per_of_steps {R : Ty → Value → Value → Prop} (hR : Steps S R) : ∀ (T : Ty) (a b : Value),
    PerT S T a a → PerT S T b b → R T a b → PerT S T a b
  | .FunctionType Ts U, f, g, hf, hg, h => by
    simp only [PerT] at hf hg ⊢
    refine ⟨hf.1, hg.1, fun xs ys hl => ?_⟩
    refine (hf.2.2 xs ys hl).trans (perT_trans U)
      ⟨(hf.2.2 ys ys (perL_right hl)).1, fun n r hr => ?_, fun m s hs => ?_⟩
    · obtain ⟨m, s, hs, hrs⟩ := hR.app h (perL_tcvl (perL_right hl)) hr
      obtain ⟨_, _, _, h1⟩ := (hf.2.2 ys ys (perL_right hl)).2.1 n r hr
      obtain ⟨_, _, _, h2⟩ := (hg.2.2 ys ys (perL_right hl)).2.1 m s hs
      exact ⟨m, s, hs, per_of_steps hR U r s (perT_left h1) (perT_left h2) hrs⟩
    · obtain ⟨n, r, hr, hrs⟩ := hR.app (hR.symm h) (perL_tcvl (perL_right hl)) hs
      obtain ⟨_, _, _, h1⟩ := (hf.2.2 ys ys (perL_right hl)).2.1 n r hr
      obtain ⟨_, _, _, h2⟩ := (hg.2.2 ys ys (perL_right hl)).2.1 m s hs
      exact ⟨n, r, hr, per_of_steps hR U r s (perT_left h1) (perT_left h2) (hR.symm hrs)⟩
  | .TupleType Ts, a, b, ha, hb, h => by
    simp only [PerT] at ha hb ⊢
    obtain ⟨xs, _, rfl, e, ha⟩ := ha
    cases e
    obtain ⟨ys, _, rfl, e, hb⟩ := hb
    cases e
    exact ⟨xs, ys, rfl, rfl, perL_of_steps (fun T hT =>
      have := List.sizeOf_lt_of_mem hT; per_of_steps hR T) _ _ ha hb (hR.tuple h)⟩
  | .IntegerType, _, _, ha, hb, h | .BooleanType, _, _, ha, hb, h | .UnitType, _, _, ha, hb, h
  | .CharType, _, _, ha, hb, h | .RealType, _, _, ha, hb, h | .StringType, _, _, ha, hb, h
  | .BVType _ _, _, _, ha, hb, h | .FPType _ _, _, _, ha, hb, h
  | .RoundingModeType, _, _, ha, hb, h | .TypeParameter _, _, _, ha, hb, h
  | .SetType _, _, _, ha, hb, h | .BagType _, _, _, ha, hb, h | .MapType _ _, _, _, ha, hb, h
  | .ADTType _ _, _, _, ha, hb, h | .PropType, _, _, ha, hb, h | .PiType _ _, _, _, ha, hb, h
  | .SigmaType _ _, _, _, ha, hb, h | .RefinementType _ _ _, _, _, ha, hb, h => by
    simp only [PerT] at ha hb ⊢; exact ⟨ha.1, ha.2.1, hb.2.1, hR.fo ha.1 ha.2.1 hb.2.1 h⟩
termination_by T => sizeOf T

/-! ## The steps of the classes -/

mutual
/-- `v` holds no function value, proposition nor bag. -/
def FoVal : Value → Prop
  | .ClosureV _ _ _ | .PropV _ _ | .BagV _ _ => False
  | .TupleV vs | .ADTV _ _ vs | .SetV _ vs => FoVals vs
  | .MapV _ _ es d => FoEnts es ∧ FoVal d
  | _ => True
/-- `FoVal` of each value. -/
def FoVals : List Value → Prop
  | [] => True
  | v :: vs => FoVal v ∧ FoVals vs
/-- `FoVal` of each key and value. -/
def FoEnts : List MapEntry → Prop
  | [] => True
  | .MapEntry k v :: es => FoVal k ∧ FoVal v ∧ FoEnts es
end

mutual
theorem foVal_of_tcv : ∀ {T : Ty} {v : Value}, TCV O P T v → FoTy P T → FoVal v
  | T, v, .base h, _ => by cases T <;> cases v <;> simp_all [baseV, FoVal]
  | _, _, .tuple h, hT => by simp only [FoTy, foTy, FoVal] at hT ⊢; exact foVals_of_tcvl h hT
  | _, _, .adt hF h _, hT => by simp only [FoVal]; exact foVals_of_tcvl h (ctorTys_foTys hF hT)
  | _, _, .prop .., hT => by simp [FoTy, foTy] at hT
  | _, _, .set h _, hT => by simp only [FoTy, foTy, FoVal] at hT ⊢; exact foVals_of_tcve h hT
  | _, _, .bag .., hT => by simp [FoTy, foTy] at hT
  | _, _, .map h hd _, hT => by
    simp only [FoTy, foTy, Bool.and_eq_true, FoVal] at hT ⊢
    exact ⟨foEnts_of_tcvm h hT.1 hT.2, foVal_of_tcv hd hT.2⟩
  | _, _, .refine h, hT => foVal_of_tcv h (by simpa only [FoTy, foTy] using hT)
  | _, _, .clo .., hT => by simp [FoTy, foTy] at hT
theorem foVals_of_tcvl : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs →
    foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true → FoVals xs
  | _, _, .nil, _ => trivial
  | _, _, .cons h t, hT => by
    simp only [foTys, Bool.and_eq_true] at hT
    exact ⟨foVal_of_tcv h hT.1, foVals_of_tcvl t hT.2⟩
theorem foVals_of_tcve : ∀ {T : Ty} {xs : List Value}, TCVE O P T xs → FoTy P T → FoVals xs
  | _, _, .nil, _ => trivial
  | _, _, .cons h t, hT => ⟨foVal_of_tcv h hT, foVals_of_tcve t hT⟩
theorem foEnts_of_tcvm : ∀ {K V : Ty} {xs : List MapEntry}, TCVM O P K V xs → FoTy P K →
    FoTy P V → FoEnts xs
  | _, _, _, .nil, _, _ => trivial
  | _, _, _, .cons h hv t, hK, hV => ⟨foVal_of_tcv h hK, foVal_of_tcv hv hV, foEnts_of_tcvm t hK hV⟩
end

mutual
/-- Equivalent first-order values have one normal form. -/
theorem canonD_ev : ∀ {a b : Value}, FoVal a → Inox.Equivalent.EV a b → canonD a = canonD b
  | .TupleV xs, _, ha, h => by
    obtain ⟨ys, rfl, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [canonD, canonDs_ev ha he]
  | .ADTV c t xs, _, ha, h => by
    obtain ⟨ys, rfl, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [canonD, canonDs_ev ha he]
  | .SetV t xs, _, ha, h => by
    obtain ⟨_, ys, rfl, -, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [canonD, canonDs_ev ha he]
  | .MapV k t es d, _, ha, h => by
    obtain ⟨_, _, ys, e, rfl, -, -, he, hd⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    rw [canonD, canonD, canonDE_ev ha.1 he, canonD_ev ha.2 hd]
  | .ClosureV .., _, ha, _ | .PropV .., _, ha, _ | .BagV .., _, ha, _ => by simp [FoVal] at ha
  | .IntV _, _, _, h | .BoolV _, _, _, h | .UnitV, _, _, h | .CharV _, _, _, h
  | .RealV .., _, _, h | .StringV _, _, _, h | .BVV .., _, _, h | .FPV .., _, _, h
  | .RoundingModeV _, _, _, h | .GenericV _ _, _, _, h => by
    rw [(Inox.Equivalent.eqv_iff _ _).1 h]
theorem canonDs_ev : ∀ {xs ys : List Value}, FoVals xs → Inox.Equivalent.EVs xs ys →
    canonDs xs = canonDs ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, ha, h => by
    replace h : equiv_values _ _ = true := h
    unfold equiv_values at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    simp only [canonDs, canonD_ev ha.1 h1, canonDs_ev ha.2 h2]
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    replace h : equiv_values _ _ = true := h
    simp at h
theorem canonDE_ev : ∀ {xs ys : List MapEntry}, FoEnts xs → equiv_map xs ys = true →
    canonDE xs = canonDE ys
  | [], [], _, _ => rfl
  | .MapEntry k v :: xs, .MapEntry l w :: ys, ha, h => by
    rw [Inox.Equivalent.map_cons] at h
    simp only [Bool.and_eq_true] at h
    simp only [canonDE, canonD_ev ha.1 h.1.1, canonD_ev ha.2.1 h.1.2, canonDE_ev ha.2.2 h.2]
  | [], _ :: _, _, h => by rw [Inox.Equivalent.map_nil_cons] at h; cases h
  | _ :: _, [], _, h => by rw [Inox.Equivalent.map_cons_nil] at h; cases h
end

theorem evs_zip : ∀ {Ts : List Ty} {xs ys : List Value}, xs.length = Ts.length →
    Inox.Equivalent.EVs xs ys →
    List.Forall₂ (fun (_ : Ty) (p : Value × Value) => Inox.Equivalent.EV p.1 p.2) Ts (xs.zip ys)
  | [], [], [], _, _ => .nil
  | T :: Ts, x :: xs, y :: ys, hl, h => by
    replace h : equiv_values _ _ = true := h
    unfold equiv_values at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact .cons h1 (evs_zip (by simpa using hl) h2)
  | [], _ :: _, _, hl, _ | _ :: _, [], _, hl, _ => by simp at hl
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => by
    replace h : equiv_values _ _ = true := h
    simp at h

/-- Values related by the typed relation both ways, each related to itself as a function, are
related as functions. -/
theorem steps_both (hO : Runs O P) {l : Leaf} (hl : LeafOk (· = O) P l) :
    Steps S fun T a b => TRq (· = O) P l T a b ∧ TRq (· = O) P l T b a where
  symm h := ⟨h.2, h.1⟩
  tuple {Ts xs ys} h := by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨_, _, e1, e2, k1⟩ := tr_tuple_cases h1
    obtain ⟨_, _, e3, e4, k2⟩ := tr_tuple_cases h2
    cases e1; cases e2; cases e3; cases e4
    clear h1 h2 hl
    revert k1 k2
    induction Ts generalizing xs ys with
    | nil => intro h1 _; cases h1; exact .nil
    | cons T Ts ih =>
      intro h1 h2
      cases h1 with | cons h1 t1 =>
      cases h2 with | cons h2 t2 =>
      exact .cons ⟨h1, h2⟩ (ih t1 t2)
  fo hT _ _ h := tr_fo h.1 hT
  app {Ts U f g xs n r} h hx hr := by
    have := hl.syn
    obtain ⟨m, s, hs, h1⟩ := tr_apply_allR (Ws := (· = O)) rfl hO hl h.1 (tcvl_tr hx) hr
    obtain ⟨n', r', hr', h2⟩ := tr_apply_allR (Ws := (· = O)) rfl hO hl h.2 (tcvl_tr hx) hs
    cases hO.uniq hr hr'
    exact ⟨m, s, hs, h1, h2⟩

theorem per_of_both (hO : Runs O P) {l : Leaf} (hl : LeafOk (· = O) P l) {T : Ty} {a b : Value}
    (ha : PerT S T a a) (hb : PerT S T b b) (h1 : TRq (· = O) P l T a b) (h2 : TRq (· = O) P l T b a) :
    PerT S T a b := per_of_steps (steps_both hO hl) T a b ha hb ⟨h1, h2⟩

/-- Equivalent values, each related to itself as a function, are related as functions. -/
theorem per_of_ev (hO : Runs O P) {T : Ty} {a b : Value} (ha : PerT S T a a) (hb : PerT S T b b)
    (h : Inox.Equivalent.EV a b) : PerT S T a b := by
  refine per_of_steps (R := fun T a b => TCV O P T a ∧ TCV O P T b ∧ Inox.Equivalent.EV a b)
    ⟨fun h => ⟨h.2.1, h.1, Inox.Equivalent.eqv_symm h.2.2⟩, fun h => ?_, fun hT _ _ h =>
      canonD_ev (foVal_of_tcv h.1 hT) h.2.2, fun h hx hr => ?_⟩ T a b ha hb
    ⟨perT_tcv _ _ _ ha, perT_tcv _ _ _ hb, h⟩
  · rename_i Ts xs ys
    clear ha hb
    obtain ⟨h1, h2, h⟩ := h
    cases h1 with
    | base h => simp [baseV] at h
    | tuple h1 =>
    cases h2 with
    | base h => simp [baseV] at h
    | tuple h2 =>
    obtain ⟨_, e, h'⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    cases e
    clear h
    revert h' h1 h2
    induction Ts generalizing xs ys with
    | nil => intro h1 h2 _; cases h1; exact .nil
    | cons T Ts ih =>
      intro h1 h2 h
      cases h1 with | cons h1 t1 =>
      cases h2 with | cons h2 t2 =>
      unfold equiv_values at h
      obtain ⟨h, t⟩ := Bool.and_eq_true_iff.mp h
      exact .cons ⟨h1, h2, h⟩ (ih t1 t2 t)
  · obtain ⟨b, hb, hab⟩ := (hO.ev h.2.2 (Inox.Equivalent.values_refl' _)).ok hr
    exact ⟨_, b, hb, tcv_apply (fun _ => tcv_eval hO.rest hO.mono _) h.1 hx hr,
      tcv_apply (fun _ => tcv_eval hO.rest hO.mono _) h.2.1 hx hb, hab⟩

end Inox.Joined
