/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ByResults
import Inox.Joined.ChainRuns
import Inox.Joined.Per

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

theorem perT_tcv_aux : ∀ (n : Nat) (T : Ty) (a b : Value), sizeOf a < n → PerT S T a b →
    TCV O P T a
  | 0, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, .FunctionType Ts U, f, g, _, h => S.tcv (perT_fn h).1
  | n + 1, .TupleType Ts, a, b, hn, h => by
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := perT_tuple.1 h
    simp only [Value.TupleV.sizeOf_spec] at hn
    refine .tuple ?_
    have key : ∀ (Us : List Ty) (xs ys : List Value), sizeOf xs < n → PerL S Us xs ys →
        TCVL O P Us xs := by
      intro Us
      induction Us with
      | nil => intro xs ys _ hl; cases xs <;> cases ys <;> simp only [PerL] at hl; exact .nil
      | cons U Us ih =>
        intro xs ys hs hl
        cases xs <;> cases ys <;> simp only [PerL] at hl
        simp only [List.cons.sizeOf_spec] at hs
        exact .cons (perT_tcv_aux n U _ _ (by omega) hl.1) (ih _ _ (by omega) hl.2)
    exact key Ts xs ys (by omega) hl
  | n + 1, .ADTType s tps, a, b, hn, h => by
    cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps)
    · obtain ⟨-, c, xs, ys, Fs, rfl, rfl, hF, hl⟩ := (perT_adt hf).1 h
      simp only [Value.ADTV.sizeOf_spec] at hn
      refine .adt hF ?_ rfl
      have key : ∀ (Us : List Ty) (xs ys : List Value), sizeOf xs < n → PerL S Us xs ys →
          TCVL O P Us xs := by
        intro Us
        induction Us with
        | nil => intro xs ys _ hl; cases xs <;> cases ys <;> simp only [PerL] at hl; exact .nil
        | cons U Us ih =>
          intro xs ys hs hl
          cases xs <;> cases ys <;> simp only [PerL] at hl
          simp only [List.cons.sizeOf_spec] at hs
          exact .cons (perT_tcv_aux n U _ _ (by omega) hl.1) (ih _ _ (by omega) hl.2)
      exact key _ xs ys (by omega) hl
    · exact tcv_of_valTy _ _ _ (Nat.lt_succ_self _) hf
        ((perT_fo_iff hf (fun _ h => by cases h)).1 h).1
  | n + 1, .IntegerType, _, _, _, h | n + 1, .BooleanType, _, _, _, h
  | n + 1, .UnitType, _, _, _, h | n + 1, .CharType, _, _, _, h
  | n + 1, .RealType, _, _, _, h | n + 1, .StringType, _, _, _, h
  | n + 1, .BVType _ _, _, _, _, h | n + 1, .FPType _ _, _, _, _, h
  | n + 1, .RoundingModeType, _, _, _, h | n + 1, .TypeParameter _, _, _, _, h
  | n + 1, .SetType _, _, _, _, h | n + 1, .BagType _, _, _, _, h
  | n + 1, .MapType _ _, _, _, _, h | n + 1, .PropType, _, _, _, h
  | n + 1, .PiType _ _, _, _, _, h | n + 1, .SigmaType _ _, _, _, _, h
  | n + 1, .RefinementType _ _ _, _, _, _, h => by
    have h := (perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h)).1 h
    exact tcv_of_valTy _ _ _ (Nat.lt_succ_self _) h.1 h.2.1

/-- Related values are of type-checked closures. -/
theorem perT_tcv (T : Ty) (a b : Value) (h : PerT S T a b) : TCV O P T a :=
  perT_tcv_aux _ T a b (Nat.lt_succ_self _) h

theorem perL_tcvl : ∀ {Ts : List Ty} {xs ys : List Value}, PerL S Ts xs ys → TCVL O P Ts xs
  | [], [], [], _ => .nil
  | [], _ :: _, _, h | [], [], _ :: _, h => by simp [PerL] at h
  | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [PerL] at h
  | T :: _, _ :: _, _ :: _, h => .cons (perT_tcv T _ _ h.1) (perL_tcvl h.2)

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
    refine perT_tuple.2 ⟨xs, ys, rfl, rfl, ?_⟩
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
  | .MapType _ _, _, _, h, h1, h2, h3
  | .PropType, _, _, h, h1, h2, h3 | .PiType _ _, _, _, h, h1, h2, h3
  | .SigmaType _ _, _, _, h, h1, h2, h3 | .RefinementType _ _ _, _, _, h, h1, h2, h3 =>
    (perT_base (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)).2
      ⟨h, h1, h2, h3⟩
  | .ADTType _ _, _, _, h, h1, h2, h3 => (perT_fo_iff h (fun _ h => by cases h)).2 ⟨h1, h2, h3⟩
termination_by T => sizeOf T

/-- Values related at a first-order type have one normal form. -/
theorem perT_fo : ∀ (T : Ty) (a b : Value), FoTy P T → PerT S T a b →
    valTy (pCs P) (pSs P) T a = true ∧ valTy (pCs P) (pSs P) T b = true ∧ canonD a = canonD b
  | .FunctionType Ts U, _, _, h, _ => by simp [FoTy, foTy] at h
  | .TupleType Ts, a, b, h, hp => by
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := perT_tuple.1 hp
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
    exact key Ts (fun _ h => h) xs ys hl
  | .IntegerType, _, _, _, h | .BooleanType, _, _, _, h | .UnitType, _, _, _, h
  | .CharType, _, _, _, h | .RealType, _, _, _, h | .StringType, _, _, _, h
  | .BVType _ _, _, _, _, h | .FPType _ _, _, _, _, h
  | .RoundingModeType, _, _, _, h | .TypeParameter _, _, _, _, h
  | .SetType _, _, _, _, h | .BagType _, _, _, _, h
  | .MapType _ _, _, _, _, h
  | .PropType, _, _, _, h | .PiType _ _, _, _, _, h
  | .SigmaType _ _, _, _, _, h | .RefinementType _ _ _, _, _, _, h =>
    ((perT_base (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)).1 h).2
  | .ADTType _ _, _, _, hT, h => (perT_fo_iff hT (fun _ h => by cases h)).1 h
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
theorem perS_perTy (T : Ty) (a b : Value) (h : PerS O P T a b) : perTy P T = true := h.1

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
  adt : ∀ {s tps c c' xs ys Fs}, foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps) = false →
    R (.ADTType s tps) (.ADTV c tps xs) (.ADTV c' tps ys) →
    ctorTys (pCs P) (pSs P) s tps c = some Fs →
    c' = c ∧ List.Forall₂ (fun T (p : Value × Value) => R T p.1 p.2) (erase_all Fs) (xs.zip ys)
  fo : ∀ {T a b}, FoTy P T → valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
    R T a b → canonD a = canonD b
  app : ∀ {Ts U f g xs n r}, R (.FunctionType Ts U) f g → TCVL O P Ts xs →
    apply O P true n f xs = .Ok r → ∃ m s, apply O P true m g xs = .Ok s ∧ R U r s

/-- The values related to one related to itself, that is related to itself and by `R` to a value
related to itself. -/
def StepsRel (S : FnSpec O P) (R : Ty → Value → Value → Prop) (T : Ty) (a c : Value) : Prop :=
  ∃ b, PerT S T a b ∧ PerT S T b b ∧ PerT S T c c ∧ R T b c

theorem relL_steps {R : Ty → Value → Value → Prop} :
    ∀ {Ts : List Ty} {xs ys zs : List Value}, PerL S Ts xs ys → PerL S Ts ys ys →
      PerL S Ts zs zs → List.Forall₂ (fun T (p : Value × Value) => R T p.1 p.2) Ts (ys.zip zs) →
      RelL (StepsRel S R) Ts xs zs
  | [], [], [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, h, _, _, _ | [], [], _ :: _, _, h, _, _, _ => by simp [PerL] at h
  | _ :: _, [], _, _, h, _, _, _ | _ :: _, _ :: _, [], _, h, _, _, _ => by simp [PerL] at h
  | [], [], [], _ :: _, _, _, h, _ | _ :: _, _ :: _, _ :: _, [], _, _, h, _ => by
    simp [PerL] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, h1, h2, h3, h4 => by
    simp only [List.zip_cons_cons, List.forall₂_cons] at h4
    exact ⟨⟨_, h1.1, h2.1, h3.1, h4.1⟩, relL_steps h1.2 h2.2 h3.2 h4.2⟩

theorem per_of_steps {R : Ty → Value → Value → Prop} (hR : Steps S R) (T : Ty) (a b : Value)
    (ha : PerT S T a a) (hb : PerT S T b b) (h : R T a b) : PerT S T a b := by
  refine perT_coind (StepsRel S R) (fun T a c h => ?_) ⟨a, ha, ha, hb, h⟩
  obtain ⟨b, hab, hbb, hcc, h⟩ := h
  refine ⟨hab.1, ?_⟩
  cases T
  case FunctionType Ts U =>
    have p1 := perT_fn hab
    have p2 := perT_fn hbb
    have p3 := perT_fn hcc
    simp only [PerF]
    refine ⟨p1.1, p3.1, fun xs ys hl => ?_⟩
    have hl := perL_iff_relL.2 hl
    have hy := perL_right hl
    refine ((p1.2.2 xs ys hl).comp (R2 := fun r t => PerT S U r r ∧ PerT S U t t ∧ R U r t)
      ⟨(p2.2.2 ys ys hy).1, fun n r hr => ?_, fun m t ht => ?_⟩).mono
      fun a c ⟨b, h1, h2, h3, h4⟩ => ⟨b, h1, h2, h3, h4⟩
    · obtain ⟨m, t, ht, hrt⟩ := hR.app h (perL_tcvl hy) hr
      obtain ⟨_, _, _, h1⟩ := (p2.2.2 ys ys hy).2.1 n r hr
      obtain ⟨_, _, _, h2⟩ := (p3.2.2 ys ys hy).2.1 m t ht
      exact ⟨m, t, ht, perT_left h1, perT_left h2, hrt⟩
    · obtain ⟨n, r, hr, hrt⟩ := hR.app (hR.symm h) (perL_tcvl hy) ht
      obtain ⟨_, _, _, h1⟩ := (p2.2.2 ys ys hy).2.1 n r hr
      obtain ⟨_, _, _, h2⟩ := (p3.2.2 ys ys hy).2.1 m t ht
      exact ⟨n, r, hr, perT_left h1, perT_left h2, hR.symm hrt⟩
  case TupleType Ts =>
    obtain ⟨xs, ys, rfl, rfl, h1⟩ := perT_tuple.1 hab
    obtain ⟨_, _, e, e', h2⟩ := perT_tuple.1 hbb
    cases e; cases e'
    obtain ⟨zs, _, rfl, e, h3⟩ := perT_tuple.1 hcc
    cases e
    simp only [PerF]
    exact ⟨xs, zs, rfl, rfl, relL_steps h1 h2 h3 (hR.tuple h)⟩
  case ADTType s tps =>
    simp only [PerF]
    cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps)
    · obtain ⟨-, c, xs, ys, Fs, rfl, rfl, hF, h1⟩ := (perT_adt hf).1 hab
      obtain ⟨-, _, _, _, Fs2, e, e', hF2, h2⟩ := (perT_adt hf).1 hbb
      simp only [Value.ADTV.injEq, true_and] at e e'
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨-, rfl⟩ := e'
      rw [hF] at hF2; cases hF2
      obtain ⟨c', zs, _, Fs', rfl, e, hF', h3⟩ := ((perT_adt hf).1 hcc).2
      simp only [Value.ADTV.injEq, true_and] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨rfl, hz⟩ := hR.adt hf h hF
      rw [hF] at hF'
      cases hF'
      exact .inr ⟨rfl, _, _, _, _, rfl, rfl, hF, relL_steps h1 h2 h3 hz⟩
    · have h1 := (perT_fo_iff hf (fun _ h => by cases h)).1 hab
      have h3 := (perT_fo_iff hf (fun _ h => by cases h)).1 hcc
      exact .inl ⟨hf, h1.1, h3.1, h1.2.2.trans (hR.fo hf h1.2.1 h3.1 h)⟩
  all_goals
    have h1 := (perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h)).1 hab
    have h3 := (perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h)).1 hcc
    simp only [PerF]
    exact ⟨h1.1, h1.2.1, h3.2.1, h1.2.2.2.trans (hR.fo h1.1 h1.2.2.1 h3.2.1 h)⟩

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

theorem forall2_both {l : Leaf} : ∀ {Ts : List Ty} {xs ys : List Value},
    TRLq (· = O) P l Ts xs ys → TRLq (· = O) P l Ts ys xs →
    List.Forall₂ (fun T (p : Value × Value) =>
      TRq (· = O) P l T p.1 p.2 ∧ TRq (· = O) P l T p.2 p.1) Ts (xs.zip ys)
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => .cons ⟨h1, h2⟩ (forall2_both t1 t2)

theorem forall2_ev : ∀ {Ts : List Ty} {xs ys : List Value}, TCVL O P Ts xs → TCVL O P Ts ys →
    Inox.Equivalent.EVs xs ys →
    List.Forall₂ (fun T (p : Value × Value) =>
      TCV O P T p.1 ∧ TCV O P T p.2 ∧ Inox.Equivalent.EV p.1 p.2) Ts (xs.zip ys)
  | _, _, _, .nil, .nil, _ => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2, h => by
    replace h : equiv_values _ _ = true := h
    unfold equiv_values at h
    obtain ⟨h, t⟩ := Bool.and_eq_true_iff.mp h
    exact .cons ⟨h1, h2, h⟩ (forall2_ev t1 t2 t)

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
    exact forall2_both k1 k2
  adt {s tps c c' xs ys Fs} hf h hF := by
    obtain ⟨h1, h2⟩ := h
    cases h1 with
    | base h => simp [baseV] at h
    | perm hT => rw [hT] at hf; cases hf
    | adt hF1 k1 _ _ =>
      rw [hF] at hF1; cases hF1
      cases h2 with
      | base h => simp [baseV] at h
      | perm hT => rw [hT] at hf; cases hf
      | adt hF2 k2 _ _ =>
        rw [hF] at hF2; cases hF2
        exact ⟨rfl, forall2_both k1 k2⟩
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
    ⟨fun h => ⟨h.2.1, h.1, Inox.Equivalent.eqv_symm h.2.2⟩, fun h => ?_, fun hf h hF => ?_,
      fun hT _ _ h => canonD_ev (foVal_of_tcv h.1 hT) h.2.2, fun h hx hr => ?_⟩ T a b ha hb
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
    exact forall2_ev h1 h2 h'
  · obtain ⟨h1, h2, h⟩ := h
    obtain ⟨_, e, h'⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [Value.ADTV.injEq] at e
    obtain ⟨rfl, -, rfl⟩ := e
    cases h1 with
    | base h => simp [baseV] at h
    | adt hF1 k1 _ =>
    cases h2 with
    | base h => simp [baseV] at h
    | adt hF2 k2 _ =>
    rw [hF] at hF1 hF2
    cases hF1; cases hF2
    exact ⟨rfl, forall2_ev k1 k2 h'⟩
  · obtain ⟨b, hb, hab⟩ := (hO.ev h.2.2 (Inox.Equivalent.values_refl' _)).ok hr
    exact ⟨_, b, hb, tcv_apply (fun _ => tcv_eval hO.rest hO.mono _) h.1 hx hr,
      tcv_apply (fun _ => tcv_eval hO.rest hO.mono _) h.2.1 hx hb, hab⟩

end Inox.Joined
