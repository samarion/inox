/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ClassLower
import Inox.Joined.LamTCongr
import Inox.Lowered.TypingOf

/-!
# Extensional equality and classes, at every type of functions of first-order values

Where the program compares functions by their values, two function values of one type are
extensionally equal exactly when they are of one class at the type (`ext_iff_csame`), where the
extensional equality ranges over the arguments that the typed relation relates to themselves.
These are the types of `ExtT`: function types, curried ones included, whose parameters are of
first-order types at which the semantics types every value of the type (`ArgT0`), and whose final
result is of a first-order type at which the extensional equality is the equality of the values up
to the order in which sets and maps list their elements (`ResT0`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- The first-order types of the program. -/
abbrev FoTy (P : Program) (T : Ty) : Prop := foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true

/-! ## The levels of the relation at first-order types -/

section Level
variable {R : Nat → Ty → Value → Value → Prop} {d : Nat}

mutual
/-- At a first-order type, values related at a level are related. -/
theorem trg_fo : ∀ {T : Ty} {a b : Value}, TRg O P R d T a b → FoTy P T → TR O P T a b
  | _, _, _, .base h, _ => .base h
  | _, _, _, .tuple h, hT => .tuple (trlg_fo h (by simpa only [FoTy, foTy] using hT))
  | _, _, _, .adt hF h heq hta, hT => .adt hF (trlg_fo h (ctorTys_foTys hF hT)) heq hta
  | _, _, _, .set h hok, hT => .set (treg_fo h (by simpa only [FoTy, foTy] using hT)) hok
  | _, _, _, .setS hC hx hy h hm hok, hT =>
    .setS hC hx hy (treg_fo h (by simpa only [FoTy, foTy] using hT)) hm hok
  | _, _, _, .map h hd hok, hT => by
    simp only [FoTy, foTy, Bool.and_eq_true] at hT
    exact .map (trmg_fo h hT.1 hT.2) (trg_fo hd hT.2) hok
  | _, _, _, .refine h, hT => .refine (trg_fo h (by simpa only [FoTy, foTy] using hT))
  | _, _, _, .perm hF ha hb h, _ => .perm hF ha hb h
  | _, _, _, .mapS hK h hd hok, hT => by
    simp only [FoTy, foTy, Bool.and_eq_true] at hT
    exact .mapS hK (fun κ => trcg_fo (h κ) hT.1 hT.2) (trg_fo hd hT.2) hok
  | _, _, _, .bag _, hT | _, _, _, .fo .., hT | _, _, _, .clo .., hT | _, _, _, .prop .., hT => by
    simp [FoTy, foTy] at hT
theorem trlg_fo : ∀ {Ts : List Ty} {xs ys : List Value}, TRLg O P R d Ts xs ys →
    foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true → TRL O P Ts xs ys
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h t, hT => by
    simp only [foTys, Bool.and_eq_true] at hT
    exact .cons (trg_fo h hT.1) (trlg_fo t hT.2)
theorem treg_fo : ∀ {T : Ty} {xs ys : List Value}, TREg O P R d T xs ys → FoTy P T →
    TRE O P T xs ys
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons h t, hT => .cons (trg_fo h hT) (treg_fo t hT)
theorem trmg_fo : ∀ {K V : Ty} {xs ys : List MapEntry}, TRMg O P R d K V xs ys → FoTy P K → FoTy P V →
    TRM O P K V xs ys
  | _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, .cons h hv t, hK, hV => .cons (trg_fo h hK) (trg_fo hv hV) (trmg_fo t hK hV)
theorem trcg_fo : ∀ {K V : Ty} {a b : Value} {xs ys : List MapEntry}, TRCg O P R d K V a b xs ys →
    FoTy P K → FoTy P V → TRC O P K V a b xs ys
  | _, _, _, _, _, _, .same h, hK, hV => .same (trmg_fo h hK hV)
  | _, _, _, _, _, _, .left hC hk h, _, hV => .left hC hk (trg_fo h hV)
  | _, _, _, _, _, _, .right hC hk h, _, hV => .right hC hk (trg_fo h hV)
end

end Level

/-- At first-order types, lists of values related at a level are related. -/
theorem relL_fo {j : Nat} : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, FoTy P T) →
    RelL (TRk O P j) Ts xs ys → TRL O P Ts xs ys
  | [], [], [], _, _ => .nil
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h => by simp [RelL] at h
  | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by simp [RelL] at h
  | T :: _, _ :: _, _ :: _, hT, ⟨h, t⟩ => by
    rw [trk_def] at h
    exact .cons (trg_fo h (hT T (.head _))) (relL_fo (fun U hU => hT U (.tail _ hU)) t)

theorem trl_refl_r : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, FoTy P T) → TRL O P Ts xs ys →
    TRL O P Ts ys ys
  | _, _, _, _, .nil => .nil
  | T :: _, _, _, hT, .cons h t =>
    .cons (.perm (hT T (.head _)) (tr_valTy_r h) (tr_valTy_r h) rfl)
      (trl_refl_r (fun U hU => hT U (.tail _ hU)) t)

/-! ## The types -/

/-- The semantics gives the first-order type `T` exactly the values of `T`. -/
def ArgT0 (O : Oracle) (P : Program) (T : Ty) : Prop :=
  FoTy P T ∧ ∀ v, O.has_type P noEnv v T = true ↔ valTy (pCs P) (pSs P) T v = true

/-- Values of the first-order type `T` are extensionally equal exactly when their normal forms are the same. -/
def ResT0 (O : Oracle) (P : Program) (T : Ty) : Prop :=
  FoTy P T ∧ ∀ a b, valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
    (O.ext_equal P a b = true ↔ canonD a = canonD b)

/-- Types of `ResT0`, and types of functions from types of `ArgT0` to such types. -/
inductive ExtT (O : Oracle) (P : Program) : Ty → Prop where
  | res {T : Ty} (h : ResT0 O P T) : ExtT O P T
  | fn {Ts : List Ty} {U : Ty} (hTs : ∀ T ∈ Ts, ArgT0 O P T) (hU : ExtT O P U) :
      ExtT O P (.FunctionType Ts U)

/-- A value related to itself at the type, whose closures, and those of their results, have the
parameters of the type. -/
def ExtV (O : Oracle) (P : Program) : Ty → Value → Prop
  | .FunctionType Ts U, v => TR O P (.FunctionType Ts U) v v ∧ (∃ ps b e, v = .ClosureV ps b e) ∧
      ptypes O v = some Ts ∧ ∀ xs, TRL O P Ts xs xs → ∀ a, Has O P v xs a → ExtV O P U a
  | T, v => TR O P T v v

theorem extV_tr : ∀ {T : Ty} {v : Value}, ExtV O P T v → TR O P T v v
  | .FunctionType _ _, _, h => by unfold ExtV at h; exact h.1
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .TupleType _, _, h | .SetType _, _, h | .BagType _, _, h
  | .MapType _ _, _, h | .ADTType _ _, _, h | .PropType, _, h | .PiType _ _, _, h
  | .SigmaType _ _, _, h | .RefinementType _ _ _, _, h => by simpa only [ExtV] using h

/-- Lists of values that the semantics gives types of `ArgT0` are those that are related to
themselves. -/
theorem have_types_argT0 (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {Ts : List Ty}
    {xs : List Value} (hT : ∀ T ∈ Ts, ArgT0 O P T) :
    O.have_types P noEnv xs Ts = true ↔ TRL O P Ts xs xs := by
  rw [Inox.Lowered.have_types_iff hO hTW]
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons h _ ih =>
      have hv := ((hT _ (.head _)).2 _).1 h
      exact .cons (.perm (hT _ (.head _)).1 hv hv rfl) (ih fun U hU => hT U (.tail _ hU))
  · intro h
    have key : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
        (∀ T ∈ Ts, ArgT0 O P T) → List.Forall₂ (fun v t => O.has_type P noEnv v t = true) xs Ts := by
      intro Ts
      induction Ts with
      | nil => intro xs ys h _; cases h; exact .nil
      | cons T Ts ih =>
        intro xs ys h hT
        cases h with
        | cons h t =>
          exact .cons (((hT _ (.head _)).2 _).2 (tr_valTy h)) (ih t fun U hU => hT U (.tail _ hU))
    exact key h hT

theorem has_apply (hO : O.Sound) {Ts : List Ty} {U : Ty} {f g : Value}
    (hfg : TR O P (.FunctionType Ts U) f g) {xs ys : List Value} (hxy : TRL O P Ts xs ys)
    {a : Value} (ha : Has O P f xs a) : ∃ b, Has O P g ys b ∧ TR O P U a b := by
  obtain ⟨n, ha⟩ := ha
  obtain ⟨m, b, hb, hab⟩ := tr_apply_all hO hfg hxy ha
  exact ⟨b, ⟨m, hb⟩, hab⟩

/-- Closures are related at a type of functions of first-order parameters where each result of the
first at arguments is related to a result of the second at related arguments. -/
theorem tr_of_results (hO : O.Sound) {Ts : List Ty} {U : Ty} (hFo : ∀ T ∈ Ts, FoTy P T)
    {f g : Value} (hf : ∃ ps b e, f = .ClosureV ps b e) (hg : ∃ ps b e, g = .ClosureV ps b e)
    (hfg : ∀ xs ys r, TRL O P Ts xs ys → Has O P f xs r → ∃ r', Has O P g ys r' ∧ TR O P U r r') :
    TR O P (.FunctionType Ts U) f g := by
  have key : ∀ n xs ys r, TRL O P Ts xs ys → apply O P true n f xs = .Ok r →
      ∃ N r', TR O P U r r' ∧ ∀ m, N ≤ m → apply O P true m g ys = .Ok r' := by
    intro n xs ys r hxy hr
    obtain ⟨r', ⟨m, hm⟩, h⟩ := hfg xs ys r hxy ⟨n, hr⟩
    exact ⟨m, r', h, fun m' hm' => (apply_mono_all hO hm' _ ys).ok hm⟩
  classical
  refine .fo (fun d j hj xs ys hxy n r hr => ?_)
    (fun n xs ys r => if h : TRL O P Ts xs ys ∧ apply O P true n f xs = .Ok r then
      (key n xs ys r h.1 h.2).choose_spec.choose else r)
    (fun n xs ys r => if h : TRL O P Ts xs ys ∧ apply O P true n f xs = .Ok r then
      (key n xs ys r h.1 h.2).choose else 0)
    (fun n xs ys r hxy hr => ?_) (fun n xs ys r hxy hr m hm => ?_) hf hg
  · rw [rk_lt hj] at hxy ⊢
    obtain ⟨N, r', hrr, h⟩ := key n xs ys r (relL_fo hFo hxy) hr
    exact ⟨N, r', tr_trk hrr j, h⟩
  · have h : TRL O P Ts xs ys ∧ apply O P true n f xs = .Ok r := ⟨relL_fo hFo (hxy 0), hr⟩
    simp only [dite_eq_left h]
    exact (key n xs ys r h.1 h.2).choose_spec.choose_spec.1
  · have h : TRL O P Ts xs ys ∧ apply O P true n f xs = .Ok r := ⟨relL_fo hFo (hxy 0), hr⟩
    simp only [dite_eq_left h] at hm ⊢
    exact (key n xs ys r h.1 h.2).choose_spec.choose_spec.2 m hm

/-- A closure with the parameters and the results of a function value of `ExtV` is of `ExtV`, and of
its class. -/
theorem extV_of_same (hO : O.Sound) (hE : IsExt P) {T : Ty} (hT : ExtT O P T) {f g : Value}
    (hf : ExtV O P T f) (hfc : ∃ ps b e, f = .ClosureV ps b e) (hg : ∃ ps b e, g = .ClosureV ps b e)
    (hp : ptypes O g = ptypes O f) (h : ∀ xs a, Has O P g xs a ↔ Has O P f xs a) :
    ExtV O P T g ∧ CSame O P T g f := by
  cases hT with
  | res hT =>
    obtain ⟨ps, b, e, rfl⟩ := hfc
    exact absurd (fo_no_closure hT.1 (tr_valTy (extV_tr hf))) (by simp [contains_function])
  | @fn Ts U hTs _ =>
  have hFo : ∀ T ∈ Ts, FoTy P T := fun T h => (hTs T h).1
  unfold ExtV at hf ⊢
  obtain ⟨ht, hfc, hpf, hr⟩ := hf
  have hgg : TR O P (.FunctionType Ts U) g g := tr_of_results hO hFo hg hg fun xs ys r hxy hg => by
    obtain ⟨r', h1, h2⟩ := has_apply hO ht hxy ((h xs r).1 hg)
    exact ⟨r', (h ys r').2 h1, h2⟩
  refine ⟨⟨hgg, hg, hp.trans hpf, fun xs hxs a ha => hr xs hxs a ((h xs a).1 ha)⟩,
    .step ⟨selfT_ext hE hgg, selfT_ext hE ht, .inl fun W hW => world_ext hE hW ▸
      ⟨tr_of_results hO hFo hg hfc fun xs ys r hxy hg => ?_,
      tr_of_results hO hFo hfc hg fun xs ys r hxy hf => ?_⟩⟩⟩
  · exact has_apply hO ht hxy ((h xs r).1 hg)
  · obtain ⟨r', h1, h2⟩ := has_apply hO ht hxy hf
    exact ⟨r', (h ys r').2 h1, h2⟩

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
theorem sameW_fo {Ws : Oracle → Prop} (hm : Ws O) {T : Ty} (hT : FoTy P T) {a b : Value}
    (h : SameW Ws P T a b) : canonD a = canonD b := by
  induction h with
  | step h =>
    obtain ⟨h1, h2, h | h⟩ := h
    · exact tr_fo (h O hm).1 hT
    · exact ev_fo _ T _ _ (Nat.lt_succ_self _) hT (tr_valTy (h1 O hm)) (tr_valTy (h2 O hm)) h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem csame_fo {T : Ty} (hT : FoTy P T) {a b : Value} (h : CSame O P T a b) :
    canonD a = canonD b := sameW_fo world_self hT h

/-! ## Extensional equality is the typed relation -/

/-- Extensionally equal values are related, also where the first is replaced by a value related to
it. -/
theorem tr_of_ext (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent) (hE : IsExt P) {T : Ty}
    (hT : ExtT O P T) : ∀ {a a' b : Value}, TR O P T a a' → ExtV O P T a' → ExtV O P T b →
      O.ext_equal P a' b = true → TR O P T a b := by
  induction hT with
  | res h =>
    intro a a' b hab ha' hb he
    have hb := extV_tr hb
    refine .perm h.1 (tr_valTy hab) (tr_valTy hb) ((tr_fo hab h.1).trans ?_)
    exact (h.2 _ _ (tr_valTy_r hab) (tr_valTy hb)).1 he
  | @fn Ts U hTs _ ih =>
    intro f f' g hff hf' hg he
    have hfc : ∃ ps b e, f = .ClosureV ps b e := by
      cases hff with
      | base h => simp [baseV] at h
      | fo _ _ _ _ _ hf _ => exact hf
      | perm h => simp [foTy] at h
      | clo => exact ⟨_, _, _, rfl⟩
    unfold ExtV at hf' hg
    obtain ⟨-, ⟨ps, b, e, rfl⟩, hp', hr'⟩ := hf'
    obtain ⟨-, ⟨qs, c, e', rfl⟩, -, hrg⟩ := hg
    simp only [ptypes, Option.some.injEq] at hp'
    rw [ext_equal_closure hO hE (hEC P _ _), hp'] at he
    have hFo : ∀ T ∈ Ts, FoTy P T := fun T h => (hTs T h).1
    -- the results at related arguments are related
    refine tr_of_results hO hFo hfc ⟨_, _, _, rfl⟩ fun xs ys r hxy hr => ?_
    have hyy := trl_refl_r hFo hxy
    obtain ⟨a, ha, hra⟩ := has_apply hO hff hxy hr
    rcases he ys ((have_types_argT0 hO hTW hTs).2 hyy) with ⟨h1, -⟩ | ⟨a1, c1, ha1, hc1, hac⟩
    · exact absurd ha (h1 a)
    · obtain ⟨n1, ha1⟩ := ha1
      obtain ⟨n0, ha⟩ := ha
      cases apply_ok_unique hO ha ha1
      exact ⟨c1, hc1, ih hra (hr' ys hyy a ⟨n0, ha⟩) (hrg ys hyy c1 hc1) hac⟩

/-- Values of one class are extensionally equal. -/
theorem ext_of_csame (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent)
    (hE : IsExt P) {T : Ty} (hT : ExtT O P T) : ∀ {a b : Value}, ExtV O P T a → ExtV O P T b →
      CSame O P T a b → O.ext_equal P a b = true := by
  induction hT with
  | @res T h =>
    intro a b ha hb hc
    refine (h.2 _ _ (tr_valTy (extV_tr ha)) (tr_valTy (extV_tr hb))).2 ?_
    exact csame_fo h.1 hc
  | @fn Ts U hTs _ ih =>
    intro f g hf hg hc
    unfold ExtV at hf hg
    obtain ⟨-, ⟨ps, b, e, rfl⟩, hp, hrf⟩ := hf
    obtain ⟨-, ⟨qs, c, e', rfl⟩, -, hrg⟩ := hg
    simp only [ptypes, Option.some.injEq] at hp
    rw [ext_equal_closure hO hE (hEC P _ _), hp]
    intro xs hxs
    have hxx := (have_types_argT0 hO hTW hTs).1 hxs
    obtain ⟨h1, h2⟩ := csame_apply_fun hO hTW (fun _ hW => world_ext hE hW ▸ hxx) hc
    by_cases hx : ∃ a, Has O P (.ClosureV ps b e) xs a
    · obtain ⟨a, n, ha⟩ := hx
      obtain ⟨m, r, hr, hab⟩ := h1 n a ha
      exact .inr ⟨a, r, ⟨n, ha⟩, ⟨m, hr⟩, ih (hrf xs hxx a ⟨n, ha⟩) (hrg xs hxx r ⟨m, hr⟩) hab⟩
    · exact .inl ⟨fun a ha => hx ⟨a, ha⟩, fun r ⟨n, hr⟩ =>
        let ⟨m, a, ha, _⟩ := h2 n r hr; hx ⟨a, m, ha⟩⟩

/-- Extensional equality is symmetric. -/
theorem ext_symm (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent) (hE : IsExt P) {T : Ty}
    (hT : ExtT O P T) : ∀ {a b : Value}, ExtV O P T a → ExtV O P T b →
      O.ext_equal P a b = true → O.ext_equal P b a = true := by
  induction hT with
  | res h =>
    intro a b ha hb he
    have ha := tr_valTy (extV_tr ha)
    have hb := tr_valTy (extV_tr hb)
    exact (h.2 _ _ hb ha).2 ((h.2 _ _ ha hb).1 he).symm
  | @fn Ts U hTs _ ih =>
    intro f g hf hg he
    unfold ExtV at hf hg
    obtain ⟨-, ⟨ps, b, e, rfl⟩, hp, hrf⟩ := hf
    obtain ⟨-, ⟨qs, c, e', rfl⟩, hq, hrg⟩ := hg
    simp only [ptypes, Option.some.injEq] at hp hq
    rw [ext_equal_closure hO hE (hEC P _ _)] at he ⊢
    rw [hp] at he
    rw [hq]
    intro xs hxs
    have hxx := (have_types_argT0 hO hTW hTs).1 hxs
    rcases he xs hxs with ⟨h1, h2⟩ | ⟨a, r, ha, hr, h⟩
    · exact .inl ⟨h2, h1⟩
    · exact .inr ⟨r, a, hr, ha, ih (hrf xs hxx a ha) (hrg xs hxx r hr) h⟩

/-- Where the program compares functions by their values, values of `ExtV` are extensionally equal
exactly when they are of one class. -/
theorem ext_iff_csame (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent)
    (hE : IsExt P) {T : Ty} (hT : ExtT O P T) {a b : Value} (ha : ExtV O P T a)
    (hb : ExtV O P T b) : O.ext_equal P a b = true ↔ CSame O P T a b :=
  ⟨fun h => .step ⟨selfT_ext hE (extV_tr ha), selfT_ext hE (extV_tr hb),
    .inl fun _ hW => world_ext hE hW ▸ ⟨tr_of_ext hO hTW hEC hE hT (extV_tr ha) ha hb h,
      tr_of_ext hO hTW hEC hE hT (extV_tr hb) hb ha (ext_symm hO hTW hEC hE hT ha hb h)⟩⟩,
    ext_of_csame hO hTW hEC hE hT ha hb⟩

end Inox.Joined
