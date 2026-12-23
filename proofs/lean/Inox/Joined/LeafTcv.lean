/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.TypedEval

/-!
# The typed relation with a leaf relation relates values of type-checked closures

Without a leaf relation, `TR` also relates closures by their values, whatever their bodies. With one
that relates to values of type-checked closures, related values are such values on both sides
(`trq_tcv`), so that the leaf relation may ask of the arguments of its closures that Inox types them.
-/

namespace Inox.Joined
open Inox.Semantics

section
variable {O : Oracle} {P : Program}

theorem tcv_unref : ∀ {T : Ty} {v : Value}, TCV O P (unrefTy T) v → TCV O P T v
  | .RefinementType _ T _, v, h => .refine (tcv_unref (T := T) (by simpa only [unrefTy] using h))
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType .., _, h | .FPType .., _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .TupleType _, _, h | .SetType _, _, h | .BagType _, _, h
  | .MapType .., _, h | .FunctionType .., _, h | .PropType, _, h | .PiType .., _, h
  | .SigmaType .., _, h | .ADTType .., _, h => by simpa only [unrefTy] using h

/-- Values of the shape of a first-order type are values of the type whose closures, of which they
have none, are type checked. -/
theorem tcv_of_valTy : ∀ (s : Nat) (T : Ty) (v : Value), sizeOf v < s → FoTy P T →
    valTy (pCs P) (pSs P) T v = true → TCV O P T v := by
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs : List Value), (∀ x ∈ xs, sizeOf x < s) →
        foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
        valTys (pCs P) (pSs P) Ts xs = true → TCVL O P Ts xs := by
      intro Ts
      induction Ts with
      | nil => intro xs _ _ h; cases xs <;> simp only [valTys, Bool.false_eq_true] at h; exact .nil
      | cons U Us ihs =>
        intro xs hs hF h
        cases xs <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at h
        simp only [foTys, Bool.and_eq_true] at hF
        exact .cons (ih U _ (hs _ List.mem_cons_self) hF.1 h.1)
          (ihs _ (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hF.2 h.2)
    intro T0 v hs hT0 h0
    obtain ⟨hf, hv, hnr⟩ := unref_fo_valTy (cs := pCs P) (ss := pSs P)
      (E := foSorts (pCs P) (pSs P)) T0 v
    have hT : FoTy P (unrefTy T0) := hf.trans hT0
    have h := hv.trans h0
    refine tcv_unref ?_
    generalize unrefTy T0 = T at hT h hnr
    clear hf hv h0 hT0
    cases T
    case RefinementType x U p => exact absurd rfl (hnr x U p)
    case TupleType Ts =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [FoTy, foTy] at hT
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact .tuple (hl Ts _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h)
    case ADTType sn tps =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [Value.ADTV.sizeOf_spec] at hs
      split at h
      · rename_i Fs hFs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .adt hFs (hl _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
          (ctorTys_foTys hFs hT) h.2) h.1
      · simp at h
    case SetType U =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [FoTy, foTy] at hT
      simp only [Value.SetV.sizeOf_spec] at hs
      simp only [Bool.and_eq_true] at h
      exact .set (tcve_iff.2 fun x hx => ih U x (by have := List.sizeOf_lt_of_mem hx; omega) hT
        (valAll_iff.mp h.1 x hx)) h.2
    case MapType K V =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [FoTy, foTy, Bool.and_eq_true] at hT
      simp only [Value.MapV.sizeOf_spec] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine .map (tcvm_iff.2 fun a b hm => ?_) (ih V _ (by omega) hT.2 h.1.1.2) ⟨h.1.2, h.2⟩
      have := List.sizeOf_lt_of_mem hm
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      have hv := valMap_iff.mp h.1.1.1 _ hm
      exact ⟨ih K a (by omega) hT.1 hv.1, ih V b (by omega) hT.2 hv.2⟩
    all_goals first
      | (simp [FoTy, foTy] at hT; done)
      | exact .base (by simpa only [valTy] using h)

theorem tcvl_of_trl : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, FoTy P T) →
    TRL O P Ts xs ys → TCVL O P Ts xs
  | _, _, _, _, .nil => .nil
  | _, _, _, hT, .cons h t => .cons (tcv_of_valTy _ _ _ (Nat.lt_succ_self _) (hT _ (.head _))
      (tr_valTy h)) (tcvl_of_trl (fun U hU => hT U (.tail _ hU)) t)

theorem tcv_closure {O : Oracle} {P : Program} {Ts : List Ty} {U : Ty} {v : Value}
    (h : TCV O P (.FunctionType Ts U) v) : ∃ ps b e, v = .ClosureV ps b e := by
  cases h with
  | base h => simp [baseV] at h
  | clo => exact ⟨_, _, _, rfl⟩

/-- The parameters of a closure of `TCV` are of the types of the parameters of its type. -/
theorem tcv_params {O : Oracle} (hO : O.SoundRest) {P : Program} {Ts : List Ty} {U : Ty}
    {ps : List Param} {b : Expr} {e : Env} (h : TCV O P (.FunctionType Ts U) (.ClosureV ps b e)) :
    erase_all (O.resolve_all (env_types e) (param_types ps)) = Ts := by
  cases h with
  | base h => simp [baseV] at h
  | clo _ _ _ _ _ _ _ hag =>
    simp only [env_types]
    rw [Intended.soundRest_resolve_all_eq hO, tyAgree_map hag]

/-- Values of `Γ` in environments related with a leaf relation, on both sides. -/
theorem ctxV_both {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (hdom : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → lookup_var vs2 x ≠ .Stuck)
    (hstk : ∀ x T, ibVarTy Γ x = some T → lookup_var vs1 x = .Stuck → lookup_var vs2 x = .Stuck)
    (h : ∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → lookup_var vs2 x = .Ok a' →
      TCV O P (erase T) a ∧ TCV O P (erase T) a') :
    (∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → TCV O P (erase T) a) ∧
      ∀ x T a, ibVarTy Γ x = some T → lookup_var vs2 x = .Ok a → TCV O P (erase T) a := by
  refine ⟨fun x T a hx ha => ?_, fun x T a hx ha => ?_⟩
  · rcases Inox.Canon.lookup_cases vs2 x with ⟨a', h2⟩ | h2
    · exact (h x T a a' hx ha h2).1
    · exact absurd h2 (hdom x T a hx ha)
  · rcases Inox.Canon.lookup_cases vs1 x with ⟨a', h1⟩ | h1
    · exact (h x T a' a hx h1 ha).2
    · rw [hstk x T hx h1] at ha; cases ha

mutual
/-- Values related with a leaf relation that relates to values of type-checked closures are such
values. -/
theorem trq_tcv : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq O P l T a b →
    (∃ L, l = some L ∧ ∀ Ts U b c, L Ts U b c →
      TCV O P (.FunctionType Ts U) b ∧ TCV O P (.FunctionType Ts U) c) →
    TCV O P T a ∧ TCV O P T b
  | _, _, _, _, .base h, _ => ⟨.base h, .base h⟩
  | _, _, _, _, .tuple h, hL => ⟨.tuple (trlq_tcv h hL).1, .tuple (trlq_tcv h hL).2⟩
  | _, _, _, _, .adt hF h _ hta, hL =>
    ⟨.adt hF (trlq_tcv h hL).1 hta, .adt hF (trlq_tcv h hL).2 hta⟩
  | _, _, _, _, .fo .., hL => by obtain ⟨_, h, _⟩ := hL; cases h
  | _, _, _, _, .comp h hl _ _, hL => by
    refine ⟨(trq_tcv h hL).1, ?_⟩
    obtain ⟨L, h1, h2⟩ := hL
    cases h1; exact (h2 _ _ _ _ hl).2
  | _, _, _, _, .sem h _ _, hL => by
    obtain ⟨L, h1, h2⟩ := hL
    cases h1; exact h2 _ _ _ _ h
  | _, _, _, _, .prop (hsd := _) Γ hfv hdom hval hstk, hL => by
    have hv := ctxV_both hdom hstk fun x T a a' h1 h2 h3 => trq_tcv (hval x T a a' h1 h2 h3) hL
    obtain ⟨L, h1, -⟩ := hL
    have hs := ((‹SideC _ (CtxBound Γ _ _ ∧ CtxBound Γ _ _)›).out L h1).2
    exact ⟨.prop Γ hfv hs.1 hv.1, .prop Γ hfv hs.2 hv.2⟩
  | _, _, _, _, .set h hok, hL => ⟨.set (treq_tcv h hL).1 hok.1, .set (treq_tcv h hL).2 hok.2⟩
  | _, _, _, _, .bag (hsd := _) h, hL => by
    have hv := trbq_tcv h hL
    obtain ⟨L, h1, -⟩ := hL
    have hs := (‹Side _ (erase _ = erase _)›).out L h1
    exact ⟨.bag hv.1 hs, .bag hv.2 hs⟩
  | _, _, _, _, .map h hd hok, hL =>
    ⟨.map (trmq_tcv h hL).1 (trq_tcv hd hL).1 ⟨hok.1, hok.2.2⟩,
      .map (trmq_tcv h hL).2 (trq_tcv hd hL).2 ⟨hok.2.1, hok.2.2⟩⟩
  | _, _, _, _, .mapS _ h hd hok, hL => by
    have hv := fun κ => trmq_tcv (h κ) hL
    refine ⟨.map (tcvm_iff.2 fun k w hm => ?_) (trq_tcv hd hL).1 ⟨hok.1, hok.2.2⟩,
      .map (tcvm_iff.2 fun k w hm => ?_) (trq_tcv hd hL).2 ⟨hok.2.1, hok.2.2⟩⟩
    · exact tcvm_iff.1 (hv _).1 k w (mem_clsE_self hm)
    · exact tcvm_iff.1 (hv _).2 k w (mem_clsE_self hm)
  | _, _, _, _, .refine h, hL => ⟨.refine (trq_tcv h hL).1, .refine (trq_tcv h hL).2⟩
  | _, _, _, _, .perm hT ha hb _, _ =>
    ⟨tcv_of_valTy _ _ _ (Nat.lt_succ_self _) hT ha, tcv_of_valTy _ _ _ (Nat.lt_succ_self _) hT hb⟩
  | _, _, _, _, .clo (hsd := _) GT hGT σ Γ hb hdom hval hstk hag, hL => by
    have hv := ctxV_both hdom hstk fun x T a a' h1 h2 h3 => trq_tcv (hval x T a a' h1 h2 h3) hL
    obtain ⟨L, h1, -⟩ := hL
    have hs := ((‹SideC _ (CtxBound Γ _ (.Lambda _ _) ∧ CtxBound Γ _ (.Lambda _ _))›).out L h1).2
    exact ⟨.clo GT hGT σ Γ hb hs.1 hv.1 hag, .clo GT hGT σ Γ hb hs.2 hv.2 hag⟩

theorem trlq_tcv : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq O P l Ts xs ys →
    (∃ L, l = some L ∧ ∀ Ts U b c, L Ts U b c →
      TCV O P (.FunctionType Ts U) b ∧ TCV O P (.FunctionType Ts U) c) →
    TCVL O P Ts xs ∧ TCVL O P Ts ys
  | _, _, _, _, .nil, _ => ⟨.nil, .nil⟩
  | _, _, _, _, .cons h t, hL =>
    ⟨.cons (trq_tcv h hL).1 (trlq_tcv t hL).1, .cons (trq_tcv h hL).2 (trlq_tcv t hL).2⟩

theorem treq_tcv : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq O P l T xs ys →
    (∃ L, l = some L ∧ ∀ Ts U b c, L Ts U b c →
      TCV O P (.FunctionType Ts U) b ∧ TCV O P (.FunctionType Ts U) c) →
    TCVE O P T xs ∧ TCVE O P T ys
  | _, _, _, _, .nil, _ => ⟨.nil, .nil⟩
  | _, _, _, _, .cons h t, hL =>
    ⟨.cons (trq_tcv h hL).1 (treq_tcv t hL).1, .cons (trq_tcv h hL).2 (treq_tcv t hL).2⟩

theorem trbq_tcv : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq O P l T xs ys →
    (∃ L, l = some L ∧ ∀ Ts U b c, L Ts U b c →
      TCV O P (.FunctionType Ts U) b ∧ TCV O P (.FunctionType Ts U) c) →
    TCVB O P T xs ∧ TCVB O P T ys
  | _, _, _, _, .nil, _ => ⟨.nil, .nil⟩
  | _, _, _, _, .cons h t, hL =>
    ⟨.cons (trq_tcv h hL).1 (trbq_tcv t hL).1, .cons (trq_tcv h hL).2 (trbq_tcv t hL).2⟩

theorem trmq_tcv : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq O P l K V xs ys →
    (∃ L, l = some L ∧ ∀ Ts U b c, L Ts U b c →
      TCV O P (.FunctionType Ts U) b ∧ TCV O P (.FunctionType Ts U) c) →
    TCVM O P K V xs ∧ TCVM O P K V ys
  | _, _, _, _, _, .nil, _ => ⟨.nil, .nil⟩
  | _, _, _, _, _, .cons h hv t, hL =>
    ⟨.cons (trq_tcv h hL).1 (trq_tcv hv hL).1 (trmq_tcv t hL).1,
      .cons (trq_tcv h hL).2 (trq_tcv hv hL).2 (trmq_tcv t hL).2⟩
end

end
end Inox.Joined
