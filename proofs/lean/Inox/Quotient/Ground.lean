/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Quotient.Stable

/-!
# The typing of data doesn't hang on the function values that the oracle admits

Whether a value has a type of data is the same for all oracles that resolve types and compare values
alike (`both_det`). A value that has a type has its erasure, at closed type arguments
(`closed_type`), so the representations of quotients are the same for all these oracles
(`typedRep_same`), and so is the discipline of the function values (`disciplined_same`): the sorts
of the program have no invariant, and the representations of quotients hold no function.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv
open Inox.Semantics.Intended (resolveT resolveA resolveP)

mutual
/-- An erased type has no refinement. -/
theorem simple_erase : ∀ t : Ty, simpleT (erase t) = true
  | .TupleType ts | .ADTType _ ts => by simpa only [erase, simpleT] using simple_eraseA ts
  | .SetType t | .BagType t => by simpa only [erase, simpleT] using simple_erase t
  | .MapType t u => by simp [erase, simpleT, simple_erase t, simple_erase u]
  | .FunctionType ts u => by simp [erase, simpleT, simple_eraseA ts, simple_erase u]
  | .RefinementType _ u _ => by simpa only [erase] using simple_erase u
  | .PiType ps u => by simp [erase, simpleT, simple_eraseP ps, simple_erase u]
  | .SigmaType ps u => by
    simp only [erase, simpleT]
    exact simple_append (simple_eraseP ps) (simple_erase u)
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp only [erase, simpleT]
theorem simple_eraseA : ∀ ts : List Ty, simpleA (erase_all ts) = true
  | [] => rfl
  | t :: ts => by simp [erase_all, simpleA, simple_erase t, simple_eraseA ts]
theorem simple_eraseP : ∀ ps : List Param, simpleA (erase_params ps) = true
  | [] => rfl
  | .Param _ t :: ps => by simp [erase_params, simpleA, simple_erase t, simple_eraseP ps]
theorem simple_append : ∀ {ts : List Ty} {u : Ty}, simpleA ts = true → simpleT u = true →
    simpleA (append_types ts [u]) = true
  | [], _, _, h => by simp [append_types, simpleA, h]
  | t :: ts, _, h, h' => by
    simp only [simpleA, Bool.and_eq_true] at h
    simp [append_types, simpleA, h.1, simple_append h.2 h']
end

theorem resolveA_length {tys : List TypeBinding} : ∀ ts : List Ty,
    (resolveA tys ts).length = ts.length
  | [] => by rw [resolveA]
  | t :: ts => by rw [resolveA]; simp [resolveA_length ts]

theorem param_types_length : ∀ ps : List Param, (param_types ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_types, param_types_length ps]

theorem zip_resolve {tys : List TypeBinding} : ∀ {vs : List Value} {ts : List Ty} {p : Value × Ty},
    p ∈ vs.zip ts → (p.1, resolveT tys p.2) ∈ vs.zip (resolveA tys ts)
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | v :: vs, t :: ts, p, h => by
    rw [resolveA]
    rcases List.mem_cons.1 h with rfl | h
    · exact .head _
    · exact .tail _ (zip_resolve h)

/-! ## Values have the erasures of their types -/

section
variable {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0)
include hT

theorem det_types {env : Env} : ∀ {vs : List Value} {ts : List Ty}, vs.length = ts.length →
    (∀ p ∈ vs.zip ts, O.DetC SQ (.has_type P env p.1 p.2) true) →
      O.DetC SQ (.have_types P env vs ts) true
  | [], [], _, _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | v :: vs, t :: ts, hl, h => hT.step fun qa hq => by
    simp only [Oracle.rhsWith]
    rw [hq.2 _ _ (h (v, t) (.head _)),
      hq.2 _ _ (det_types (by simpa using hl) fun p m => h p (.tail _ m))]; rfl

theorem det_all {env : Env} {t : Ty} : ∀ {vs : List Value},
    (∀ v ∈ vs, O.DetC SQ (.has_type P env v t) true) → O.DetC SQ (.all_have_type P env vs t) true
  | [], _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | v :: vs, h => hT.step fun qa hq => by
    simp only [Oracle.rhsWith]
    rw [hq.2 _ _ (h v (.head _)), hq.2 _ _ (det_all fun v m => h v (.tail _ m))]; rfl

theorem det_bag {env : Env} {t : Ty} : ∀ {xs : List BagEntry},
    (∀ v n, BagEntry.BagEntry v n ∈ xs → 0 < n ∧ O.DetC SQ (.has_type P env v t) true) →
      O.DetC SQ (.bag_has_type P env xs t) true
  | [], _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | .BagEntry v n :: vs, h => hT.step fun qa hq => by
    simp only [Oracle.rhsWith]
    rw [hq.2 _ _ (h v n (.head _)).2, hq.2 _ _ (det_bag fun v n m => h v n (.tail _ m))]
    simp [(h v n (.head _)).1]

theorem det_map {env : Env} {t u : Ty} : ∀ {xs : List MapEntry},
    (∀ k v, MapEntry.MapEntry k v ∈ xs →
      O.DetC SQ (.has_type P env k t) true ∧ O.DetC SQ (.has_type P env v u) true) →
      O.DetC SQ (.map_has_type P env xs t u) true
  | [], _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | .MapEntry k v :: vs, h => hT.step fun qa hq => by
    simp only [Oracle.rhsWith]
    rw [hq.2 _ _ (h k v (.head _)).1, hq.2 _ _ (h k v (.head _)).2,
      hq.2 _ _ (det_map fun k v m => h k v (.tail _ m))]; rfl

theorem det_params {tys : List TypeBinding} : ∀ {vs : List Value} {ps : List Param}
    {bs : List Binding}, vs.length = ps.length →
    (∀ p ∈ vs.zip (param_types ps), ∀ bs, O.DetC SQ (.has_type P (.Env tys bs) p.1 p.2) true) →
      O.DetC SQ (.params_have_types P (.Env tys bs) vs ps) true
  | [], [], _, _, _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp at h
  | v :: vs, .Param x t :: ps, bs, hl, h => hT.step fun qa hq => by
    simp only [Oracle.rhsWith, env_bind]
    rw [hq.2 _ _ (h (v, t) (.head _) bs),
      hq.2 _ _ (det_params (by simpa using hl) fun p m => h p (.tail _ m))]; rfl

/-- A value of the type of a field has it at the erased type arguments. -/
theorem closed_field (hO : O.Sound) {W : Id → List Ty → Bool} {T T' : List TypeBinding}
    (hE : SameEr T T') (hs : ∀ x, simpleT (resolveT T' (.TypeParameter x)) = true) {v : Value}
    (sub : ∀ (env : Env) (t : Ty), O.has_type P env v t = true →
      detB W (erase (resolveT (env_types env) t)) = true →
        O.DetC SQ (.has_type P (.Env [] []) v (erase (resolveT (env_types env) t))) true)
    (hn : ∀ (env : Env) (t : Ty), O.has_type P env v t = true →
      detB W (erase (resolveT (env_types env) t)) = true → NoFn v)
    {t : Ty} (ht : FieldOk O P t) : ∀ bs, NoFnEnv bs → detB W (erase (resolveT T' t)) = true →
      O.has_type P (.Env T bs) v t = true → O.DetC SQ (.has_type P (.Env T' bs) v t) true := by
  have hE1 : ∀ t, erase (resolveT T t) = erase (resolveT T' t) := fun t => by
    simpa only [resolveA, erase_all, List.cons.injEq, and_true] using hE [t]
  induction ht with
  | @simple t h1 =>
    intro bs _ hd h
    have h2 := sub _ _ h (by rw [show env_types (.Env T bs) = T from rfl, hE1]; exact hd)
    rw [show env_types (.Env T bs) = T from rfl, hE1, erase_simple _ (simple_resolve hs h1)] at h2
    exact h2.inv hT.rhs_sq (sq_equivalence.symm (sq_closed (simple_resolve hs h1)))
  | @ref x u p _ hp ih =>
    intro bs hb hd h
    simp only [resolveT, erase] at hd
    rw [(hT.sound hO.toSoundRest).has_type _ _ _ _ (hT.has_type h)] at h
    simp only [Bool.and_eq_true] at h
    have h1 := ih bs hb hd h.1
    have hb' := hb.cons (x := x) (hn _ _ (hT.detC _ _ h1) hd)
    have hq : O.answer (.holds P (env_bind (.Env T bs) x v) p) = true := h.2
    have h2 := hT.answer (hT.wf hq)
    rw [hq] at h2
    have h2 := h2.symm
    simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨m, r, h2, h3⟩ := h2
    have h4 : O.DetC SQ (.holds P (env_bind (.Env T' bs) x v) p) true := by
      refine hT.step fun qa _ => ?_
      obtain ⟨b, m', rfl, h5⟩ := hp (qa' := qa) hE hb' h2
      simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨m', _, h5, h3⟩
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, hq.2 _ _ h1, hq.2 _ _ h4, Bool.and_self]

/-- Values of the types of the fields have them at the erased type arguments. -/
theorem closed_params (hO : O.Sound) {W : Id → List Ty → Bool} {T T' : List TypeBinding}
    (hE : SameEr T T') (hs : ∀ x, simpleT (resolveT T' (.TypeParameter x)) = true) :
    ∀ {vs : List Value} {ps : List Param} {bs : List Binding}, (∀ v ∈ vs, ∀ (env : Env) (t : Ty),
      O.has_type P env v t = true → detB W (erase (resolveT (env_types env) t)) = true →
        O.DetC SQ (.has_type P (.Env [] []) v (erase (resolveT (env_types env) t))) true) →
      (∀ v (env : Env) (t : Ty), O.has_type P env v t = true →
        detB W (erase (resolveT (env_types env) t)) = true → NoFn v) → NoFnEnv bs →
      (∀ t ∈ param_types ps, FieldOk O P t) →
        detBs W (erase_all (resolveA T' (param_types ps))) = true →
          O.params_have_types P (.Env T bs) vs ps = true →
            O.DetC SQ (.params_have_types P (.Env T' bs) vs ps) true
  | [], [], _, _, _, _, _, _, _ => hT.step fun _ _ => by simp only [Oracle.rhsWith]
  | [], _ :: _, _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, _, h => by
    rw [(hT.sound hO.toSoundRest).params_have_types _ _ _ _ (hT.wf (q := .params_have_types ..) h)] at h
    cases h
  | v :: vs, .Param x t :: ps, bs, sub, hn, hb, hf, hd, h => by
    rw [(hT.sound hO.toSoundRest).params_have_types _ _ _ _ (hT.wf (q := .params_have_types ..) h)] at h
    simp only [Bool.and_eq_true] at h
    simp only [param_types, resolveA, erase_all, detBs, Bool.and_eq_true] at hf hd
    have h1 := closed_field hT hO hE hs (sub v (.head _)) (hn v) (hf t (.head _)) bs hb hd.1 h.1
    have h2 := closed_params hO hE hs (bs := .Binding x v :: bs) (fun w m => sub w (.tail _ m)) hn
      (hb.cons (hn v _ _ (hT.detC _ _ h1) hd.1))
      (fun t m => hf t (.tail _ m)) hd.2 h.2
    exact hT.step fun qa hq => by
      simp only [Oracle.rhsWith, env_bind, hq.2 _ _ h1, hq.2 _ _ h2, Bool.and_self]

variable (hO : O.Sound) {W : Id → List Ty → Bool} (hW : DetFields O P W) (hI : InvDet O P W)
include hO hW hI

/-- A value that has a type whose erasure is one of data has the erasure, at closed type
arguments. -/
theorem closed_type_k : ∀ (n : Nat) (v : Value), sizeOf v < n → ∀ (m : Nat) (env : Env) (T : Ty),
    sizeOf (env_types env) + sizeOf T < m → O.has_type P env v T = true →
      detB W (erase (resolveT (env_types env) T)) = true →
        O.DetC SQ (.has_type P (.Env [] []) v (erase (resolveT (env_types env) T))) true := by
  intro n
  induction n with
  | zero => intro v h; exact absurd h (Nat.not_lt_zero _)
  | succ n ihn =>
  intro v hv m
  induction m with
  | zero => intro env T h; exact absurd h (Nat.not_lt_zero _)
  | succ m ihm =>
  intro env T hm h hd
  have sub : ∀ w : Value, sizeOf w < sizeOf v → ∀ (env : Env) (T : Ty),
      O.has_type P env w T = true → detB W (erase (resolveT (env_types env) T)) = true →
        O.DetC SQ (.has_type P (.Env [] []) w (erase (resolveT (env_types env) T))) true :=
    fun w hw env T h => ihn w (by omega) _ env T (Nat.lt_succ_self _) h
  have all : ∀ {vs : List Value} (tys : List TypeBinding), (∀ w ∈ vs, sizeOf w < sizeOf v) →
      ErasesAll (fun T w => detB W T = true → O.DetC SQ (.has_type P (.Env [] []) w T) true)
        O P tys vs := fun tys hs w hw env T he h => he ▸ sub w (hs w hw) env T h
  rw [(hT.sound hO.toSoundRest).has_type _ _ _ _ (hT.has_type h)] at h
  have er : ∀ {b t : Ty}, erase b = erase (O.resolve (env_types env) t) →
      erase b = erase (O.resolve (env_types (.Env [] [])) (erase (resolveT (env_types env) t))) :=
    fun h => by
      rw [h, show env_types (.Env [] []) = [] from rfl, resolve_nil hO.toSoundRest, erase_erase,
        Intended.soundRest_resolve_eq hO.toSoundRest]
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | BVType | FPType
  | RoundingModeType =>
    simp only [resolveT, erase]
    exact hT.step fun _ _ => by simp only [Oracle.rhsWith]; exact h
  | PropType =>
    simp only [resolveT, erase]
    refine hT.step fun _ _ => ?_
    simp only [Oracle.rhsWith]; exact h
  | FunctionType | PiType => simp only [resolveT, erase, detB, Bool.false_eq_true] at hd
  | TypeParameter x =>
    dsimp only at h
    split at h
    · next y u uenv hl =>
      rw [Intended.resolveT_tp_some hl] at hd ⊢
      have := lookup_type_sizeOf hl
      exact ihm (.Env uenv []) u (by simp only [env_types]; omega) h hd
    · next hl =>
      rw [Intended.resolveT_tp_none hl]
      simp only [erase]
      refine hT.step fun _ _ => ?_
      simp only [Oracle.rhsWith, env_types, lookup_type]; exact h
  | RefinementType x u p =>
    simp only [Bool.and_eq_true] at h
    simp only [resolveT, erase] at hd ⊢
    exact ihm env u (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1 hd
  | TupleType ts =>
    dsimp only at h
    split at h
    · obtain ⟨h1, h2⟩ := erased_types hT hO rfl (all _ fun w hw => size_tuple hw) h
      simp only [resolveT, erase, detB] at hd ⊢
      have := det_types hT h1 fun p m => h2 p m (detBs_mem hd _ (List.of_mem_zip (a := p.1) m).2)
      exact hT.step fun qa hq => by simp only [Oracle.rhsWith]; exact hq.2 _ _ this
    · cases h
  | SigmaType ps u =>
    dsimp only at h
    split at h
    · obtain ⟨h1, h2⟩ := erased_sigma hT hO rfl (all _ fun w hw => size_tuple hw) h
      simp only [resolveT, erase, detB] at hd ⊢
      have := det_types hT h1 fun p m => h2 p m (detBs_mem hd _ (List.of_mem_zip (a := p.1) m).2)
      exact hT.step fun qa hq => by simp only [Oracle.rhsWith]; exact hq.2 _ _ this
    · cases h
  | SetType u =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [resolveT, erase, detB] at hd ⊢
      have := det_all hT fun x hx => sub x (size_set hx) env u (all_typed hT hO h.2.1 x hx) hd
      refine hT.step fun qa hq => ?_
      simp only [Oracle.rhsWith, Bool.and_eq_true]
      exact ⟨by simpa only [decide_eq_true_eq] using er h.1, hq.2 _ _ this,
        by simpa only [decide_eq_true_eq] using h.2.2⟩
    · cases h
  | BagType u =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [resolveT, erase, detB] at hd ⊢
      have := det_bag hT fun x n hx => ⟨(bag_typed hT hO h.2.1 x n hx).1,
        sub x (size_bag hx) env u (bag_typed hT hO h.2.1 x n hx).2 hd⟩
      refine hT.step fun qa hq => ?_
      simp only [Oracle.rhsWith, Bool.and_eq_true]
      exact ⟨by simpa only [decide_eq_true_eq] using er h.1, hq.2 _ _ this,
        by simpa only [decide_eq_true_eq] using h.2.2⟩
    · cases h
  | MapType u w =>
    dsimp only at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [resolveT, erase, detB, Bool.and_eq_true] at hd ⊢
      have t := map_typed hT hO h.2.2.1
      have := det_map hT fun x v hx => ⟨sub x (size_map_key hx) env u (t x v hx).1 hd.1,
        sub v (size_map_val hx) env w (t x v hx).2 hd.2⟩
      have h3 := sub _ size_map_default env w h.2.1 hd.2
      refine hT.step fun qa hq => ?_
      simp only [Oracle.rhsWith, Bool.and_eq_true]
      exact ⟨⟨by simpa only [decide_eq_true_eq] using er h.1.1,
        by simpa only [decide_eq_true_eq] using er h.1.2⟩, hq.2 _ _ h3, hq.2 _ _ this,
        by simpa only [decide_eq_true_eq] using h.2.2.2⟩
    · cases h
  | ADTType s args =>
    cases P with
    | Program fs cs ss is eqm ft =>
    dsimp only at h
    split at h
    · next c tps vs =>
      split at h
      · next c1 s2 fields hc =>
        split at h
        · next s3 tparams inv eqv hs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, htps⟩, h1, hinv⟩ := h
          rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at htps
          rw [resolveT] at hd ⊢
          simp only [erase, detB, Bool.and_eq_true, ← htps] at hd ⊢
          obtain ⟨i2, i3⟩ := hW s tps c c1 fields hd.2 hc
          have i4 := i3 (erase_all (resolveA (bind_types tparams tps []) (param_types fields)))
            (by simp only [fieldTys, hc, hs])
          have := closed_params hT hO (T := bind_types tparams args (env_types env))
            (T' := bind_types tparams tps []) (fun ts => by rw [erase_bindA, ← htps])
            (fun x => bind_simple hd.1) (vs := vs) (fun w hw => sub w (size_adt hw))
            (fun _ _ _ h h' => noFn_typed hT hO.toSoundRest hW h h') .nil i2 i4 h1
          have e : tps = erase_all (O.resolve_all (env_types (.Env [] [])) tps) := by
            rw [show env_types (.Env [] []) = [] from rfl, resolveAll_nil hO.toSoundRest,
              erase_simpleA _ hd.1]
          have hi : ∀ f, inv = some f →
              O.DetC SQ (.invariant_holds (.Program fs cs ss is eqm ft) f tps [] (.ADTV c tps vs))
                true := by
            rintro f rfl
            have hq : O.answer (.invariant_holds (.Program fs cs ss is eqm ft) f args
              (env_types env) (.ADTV c tps vs)) = true := hinv
            have h2 := hT.answer (hT.wf hq)
            rw [hq] at h2
            have h2 := h2.symm
            simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at h2
            obtain ⟨m, r, h2⟩ := h2
            refine hT.step fun qa _ => ?_
            obtain ⟨b, m', rfl, h3⟩ := hI hd.2 hd.1 hc hs e.symm ‹_› (qa' := qa)
              (by rw [Intended.soundRest_resolve_all_eq hO.toSoundRest]; exact htps.symm) e.symm h2.1
            simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨m', _, h3, h2.2⟩
          refine hT.step fun qa hq => ?_
          simp only [Oracle.rhsWith, hc, hs, Bool.and_eq_true]
          exact ⟨⟨by simp, by simp only [decide_eq_true_eq]; exact e⟩,
            hq.2 _ _ this, by
              cases inv with
              | none => rfl
              | some f => exact hq.2 _ _ (hi f rfl)⟩
        · cases h
      · cases h
    · cases h

theorem closed_type {v : Value} {env : Env} {T : Ty} (h : O.has_type P env v T = true)
    (hd : detB W (erase (resolveT (env_types env) T)) = true) :
    O.DetC SQ (.has_type P (.Env [] []) v (erase (resolveT (env_types env) T))) true :=
  closed_type_k hT hO hW hI _ v (Nat.lt_succ_self _) _ env T (Nat.lt_succ_self _) h hd

end

/-! ## The representations of quotients -/

/-- The sorts whose values hold no function, not in representations either, at such types. -/
def dataSort (E : Bool → Id → Bool) (s : Id) (ts : List Ty) : Bool := E true s && cmpA E true ts

section
variable {E : Bool → Id → Bool}

mutual
theorem detB_cmp : ∀ {t : Ty}, simpleT t = true → cmpT E true t = true →
    detB (dataSort E) t = true
  | .TupleType ts, h, h' => by
    simp only [simpleT, cmpT] at h h'; simpa only [detB] using detBs_cmp h h'
  | .SetType t, h, h' | .BagType t, h, h' => by
    simp only [simpleT, cmpT] at h h'; simpa only [detB] using detB_cmp h h'
  | .MapType t u, h, h' => by
    simp only [simpleT, cmpT, Bool.and_eq_true] at h h'
    simp [detB, detB_cmp h.1 h'.1, detB_cmp h.2 h'.2]
  | .ADTType s ts, h, h' => by
    simp only [simpleT, cmpT] at h h'; simpa [detB, dataSort, h] using h'
  | .FunctionType _ _, _, h | .PiType _ _, _, h | .PropType, _, h => by simp [cmpT] at h
  | .RefinementType _ _ _, h, _ | .SigmaType _ _, h, _ => by simp [simpleT] at h
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .TypeParameter _, _, _ => by simp only [detB]
theorem detBs_cmp : ∀ {ts : List Ty}, simpleA ts = true → cmpA E true ts = true →
    detBs (dataSort E) ts = true
  | [], _, _ => rfl
  | t :: ts, h, h' => by
    simp only [simpleA, cmpA, Bool.and_eq_true] at h h'
    simp [detBs, detB_cmp h.1 h'.1, detBs_cmp h.2 h'.2]
end
end

/-- The quotients of the program are of data, and the fields of the sorts of data are only refined by
predicates that have the same results whatever is assumed of propositions. -/
structure DataProgram (E : Bool → Id → Bool) (O : Oracle) (P : Program) : Prop where
  field : ∀ c k s fs, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) → E true s = true →
    ∀ t ∈ param_types fs, FieldOk O P t
  quot : ∀ c s f, ctorSort P c = some s → sort_equality P c = some f → E true s = true

theorem DataProgram.sorts {E : Bool → Id → Bool} {O : Oracle} {P : Program}
    (h : DataProgram E O P) (hC : SortsCmp E P) : DetFields O P (dataSort E) := by
  intro s θ c k fs hs hk
  simp only [dataSort, Bool.and_eq_true] at hs
  refine ⟨h.field c k s fs hk hs.1, fun ts hf => detBs_cmp ?_ ?_⟩
  · cases P with
    | Program fns cs ss is eqm ft =>
    simp only [fieldTys] at hf
    split at hf
    · split at hf <;> cases hf
      exact simple_eraseA _
    · cases hf
  · exact hC.fields true c s θ ts (by
      cases P; simp only [ctors] at hk; simp only [ctorSort, hk]) hs.1 hs.2 (.inl rfl) hf

/-- The value of a quotient that holds a representation has a type of data. -/
theorem typedRep_det {E : Bool → Id → Bool} {P P0 : Program} {O : Oracle}
    (hT : O.TypingWF P0) (hO : O.Sound) (hP : DataProgram E O P) {f : Id} {tps : List Ty} {x : Value}
    (h : TypedRep (CmpArgs E) O P f tps x) : ∃ c env s args, sort_equality P c = some f ∧
      O.has_type P env (.ADTV c tps [x]) (.ADTType s args) = true ∧
        erase (resolveT (env_types env) (.ADTType s args)) = .ADTType s tps ∧
          detB (dataSort E) (.ADTType s tps) = true := by
  obtain ⟨hc, c, env, s, args, he, h⟩ := h
  have h0 := h
  rw [(hT.sound hO.toSoundRest).has_type _ _ _ _ (hT.has_type h)] at h0
  have key : erase_all (resolveA (env_types env) args) = tps ∧ ctorSort P c = some s := by
    cases P with
    | Program fns cs ss is eqm ft =>
    dsimp only at h0
    split at h0
    · next c1 s2 fields hk =>
      split at h0
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
        obtain ⟨⟨rfl, h1⟩, -⟩ := h0
        rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at h1
        exact ⟨h1.symm, by simp [ctorSort, hk]⟩
      · cases h0
    · cases h0
  refine ⟨c, env, s, args, he, h, by simp only [resolveT, erase, key.1], ?_⟩
  have hs : simpleA tps = true := key.1 ▸ simple_eraseA _
  have hq := hP.quot c s f key.2 he
  simp [detB, dataSort, hs, hq, show cmpA E true tps = true from hc]

/-- The representations of the quotients hold no function. -/
theorem noFn_rep {E : Bool → Id → Bool} {P P0 : Program} {O : Oracle}
    (hT : O.TypingWF P0) (hO : O.Sound) (hP : DataProgram E O P) (hC : SortsCmp E P) {f : Id}
    {tps : List Ty} {x : Value} (h : TypedRep (CmpArgs E) O P f tps x) : NoFn x := by
  obtain ⟨c, env, s, args, -, h, e, hd⟩ := typedRep_det hT hO hP h
  cases noFn_typed hT hO.toSoundRest (hP.sorts hC) h (e ▸ hd) with
  | scalar h => cases h
  | adt h => exact h x (.head _)

/-- The representations of the quotients are the same for all the oracles. -/
theorem typedRep_same {E : Bool → Id → Bool} {P P0 P0' : Program} {O O' : Oracle}
    (hT : O.TypingWF P0) (hO : O.Sound) (hT' : O'.TypingWF P0') (hr : SameRest O O')
    (hP : DataProgram E O P) (hC : SortsCmp E P)
    (hI : InvDet O P (dataSort E)) {f : Id} {tps : List Ty} {x : Value}
    (h : TypedRep (CmpArgs E) O P f tps x) : TypedRep (CmpArgs E) O' P f tps x := by
  have hc := h.1
  obtain ⟨c, env, s, args, he, h, e, hd⟩ := typedRep_det hT hO hP h
  have hW := hP.sorts hC
  have h1 := closed_type hT hO hW hI h (e ▸ hd)
  rw [e] at h1
  obtain ⟨β, d, d'⟩ := both_det (P := P) hT hT' hr hO.toSoundRest hW hI (v := .ADTV c tps [x]) (vs := []) hd
  cases hT.detC_functional h1 d
  exact ⟨hc, c, _, s, tps, he, hT'.detC _ _ d'⟩

end Inox.Quotient
