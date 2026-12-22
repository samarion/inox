/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Quotient.Respect
import Inox.Quotient.Decide
import Inox.Quotient.Exists

/-!
# Equivalent function values obey the discipline alike

The rules of a table of declarations give a function the same types at type arguments that match
(`Decls.stable`), and equivalent values are representations alike (`respRep_typed`). So the values
equivalent to one that obeys the discipline do (`disciplined_ev`), and the oracle of `Exists.lean`
admits all of them or none.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.Equivalent Inox.Semantics.Intended

/-! ## Types that match -/

/-- Matching types resolve to types without refinements alike. -/
theorem pair_simple_k : ∀ (n : Nat) (tys1 tys2 : List TypeBinding),
    sizeOf tys1 + sizeOf tys2 < n → ∀ m : Nat,
    (∀ (t u : Ty) rho ps, sizeOf t < m → pair_type tys1 tys2 rho t u = some ps →
      simpleT (resolveT tys1 t) = simpleT (resolveT tys2 u)) ∧
    (∀ (ts us : List Ty) rho ps, sizeOf ts < m → pair_types tys1 tys2 rho ts us = some ps →
      simpleA (resolveA tys1 ts) = simpleA (resolveA tys2 us))
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, _, 0 =>
    ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, tys1, tys2, hn, m + 1 => by
    have ihO : ∀ a b, sizeOf a + sizeOf b < n → ∀ t u ps, pair_type a b [] t u = some ps →
        simpleT (resolveT a t) = simpleT (resolveT b u) := fun a b h t u ps hp =>
      (pair_simple_k n a b h (sizeOf t + 1)).1 t u [] ps (Nat.lt_succ_self _) hp
    have ihI := pair_simple_k (n + 1) tys1 tys2 hn m
    refine ⟨?_, ?_⟩
    · intro t u rho ps ht hp
      rw [pair_type_unfold] at hp
      by_cases h1 : bound tys1 t = true
      · obtain ⟨x, rfl⟩ := bound_tp h1
        obtain ⟨a, t1, tenv, hl1⟩ := bound_iff.1 h1
        rw [ite_eq_left h1] at hp
        rw [resolveT_tp_some hl1]
        have s1 := Inox.Equivalent.lookup_type_size hl1
        by_cases h2 : bound tys2 u = true
        · obtain ⟨y, rfl⟩ := bound_tp h2
          obtain ⟨b, u1, uenv, hl2⟩ := bound_iff.1 h2
          have s2 := Inox.Equivalent.lookup_type_size hl2
          rw [ite_eq_left h2, bound_left_eq, hl1] at hp
          dsimp only at hp
          rw [bound_right_eq, hl2] at hp
          dsimp only at hp
          rw [resolveT_tp_some hl2]
          cases hq : pair_type tenv uenv [] t1 u1 with
          | none => rw [hq] at hp; cases hp
          | some qs => exact ihO _ _ (by omega) _ _ _ hq
        · rw [ite_eq_right h2, unfold_left_eq, hl1] at hp
          dsimp only at hp
          cases hq : pair_type tenv tys2 [] t1 u with
          | none => rw [hq] at hp; cases hp
          | some qs => exact ihO _ _ (by omega) _ _ _ hq
      · rw [ite_eq_right h1] at hp
        by_cases h2 : bound tys2 u = true
        · obtain ⟨y, rfl⟩ := bound_tp h2
          obtain ⟨b, u1, uenv, hl2⟩ := bound_iff.1 h2
          have s2 := Inox.Equivalent.lookup_type_size hl2
          rw [ite_eq_left h2, unfold_right_eq, hl2] at hp
          dsimp only at hp
          rw [resolveT_tp_some hl2]
          cases hq : pair_type tys1 uenv [] t u1 with
          | none => rw [hq] at hp; cases hp
          | some qs => exact ihO _ _ (by omega) _ _ _ hq
        · rw [ite_eq_right h2] at hp
          cases t <;> cases u <;> simp only [pair_shape, reduceCtorEq] at hp
          case TypeParameter.TypeParameter x y =>
            have e := Equivalent.pairs_if_some hp
            simp only [decide_eq_true_eq] at e
            obtain ⟨e, -⟩ := e
            subst e
            rw [resolveT_tp_none (lookup_none_of_not_bound h1),
              resolveT_tp_none (lookup_none_of_not_bound h2)]
          all_goals simp only [resolveT, simpleT]
          all_goals (simp only [Ty.TupleType.sizeOf_spec, Ty.SetType.sizeOf_spec,
            Ty.BagType.sizeOf_spec, Ty.MapType.sizeOf_spec, Ty.FunctionType.sizeOf_spec,
            Ty.ADTType.sizeOf_spec] at ht)
          all_goals first
            | rw [ihI.1 _ _ _ _ (by omega) hp]
            | rw [ihI.2 _ _ _ _ (by omega) hp]
            | (obtain ⟨xs, ys, h1', h2', -⟩ := join_some hp
               first
               | (have e1 := (Equivalent.pairs_if_some h1').1
                  simp only [decide_eq_true_eq] at e1
                  subst e1
                  rw [ihI.2 _ _ _ _ (by omega) h2'])
               | rw [ihI.1 _ _ _ _ (by omega) h1', ihI.1 _ _ _ _ (by omega) h2']
               | rw [ihI.2 _ _ _ _ (by omega) h1', ihI.1 _ _ _ _ (by omega) h2'])
    · intro ts us rho ps ht hp
      cases ts with
      | nil => cases us with
        | nil => simp only [resolveA, simpleA]
        | cons _ _ => simp [pair_types] at hp
      | cons t ts => cases us with
        | nil => simp [pair_types] at hp
        | cons u us =>
          simp only [pair_types] at hp
          obtain ⟨xs, ys, h1, h2, -⟩ := join_some hp
          simp only [List.cons.sizeOf_spec] at ht
          simp only [resolveA, simpleA]
          rw [ihI.1 t u rho xs (by omega) h1, ihI.2 ts us rho ys (by omega) h2]

mutual
theorem erase_simple : ∀ t : Ty, simpleT t = true → erase t = t
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [simpleT] at h; simp only [erase, erase_simpleA ts h]
  | .SetType t, h | .BagType t, h => by
    simp only [simpleT] at h; simp only [erase, erase_simple t h]
  | .MapType t u, h => by
    simp only [simpleT, Bool.and_eq_true] at h
    simp only [erase, erase_simple t h.1, erase_simple u h.2]
  | .FunctionType ts u, h => by
    simp only [simpleT, Bool.and_eq_true] at h
    simp only [erase, erase_simpleA ts h.1, erase_simple u h.2]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [simpleT] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp only [erase]
theorem erase_simpleA : ∀ ts : List Ty, simpleA ts = true → erase_all ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [simpleA, Bool.and_eq_true] at h
    simp only [erase_all, erase_simple t h.1, erase_simpleA ts h.2]
end

/-- A type that matches one that resolves to a type without refinements resolves to it too. -/
theorem pair_resolve_eq {ta tb : List TypeBinding} {rho ps : List IdPair} {t u : Ty}
    (h : pair_type ta tb rho t u = some ps) (hs : simpleT (resolveT ta t) = true) :
    resolveT tb u = resolveT ta t := by
  have h1 := (pair_simple_k _ ta tb (Nat.lt_succ_self _) _).1 t u rho ps (Nat.lt_succ_self _) h
  have h2 := (pair_resolve_k _ ta tb (Nat.lt_succ_self _) _).1 t u rho ps (Nat.lt_succ_self _) h
  rw [erase_simple _ hs, erase_simple _ (h1 ▸ hs)] at h2
  exact h2.symm

/-- The resolution of a type is that of its parameters. -/
theorem resolve_congr {ta tb : List TypeBinding}
    (h : ∀ x, resolveT ta (.TypeParameter x) = resolveT tb (.TypeParameter x)) :
    ∀ n : Nat, (∀ t : Ty, sizeOf t < n → resolveT ta t = resolveT tb t) ∧
      (∀ ts : List Ty, sizeOf ts < n → resolveA ta ts = resolveA tb ts) ∧
      ∀ ps : List Param, sizeOf ps < n → resolveP ta ps = resolveP tb ps
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨i1, i2, i3⟩ := resolve_congr h n
    refine ⟨fun t ht => ?_, fun ts ht => ?_, fun ps ht => ?_⟩
    · cases t <;> first
        | exact h _
        | (simp only [resolveT]; done)
        | (simp only [Ty.TupleType.sizeOf_spec, Ty.SetType.sizeOf_spec, Ty.BagType.sizeOf_spec,
            Ty.MapType.sizeOf_spec, Ty.FunctionType.sizeOf_spec, Ty.ADTType.sizeOf_spec,
            Ty.RefinementType.sizeOf_spec, Ty.PiType.sizeOf_spec, Ty.SigmaType.sizeOf_spec] at ht
           simp only [resolveT]
           first
           | rw [i1 _ (by omega), i1 _ (by omega)]
           | rw [i2 _ (by omega), i1 _ (by omega)]
           | rw [i3 _ (by omega), i1 _ (by omega)]
           | rw [i1 _ (by omega)]
           | rw [i2 _ (by omega)])
    · cases ts with
      | nil => simp only [resolveA]
      | cons t ts =>
        simp only [List.cons.sizeOf_spec] at ht
        simp only [resolveA]
        rw [i1 _ (by omega), i2 _ (by omega)]
    · cases ps with
      | nil => simp only [resolveP]
      | cons p ps =>
        obtain ⟨x, t⟩ := p
        simp only [List.cons.sizeOf_spec, Param.Param.sizeOf_spec] at ht
        simp only [resolveP]
        rw [i1 _ (by omega), i3 _ (by omega)]

theorem resolve_bind {x y : Id} {xs : List Id} {t : Ty} {ts : List Ty} {tys : List TypeBinding} :
    resolveT (bind_types (y :: xs) (t :: ts) tys) (.TypeParameter x) =
      if x = y then resolveT tys t else resolveT (bind_types xs ts tys) (.TypeParameter x) := by
  by_cases e : x = y
  · rw [resolveT_tp_some (a := y) (u := t) (uenv := tys) (by simp [bind_types, lookup_type, e])]
    simp [e]
  · simp only [e, ite_false]
    cases hl : lookup_type (bind_types xs ts tys) x with
    | none => rw [resolveT_tp_none hl, resolveT_tp_none (by simp [bind_types, lookup_type, e, hl])]
    | some b =>
      obtain ⟨z, u, uenv⟩ := b
      rw [resolveT_tp_some hl, resolveT_tp_some (by simp only [bind_types, lookup_type, e, dite_false]; exact hl)]

/-- Type arguments that match, where the first resolve to types without refinements, are of the
same types. -/
theorem bind_resolve {ta tb : List TypeBinding} {rho : List IdPair} {x : Id} :
    ∀ {xs : List Id} {ts us : List Ty} {ps : List IdPair}, pair_types ta tb rho ts us = some ps →
      (x ∈ xs → simpleT (resolveT (bind_types xs ts ta) (.TypeParameter x)) = true) →
      resolveT (bind_types xs us tb) (.TypeParameter x) =
        resolveT (bind_types xs ts ta) (.TypeParameter x)
  | [], _, _, _, _, _ => by simp only [bind_types, resolveT_nil]
  | _ :: _, [], [], _, _, _ => by simp only [bind_types, resolveT_nil]
  | _ :: _, [], _ :: _, _, h, _ => by simp [pair_types] at h
  | _ :: _, _ :: _, [], _, h, _ => by simp [pair_types] at h
  | y :: xs, t :: ts, u :: us, ps, h, hs => by
    simp only [pair_types] at h
    obtain ⟨as, bs, h1, h2, -⟩ := join_some h
    simp only [resolve_bind] at hs ⊢
    split
    · next e => simp only [e, ite_true] at hs; exact pair_resolve_eq h1 (hs (.head _))
    · next e =>
      simp only [e, ite_false] at hs
      exact bind_resolve h2 fun m => hs (.tail _ m)

theorem bind_simple {x : Id} : ∀ {xs : List Id} {θ : List Ty}, simpleA θ = true →
    simpleT (resolveT (bind_types xs θ []) (.TypeParameter x)) = true
  | [], _, _ | _ :: _, [], _ => by simp only [bind_types, resolveT_nil, simpleT]
  | y :: xs, t :: θ, h => by
    simp only [simpleA, Bool.and_eq_true] at h
    rw [resolve_bind]
    split
    · rw [resolveT_nil]; exact h.1
    · exact bind_simple h.2

section
variable {O : Oracle} {P : Program}

/-- Type arguments that match give the parameters of a function the same types. -/
theorem sameTys_pair (hO : O.SoundRest) {ta tb tys : List TypeBinding} {rho ps : List IdPair}
    {xs : List Id} {ts us : List Ty} (h : pair_types ta tb rho ts us = some ps)
    (hT : SameTys O (bind_types xs ts ta) tys)
    (hs : ∀ x, simpleT (O.resolve tys (.TypeParameter x)) = true) :
    SameTys O (bind_types xs us tb) tys := by
  intro t
  rw [← hT t]
  simp only [SameTys, soundRest_resolve_eq hO] at hT hs ⊢
  exact (resolve_congr (fun x => bind_resolve h fun _ => by rw [hT]; exact hs x) _).1 t
    (Nat.lt_succ_self _)

/-- The declared types are at type arguments without refinements. -/
def Decls.flat (dc : Decls) : Bool := dc.sigs.all fun s => simpleA s.θ

/-- The rules of declarations at type arguments without refinements give the functions the same
types at type arguments that match. -/
theorem Decls.stable {dc : Decls} (hO : O.SoundRest) (hf : dc.flat = true) :
    (dc.rules P O).Stable P := by
  have key : ∀ {law f g xs params ptypes r body tys tys' rho ps tps tps' Ts U},
      lookup_fun (funs P) f = .Ok (.FunDef g xs params ptypes r body) →
      pair_types tys tys' rho tps tps' = some ps → dc.Has P O law f (bind_types xs tps tys) Ts U →
        dc.Has P O law f (bind_types xs tps' tys') Ts U := by
    intro law f g xs params ptypes r body tys tys' rho ps tps tps' Ts U _ hp ⟨s, hm, h1, h2, h3, h4, h5⟩
    refine ⟨s, hm, h1, h2, h3, h4, sameTys_pair hO hp h5 fun x => ?_⟩
    rw [soundRest_resolve_eq hO]
    exact bind_simple (List.all_eq_true.1 hf s hm)
  exact ⟨key, key, fun _ _ h => h.elim⟩

/-! ## Representations -/

/-- Equivalent values have the same types. -/
theorem has_type_ev {PW : Program} (hT : O.TypingWF PW) {env : Env} {v w : Value} {t : Ty}
    (h : equiv_value v w = true) : O.has_type P env v t = O.has_type P env w t := by
  obtain ⟨tys, vs⟩ := env
  obtain ⟨ps, hp, hd⟩ := refl_type (TEq.self tys) Diag.nil t
  exact qe_eq hT.respecting (q := .has_type P _ v t) (q' := .has_type P _ w t)
    (.has_type h ⟨tys, tys, vs, vs, [], rfl, rfl, ps, hp, Rel.same hd fun x => lookup_refl vs x fun v _ => eqv_refl v⟩)

/-- Equivalent values are representations alike, for those of the types of the quotients. -/
theorem respRep_typed {C : List Ty → Prop} {PW : Program}
    (hT : O.TypingWF PW) : RespRep P (TypedRep C O P) where
  rep := by
    rintro f θ v w h ⟨hC, c, env, s, args, h1, h2⟩
    exact ⟨hC, c, env, s, args, h1, by
      rw [← has_type_ev hT (ev_adt (c := c) (tps := θ) (vs := [v]) (ws := [w]) (by
        simpa only [EVs, values_cons, equiv_values, Bool.and_true] using h))]; exact h2⟩
  sort := by
    rintro f θ v ⟨-, c, -, -, -, h, -⟩
    exact ⟨c, h⟩

/-! ## Function values -/

/-- The function values equivalent to one that obeys the discipline obey it. -/
theorem disciplined_ev {E : Bool → Id → Bool} {D : Rules} {Rep : Id → List Ty → Value → Prop}
    {Te : List TypeBinding → List TypeBinding → Prop} (hO : O.Sound) (hR : O.Respects)
    (hL : Laws O P Rep) (hs : RespRep P Rep) (hr : ∀ tys, Te tys tys) (hS : D.Stable P) {T : Ty}
    {v w : Value} (h : Disciplined E D O P Rep Te T v) (hw : equiv_value v w = true) :
    Disciplined E D O P Rep Te T w :=
  let ⟨ts, u, h1, h2⟩ := h
  ⟨ts, u, h1, r_ev hR hO hL hs hr hS h2 hw⟩

end

/-- For the rules of declarations at type arguments without refinements, where the laws hold
whatever closures the oracle admits and the discipline doesn't hang on these, some oracle admits
exactly the closures that obey its discipline. -/
theorem exists_admits_iff {E : Bool → Id → Bool} {P : Program} {dc : Decls} (hf : dc.flat = true)
    {C : Oracle → List Ty → Prop}
    (hL : ∀ a, Admission P a →
      Laws (admitting a) P (TypedRep (C (admitting a)) (admitting a) P))
    (hi : ∀ a a', Admission P a → Admission P a' → ∀ T v,
      DisciplinedWith E (dc.rules P) P (fun O => TypedRep (C O) O P) SameTys a T v →
        DisciplinedWith E (dc.rules P) P (fun O => TypedRep (C O) O P) SameTys a' T v) :
    ∃ O : Oracle, O.Sound ∧ (∃ P', O.TypingWF P') ∧ O.Respects ∧ ∀ T v, O.admits P T v = true ↔
      Disciplined E (dc.rules P O) O P (TypedRep (C O) O P) (SameTys O) T v := by
  refine ⟨_, disciplinedOracle_sound E (dc.rules P) P (fun O => TypedRep (C O) O P) SameTys,
    ⟨_, disciplinedOracle_typingWF ..⟩, disciplinedOracle_respects .., fun T v =>
    disciplinedAnswers_iff E (dc.rules P) P _ SameTys (fun a a' h h' v => hi a a' h h' T v)
      (fun a ha v w hw h => ?_) v⟩
  exact disciplined_ev ha.sound ha.respects (hL a ha) (respRep_typed ha.typingWF)
    (fun _ _ => rfl) (Decls.stable ha.sound.toSoundRest hf) h hw

end Inox.Quotient
