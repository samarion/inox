/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Calls
import Inox.QClass

/-!
# The values of a type only reach shared definitions

A value that reaches a definition that isn't shared isn't of a type of `RD`, and the definitions of
the questions of types determine that (`untyped`): their types hold no functions and no
propositions, so that the closure in the value is where the type expects something else. A
quantifier over such types therefore only ranges over values that only reach shared definitions,
in each of two programs that agree.
-/

namespace Inox.Unused
open Inox.Semantics

variable {C : Reach} {O : Oracle} {S : Question → Question → Prop} {P Q : Program}

/-- A question whose definition is `false` where the answers that are determined to be `false` are
is determined to be `false`. -/
theorem det_false {q : Question}
    (h : ∀ qa, (∀ r, O.DetC S r false → qa r = false) → O.rhsWith qa q = false) :
    O.DetC S q false :=
  Oracle.DetC.closed ⟨fun r γ => γ = false ∧ O.DetC S r false, fun _ _ ⟨e, h⟩ => e ▸ h,
    fun _ _ _ _ _ e e' => e.1.trans e'.1.symm, fun qa _ he => h qa fun r hr => he r _ ⟨rfl, hr⟩⟩

/-- The value isn't of any type of `RD`. -/
def Untyped (C : Reach) (O : Oracle) (S : Question → Question → Prop) (P : Program) (v : Value) :
    Prop :=
  ∀ env t, RD C (TyOk C (env_types env)) t → O.DetC S (.has_type P env v t) false

@[simp] theorem env_types_bind (env : Env) (x : Id) (v : Value) :
    env_types (env_bind env x v) = env_types env := by cases env; rfl

theorem all_untyped {env : Env} {t : Ty} (ht : RD C (TyOk C (env_types env)) t) :
    ∀ {vs : List Value}, (∃ v ∈ vs, Untyped C O S P v) → O.DetC S (.all_have_type P env vs t) false
  | [], h => by simp at h
  | v :: vs, h => det_false fun qa hqa => by
    simp only [Oracle.rhsWith, Bool.and_eq_false_iff]
    obtain ⟨w, hw, h⟩ := h
    rcases List.mem_cons.1 hw with rfl | hw
    · exact .inl (hqa _ (h env t ht))
    · exact .inr (hqa _ (all_untyped ht ⟨w, hw, h⟩))

theorem bag_untyped {env : Env} {t : Ty} (ht : RD C (TyOk C (env_types env)) t) :
    ∀ {xs : List BagEntry}, (∃ v n, BagEntry.BagEntry v n ∈ xs ∧ Untyped C O S P v) →
      O.DetC S (.bag_has_type P env xs t) false
  | [], h => by simp at h
  | .BagEntry v n :: xs, h => det_false fun qa hqa => by
    simp only [Oracle.rhsWith, Bool.and_eq_false_iff]
    obtain ⟨w, m, hw, h⟩ := h
    rcases List.mem_cons.1 hw with e | hw
    · cases e; exact .inl (.inr (hqa _ (h env t ht)))
    · exact .inr (hqa _ (bag_untyped ht ⟨w, m, hw, h⟩))

theorem map_untyped {env : Env} {t u : Ty} (ht : RD C (TyOk C (env_types env)) t)
    (hu : RD C (TyOk C (env_types env)) u) :
    ∀ {xs : List MapEntry}, (∃ k v, MapEntry.MapEntry k v ∈ xs ∧
        (Untyped C O S P k ∨ Untyped C O S P v)) →
      O.DetC S (.map_has_type P env xs t u) false
  | [], h => by simp at h
  | .MapEntry k v :: xs, h => det_false fun qa hqa => by
    simp only [Oracle.rhsWith, Bool.and_eq_false_iff]
    obtain ⟨l, w, hw, h⟩ := h
    rcases List.mem_cons.1 hw with e | hw
    · cases e
      rcases h with h | h
      · exact .inl (.inl (hqa _ (h env t ht)))
      · exact .inl (.inr (hqa _ (h env u hu)))
    · exact .inr (hqa _ (map_untyped ht hu ⟨l, w, hw, h⟩))

theorem list_untyped {env : Env} : ∀ {vs : List Value} {ts : List Ty},
    RDs C (TyOk C (env_types env)) ts → (∃ v ∈ vs, Untyped C O S P v) →
      O.DetC S (.have_types P env vs ts) false
  | [], _, _, h => by simp at h
  | v :: vs, [], _, h => det_false fun qa _ => by simp only [Oracle.rhsWith]
  | v :: vs, t :: ts, ht, h => det_false fun qa hqa => by
    simp only [Oracle.rhsWith, Bool.and_eq_false_iff]
    simp only [RDs] at ht
    obtain ⟨w, hw, h⟩ := h
    rcases List.mem_cons.1 hw with rfl | hw
    · exact .inl (hqa _ (h env t ht.1))
    · exact .inr (hqa _ (list_untyped ht.2 ⟨w, hw, h⟩))

theorem params_untyped : ∀ {vs : List Value} {ps : List Param} {env : Env},
    RDps C (TyOk C (env_types env)) ps → (∃ v ∈ vs, Untyped C O S P v) →
      O.DetC S (.params_have_types P env vs ps) false
  | [], _, _, _, h => by simp at h
  | v :: vs, [], _, _, h => det_false fun qa _ => by simp only [Oracle.rhsWith]
  | v :: vs, .Param x t :: ps, env, ht, h => det_false fun qa hqa => by
    simp only [Oracle.rhsWith, Bool.and_eq_false_iff]
    simp only [RDps] at ht
    obtain ⟨w, hw, h⟩ := h
    rcases List.mem_cons.1 hw with rfl | hw
    · exact .inl (hqa _ (h env t ht.1))
    · exact .inr (hqa _ (params_untyped (by simpa using ht.2) ⟨w, hw, h⟩))

theorem sigma_untyped {to : Ty} : ∀ {ps : List Param} {vs : List Value} {env : Env},
    RDps C (TyOk C (env_types env)) ps → RD C (TyOk C (env_types env)) to →
      (∃ v ∈ vs, Untyped C O S P v) → O.DetC S (.sigma_has_type P env vs ps to) false
  | _, [], _, _, _, h => by simp at h
  | [], [v], env, _, hto, h => det_false fun qa hqa => by
    simp only [Oracle.rhsWith]
    obtain ⟨w, hw, h⟩ := h
    rw [List.mem_singleton.1 hw] at h
    exact hqa _ (h env to hto)
  | [], _ :: _ :: _, _, _, _, _ => det_false fun qa _ => by simp only [Oracle.rhsWith]
  | .Param x t :: ps, v :: vs, env, ht, hto, h => det_false fun qa hqa => by
    simp only [Oracle.rhsWith, Bool.and_eq_false_iff]
    simp only [RDps] at ht
    obtain ⟨w, hw, h⟩ := h
    rcases List.mem_cons.1 hw with rfl | hw
    · exact .inl (hqa _ (h env t ht.1))
    · exact .inr (hqa _ (sigma_untyped (by simpa using ht.2) (by simpa using hto) ⟨w, hw, h⟩))

/-- The values of the types of the solver are scalars. -/
theorem prim_scalar {v : Value} {t : Ty} (h : prim_has_type v t = true) : RV C v := by
  unfold prim_has_type at h
  split at h <;> (try cases h) <;> split at h <;> first
    | exact RV_scalar rfl
    | cases h

theorem untyped_k (hO : O.SoundRest) (hA : C.Agree P Q) : ∀ (n : Nat) (v : Value), sizeOf v < n →
    ¬RV C v → Untyped C O S P v := by
  intro n
  induction n with
  | zero => intro v h; omega
  | succ n ihv =>
    intro v hs hr
    suffices H : ∀ (m : Nat) (env : Env) (t : Ty), sizeOf (env_types env) + sizeOf t < m →
        RD C (TyOk C (env_types env)) t → O.DetC S (.has_type P env v t) false from
      fun env t => H _ env t (Nat.lt_succ_self _)
    intro m
    induction m with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro env t hm ht
      have hvs : ∀ {vs : List Value}, sizeOf vs < n + 1 → (¬∀ v ∈ vs, RV C v) →
          ∃ v ∈ vs, Untyped C O S P v := fun hs h => by
        obtain ⟨v, h⟩ := Classical.not_forall.1 h
        obtain ⟨hv, h⟩ := Classical.not_imp.1 h
        exact ⟨v, hv, ihv v (by have := List.sizeOf_lt_of_mem hv; omega) h⟩
      cases t <;> simp only [RD] at ht
      case TypeParameter x =>
        cases hl : lookup_type (env_types env) x with
        | none =>
          refine det_false fun qa _ => ?_
          simp only [Oracle.rhsWith]
          split
          · next h => rw [hl] at h; cases h
          · split
            · exact absurd RV_int hr
            · rfl
        | some b =>
          obtain ⟨a, u, uenv⟩ := b
          have := lookup_type_sizeOf hl
          refine Oracle.DetC.of_rhs (ih (.Env uenv []) u ?_ ((tyOk_some hl).1 ht)) fun qa => ?_
          · simp at hm; simp only [env_types]; omega
          · refine Eq.trans ?_ (Oracle.rhs_has_type_eq O qa P (.Env uenv []) v u)
            simp only [Oracle.rhsWith]
            split
            · next h => rw [hl] at h; cases h; rfl
            · next h => rw [hl] at h; cases h
      case TupleType ts =>
        refine det_false fun qa hqa => ?_
        simp only [Oracle.rhsWith]
        split
        · simp at hs
          exact hqa _ (list_untyped ht (hvs (by omega) fun h => hr (RV_tuple.2 h)))
        · rfl
      case SetType t =>
        refine det_false fun qa hqa => ?_
        simp only [Oracle.rhsWith]
        split
        · simp at hs
          rw [hqa _ (all_untyped ht (hvs (by omega) fun h => hr (RV_set.2 h)))]
          simp
        · rfl
      case BagType t =>
        refine det_false fun qa hqa => ?_
        simp only [Oracle.rhsWith]
        split
        · next base xs =>
          simp at hs
          have : ∃ v n, BagEntry.BagEntry v n ∈ xs ∧ Untyped C O S P v :=
            Classical.byContradiction fun hc => hr (RV_bag.2 fun v k hv =>
              Classical.byContradiction fun h => hc ⟨v, k, hv, ihv v (by
                have := List.sizeOf_lt_of_mem hv; simp at this; omega) h⟩)
          rw [hqa _ (bag_untyped ht this)]
          simp
        · rfl
      case MapType t u =>
        refine det_false fun qa hqa => ?_
        simp only [Oracle.rhsWith]
        split
        · next kt vt xs d =>
          simp at hs
          by_cases hd : RV C d
          · have : ∃ k v, MapEntry.MapEntry k v ∈ xs ∧ (Untyped C O S P k ∨ Untyped C O S P v) :=
              Classical.byContradiction fun hc => hr (RV_map.2 ⟨fun k v hv => by
                have := List.sizeOf_lt_of_mem hv
                simp at this
                exact ⟨Classical.byContradiction fun h => hc ⟨k, v, hv, .inl (ihv k (by omega) h)⟩,
                  Classical.byContradiction fun h => hc ⟨k, v, hv, .inr (ihv v (by omega) h)⟩⟩, hd⟩)
            rw [hqa _ (map_untyped ht.1 ht.2 this)]
            simp
          · rw [hqa _ (ihv d (by omega) hd env u ht.2)]
            simp
        · rfl
      case ADTType s args =>
        refine det_false fun qa hqa => ?_
        simp only [Oracle.rhsWith]
        split
        · next c tps vs =>
          obtain ⟨-, h2⟩ := hA.sort s ht.1
          obtain ⟨_, cs, ss, _, _, _⟩ := P
          simp only [ctors, sorts] at h2
          dsimp only
          split
          · next d s2 fields hc =>
            split
            · next s' tparams inv eq hs' =>
              by_cases hss : s = s2
              · subst hss
                obtain ⟨h3, h4, h5⟩ := h2 c d fields (.inl hc)
                by_cases htps : tps = erase_all (O.resolve_all (env_types env) args)
                · simp at hs
                  rw [hqa _ (params_untyped (env := .Env (bind_types tparams args (env_types env)) [])
                    (RDps_mono (tyOk_bind ht.2) fields (h5 _ _ _ _ hs'))
                    (hvs (by omega) fun h => hr (RV_adt.2 ⟨h3, by
                      rw [htps]; exact (RDat_stored hO ht.2).dom h4, h⟩)))]
                  simp
                · simp [htps]
              · simp [hss]
            · rfl
          · rfl
        · rfl
      case RefinementType x u p =>
        refine det_false fun qa hqa => ?_
        simp only [Oracle.rhsWith, Bool.and_eq_false_iff]
        exact .inl (hqa _ (ih env u (by simp at hm; omega) ht.1))
      case SigmaType ps to =>
        refine det_false fun qa hqa => ?_
        simp only [Oracle.rhsWith]
        split
        · simp at hs
          exact hqa _ (sigma_untyped ht.1 ht.2 (hvs (by omega) fun h => hr (RV_tuple.2 h)))
        · rfl
      all_goals
        refine det_false fun qa _ => ?_
        simp only [Oracle.rhsWith]
        exact Bool.eq_false_iff.2 fun h => hr (prim_scalar h)

/-- **A value that reaches a definition that isn't shared is of no type of `RD`**, and the
definitions determine that. -/
theorem untyped (hO : O.SoundRest) (hA : C.Agree P Q) {v : Value} (h : ¬RV C v) :
    Untyped C O S P v := untyped_k hO hA _ v (Nat.lt_succ_self _) h

end Inox.Unused
