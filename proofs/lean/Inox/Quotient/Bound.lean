/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ExprEq
import Inox.TypingClass
import Inox.Quotient.Match
import Inox.Quotient.Reflexive

/-!
# The values that quantifiers range over

A quantifier ranges over the values that aren't determined to lack the types of its parameters. The
check accepts it when these values are related to themselves (`rl_bound`) and are the same in related
environments (`sq_bound`):

- the values of a type without functions, whose sorts have no invariant, either have the type or
  don't (`wfc_det`), and those that have it are related to themselves (`r_refl_type`);
- the function values of a function type obey the discipline, which the oracle asks of those that it
  admits (`ReadDiscipline`), whether or not their typing is determined.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-! ## Accepted types -/

mutual
/-- Decides `okT`, for the sorts at type arguments of a list. -/
def okB (E : Bool → Id → Bool) (W : List (Id × List Ty)) : Ty → Bool
  | .TupleType ts => okBs E W ts
  | .MapType u w => cmpT E false u && okB E W w
  | .ADTType s ts =>
    cmpT E false (.ADTType s ts) || W.any fun p => s == p.1 && tysBeq ts p.2
  | .FunctionType _ _ => true
  | T => cmpT E false T
def okBs (E : Bool → Id → Bool) (W : List (Id × List Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => okB E W t && okBs E W ts
end

section
variable {E : Bool → Id → Bool} {W : List (Id × List Ty)}

mutual
theorem okB_ok : ∀ {t : Ty}, okB E W t = true → okT E (fun s ts => (s, ts) ∈ W) t
  | .TupleType ts, h => okBs_ok (by simpa only [okB] using h)
  | .MapType u w, h => by
    simp only [okB, Bool.and_eq_true] at h
    exact ⟨h.1, okB_ok h.2⟩
  | .ADTType s ts, h => by
    simp only [okB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    refine h.imp id fun ⟨p, hp, h1, h2⟩ => ?_
    rw [h1, tysBeq_eq _ _ h2]; exact hp
  | .FunctionType _ _, _ => trivial
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .PropType, h
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simpa only [okB, okT] using h
theorem okBs_ok : ∀ {ts : List Ty}, okBs E W ts = true → okT.okA E (fun s ts => (s, ts) ∈ W) ts
  | [], _ => trivial
  | t :: ts, h => by
    simp only [okBs, Bool.and_eq_true] at h
    exact ⟨okB_ok h.1, okBs_ok h.2⟩
end
end


mutual
/-- The values of the type are of data, and its sorts at type arguments are of the list `W`. -/
def detB (W : List (Id × List Ty)) : Ty → Bool
  | .TupleType ts => detBs W ts
  | .SetType t | .BagType t => detB W t
  | .MapType t u => detB W t && detB W u
  | .ADTType s ts => simpleA ts && W.any fun p => s == p.1 && tysBeq ts p.2
  | .FunctionType _ _ | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => false
  | _ => true
def detBs (W : List (Id × List Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => detB W t && detBs W ts
end

section
variable {W : List (Id × List Ty)}

mutual
theorem detB_simple : ∀ {t : Ty}, detB W t = true → simpleT t = true
  | .TupleType ts, h => by simp only [detB] at h; simpa only [simpleT] using detBs_simple h
  | .SetType t, h | .BagType t, h => by
    simp only [detB] at h; simpa only [simpleT] using detB_simple h
  | .MapType t u, h => by
    simp only [detB, Bool.and_eq_true] at h
    simp [simpleT, detB_simple h.1, detB_simple h.2]
  | .ADTType _ ts, h => by simp only [detB, Bool.and_eq_true] at h; simpa only [simpleT] using h.1
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [detB] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => rfl
theorem detBs_simple : ∀ {ts : List Ty}, detBs W ts = true → simpleA ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [detBs, Bool.and_eq_true] at h
    simp [simpleA, detB_simple h.1, detBs_simple h.2]
end

theorem detBs_mem : ∀ {ts : List Ty}, detBs W ts = true → ∀ t ∈ ts, detB W t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [detBs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact detBs_mem h.2 t ht
end

theorem simpleA_mem : ∀ {ts : List Ty}, simpleA ts = true → ∀ t ∈ ts, simpleT t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [simpleA, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact simpleA_mem h.2 t ht

/-- The type is one of functions. -/
def isFn : Ty → Bool
  | .FunctionType _ _ => true
  | _ => false

/-- The types of the variables of the quantifiers that the check accepts. -/
def bndB (E : Bool → Id → Bool) (W V : List (Id × List Ty)) (t : Ty) : Bool :=
  simpleT t && okB E W t && (detB V t || isFn t)

/-- The sorts of `W` have no invariant, and fields of accepted types. -/
def DetSorts (P : Program) (W : List (Id × List Ty)) : Prop :=
  ∀ s θ c k fs, (s, θ) ∈ W → lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
    (∀ n xs inv eq, lookup_sort (sorts P) s = .Ok (.Sort n xs inv eq) → inv = none) ∧
      simpleA (param_types fs) = true ∧ ∀ ts, fieldTys P c θ = some ts → detBs W ts = true

mutual
theorem simple_resolve {tys : List TypeBinding}
    (h : ∀ x, simpleT (resolveT tys (.TypeParameter x)) = true) :
    ∀ {t : Ty}, simpleT t = true → simpleT (resolveT tys t) = true
  | .TypeParameter x, _ => h x
  | .TupleType ts, hs | .ADTType _ ts, hs => by
    simp only [simpleT] at hs; simpa only [resolveT, simpleT] using simple_resolveA h hs
  | .SetType t, hs | .BagType t, hs => by
    simp only [simpleT] at hs; simpa only [resolveT, simpleT] using simple_resolve h hs
  | .MapType t u, hs => by
    simp only [simpleT, Bool.and_eq_true] at hs
    simp [resolveT, simpleT, simple_resolve h hs.1, simple_resolve h hs.2]
  | .FunctionType ts u, hs => by
    simp only [simpleT, Bool.and_eq_true] at hs
    simp [resolveT, simpleT, simple_resolveA h hs.1, simple_resolve h hs.2]
  | .RefinementType _ _ _, hs | .PiType _ _, hs | .SigmaType _ _, hs => by simp [simpleT] at hs
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp only [resolveT, simpleT]
theorem simple_resolveA {tys : List TypeBinding}
    (h : ∀ x, simpleT (resolveT tys (.TypeParameter x)) = true) :
    ∀ {ts : List Ty}, simpleA ts = true → simpleA (resolveA tys ts) = true
  | [], _ => by simp only [resolveA, simpleA]
  | t :: ts, hs => by
    simp only [simpleA, Bool.and_eq_true] at hs
    simp [resolveA, simpleA, simple_resolve h hs.1, simple_resolveA h hs.2]
end

theorem resolveA_mem {tys : List TypeBinding} {t : Ty} : ∀ {ts : List Ty}, t ∈ ts →
    resolveT tys t ∈ resolveA tys ts
  | u :: ts, h => by
    rw [resolveA]
    rcases List.mem_cons.1 h with rfl | h
    · exact .head _
    · exact .tail _ (resolveA_mem h)

/-! ## Typing questions on resolved types -/

theorem rel_nil {vs vs' : List Binding} : Equivalent.Rel [] [] vs vs' := by
  intro x y qs h1 h2
  simp only [pair_var, Option.some.injEq] at h1
  subst h1
  cases h2 _ (.head _)

/-- Whether a value has a type without refinements only hangs on what the type resolves to. -/
theorem sq_closed {P : Program} {tys : List TypeBinding} {vs : List Binding} {v : Value} {t : Ty}
    (hs : simpleT (resolveT tys t) = true) :
    SQ (.has_type P (.Env tys vs) v t) (.has_type P (.Env [] []) v (resolveT tys t)) :=
  .inr (.step (.has_type (Equivalent.eqv_refl v) ⟨tys, [], vs, [], [], rfl, rfl, [],
    pair_of_resolve [] hs (resolveT_nil _).symm, rel_nil⟩))

theorem pair_params_of {ta tb : List TypeBinding} : ∀ {ps qs : List Param} {rho : List IdPair},
    simpleA (resolveA ta (param_types ps)) = true →
    resolveA ta (param_types ps) = resolveA tb (param_types qs) →
      pair_params ta tb rho ps qs = some []
  | [], [], _, _, _ => by simp [pair_params]
  | [], .Param _ _ :: _, _, _, h | .Param _ _ :: _, [], _, _, h => by
    simp [param_types, resolveA] at h
  | .Param x t :: ps, .Param y u :: qs, rho, hs, h => by
    simp only [param_types, resolveA, simpleA, Bool.and_eq_true, List.cons.injEq] at hs h
    simp only [pair_params]
    rw [pair_of_resolve _ hs.1 h.1, pair_params_of hs.2 h.2]; simp

/-- Quantifiers whose variables have types that resolve to the same range over the same values. -/
theorem sq_bound {P : Program} {ta tb : List TypeBinding} {vs vs' : List Binding}
    {ps qs : List Param} {xs : List Value} (hs : simpleA (resolveA ta (param_types ps)) = true)
    (h : resolveA ta (param_types ps) = resolveA tb (param_types qs)) :
    SQ (.params_have_types P (.Env ta vs) xs ps) (.params_have_types P (.Env tb vs') xs qs) :=
  .inr (.step (.params_have_types (Equivalent.values_refl' xs) ⟨ta, tb, vs, vs', [], rfl, rfl, [],
    pair_params_of hs h, rel_nil⟩))

/-! ## Determined typings -/

section
variable {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0)
include hT

/-- A question whose definition reads no answer but those of determined questions is determined. -/
theorem wfc_dep {q : Question} (h : ∀ qa qa', O.ConsistentC qa → O.ConsistentC qa' →
    O.rhsWith qa q = O.rhsWith qa' q) : O.WFC q :=
  ⟨_, hT.step fun qa hq => h qa O.answer hq hT.consistentC⟩

omit hT in
theorem wfc_eq {q : Question} (h : O.WFC q) {qa qa' : Question → Bool} (h1 : O.ConsistentC qa)
    (h2 : O.ConsistentC qa') : qa q = qa' q :=
  let ⟨_, d⟩ := h; (h1.2 _ _ d).trans (h2.2 _ _ d).symm

theorem wfc_types {env : Env} : ∀ {vs : List Value} {ts : List Ty},
    (∀ v ∈ vs, ∀ t ∈ ts, O.WFC (.has_type P env v t)) → O.WFC (.have_types P env vs ts)
  | [], _, _ | _ :: _, [], _ => wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith]
  | v :: vs, t :: ts, h => wfc_dep hT fun qa qa' h1 h2 => by
    simp only [Oracle.rhsWith]
    rw [wfc_eq (h v (.head _) t (.head _)) h1 h2,
      wfc_eq (wfc_types fun v m t m' => h v (.tail _ m) t (.tail _ m')) h1 h2]

theorem wfc_all {env : Env} {t : Ty} : ∀ {vs : List Value},
    (∀ v ∈ vs, O.WFC (.has_type P env v t)) → O.WFC (.all_have_type P env vs t)
  | [], _ => wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith]
  | v :: vs, h => wfc_dep hT fun qa qa' h1 h2 => by
    simp only [Oracle.rhsWith]
    rw [wfc_eq (h v (.head _)) h1 h2, wfc_eq (wfc_all fun v m => h v (.tail _ m)) h1 h2]

theorem wfc_bag {env : Env} {t : Ty} : ∀ {xs : List BagEntry},
    (∀ v n, BagEntry.BagEntry v n ∈ xs → O.WFC (.has_type P env v t)) →
      O.WFC (.bag_has_type P env xs t)
  | [], _ => wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith]
  | .BagEntry v n :: vs, h => wfc_dep hT fun qa qa' h1 h2 => by
    simp only [Oracle.rhsWith]
    rw [wfc_eq (h v n (.head _)) h1 h2, wfc_eq (wfc_bag fun v n m => h v n (.tail _ m)) h1 h2]

theorem wfc_map {env : Env} {t u : Ty} : ∀ {xs : List MapEntry},
    (∀ k v, MapEntry.MapEntry k v ∈ xs →
      O.WFC (.has_type P env k t) ∧ O.WFC (.has_type P env v u)) →
      O.WFC (.map_has_type P env xs t u)
  | [], _ => wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith]
  | .MapEntry k v :: vs, h => wfc_dep hT fun qa qa' h1 h2 => by
    simp only [Oracle.rhsWith]
    rw [wfc_eq (h k v (.head _)).1 h1 h2, wfc_eq (h k v (.head _)).2 h1 h2,
      wfc_eq (wfc_map fun k v m => h k v (.tail _ m)) h1 h2]

theorem wfc_params {tys : List TypeBinding} : ∀ {vs : List Value} {ps : List Param}
    {bs : List Binding}, (∀ v ∈ vs, ∀ t ∈ param_types ps, ∀ bs,
      O.WFC (.has_type P (.Env tys bs) v t)) → O.WFC (.params_have_types P (.Env tys bs) vs ps)
  | [], _, _, _ | _ :: _, [], _, _ => wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith]
  | v :: vs, .Param x t :: ps, bs, h =>
    hT.wfc_params_cons (h v (.head _) t (.head _) bs)
      (wfc_params fun v m t m' => h v (.tail _ m) t (.tail _ m'))

variable {W : List (Id × List Ty)} (hW : DetSorts P W)
include hW

/-- Whether a value has a type of data whose sorts have no invariant is determined. -/
theorem wfc_det_k : ∀ (n : Nat) (v : Value), sizeOf v < n → ∀ t vs, detB W t = true →
    O.WFC (.has_type P (.Env [] vs) v t)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hn => by
    have ih := wfc_det_k n
    intro t vs ht
    cases t <;> simp only [detB, Bool.false_eq_true, Bool.and_eq_true] at ht
    case TupleType ts =>
      cases v
      case TupleV xs =>
        simp only [Value.TupleV.sizeOf_spec] at hn
        have := wfc_types hT (P := P) (env := .Env [] vs) (vs := xs) (ts := ts) fun v m t m' =>
          ih v (by have := List.sizeOf_lt_of_mem m; omega) t vs (detBs_mem ht t m')
        exact wfc_dep hT fun qa qa' h1 h2 => by simp only [Oracle.rhsWith]; exact wfc_eq this h1 h2
      all_goals exact wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith]
    case SetType u =>
      cases v
      case SetV b xs =>
        simp only [Value.SetV.sizeOf_spec] at hn
        have := wfc_all hT (P := P) (env := .Env [] vs) (vs := xs) (t := u) fun v m =>
          ih v (by have := List.sizeOf_lt_of_mem m; omega) u vs ht
        exact wfc_dep hT fun qa qa' h1 h2 => by
          simp only [Oracle.rhsWith]; rw [wfc_eq this h1 h2]
      all_goals exact wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith]
    case BagType u =>
      cases v
      case BagV b xs =>
        simp only [Value.BagV.sizeOf_spec] at hn
        have := wfc_bag hT (P := P) (env := .Env [] vs) (xs := xs) (t := u) fun v k m =>
          ih v (by
            have := List.sizeOf_lt_of_mem m
            simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega) u vs ht
        exact wfc_dep hT fun qa qa' h1 h2 => by
          simp only [Oracle.rhsWith]; rw [wfc_eq this h1 h2]
      all_goals exact wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith]
    case MapType u w =>
      cases v
      case MapV k b xs d =>
        simp only [Value.MapV.sizeOf_spec] at hn
        have h3 := ih d (by omega) w vs ht.2
        have := wfc_map hT (P := P) (env := .Env [] vs) (xs := xs) (t := u) (u := w) fun k v m => by
          have := List.sizeOf_lt_of_mem m
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          exact ⟨ih k (by omega) u vs ht.1, ih v (by omega) w vs ht.2⟩
        exact wfc_dep hT fun qa qa' h1 h2 => by
          simp only [Oracle.rhsWith]; rw [wfc_eq this h1 h2, wfc_eq h3 h1 h2]
      all_goals exact wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith]
    case ADTType s θ =>
      obtain ⟨hs, hm⟩ := ht
      obtain ⟨⟨s', θ'⟩, hp, he⟩ := List.any_eq_true.1 hm
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨rfl, he⟩ := he
      cases tysBeq_eq _ _ he
      cases v
      case ADTV c tps xs =>
        simp only [Value.ADTV.sizeOf_spec] at hn
        cases P with
        | Program fns cs ss is eqm ft =>
        cases hc : lookup_ctor cs c with
        | Ok k =>
          obtain ⟨k, s2, fs⟩ := k
          cases hl : lookup_sort ss s with
          | Ok d =>
            obtain ⟨n', ys, inv, eq⟩ := d
            by_cases e : s = s2
            · subst e
              obtain ⟨h1, h2, h3⟩ := hW s θ c k fs hp hc
              cases h1 _ _ _ _ hl
              have := wfc_params hT (P := .Program fns cs ss is eqm ft)
                (tys := bind_types ys θ []) (vs := xs) (ps := fs) (bs := []) fun v m t m' bs => by
                  have hsz := List.sizeOf_lt_of_mem m
                  have hr : simpleA (resolveA (bind_types ys θ []) (param_types fs)) = true :=
                    simple_resolveA (fun x => bind_simple hs) h2
                  have hd := h3 (resolveA (bind_types ys θ []) (param_types fs)) (by
                    simp only [fieldTys, hc, hl, erase_simpleA _ hr])
                  have hm : resolveT (bind_types ys θ []) t ∈
                      resolveA (bind_types ys θ []) (param_types fs) := resolveA_mem m'
                  obtain ⟨β, d⟩ := ih v (by omega) _ [] (detBs_mem hd _ hm)
                  exact ⟨β, d.inv hT.rhs_sq
                    (sq_equivalence.symm (sq_closed (simpleA_mem hr _ hm)))⟩
              exact wfc_dep hT fun qa qa' h1 h2 => by
                simp only [Oracle.rhsWith, hc, hl, env_types]; rw [wfc_eq this h1 h2]
            · exact wfc_dep hT fun _ _ _ _ => by simp [Oracle.rhsWith, hc, hl, e]
          | _ => exact wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith, hc, hl]
        | _ => exact wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith, hc]
      all_goals exact wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith]
    case TypeParameter x =>
      exact wfc_dep hT fun _ _ _ _ => by simp [Oracle.rhsWith, env_types, lookup_type]
    all_goals exact wfc_dep hT fun _ _ _ _ => by simp only [Oracle.rhsWith]

theorem wfc_det {v : Value} {t : Ty} {vs : List Binding} (h : detB W t = true) :
    O.WFC (.has_type P (.Env [] vs) v t) := wfc_det_k hT hW _ v (Nat.lt_succ_self _) t vs h

omit hW

/-- The values that the typing of parameters doesn't rule out are not ruled out by the types that
the parameters resolve to. -/
theorem open_params {tys : List TypeBinding} : ∀ {ps : List Param} {xs : List Value}
    {bs : List Binding}, simpleA (resolveA tys (param_types ps)) = true →
      ¬O.DetC SQ (.params_have_types P (.Env tys bs) xs ps) false →
        List.Forall₂ (fun x t => ¬O.DetC SQ (.has_type P (.Env [] []) x t) false) xs
          (resolveA tys (param_types ps))
  | [], [], _, _, _ => by simp only [param_types, resolveA]; exact .nil
  | [], _ :: _, _, _, h => absurd (hT.step fun _ _ => by simp only [Oracle.rhsWith]) h
  | _ :: _, [], _, _, h => absurd (hT.step fun _ _ => by simp only [Oracle.rhsWith]) h
  | .Param x t :: ps, v :: xs, bs, hs, h => by
    simp only [param_types, resolveA, simpleA, Bool.and_eq_true] at hs ⊢
    refine .cons (fun d => h ?_) (open_params hs.2 fun d => h (hT.params_cons_false_tail d))
    have d := d.inv hT.rhs_sq (sq_equivalence.symm (sq_closed (vs := bs) hs.1))
    exact hT.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ d, Bool.false_and]

end

section
variable {E : Bool → Id → Bool} {W V : List (Id × List Ty)} {D : Rules} {O : Oracle}
  {P P0 : Program} {Rep : Id → List Ty → Value → Prop}
  {Te : List TypeBinding → List TypeBinding → Prop}
  (hO : O.Sound) (hT : O.TypingWF P0) (hL : Laws O P Rep)
  (hS : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → Rep f tps x) (hC : SortsCmp E P)
  (hW : SortsOk E P fun s ts => (s, ts) ∈ W) (hV : DetSorts P V) (hF : D.F = fieldShapes P)
  (hFT : ∀ c θ ts, fieldTys P c θ = some ts → D.FT c θ = some (stA E ts))
  (hQ : HasQuotients P) (hR : ReadDiscipline E D O P Rep Te)
include hO hT hL hS hC hW hV hF hFT hQ hR

/-- A value that an accepted type doesn't rule out is related to itself. -/
theorem r_open {v : Value} {t : Ty} (hb : bndB E W V t = true)
    (h : ¬O.DetC SQ (.has_type P (.Env [] []) v t) false) :
    R D O P Rep Te (stT E t) v v := by
  simp only [bndB, Bool.and_eq_true, Bool.or_eq_true] at hb
  obtain ⟨⟨hs, hk⟩, hd | hf⟩ := hb
  · have e : erase (resolveT (env_types (.Env [] [])) t) = t := by
      simp only [env_types, resolveT_nil, erase_simple t hs]
    have := r_refl_type hO hL hS hC hW hF hFT hQ hR hT (env := .Env [] []) (T := t) (v := v)
    rw [e] at this
    refine this (okB_ok hk) ?_
    obtain ⟨β, d⟩ := wfc_det hT hV (v := v) (vs := []) hd
    cases β
    · exact absurd d h
    · exact hT.detC _ _ d
  · cases t <;> simp only [isFn, Bool.false_eq_true] at hf
    next ts u =>
    have hn : admitted O P (.FunctionType ts u) v = true := by
      refine Classical.byContradiction fun hn => h (hT.step fun qa _ => ?_)
      cases v <;> simp only [Oracle.rhsWith]
      simp only [env_types, resolve_nil hO.toSoundRest, Bool.eq_false_of_ne_true hn, Bool.and_false]
    exact hR hQ _ v ts u (erase_simple _ hs) hn

/-- The values that a quantifier with variables of accepted types ranges over are related to
themselves. -/
theorem rl_bound {tys : List TypeBinding} {bs : List Binding} {ps : List Param} {xs : List Value}
    (hb : ∀ t ∈ resolveA tys (param_types ps), bndB E W V t = true)
    (hs : simpleA (resolveA tys (param_types ps)) = true)
    (h : O.WFC (.params_have_types P (.Env tys bs) xs ps) →
      O.params_have_types P (.Env tys bs) xs ps = true) :
    RL D O P Rep Te (stA E (resolveA tys (param_types ps))) xs xs := by
  have hn := open_params hT hs fun d => by
    have := h ⟨_, d⟩
    rw [show O.params_have_types P (.Env tys bs) xs ps = false from hT.detC _ _ d] at this
    cases this
  clear h hs
  generalize resolveA tys (param_types ps) = ts at hb hn
  induction hn with
  | nil => exact .nil
  | cons h1 _ ih =>
    exact .cons (r_open hO hT hL hS hC hW hV hF hFT hQ hR (hb _ (.head _)) h1)
      (ih fun t m => hb t (.tail _ m))

end

end Inox.Quotient
