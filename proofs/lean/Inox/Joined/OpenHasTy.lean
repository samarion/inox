/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HasTypeTcv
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
# Values that any answers give a type are values of type-checked closures

`tcv_of_has_type` says it of the oracle's answers. Congruence and the typings of function values ask
it of any answers that agree with determination: of those that say `true` wherever determination
doesn't say `false` (`openAns`). It holds at the same types, sets, bags and maps included
(`open_hasTy`).
-/

namespace Inox.Joined

open Inox.Semantics

section
variable {A : Ask} {O : Oracle} {P : Program}

theorem tcve_of_all (hTW : O.Answered) {env : Env} {T U : Ty} :
    ∀ {xs : List Value}, (∀ x ∈ xs, openAns O (.has_type P env x T) = true → TCVA A P U x) →
      openAns O (.all_have_type P env xs T) = true → TCVEA A P U xs
  | [], _, _ => .nil
  | x :: xs, ih, h => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact .cons (ih x (.head _) h.1) (tcve_of_all hTW (fun y hy => ih y (.tail _ hy)) h.2)

theorem tcvb_of_bag (hTW : O.Answered) {env : Env} {T U : Ty} : ∀ {xs : List BagEntry},
    (∀ x k, .BagEntry x k ∈ xs → openAns O (.has_type P env x T) = true → TCVA A P U x) →
      openAns O (.bag_has_type P env xs T) = true →
        TCVBA A P U xs ∧ ∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k
  | [], _, _ => ⟨.nil, fun _ _ h => by cases h⟩
  | .BagEntry x k :: xs, ih, h => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := tcvb_of_bag hTW (fun y j hy => ih y j (.tail _ hy)) h.2
    refine ⟨.cons (ih x k (.head _) h.1.2) h1, fun y j hy => ?_⟩
    rcases List.mem_cons.mp hy with hy | hy
    · cases hy; exact h.1.1
    · exact h2 y j hy

theorem tcvm_of_map (hTW : O.Answered) {env : Env} {K V K' V' : Ty} : ∀ {xs : List MapEntry},
    (∀ x y, .MapEntry x y ∈ xs → (openAns O (.has_type P env x K) = true → TCVA A P K' x) ∧
      (openAns O (.has_type P env y V) = true → TCVA A P V' y)) →
      openAns O (.map_has_type P env xs K V) = true → TCVMA A P K' V' xs
  | [], _, _ => .nil
  | .MapEntry x y :: xs, ih, h => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact .cons ((ih x y (.head _)).1 h.1.1) ((ih x y (.head _)).2 h.1.2)
      (tcvm_of_map hTW (fun a b hy => ih a b (.tail _ hy)) h.2)

end

set_option linter.unusedVariables false in
/-- The values that any answers that agree with determination give a type of `HasTyOk`, in an
environment of such types, are values of type-checked closures of it. -/
theorem open_hasTy {O : Oracle} (hO : O.Sound) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
    [hC : AdmitsCaptured (.admitted O (.Program fs cs ss is eqs ft)) O (.Program fs cs ss is eqs ft)]
    (hTW : O.Answered) (hF : HasTyFields (.Program fs cs ss is eqs ft)) (v : Value)
    (tenv : List TypeBinding) (T : Ty) (vars : List Binding) (hE : HasTyEnv ss tenv)
    (hT : HasTyOk ss T = true)
    (hQ : EqCov (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv T)))
    (h : O.rhsWith (openAns O) (.has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) v T) = true) :
    TCV O (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv T)) v := by
  have hR := Intended.soundRest_resolve_eq hO.toSoundRest
  have fnc : ∀ t, admitted O (.Program fs cs ss is eqs ft) (O.resolve tenv t) v = true →
      (∃ ps b e, v = .ClosureV ps b e) →
      TCV O (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv t)) v := by
    rintro t h ⟨ps, b, e, rfl⟩
    rw [hR] at h
    exact hC.tcv hO.toSoundRest h
  have : ∀ s tps c t xs, Asked (Ask.admitted O (.Program fs cs ss is eqs ft) (.ADTType s tps) (.ADTV c t xs)) := fun _ _ _ _ _ => ⟨hC.data _ _ _ _ _⟩
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType
  | BVType _ _ | FPType _ _ =>
    simp only [Intended.resolveT, erase]
    simp only [Oracle.rhsWith] at h; exact .base (baseV_of_hasTy hT h)
  | TypeParameter x =>
    cases hl : lookup_type tenv x with
    | none =>
      rw [resolveT_tp_none hl]
      have : ∃ i, v = .GenericV x i := by
        rw [Oracle.rhsWith_tparam_none _ (by simpa only [env_types] using hl)] at h
        cases v <;> simp at h; subst h; exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ := this
      exact .base (by simp [baseV, erase])
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      have hsz := Intended.lookup_type_size hl
      rw [resolveT_tp_some hl] at hQ ⊢
      obtain ⟨hu, hue⟩ := hasTyEnv_lookup hE hl
      refine open_hasTy hO hTW hF v uenv u [] hue hu hQ ?_
      rwa [Oracle.rhsWith_tparam _ (by simpa only [env_types] using hl)] at h
  | TupleType Ts =>
    simp only [HasTyOk] at hT
    simp only [Intended.resolveT, erase] at hQ ⊢
    simp only [Oracle.rhsWith] at h
    cases v <;> simp at h
    rename_i xs
    exact .tuple (tcvl_of_types hTW (fun x hx T hm hs =>
      have := List.sizeOf_lt_of_mem hx
      open_hasTy hO hTW hF x tenv T vars hE (hasTysOk_mem hT T hm)
        (hQ.tuple _ (erase_resolve_mem hm)) (open_type hTW hs)) h)
  | ADTType s args =>
    have key : ∃ c xs c' s3 fs' tparams inv eqf, v = .ADTV c (erase_all
        (Intended.resolveA tenv args)) xs ∧ lookup_ctor cs c = .Ok (.Constructor c' s fs') ∧
        lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) ∧
        openAns O (.params_have_types (.Program fs cs ss is eqs ft)
          (.Env (bind_types tparams args tenv) []) xs fs') = true := by
      simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true] at h
      split at h <;> try cases h
      split at h <;> try cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, env_types] at h
      obtain ⟨⟨rfl, ht⟩, h, -⟩ := h
      have ht := @of_decide_eq_true _ (@instDecidableEqList _
        (fun a b => Classical.propDecidable (a = b)) _ _) ht
      rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at ht
      subst ht
      exact ⟨_, _, _, _, _, _, _, _, rfl, by assumption, by assumption, h⟩
    obtain ⟨c, xs, c', s3, fs', tparams, inv, eqf, rfl, hc, hs, h⟩ := key
    simp only [HasTyOk, Bool.and_eq_true] at hT
    obtain ⟨har, hargs⟩ := hT
    simp only [sortArityEq, hs, beq_iff_eq] at har
    have hct : ctorTys cs ss s (erase_all (Intended.resolveA tenv args)) c =
        some ((param_types fs').map (esubst fun x =>
          (tparams.zip (erase_all (Intended.resolveA tenv args))).lookup x)) := by
      simp [ctorTys, hc, hs, erase_all_len, resolveA_length, har]
    simp only [Intended.resolveT, erase] at hQ ⊢
    refine .adt (P := .Program fs cs ss is eqs ft) hct ?_ (fun hq => hQ.eqEv hct hq) rfl
    have hag := tyAgree_bind_resolve tenv tparams args
    rw [← tyAgree_map hag]
    exact tcvl_of_params hTW (fun x hx T hm vars' hs =>
      have := List.sizeOf_lt_of_mem hx
      open_hasTy hO hTW hF x _ T vars' (hasTyEnv_bind hE tparams args hargs)
        (hasPsOk_mem (hF _ _ _ _ hc) T hm)
        (by rw [tyAgree_erase hag T]; exact hQ.fields hct _ (erase_mem_erase_all (List.mem_map_of_mem hm)))
        (open_type hTW hs)) h
  | RefinementType y U p =>
    simp only [HasTyOk] at hT
    simp only [Intended.resolveT, erase] at hQ ⊢
    refine open_hasTy hO hTW hF v tenv U vars hE hT hQ ?_
    simp only [Oracle.rhsWith] at h
    simp only [Bool.and_eq_true] at h; exact open_type hTW h.1
  | FunctionType As U =>
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact fnc _ h.2.2 ⟨_, _, _, rfl⟩
  | PropType => simp [HasTyOk] at hT
  | SetType U =>
    simp only [HasTyOk] at hT
    simp only [Intended.resolveT, erase] at hQ ⊢
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rename_i t xs
    obtain ⟨ht, ha, n, hd⟩ := h
    rw [env_types, hR] at ht
    exact .set (hA := ⟨n, hd⟩) (tcve_of_all hTW (fun x hx hs =>
      have := List.sizeOf_lt_of_mem hx
      open_hasTy hO hTW hF x tenv U vars hE hT hQ.set (open_type hTW hs)) ha)
      (storedOk_iff.mpr ⟨by rw [erase_erase]; exact ht, prims_distinct_of_distinct_values hO hd⟩)
  | BagType U =>
    simp only [HasTyOk, Bool.and_eq_true] at hT
    simp only [Intended.resolveT, erase] at hQ ⊢
    have key : ∃ t xs, v = .BagV t xs ∧ erase t = erase (O.resolve tenv U) ∧
        openAns O (.bag_has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) xs U) = true ∧
        ∃ n, distinct_values O (.Program fs cs ss is eqs ft) n (bag_elems xs) = .Ok true := by
      simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨_, _, rfl, h⟩
    obtain ⟨t, xs, rfl, ht, ha, n, hd⟩ := key
    rw [hR] at ht
    obtain ⟨hb, hk⟩ := tcvb_of_bag hTW (fun x k hx hs =>
      have : sizeOf x < sizeOf xs := by have := List.sizeOf_lt_of_mem hx; simp at this; omega
      open_hasTy hO hTW hF x tenv U vars hE hT.1 hQ.bag (open_type hTW hs)) ha
    refine .bag (hA := ⟨?_, hk, n, hd⟩) hb (by rw [erase_erase]; exact ht)
    rw [erase_erase]; exact eqTy_of_bagTy _ _ hT.2
  | MapType K V =>
    simp only [HasTyOk, Bool.and_eq_true] at hT
    simp only [Intended.resolveT, erase] at hQ ⊢
    have key : ∃ k t xs d, v = .MapV k t xs d ∧ (erase k = erase (O.resolve tenv K) ∧
        erase t = erase (O.resolve tenv V)) ∧
        openAns O (.has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) d V) = true ∧
        openAns O (.map_has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) xs K V) = true ∧
        ∃ n, distinct_values O (.Program fs cs ss is eqs ft) n (map_keys xs) = .Ok true := by
      simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨_, _, _, _, rfl, h⟩
    obtain ⟨k, t, xs, d, rfl, ⟨hk, ht⟩, hd, ha, n, hn⟩ := key
    rw [hR] at hk ht
    exact .map (hA := ⟨n, hn⟩) (tcvm_of_map hTW (fun x y hx =>
      have : sizeOf x < sizeOf xs ∧ sizeOf y < sizeOf xs := by
        have := List.sizeOf_lt_of_mem hx; simp at this; omega
      ⟨fun hs => open_hasTy hO hTW hF x tenv K vars hE hT.1 hQ.mapK (open_type hTW hs),
        fun hs => open_hasTy hO hTW hF y tenv V vars hE hT.2 hQ.mapV (open_type hTW hs)⟩) ha)
      (open_hasTy hO hTW hF d tenv V vars hE hT.2 hQ.mapV (open_type hTW hd))
      ⟨storedOk_iff.mpr ⟨by rw [erase_erase]; exact hk, prims_distinct_of_distinct_values hO hn⟩,
        by rw [erase_erase]; exact ht⟩
  | SigmaType ps U =>
    simp only [HasTyOk, Bool.and_eq_true] at hT
    simp only [Intended.resolveT, erase] at hQ ⊢
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    rename_i xs
    exact .tuple (tcvl_of_sigma hTW (fun x hx T hm vars' hs =>
      have := List.sizeOf_lt_of_mem hx
      open_hasTy hO hTW hF x tenv T vars' hE (by
        rcases hm with hm | rfl
        · exact hasPsOk_mem hT.1 T hm
        · exact hT.2) (by
        rcases hm with hm | rfl
        · exact hQ.tuple _ (erase_resolve_mem_params hm)
        · exact hQ.tuple _ (mem_append_types_right List.mem_cons_self _)) (open_type hTW hs)) h)
  | _ =>
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact fnc _ h.2.2 ⟨_, _, _, rfl⟩
termination_by (sizeOf v, sizeOf tenv, sizeOf T)
decreasing_by all_goals first
  | decreasing_tactic
  | (apply Prod.Lex.left; subst_vars; simp; omega)


end Inox.Joined
