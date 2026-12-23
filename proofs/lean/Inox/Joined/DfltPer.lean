/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.AlwaysValued
import Inox.Joined.DefCodes
import Inox.Joined.TypedEval
import Inox.Joined.WitFns
import Inox.LocalTyping

/-!
# The default function values where the classes go by results

The default function values (`dfltV`) have results of one class at any arguments: their bodies are
literals and lambdas of literals, whose values are related in any two environments (`dfltE_per`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

theorem params_closed (x : Id) : ∀ {Ts : List Ty}, erase_all Ts = Ts →
    occurs_free_params x (Ts.map (.Param "$x")) = false
  | [], _ => by simp [occurs_free_params]
  | T :: Ts, h => by
    simp only [erase_all, List.cons.injEq] at h
    have := Inox.Local.fv_erase x T
    rw [h.1] at this
    simp [occurs_free_params, this, params_closed x h.2]

mutual
/-- The default expressions of types without refinements have no free variables. -/
theorem dfltE_closed {E : List Id} (x : Id) : ∀ {T : Ty} {e : Expr}, dfltE E T = some e →
    erase T = T → occurs_free x e = false
  | .IntegerType, _, h, _ | .BooleanType, _, h, _ | .UnitType, _, h, _ | .RealType, _, h, _
  | .StringType, _, h, _ => by
    simp only [dfltE, Option.some.injEq] at h
    subst h
    simp [occurs_free]
  | .SetType T, _, h, hE => by
    simp only [dfltE, Option.some.injEq] at h
    subst h
    simp only [erase, Ty.SetType.injEq] at hE
    have := Inox.Local.fv_erase x T
    rw [hE] at this
    simp [occurs_free, occurs_free_exprs, this]
  | .BagType T, _, h, hE => by
    simp only [dfltE] at h
    split at h <;> cases h
    simp only [erase, Ty.BagType.injEq] at hE
    have := Inox.Local.fv_erase x T
    rw [hE] at this
    simp [occurs_free, occurs_free_entries, this]
  | .TupleType Ts, _, h, hE => by
    simp only [dfltE, Option.map_eq_some_iff] at h
    obtain ⟨es, h, rfl⟩ := h
    simp only [erase, Ty.TupleType.injEq] at hE
    simpa only [occurs_free] using dfltEs_closed x h hE
  | .FunctionType Ts U, _, h, hE => by
    simp only [dfltE, Option.map_eq_some_iff] at h
    obtain ⟨b, h, rfl⟩ := h
    simp only [erase, Ty.FunctionType.injEq] at hE
    simp [occurs_free, dfltE_closed x h hE.2, params_closed x hE.1]
  | .CharType, _, h, _ | .BVType _ _, _, h, _ | .FPType _ _, _, h, _ | .RoundingModeType, _, h, _
  | .TypeParameter _, _, h, _ | .MapType _ _, _, h, _ | .ADTType _ _, _, h, _
  | .RefinementType _ _ _, _, h, _ | .PropType, _, h, _ | .PiType _ _, _, h, _
  | .SigmaType _ _, _, h, _ => by simp [dfltE] at h
/-- `dfltE_closed` of each expression. -/
theorem dfltEs_closed {E : List Id} (x : Id) : ∀ {Ts : List Ty} {es : List Expr},
    dfltEs E Ts = some es → erase_all Ts = Ts → occurs_free_exprs x es = false
  | [], _, h, _ => by
    simp only [dfltEs, Option.some.injEq] at h
    subst h; simp [occurs_free_exprs]
  | T :: Ts, _, h, hE => by
    simp only [dfltEs] at h
    simp only [erase_all, List.cons.injEq] at hE
    split at h <;> cases h
    next h1 h2 =>
      simp only [occurs_free_exprs, dfltE_closed x h1 hE.1, dfltEs_closed x h2 hE.2, Bool.or_self]
end

/-- A value of the default expression of a type is of the type. -/
theorem dfltE_val (hO : O.Sound) {T : Ty} {e : Expr} (h : dfltE (compP P) T = some e)
    (hE : erase T = T)     {vs : List Binding} {n : Int} {v : Value} (hv : eval O P true n (.Env [] vs) e = .Ok v) :
    TCV O P (erase T) v := by
  have := eval_with_tcv hO O.answer (gtOk_nil (P := P)) (Γ := []) (σ := []) (dfltE_tc h)
    (fun x T a hx => by simp [ibVarTy] at hx) (fun x hx => by rw [dfltE_closed x h hE] at hx; cases hx) tyAgree_nil
    (by rw [eval_with_answer]; exact hv)
  simpa only [erase_erase] using this

/-- The oracle admits the closures whose bodies are default expressions, in any environments. -/
def DfltAdm (O : Oracle) (P : Program) : Prop :=
  ∀ T U b ps E, dfltE (compP P) U = some b → erase U = U → O.admits P T (.ClosureV ps b E) = true

mutual
/-- Default expressions assume nothing and call no function. -/
theorem dfltE_noAsm {E : List Id} (S : Safe) : ∀ {T : Ty} {e : Expr}, dfltE E T = some e →
    noAsm S e = true
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .RealType, _, h
  | .StringType, _, h | .SetType _, _, h => by
    simp only [dfltE, Option.some.injEq] at h; subst h; simp [noAsm, noAsmL]
  | .BagType _, _, h => by
    simp only [dfltE] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp [noAsm, noAsmE]
    · cases h
  | .TupleType Ts, _, h => by
    simp only [dfltE, Option.map_eq_some_iff] at h
    obtain ⟨es, hs, rfl⟩ := h
    simp only [noAsm]; exact dfltEs_noAsm S hs
  | .FunctionType Ts U, _, h => by
    simp only [dfltE, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    simp only [noAsm]; exact dfltE_noAsm S hb
  | .CharType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .MapType _ _, _, h | .ADTType _ _, _, h | .PropType, _, h
  | .PiType _ _, _, h | .SigmaType _ _, _, h | .RefinementType _ _ _, _, h => by
    simp [dfltE] at h
theorem dfltEs_noAsm {E : List Id} (S : Safe) : ∀ {Ts : List Ty} {es : List Expr},
    dfltEs E Ts = some es → noAsmL S es = true
  | [], _, h => by simp only [dfltEs, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, _, h => by
    simp only [dfltEs] at h
    split at h
    · next e es h1 h2 =>
      simp only [Option.some.injEq] at h; subst h
      simp only [noAsmL, dfltE_noAsm S h1, dfltEs_noAsm S h2, Bool.and_self]
    · cases h
end

theorem noAsmFree_closed {S : Safe} {e : Expr} (h : ∀ x, occurs_free x e = false) :
    ∀ (seen : List Id) (bs : List Binding), noAsmFree S e seen bs = true
  | _, [] => by simp [noAsmFree]
  | seen, .Binding y v :: bs => by simp [noAsmFree, h, noAsmFree_closed h (y :: seen) bs]

/-- An oracle of the typings admits the closures of default expressions. -/
theorem dfltAdm_of (hTW : O.TypingWF P) : DfltAdm O P := fun T U b ps E hb hE => by
  obtain ⟨tys, bs⟩ := E
  refine hTW.admits _ _ (.inr (.inr ?_))
  simp only [noAsmV, dfltE_noAsm _ hb, noAsmFree_closed (fun x => dfltE_closed x hb hE),
    Bool.and_self, Bool.or_true]

/-- Closures of related results at any arguments are related, where the oracle admits closures. -/
theorem per_clo (hO : O.Sound) {Ts : List Ty} {U : Ty}
    {b : Expr} (hA : ∀ T ps E, O.admits P T (.ClosureV ps b E) = true) {E E' : Env} {ps ps' : List Param}
    (hT : perTy P (erase (.FunctionType Ts U)) = true)
    (h1 : TCV O P (erase (.FunctionType Ts U)) (.ClosureV ps b E))
    (h2 : TCV O P (erase (.FunctionType Ts U)) (.ClosureV ps' b E'))
    (h : ∃ n, ∀ xs ys, xs.length = Ts.length → ys.length = Ts.length → ∃ r s,
      apply O P true n (.ClosureV ps b E) xs = .Ok r ∧
      apply O P true n (.ClosureV ps' b E') ys = .Ok s ∧ PerS O P (erase U) r s) :
    PerS O P (erase (.FunctionType Ts U)) (.ClosureV ps b E) (.ClosureV ps' b E') := by
  have hadm : ∀ {ps E}, TCV O P (erase (.FunctionType Ts U)) (.ClosureV ps b E) →
      (fnSpec O P).adm (erase (.FunctionType Ts U)) (.ClosureV ps b E) := fun h => by
    have := (admissible_iff_tcv hO.toSoundRest (T := erase (.FunctionType Ts U))).2
      (by rw [erase_erase]; exact h)
    exact ⟨erase_erase _, hT, by simp [admitted, this, hA], h⟩
  have a1 := hadm h1
  have a2 := hadm h2
  simp only [erase] at a1 a2 hT ⊢
  refine perT_fn_intro hT a1 a2 fun xs ys hxy => ?_
  obtain ⟨n, h⟩ := h
  have l1 := (tcvl_length (perL_tcvl hxy)).symm
  have l2 := (tcvl_length (perL_tcvl (perL_symm hxy))).symm
  rw [erase_all_length] at l1 l2
  obtain ⟨r, s, hr, hs, hrs⟩ := h xs ys l1 l2
  refine ⟨fun _ => ⟨n, r, hr⟩, fun m r' hr' => ?_, fun m s' hs' => ?_⟩
  · obtain rfl := Inox.Bridge.apply_ok_unique hO hr hr'
    exact ⟨n, s, hs, hrs⟩
  · obtain rfl := Inox.Bridge.apply_ok_unique hO hs hs'
    exact ⟨n, r, hr, hrs⟩

/-- The results of closures of an expression whose values are related in any environments. -/
theorem apply_dflt (hO : O.Sound) {Ts : List Ty} {U : Ty} {b : Expr}
    (h : ∃ n, ∀ vs vs' : List Binding, ∃ v v', eval O P true n (.Env [] vs) b = .Ok v ∧
      eval O P true n (.Env [] vs') b = .Ok v' ∧ PerS O P (erase U) v v') (us us' : List Binding) :
    ∃ n, ∀ xs ys, xs.length = Ts.length → ys.length = Ts.length → ∃ r s,
      apply O P true n (.ClosureV (Ts.map (.Param "$x")) b (.Env [] us)) xs = .Ok r ∧
      apply O P true n (.ClosureV (Ts.map (.Param "$x")) b (.Env [] us')) ys = .Ok s ∧
      PerS O P (erase U) r s := by
  obtain ⟨n, h⟩ := h
  refine ⟨max n 0 + 1, fun xs ys hx hy => ?_⟩
  have hl : (param_ids (Ts.map (.Param "$x"))).length = Ts.length := by
    clear hx hy h
    induction Ts with
    | nil => rfl
    | cons T Ts ih => simp only [List.map_cons, param_ids, List.length_cons, ih]
  obtain ⟨bs, hb⟩ := Inox.Lowered.bind_all_ok' (hl.trans hx.symm)
  obtain ⟨bs', hb'⟩ := Inox.Lowered.bind_all_ok' (hl.trans hy.symm)
  obtain ⟨v, v', hv, hv', hr⟩ := h (append_env bs us) (append_env bs' us')
  have key : ∀ {bs us zs v}, bind_all (param_ids (Ts.map (.Param "$x"))) zs = .Ok bs →
      eval O P true n (.Env [] (append_env bs us)) b = .Ok v →
      apply O P true (max n 0 + 1) (.ClosureV (Ts.map (.Param "$x")) b (.Env [] us)) zs = .Ok v := by
    intro bs us zs v hb hv
    rw [apply.eq_def]
    simp only [hb]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    exact eval_up (evalOk_of_sound hO) (by omega) hv
  exact ⟨v, v', key hb hv, key hb' hv', hr⟩

/-- A default expression of a first-order type, whose value doesn't depend on the environment. -/
theorem per_fo (hO : O.Sound) {T : Ty} {e : Expr} {w : Value} (h : dfltE (compP P) T = some e)
    (hE : erase T = T)     (hT : FoTy P (erase T)) (he : ∀ vs, eval O P true 1 (.Env [] vs) e = .Ok w) :
    ∃ n, ∀ vs vs' : List Binding, ∃ v v', eval O P true n (.Env [] vs) e = .Ok v ∧
      eval O P true n (.Env [] vs') e = .Ok v' ∧ PerS O P (erase T) v v' :=
  ⟨1, fun vs vs' => ⟨w, w, he vs, he vs', perT_self_fo hT (dfltE_val hO h hE (he vs))⟩⟩

mutual
/-- The default expression of a type has related values in any two environments. -/
theorem dfltE_per (hO : O.Sound) (hA : DfltAdm O P) :
    ∀ (T : Ty) {e : Expr}, dfltE (compP P) T = some e → erase T = T → perTy P (erase T) = true →
      ∃ n, ∀ vs vs' : List Binding, ∃ v v', eval O P true n (.Env [] vs) e = .Ok v ∧
        eval O P true n (.Env [] vs') e = .Ok v' ∧ PerS O P (erase T) v v'
  | .FunctionType Ts U, _, h, hE, hp => by
    have h0 := h
    simp only [dfltE, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    have hp' := hp
    simp only [erase, perTy, Bool.and_eq_true] at hp'
    have hE' := hE
    simp only [erase, Ty.FunctionType.injEq] at hE'
    refine ⟨1, fun vs vs' => ?_⟩
    have e1 : ∀ vs, ∃ us, eval O P true 1 (.Env [] vs) (.Lambda (Ts.map (.Param "$x")) b) =
        .Ok (.ClosureV (Ts.map (.Param "$x")) b (.Env [] us)) := fun vs => 
        ⟨sort_bindings (trim_vars (.Lambda (Ts.map (.Param "$x")) b) [] vs), by simp [eval, capture]⟩
    obtain ⟨us, h1⟩ := e1 vs
    obtain ⟨us', h2⟩ := e1 vs'
    exact ⟨_, _, h1, h2, per_clo hO (fun T ps E => hA T U b ps E hb hE'.2) hp (dfltE_val hO h0 hE h1)
      (dfltE_val hO h0 hE h2)
      (apply_dflt hO (dfltE_per hO hA U hb hE'.2 hp'.2) us us')⟩
  | .TupleType Ts, _, h, hE, hp => by
    simp only [dfltE, Option.map_eq_some_iff] at h
    obtain ⟨es, hs, rfl⟩ := h
    simp only [erase, perTy] at hp
    simp only [erase, Ty.TupleType.injEq] at hE
    obtain ⟨n, h⟩ := dfltEs_per hO hA Ts hs hE hp
    refine ⟨max n 0 + 1, fun vs vs' => ?_⟩
    obtain ⟨xs, xs', h1, h2, hr⟩ := h vs vs'
    have key : ∀ {vs xs}, eval_list O P true n (.Env [] vs) es = .Ok xs →
        eval O P true (max n 0 + 1) (.Env [] vs) (.Tuple es) = .Ok (.TupleV xs) := fun h => by
      rw [eval.eq_def]
      simp [up_list (evalOk_of_sound hO) (show n ≤ max n 0 + 1 by omega) es h]
    refine ⟨_, _, key h1, key h2, ?_⟩
    simp only [erase]
    exact perT_tuple.2 ⟨_, _, rfl, rfl, hr⟩
  | .IntegerType, _, h, hE, hp | .BooleanType, _, h, hE, hp | .UnitType, _, h, hE, hp | .RealType, _, h, hE, hp
  | .StringType, _, h, hE, hp | .SetType _, _, h, hE, hp => by
    have h0 := h
    simp only [dfltE, Option.some.injEq] at h
    subst h
    exact per_fo hO h0 hE (by simpa only [erase, perTy] using hp) fun vs => by
      simp [eval, eval_list, set_insert_all, env_types]; rfl
  | .BagType _, _, h, hE, hp => by
    have h0 := h
    simp only [dfltE] at h
    split at h <;> cases h
    exact per_fo hO h0 hE (by simpa only [erase, perTy] using hp) fun vs => by
      simp [eval, eval_bag_entries, env_types]; rfl
  | .CharType, _, h, _, _ | .BVType _ _, _, h, _, _ | .FPType _ _, _, h, _, _ | .RoundingModeType, _, h, _, _
  | .TypeParameter _, _, h, _, _ | .MapType _ _, _, h, _, _ | .ADTType _ _, _, h, _, _
  | .RefinementType _ _ _, _, h, _, _ | .PropType, _, h, _, _ | .PiType _ _, _, h, _, _
  | .SigmaType _ _, _, h, _, _ => by simp [dfltE] at h
/-- `dfltE_per` of each type. -/
theorem dfltEs_per (hO : O.Sound) (hA : DfltAdm O P) :
    ∀ (Ts : List Ty) {es : List Expr}, dfltEs (compP P) Ts = some es → erase_all Ts = Ts → perTys P (erase_all Ts) = true →
      ∃ n, ∀ vs vs' : List Binding, ∃ xs xs', eval_list O P true n (.Env [] vs) es = .Ok xs ∧
        eval_list O P true n (.Env [] vs') es = .Ok xs' ∧ PerL (fnSpec O P) (erase_all Ts) xs xs'
  | [], _, h, _, _ => by
    simp only [dfltEs, Option.some.injEq] at h
    subst h
    exact ⟨1, fun _ _ => ⟨[], [], by rw [eval_list.eq_def], by rw [eval_list.eq_def],
      by simp only [erase_all, PerL]⟩⟩
  | T :: Ts, _, h, hE, hp => by
    simp only [dfltEs] at h
    split at h
    · next e es he hs =>
      cases h
      simp only [erase_all, perTys, Bool.and_eq_true] at hp
      simp only [erase_all, List.cons.injEq] at hE
      obtain ⟨n, h1⟩ := dfltE_per hO hA T he hE.1 hp.1
      obtain ⟨m, h2⟩ := dfltEs_per hO hA Ts hs hE.2 hp.2
      refine ⟨max n m, fun vs vs' => ?_⟩
      obtain ⟨v, v', a1, a2, a⟩ := h1 vs vs'
      obtain ⟨xs, xs', b1, b2, b⟩ := h2 vs vs'
      refine ⟨v :: xs, v' :: xs', ?_, ?_, by simp only [erase_all, PerL]; exact ⟨a, b⟩⟩
      · rw [eval_list.eq_def]
        simp [eval_up (evalOk_of_sound hO) (Int.le_max_left n m) a1, up_list (evalOk_of_sound hO) (Int.le_max_right n m) es b1]
      · rw [eval_list.eq_def]
        simp [eval_up (evalOk_of_sound hO) (Int.le_max_left n m) a2, up_list (evalOk_of_sound hO) (Int.le_max_right n m) es b2]
    · cases h
end

/-- Where the oracle admits every closure, the default function values are of a class. -/
theorem dfltPer_of [ByResults] (hO : O.Sound) (hA : DfltAdm O P) : DfltPer O P := by
  have key : ∀ T v, erase T = T → perTy P (erase T) = true → dfltV (compP P) T = some v →
      PerS O P (erase T) v v := by
    intro T v hE hp h
    have h0 := dfltV_tcv (O := O) h
    cases T <;> simp only [dfltV, reduceCtorEq] at h
    case FunctionType Ts U =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    have hp' := hp
    simp only [erase, perTy, Bool.and_eq_true] at hp'
    have hE' := hE
    simp only [erase, Ty.FunctionType.injEq] at hE'
    exact per_clo hO (fun T ps E => hA T U b ps E hb hE'.2) hp h0 h0
      (apply_dflt hO (dfltE_per hO hA U hb hE'.2 hp'.2) [] [])
  intro T v hp h
  have := key (erase T) v (erase_erase T) (by rwa [erase_erase]) h
  rwa [erase_erase] at this

end Inox.Joined
