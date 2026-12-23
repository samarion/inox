/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.AlwaysValued
import Inox.Joined.CodedLow
import Inox.Joined.DefCodes
import Inox.Joined.TypedEval
import Inox.Joined.WitFns
import Inox.LocalTyping

/-!
# The default function values where the classes go by results

The default function values (`dfltV`) have results of one class at any arguments: their bodies
(`dfltE`) have related values in any two environments that give the variables of the type parameters
(`dfltN`) their values (`dfltE_per`), and one value where their type is first-order (`dfltE_fo`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- The bindings give the variables of `dfltN` in `e` the values of `dfltVars`. -/
def DfltEnv (L : List Id) (vs : List Binding) (e : Expr) : Prop :=
  ∀ a ∈ L, occurs_free (dfltN a) e = true → lookup_var vs (dfltN a) = .Ok (.GenericV a 0)

theorem DfltEnv.mono {L : List Id} {vs : List Binding} {e e' : Expr} (h : DfltEnv L vs e)
    (hf : ∀ x, occurs_free x e' = true → occurs_free x e = true) : DfltEnv L vs e' :=
  fun a ha hx => h a ha (hf _ hx)

theorem dfltEnv_vars (L : List Id) (e : Expr) : DfltEnv L (dfltVars L) e := by
  intro a ha _
  induction L with
  | nil => cases ha
  | cons b L ih =>
    simp only [dfltVars, List.map_cons, lookup_var]
    split
    · next hab =>
      have : a = b := by simpa [dfltN] using hab
      rw [this]
    · next hab => exact ih ((List.mem_cons.mp ha).resolve_left fun h => hab (by rw [h]))

theorem param_ids_dflt (Ts : List Ty) : ∀ x ∈ param_ids (Ts.map (.Param "$x")), x = "$x" := by
  induction Ts with
  | nil => intro x h; simp [param_ids] at h
  | cons T Ts ih =>
    intro x h
    simp only [List.map_cons, param_ids, List.mem_cons] at h
    exact h.elim id (ih x)

/-- Expressions of `dfltE` that have a value each, the same in any environments that give the
variables of `dfltN` their values, have such values together. -/
theorem dfltEs_fo (hO : O.Sound) {L : List Id} {f : Ty → Option Expr} {Γ : List (Id × Ty)}
    (h : ∀ {T A : Ty} {e : Expr}, f T = some e → tcE (pCs P) (pSs P) [] [] Γ e = some A →
      FoTy P (erase T) → ∃ m w, ∀ vs, DfltEnv L vs e → eval O P true m (.Env [] vs) e = .Ok w) :
    ∀ {Ts As : List Ty} {es : List Expr}, allSome f Ts = some es →
      tcL (pCs P) (pSs P) [] [] Γ es = some As →
      foTys (pSs P) (foSorts (pCs P) (pSs P)) (erase_all Ts) = true →
      ∃ m ws, ∀ vs, (∀ e ∈ es, DfltEnv L vs e) → eval_list O P true m (.Env [] vs) es = .Ok ws
  | [], _, _, ha, _, _ => by
    cases ha
    exact ⟨0, [], fun _ _ => by rw [eval_list.eq_def]⟩
  | T :: Ts, _, _, ha, ht, hf => by
    simp only [allSome] at ha
    split at ha
    · next e es he hes =>
      cases ha
      simp only [tcL] at ht
      split at ht
      · next B Bs hB hBs =>
        simp only [erase_all, foTys, Bool.and_eq_true] at hf
        obtain ⟨m, w, h1⟩ := h he hB hf.1
        obtain ⟨k, ws, h2⟩ := dfltEs_fo hO h hes hBs hf.2
        refine ⟨max m k, w :: ws, fun vs hv => ?_⟩
        rw [eval_list.eq_def]
        simp [eval_up (evalOk_of_sound hO) (Int.le_max_left m k) (h1 vs (hv _ (.head _))),
          up_list (evalOk_of_sound hO) (Int.le_max_right m k) es
            (h2 vs fun e he => hv e (.tail _ he))]
      · cases ht
    · cases ha

/-- A default expression of a first-order type has one value in all environments that give the
variables of `dfltN` their values. -/
theorem dfltE_fo (hO : O.Sound) {S : List (Id × Id)} {L : List Id} {Γ : List (Id × Ty)} :
    ∀ (n : Nat) {seen : List Ty} {T A : Ty} {e : Expr},
      dfltE (pCs P) (pSs P) S L n seen T = some e → tcE (pCs P) (pSs P) [] [] Γ e = some A →
      FoTy P (erase T) →
      ∃ m w, ∀ vs, DfltEnv L vs e → eval O P true m (.Env [] vs) e = .Ok w := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro seen T A e h ht hf
    cases T <;> simp only [dfltE, Option.some.injEq, reduceCtorEq] at h
    case IntegerType | BooleanType | UnitType | RoundingModeType | CharType | StringType | BVType |
        FPType =>
      subst h; exact ⟨1, _, fun vs _ => by rw [eval.eq_def]⟩
    case RealType =>
      subst h; exact ⟨1, _, fun vs _ => by simp [eval]; rfl⟩
    case SetType T =>
      subst h; exact ⟨1, _, fun vs _ => by simp [eval, eval_list, set_insert_all, env_types]; rfl⟩
    case BagType | FunctionType => simp [FoTy, erase, foTy] at hf
    case TypeParameter a =>
      split at h
      · next ha =>
        cases h
        exact ⟨1, .GenericV a 0, fun vs hv => by
          simp [eval, env_vars, hv a (by simpa using ha) (by simp [occurs_free])]⟩
      · cases h
    case MapType K V =>
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [tcE] at ht
      split at ht
      · next hB =>
        simp only [FoTy, erase, foTy, Bool.and_eq_true] at hf
        obtain ⟨m, w, h1⟩ := ih hd (by assumption) hf.2
        refine ⟨max m 1, .MapV (O.resolve [] K) (O.resolve [] V) [] w, fun vs hv => ?_⟩
        rw [eval.eq_def]
        simp [eval_map_entries, env_types, eval_up (evalOk_of_sound hO) (Int.le_max_left m 1)
          (h1 vs (hv.mono fun x hx => by simp [occurs_free, hx]))]
      · cases ht
    case TupleType Ts =>
      obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [tcE, Option.map_eq_some_iff] at ht
      obtain ⟨As, hAs, -⟩ := ht
      simp only [FoTy, erase, foTy] at hf
      obtain ⟨m, ws, h1⟩ := dfltEs_fo hO (fun h => ih h) hes hAs hf
      refine ⟨m, .TupleV ws, fun vs hv => ?_⟩
      rw [eval.eq_def]
      simp [h1 vs fun e he => hv.mono fun x hx => by
        simp only [occurs_free]; exact occurs_free_exprs_of_mem hx he]
    case ADTType s Us =>
      split at h
      · cases h
      split at h
      · next c hc =>
        split at h
        · next Fs hF =>
          obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
          simp only [FoTy, erase] at hf
          obtain ⟨Fs', hF', he⟩ := ctorTys_erase hF
          have hfs := foTys_erase (ctorTys_foTys hF' hf)
          rw [he] at hfs
          have hF0 := hF
          unfold ctorTys at hF
          split at hF
          · next k s' fs s0 tp iv q h1 h2 =>
            split at hF
            · next hs =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hs
              obtain ⟨rfl, -⟩ := hs
              simp only [tcE, ctorSortP, h1] at ht
              split at ht
              · next Gs As hG hAs =>
                split at ht
                · next hi =>
                  simp only [Bool.and_eq_true] at hi
                  have hn : iv = none := by
                    cases iv with
                    | none => rfl
                    | some g => simp [invOk, h2, findInst] at hi
                  subst hn
                  obtain ⟨m, ws, h3⟩ := dfltEs_fo hO (fun h => ih h) hes hAs hfs
                  refine ⟨m, .ADTV c (erase_all (O.resolve_all [] Us)) ws, fun vs hv => ?_⟩
                  rw [eval.eq_def]
                  simp only [h3 vs fun e he => hv.mono fun x hx => by
                    simp only [occurs_free, Bool.or_eq_true]; exact .inr (occurs_free_exprs_of_mem hx he)]
                  cases P
                  simp only [pCs, pSs] at h1 h2
                  simp [construct, h1, h2, env_types]
                · cases ht
              · cases ht
            · cases hF
          · cases hF
        · cases h
      · cases h

/-- Closures of related results at related arguments are related, where the oracle admits closures. -/
theorem per_clo (hO : O.Sound) (hA : ∀ T v, O.admits P T v = true) {Ts : List Ty} {U : Ty}
    {b : Expr} {E E' : Env} {ps ps' : List Param}
    (hT : perTy P (erase (.FunctionType Ts U)) = true)
    (h1 : TCV O P (erase (.FunctionType Ts U)) (.ClosureV ps b E))
    (h2 : TCV O P (erase (.FunctionType Ts U)) (.ClosureV ps' b E'))
    (h : ∃ n, ∀ xs ys, PerL (fnSpec O P) (erase_all Ts) xs ys → ∃ r s,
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
  simp only [erase] at a1 a2 ⊢
  simp only [PerT]
  refine ⟨a1, a2, fun xs ys hxy => ?_⟩
  obtain ⟨n, h⟩ := h
  obtain ⟨r, s, hr, hs, hrs⟩ := h xs ys hxy
  refine ⟨fun _ => ⟨n, r, hr⟩, fun m r' hr' => ?_, fun m s' hs' => ?_⟩
  · obtain rfl := Inox.Bridge.apply_ok_unique hO hr hr'
    exact ⟨n, s, hs, hrs⟩
  · obtain rfl := Inox.Bridge.apply_ok_unique hO hs hs'
    exact ⟨n, r, hr, hrs⟩

/-- The environments of values of `Γ` that bind the variables of `e` as `Γ` does, and those of
`dfltN` to their values. -/
structure DfltIn (O : Oracle) (P : Program) (L : List Id) (Γ : List (Id × Ty)) (vs : List Binding)
    (e : Expr) : Prop where
  val : CtxV O P Γ vs
  bound : CtxBound Γ vs e
  dflt : DfltEnv L vs e

theorem DfltIn.mono {L : List Id} {Γ : List (Id × Ty)} {vs : List Binding} {e e' : Expr}
    (h : DfltIn O P L Γ vs e) (hf : ∀ x, occurs_free x e' = true → occurs_free x e = true) :
    DfltIn O P L Γ vs e' :=
  ⟨h.val, fun x hx => h.bound x (hf x hx), h.dflt.mono hf⟩

/-- What a closure of the parameters of a default function value captures. -/
theorem DfltIn.trim {L : List Id} {Γ : List (Id × Ty)} {vs : List Binding} {e : Expr}
    (h : DfltIn O P L Γ vs e) : DfltIn O P L Γ (sort_bindings (trim_vars e [] vs)) e :=
  ⟨ctxV_trim h.val e, h.bound.trim, fun a ha hx => by
    rw [Inox.Canon.lookup_sort_trim hx]; exact h.dflt a ha hx⟩

/-- The environment of the body of a default function value at arguments of its types. -/
theorem DfltIn.bind {L : List Id} {Γ : List (Id × Ty)} {us : List Binding} {Ts Ts' : List Ty} {b : Expr}
    (h : DfltIn O P L Γ us (.Lambda (Ts.map (.Param "$x")) b)) (hT : erase_all Ts' = erase_all Ts)
    {xs : List Value} (hx : TCVL O P (erase_all Ts) xs) {bs : List Binding}
    (hb : bind_all (param_ids (Ts.map (.Param "$x"))) xs = .Ok bs) :
    DfltIn O P L ((param_ids (Ts.map (.Param "$x"))).zip Ts' ++ Γ) (append_env bs us) b := by
  have hf : ∀ x, x ∉ param_ids (Ts.map (.Param "$x")) → occurs_free x b = true →
      occurs_free x (.Lambda (Ts.map (.Param "$x")) b) = true := fun x hx hb => by
    simp [occurs_free, hb, Bool.eq_false_iff.mpr fun h => hx (Inox.Canon.mem_id_iff.mp h)]
  have hl : (param_ids (Ts.map (.Param "$x"))).length = Ts'.length := by
    rw [Inox.Typing.param_ids_length', List.length_map, ← erase_all_len, ← hT, erase_all_len]
  refine ⟨ctxV_bind h.val (by rwa [hT]) hb, .bind hl hb fun x hx hxb => h.bound x
    (hf x (fun h => by rw [Inox.Canon.mem_id_iff.mpr h] at hx; cases hx) hxb),
    fun a ha hx => ?_⟩
  have hn : dfltN a ∉ param_ids (Ts.map (.Param "$x")) := fun h => dfltN_ne a (param_ids_dflt Ts _ h)
  rw [lookup_append_other hb hn]
  exact h.dflt a ha (hf _ hn hx)

/-- The results of closures of a body whose values are related in the environments of its
arguments. -/
theorem apply_dflt (hO : O.Sound) {L : List Id} {Γ : List (Id × Ty)} {Ts Ts' : List Ty} {U : Ty}
    {b : Expr} (hT : erase_all Ts' = erase_all Ts)
    (h : ∃ n, ∀ vs vs' : List Binding,
      DfltIn O P L ((param_ids (Ts.map (.Param "$x"))).zip Ts' ++ Γ) vs b →
      DfltIn O P L ((param_ids (Ts.map (.Param "$x"))).zip Ts' ++ Γ) vs' b →
      ∃ v v', eval O P true n (.Env [] vs) b = .Ok v ∧
        eval O P true n (.Env [] vs') b = .Ok v' ∧ PerS O P (erase U) v v') :
    ∃ n, ∀ us us' : List Binding, DfltIn O P L Γ us (.Lambda (Ts.map (.Param "$x")) b) →
      DfltIn O P L Γ us' (.Lambda (Ts.map (.Param "$x")) b) →
      ∀ xs ys, PerL (fnSpec O P) (erase_all Ts) xs ys → ∃ r s,
      apply O P true n (.ClosureV (Ts.map (.Param "$x")) b (.Env [] us)) xs = .Ok r ∧
      apply O P true n (.ClosureV (Ts.map (.Param "$x")) b (.Env [] us')) ys = .Ok s ∧
      PerS O P (erase U) r s := by
  obtain ⟨n, h⟩ := h
  refine ⟨max n 0 + 1, fun us us' hu hu' xs ys hxy => ?_⟩
  have hx := perL_tcvl hxy
  have hy := perL_tcvl (perL_symm hxy)
  have hl : ∀ {xs}, TCVL O P (erase_all Ts) xs →
      ∃ bs, bind_all (param_ids (Ts.map (.Param "$x"))) xs = .Ok bs := fun hx =>
    Inox.Lowered.bind_all_ok' (by
      rw [Inox.Typing.param_ids_length', List.length_map, ← tcvl_length hx, erase_all_len])
  obtain ⟨bs, hb⟩ := hl hx
  obtain ⟨bs', hb'⟩ := hl hy
  obtain ⟨v, v', hv, hv', hr⟩ := h _ _ (hu.bind hT hx hb) (hu'.bind hT hy hb')
  have key : ∀ {bs us zs v}, bind_all (param_ids (Ts.map (.Param "$x"))) zs = .Ok bs →
      eval O P true n (.Env [] (append_env bs us)) b = .Ok v →
      apply O P true (max n 0 + 1) (.ClosureV (Ts.map (.Param "$x")) b (.Env [] us)) zs = .Ok v := by
    intro bs us zs v hb hv
    rw [apply.eq_def]
    simp only [hb]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    exact eval_up (evalOk_of_sound hO) (by omega) hv
  exact ⟨v, v', key hb hv, key hb' hv', hr⟩

/-- `dfltE_per` of each expression. -/
theorem dfltEs_per (hO : O.Sound) {L : List Id} {f : Ty → Option Expr} {Γ : List (Id × Ty)}
    (h : ∀ {T A : Ty} {e : Expr}, f T = some e → tcE (pCs P) (pSs P) [] [] Γ e = some A →
      perTy P (erase T) = true → ∃ n, ∀ vs vs', DfltIn O P L Γ vs e → DfltIn O P L Γ vs' e →
        ∃ v v', eval O P true n (.Env [] vs) e = .Ok v ∧ eval O P true n (.Env [] vs') e = .Ok v' ∧
          PerS O P (erase T) v v') :
    ∀ {Ts As : List Ty} {es : List Expr}, allSome f Ts = some es →
      tcL (pCs P) (pSs P) [] [] Γ es = some As → perTys P (erase_all Ts) = true →
      ∃ n, ∀ vs vs', (∀ e ∈ es, DfltIn O P L Γ vs e) → (∀ e ∈ es, DfltIn O P L Γ vs' e) →
        ∃ xs xs', eval_list O P true n (.Env [] vs) es = .Ok xs ∧
          eval_list O P true n (.Env [] vs') es = .Ok xs' ∧ PerL (fnSpec O P) (erase_all Ts) xs xs'
  | [], _, _, ha, _, _ => by
    cases ha
    exact ⟨0, fun _ _ _ _ => ⟨[], [], by rw [eval_list.eq_def], by rw [eval_list.eq_def],
      by simp only [erase_all, PerL]⟩⟩
  | T :: Ts, _, _, ha, ht, hp => by
    simp only [allSome] at ha
    split at ha
    · next e es he hes =>
      cases ha
      simp only [tcL] at ht
      split at ht
      · next B Bs hB hBs =>
        simp only [erase_all, perTys, Bool.and_eq_true] at hp
        obtain ⟨n, h1⟩ := h he hB hp.1
        obtain ⟨m, h2⟩ := dfltEs_per hO h hes hBs hp.2
        refine ⟨max n m, fun vs vs' hv hv' => ?_⟩
        obtain ⟨v, v', a1, a2, a⟩ := h1 vs vs' (hv _ (.head _)) (hv' _ (.head _))
        obtain ⟨xs, xs', b1, b2, b⟩ := h2 vs vs' (fun e he => hv e (.tail _ he)) fun e he =>
          hv' e (.tail _ he)
        have key : ∀ {vs v xs}, eval O P true n (.Env [] vs) e = .Ok v →
            eval_list O P true m (.Env [] vs) es = .Ok xs →
            eval_list O P true (max n m) (.Env [] vs) (e :: es) = .Ok (v :: xs) := fun h1 h2 => by
          rw [eval_list.eq_def]
          simp [eval_up (evalOk_of_sound hO) (Int.le_max_left n m) h1,
            up_list (evalOk_of_sound hO) (Int.le_max_right n m) es h2]
        exact ⟨_, _, key a1 b1, key a2 b2, by simp only [erase_all, PerL]; exact ⟨a, b⟩⟩
      · cases ht
    · cases ha

/-- A default expression has related values in any two environments that give the variables of
`dfltN` their values. -/
theorem dfltE_per (hO : O.Sound) (hA : ∀ T v, O.admits P T v = true) {S : List (Id × Id)}
    {L : List Id} : ∀ (n : Nat) {seen : List Ty} {T A : Ty} {e : Expr} {Γ : List (Id × Ty)},
      DfltCtxOk Γ L → dfltE (pCs P) (pSs P) S L n seen T = some e →
      tcE (pCs P) (pSs P) [] [] Γ e = some A → perTy P (erase T) = true →
      ∃ m, ∀ vs vs', DfltIn O P L Γ vs e → DfltIn O P L Γ vs' e →
        ∃ v v', eval O P true m (.Env [] vs) e = .Ok v ∧ eval O P true m (.Env [] vs') e = .Ok v' ∧
          PerS O P (erase T) v v' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro seen T A e Γ hΓ h ht hp
    have hσ : ∀ T : Ty, erase (esubst (fun y => ([] : List (Id × Ty)).lookup y) T) = erase T :=
      fun T => by rw [esubst_nil, erase_erase]
    have hAT := dfltE_ty hσ (n + 1) hΓ h ht
    have hval : ∀ {vs m v}, DfltIn O P L Γ vs e → eval O P true m (.Env [] vs) e = .Ok v →
        TCV O P (erase T) v := fun hv he => by
      have := eval_with_tcv hO O.answer (gtOk_nil (P := P)) ht hv.val hv.bound tyAgree_nil
        (by rw [eval_with_answer]; exact he)
      rwa [hAT, erase_erase] at this
    have fo : FoTy P (erase T) → ∃ m, ∀ vs vs', DfltIn O P L Γ vs e → DfltIn O P L Γ vs' e →
        ∃ v v', eval O P true m (.Env [] vs) e = .Ok v ∧ eval O P true m (.Env [] vs') e = .Ok v' ∧
          PerS O P (erase T) v v' := fun hf =>
      let ⟨m, w, h1⟩ := dfltE_fo hO (n + 1) h ht hf
      ⟨m, fun vs vs' hv hv' => ⟨w, w, h1 vs hv.dflt, h1 vs' hv'.dflt,
        perT_self_fo hf (hval hv (h1 vs hv.dflt))⟩⟩
    cases T
    case FunctionType Ts U =>
      simp only [dfltE] at h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [tcE, Option.map_eq_some_iff] at ht
      obtain ⟨B, hB, -⟩ := ht
      have hp' := hp
      simp only [erase, perTy, Bool.and_eq_true] at hp'
      obtain ⟨m, h1⟩ := apply_dflt (Ts := Ts) hO (by
        simp only [param_types_dflt, erases_esubst hσ, erase_all_erase_all])
        (ih (dfltCtxOk_params hΓ _ _) hb hB hp'.2)
      refine ⟨1, fun vs vs' hv hv' => ?_⟩
      have e1 : ∀ vs, eval O P true 1 (.Env [] vs) (.Lambda (Ts.map (.Param "$x")) b) =
          .Ok (.ClosureV (Ts.map (.Param "$x")) b (.Env []
            (sort_bindings (trim_vars (.Lambda (Ts.map (.Param "$x")) b) [] vs)))) := fun vs => by
        simp [eval, capture]
      exact ⟨_, _, e1 vs, e1 vs', per_clo hO hA hp (hval hv (e1 vs)) (hval hv' (e1 vs'))
        ⟨m, h1 _ _ hv.trim hv'.trim⟩⟩
    case TupleType Ts =>
      simp only [dfltE] at h
      obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [tcE, Option.map_eq_some_iff] at ht
      obtain ⟨As, hAs, -⟩ := ht
      simp only [erase, perTy] at hp
      obtain ⟨m, h1⟩ := dfltEs_per hO (fun h => ih hΓ h) hes hAs hp
      have hm : ∀ {vs}, DfltIn O P L Γ vs (.Tuple es) → ∀ e ∈ es, DfltIn O P L Γ vs e :=
        fun hv e he => hv.mono fun x hx => by simp only [occurs_free]; exact occurs_free_exprs_of_mem hx he
      refine ⟨m, fun vs vs' hv hv' => ?_⟩
      obtain ⟨xs, xs', a1, a2, a⟩ := h1 vs vs' (hm hv) (hm hv')
      have key : ∀ {vs xs}, eval_list O P true m (.Env [] vs) es = .Ok xs →
          eval O P true m (.Env [] vs) (.Tuple es) = .Ok (.TupleV xs) := fun h => by
        rw [eval.eq_def]; simp [h]
      refine ⟨_, _, key a1, key a2, ?_⟩
      simp only [erase, PerT]
      exact ⟨_, _, rfl, rfl, a⟩
    all_goals first
      | exact fo (by simpa only [erase, perTy] using hp)
      | simp [dfltE] at h

theorem dfltCtxOk_ctx (L : List Id) : DfltCtxOk (dfltCtx L) L := fun a _ T hT => by
  obtain ⟨b, rfl, h⟩ := ibVarTy_dfltCtx hT
  rw [dfltEnv_vars L (.Variable (dfltN a)) a ‹_› (by simp [occurs_free])] at h
  cases h; simp [erase]

/-- The environment of a default function value. -/
theorem dfltIn_vars (L : List Id) (e : Expr) : DfltIn O P L (dfltCtx L) (dfltVars L) e where
  val x T v hx hv := by
    obtain ⟨a, rfl, ha⟩ := ibVarTy_dfltCtx hx
    rw [ha] at hv; cases hv
    exact .base (by simp [erase, baseV])
  bound x _ := ⟨fun h => by
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨a, -, ha⟩ := ibVarTy_dfltCtx hT
    exact ⟨_, ha⟩, fun ⟨_, h⟩ => lookup_dfltVars h⟩
  dflt := dfltEnv_vars L e

/-- Where the oracle admits every closure, the default function values are of a class. -/
theorem dfltPer_of [ByResults] (hO : O.Sound) (hA : ∀ T v, O.admits P T v = true) : DfltPer O P := by
  suffices key : ∀ T v, erase T = T → perTy P T = true → dfltV (pCs P) (pSs P) T = some v →
      PerS O P T v v from fun T v => key (erase T) v (erase_erase T)
  intro T v hE hp h
  have h0 := dfltV_tcv (O := O) h
  rw [← hE] at hp ⊢
  cases T <;> simp only [dfltV, reduceCtorEq] at h
  case FunctionType Ts U =>
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  have hp' := hp
  simp only [erase, perTy, Bool.and_eq_true] at hp'
  have h1 := dfltE_per hO hA 100 (dfltCtxOk_params (dfltCtxOk_ctx _) _ _)
    (Option.filter_eq_some_iff.mp hb).1 (dfltB_tc hb) (by rw [erase_erase]; exact hp'.2)
  rw [erase_erase] at h1
  obtain ⟨m, h1⟩ := apply_dflt (Ts := Ts) hO (by
    simp only [param_types_dflt, esubsts_nil, erase_all_erase_all]) h1
  exact per_clo hO hA hp h0 h0 ⟨m, h1 _ _ (dfltIn_vars _ _) (dfltIn_vars _ _)⟩

end Inox.Joined
