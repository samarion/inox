/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ContractVals
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Function values that Inox types, where expressions apply them

Under total functions, a function value that Inox types has a value at the arguments of the types of its
parameters (`funs_of_typed`), and its results are of the type of its results. So the expressions that
apply such function values have values: those of variables, and those that calls and applications return,
as those of an uninterpreted function `f` in `f(x)(y)`. `typedHead` finds the expressions whose values
Inox types (`typedHead_sound`), from the calls whose results it does (`CallsT`), and `rich_head` gives
them to `valuedIn` and `typedAs`. The arguments may be such expressions too, as in `f(g(x))`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.TypedTerms

/-- A type of function values that have values at the arguments of the types of its parameters, where
Inox types them. -/
def appTy (R : InputRead) : Ty → Bool
  | .FunctionType Ts _ => R.total && contractArgTys R Ts && Ts.all fun T => !(fvT T).contains ""
  | _ => false

/-- The value `v` of the type `T` is first-order, or a function value of `appTy` that Inox types. -/
def HeadV (O : Oracle) (R : InputRead) (T : Ty) (v : Value) : Prop :=
  TCV O R.program T v ∧ (FoTy R.program T ∨ appTy R T = true ∧ TypedV O R.program T v)

/-- The values of the variables of the types `Γ` that are of `appTy` are ones that Inox types. -/
def HeadEnv (O : Oracle) (R : InputRead) (Γ : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x T w, ibVarTy Γ x = some T → lookup_var vs x = .Ok w →
    appTy R (erase T) = true → TypedV O R.program (erase T) w

/-- The value of the expression `e`, if it has one, is of its type as Inox types it, where the variables are of
`HeadEnv` and the calls of `V` have values of their types: it is a variable, a call of `V`, without type
arguments, an application of such an expression, or an expression that gives one of these. -/
def typedHead (R : InputRead) (V : List (Callee × List Ty × List Ty × Ty))
    (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty)) :
    Nat → List (Id × Ty) → Expr → Bool
  | 0, _, _ => false
  | n + 1, Γ, e =>
    let ty := tcE R.ctors R.sorts GT σ Γ
    let called := fun g es => match tcL R.ctors R.sorts GT σ Γ es, ty e with
      | some As, some U => arrowArgs (typedHead R V GT σ n) Γ As es &&
          V.any fun q => q.1 == g && q.2.1.isEmpty && ebeqs As q.2.2.1 && ebeq q.2.2.2 U
      | _, _ => false
    match e with
    | .Variable x => (ibVarTy Γ x).any fun T => appTy R (erase T)
    | .Let y v b => match ty v with
      | some T => (!appTy R T || typedHead R V GT σ n Γ v) &&
          typedHead R V GT σ n ((y, T) :: Γ) b
      | none => false
    | .IfExpr _ t f => match ty e, ty t, ty f with
      | some U, some T, some T' => ebeq T U && ebeq T' U && typedHead R V GT σ n Γ t && typedHead R V GT σ n Γ f
      | _, _, _ => false
    | .FunctionInvocation f [] es => called (.DefinedFun f) es
    | .UninterpretedCall f [] es => called (.UninterpretedFun f) es
    | .Application f es => match ty f, tcL R.ctors R.sorts GT σ Γ es with
      | some (.FunctionType Ts U), some As =>
        appTy R (.FunctionType Ts U) && ebeqs As Ts && sameClosed [] U U && typedHead R V GT σ n Γ f &&
          arrowArgs (typedHead R V GT σ n) Γ As es
      | _, _ => false
    | _ => false

/-- The expressions of `typedHead` whose types are of `appTy`. -/
def typedHeadB (R : InputRead) (V : List (Callee × List Ty × List Ty × Ty))
    (GT : List (Callee × List Ty × List Ty × Ty)) (σ Γ : List (Id × Ty)) (e : Expr) : Bool :=
  (tcE R.ctors R.sorts GT σ Γ e).any (appTy R) && typedHead R V GT σ 200 Γ e

theorem typedHead_interps (R : InputRead) (is : List Interpretation) :
    typedHead { R with interps := is } = typedHead R := by
  have h : appTy { R with interps := is } = appTy R := by funext T; cases T <;> rfl
  funext V GT σ n
  induction n with
  | zero => funext Γ e; rfl
  | succ n ih => funext Γ e; unfold typedHead; simp only [ih, h]

theorem typedHeadB_interps (R : InputRead) (is : List Interpretation) :
    typedHeadB { R with interps := is } = typedHeadB R := by
  have h : appTy { R with interps := is } = appTy R := by funext T; cases T <;> rfl
  funext V GT σ Γ e
  simp only [typedHeadB, typedHead_interps, h]

section
variable {O : Oracle} {R : InputRead}

theorem HeadV.typed {Ts : List Ty} {U : Ty} {v : Value} (h : HeadV O R (.FunctionType Ts U) v) :
    TypedV O R.program (.FunctionType Ts U) v :=
  h.2.elim (fun h => by simp [FoTy, foTy] at h) And.right

theorem headV_of_app {T : Ty} {v : Value} (hT : appTy R T = true) (h : HeadV O R T v) : TypedV O R.program T v := by
  cases T <;> simp only [appTy, Bool.false_eq_true] at hT
  exact h.typed

theorem headV_arrow : ∀ T v, arrowTy T = true → HeadV O R T v → TypedV O R.program T v
  | .FunctionType _ _, _, _, h => h.typed

theorem headEnv_cons {Γ : List (Id × Ty)} {vs : List Binding} (h : HeadEnv O R Γ vs) (y : Id) {T : Ty}
    {a : Value} (ha : appTy R (erase T) = true → TypedV O R.program (erase T) a) : HeadEnv O R ((y, T) :: Γ) (.Binding y a :: vs) := by
  intro x U w hx hw
  by_cases hxy : x = y
  · subst hxy
    simp only [ibVarTy, ite_true, Option.some.injEq] at hx
    simp only [lookup_var, dite_true, Result.Ok.injEq] at hw
    subst hx hw; exact ha
  · simp only [ibVarTy, hxy, ite_false] at hx
    simp only [lookup_var, hxy, dite_false] at hw
    exact h x U w hx hw

theorem headEnv_bind {Γ : List (Id × Ty)} {vs : List Binding} (h : HeadEnv O R Γ vs) :
    ∀ {ids : List Id} {Ts : List Ty} {xs : List Value} {bs : List Binding},
      List.Forall₂ (HeadV O R) (erase_all Ts) xs → bind_all ids xs = .Ok bs →
      HeadEnv O R (ids.zip Ts ++ Γ) (append_env bs vs)
  | [], Ts, xs, bs, hx, hb => by
    cases xs with
    | nil => rw [bind_all] at hb; cases hb; simpa [append_env] using h
    | cons => simp [bind_all] at hb
  | y :: ids, [], xs, bs, hx, hb => by cases hx; simp [bind_all] at hb
  | y :: ids, T :: Ts, xs, bs, hx, hb => by
    rw [erase_all_cons] at hx
    cases hx with
    | cons ha hx =>
      simp only [bind_all] at hb
      split at hb
      · next bs' hb' =>
        cases hb
        simpa [append_env] using headEnv_cons (headEnv_bind h hx hb') y fun h => headV_of_app h ha
      all_goals cases hb

variable [KeepsAdmitted O R.program] (hO : O.Sound) (hTW : O.TypingWF R.program)
  {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub R.program GT)
include hO hGT

omit hTW in
/-- Type-checked operands have values of type-checked closures. -/
theorem tcvl_at {σ Γ Γ0 : List (Id × Ty)} {tys : List TypeBinding} {vs vs0 : List Binding} (hag : TyAgree σ tys)
    (hRt : Rooted Γ0 vs0 Γ vs) (hΓ : CtxV O R.program Γ vs) {m : Int} :
    ∀ {es : List Expr} {Ts : List Ty} {xs : List Value}, (∀ e ∈ es, CtxBound Γ vs e) →
      (∀ e ∈ es, LamsAt (.admitted O R.program) R.program GT σ Γ0 tys vs0 Γ e) →
      tcL R.ctors R.sorts GT σ Γ es = some Ts → eval_list O R.program true m (.Env tys vs) es = .Ok xs →
        TCVL O R.program Ts xs
  | [], Ts, xs, _, _, ht, h => by
    rw [tcL] at ht; cases ht
    rw [eval_list] at h; cases h; exact .nil
  | e :: es, Ts, xs, hB, hL, ht, h => by
    rw [tcL] at ht
    split at ht
    · next T Ts' h1 h2 =>
      cases ht
      obtain ⟨x, xs, hx, hxs, rfl⟩ := evals_cons.1 h
      have := tcva_eval_sub hO.toSoundRest (evalOk_of_sound hO).call m hGT h1 (hL e (.head _)) hRt hΓ
        (hB e (.head _)) hag x hx
      exact .cons (by rwa [tcE_erased' h1] at this)
        (tcvl_at hag hRt hΓ (fun a ha => hB a (.tail _ ha)) (fun a ha => hL a (.tail _ ha)) h2 hxs)
    · cases ht

omit [KeepsAdmitted O R.program] hO hGT in
/-- Operands of `arrowArgs` have function values of `Rv`, where the expressions of `A` do. -/
theorem arrows_at {A : List (Id × Ty) → Expr → Bool} {Rv : Ty → Value → Prop} {σ Γ : List (Id × Ty)}
    {env : Env} {m : Int} : ∀ {es : List Expr} {Ts : List Ty} {xs : List Value},
      (∀ e ∈ es, ∀ T v, A Γ e = true → tcE R.ctors R.sorts GT σ Γ e = some T →
        eval O R.program true m env e = .Ok v → Rv T v) →
      arrowArgs A Γ Ts es = true → tcL R.ctors R.sorts GT σ Γ es = some Ts →
      eval_list O R.program true m env es = .Ok xs → ArrowArgs Rv Ts xs
  | [], Ts, xs, _, _, ht, h => by
    rw [tcL] at ht; cases ht
    rw [eval_list] at h; cases h; exact .nil
  | e :: es, Ts, xs, hA, ha, ht, h => by
    rw [tcL] at ht
    split at ht
    · next T Ts' h1 h2 =>
      cases ht
      obtain ⟨x, xs, hx, hxs, rfl⟩ := evals_cons.1 h
      simp only [arrowArgs, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at ha
      exact .cons (fun hT => hA e (.head _) T x (ha.1.resolve_left (by simp [hT])) h1 hx)
        (arrows_at (fun a h => hA a (.tail _ h)) ha.2 h2 hxs)
    · cases ht

include hTW in
/-- The values of the expressions of `typedHead` are of their types as Inox types them. -/
theorem typedHead_sound {V : List (Callee × List Ty × List Ty × Ty)} (hV : CallsT O R.program V)
    {σ Γ0 : List (Id × Ty)} {tys : List TypeBinding} {vs0 : List Binding} (hag : TyAgree σ tys) :
    ∀ (n : Nat) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) (vs : List Binding) (m : Int) (v : Value),
      typedHead R V GT σ n Γ e = true → tcE R.ctors R.sorts GT σ Γ e = some T →
      LamsAt (.admitted O R.program) R.program GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs →
      CtxV O R.program Γ vs → CtxBound Γ vs e → HeadEnv O R Γ vs →
      eval O R.program true m (.Env tys vs) e = .Ok v → TypedV O R.program T v
  | 0, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [typedHead] at h
  | n + 1, Γ, e, T, vs, m, v, h, hT, hL, hRt, hΓ, hB, hE, hv => by
    have ih := typedHead_sound hV (Γ0 := Γ0) (vs0 := vs0) hag n
    have tc : ∀ {a : Expr} {U : Ty} {w : Value}, tcE R.ctors R.sorts GT σ Γ a = some U → a ∈ valKids e →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        eval O R.program true m (.Env tys vs) a = .Ok w → TCV O R.program U w := fun h1 hk hx hw => by
      have := tcva_eval_sub hO.toSoundRest (evalOk_of_sound hO).call m hGT h1 (hL.kid hk) hRt hΓ
        (fun x h => hB x (hx x h)) hag _ hw
      rwa [tcE_erased' h1] at this
    have arrows : ∀ {es : List Expr} {As : List Ty} {xs : List Value}, (∀ a ∈ es, a ∈ valKids e) →
        (∀ x, occurs_free_exprs x es = true → occurs_free x e = true) →
        arrowArgs (typedHead R V GT σ n) Γ As es = true → tcL R.ctors R.sorts GT σ Γ es = some As →
        eval_list O R.program true m (.Env tys vs) es = .Ok xs → ArrowArgs (TypedV O R.program) As xs :=
      fun hk hx ha hAs hxs => arrows_at (fun a h T v ht hT hv => ih Γ a T vs m v ht hT (hL.kid (hk a h)) hRt hΓ
        (fun x hf => hB x (hx x (occurs_free_exprs_of_mem hf h))) hE hv) ha hAs hxs
    have called : ∀ {g : Callee} {es : List Expr} {xs : List Value}, valKids e = es →
        (∀ x, occurs_free_exprs x es = true → occurs_free x e = true) →
        (match tcL R.ctors R.sorts GT σ Γ es, tcE R.ctors R.sorts GT σ Γ e with
          | some As, some U => arrowArgs (typedHead R V GT σ n) Γ As es &&
              V.any fun q => q.1 == g && q.2.1.isEmpty && ebeqs As q.2.2.1 && ebeq q.2.2.2 U
          | _, _ => false) = true →
        eval_list O R.program true m (.Env tys vs) es = .Ok xs → calleeCall O R.program m g [] xs = .Ok v →
          TypedV O R.program T v := by
      intro g es xs hk hx h hxs hr
      rw [hT] at h
      split at h
      swap
      · cases h
      next As U hAs hU =>
      cases hU
      obtain ⟨ha, h⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨hg, hθ⟩, hA⟩, hU⟩ := h
      have := hV q hq xs (ebeqs_sound hA ▸ tcvl_at hO hGT hag hRt hΓ
        (fun a ha x h => hB x (hx x (occurs_free_exprs_of_mem h ha))) (fun a ha => hL.kid (hk ▸ ha)) hAs hxs)
        (ebeqs_sound hA ▸ arrows (fun a ha => hk ▸ ha) hx ha hAs hxs) m v
        (by rw [hg, hθ]; exact hr)
      exact ebeq_sound hU ▸ this
    unfold typedHead at h
    simp only at h
    split at h
    · next x =>
      obtain ⟨U, hU, h⟩ := Option.any_eq_true _ _ |>.mp h
      simp only [tcE, hU, Option.map_some, Option.some.injEq] at hT
      subst hT
      rw [eval] at hv
      exact hE x U v hU hv h
    · next y a b =>
      split at h
      swap
      · cases h
      next U hU =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      simp only [tcE, hU] at hT
      rw [eval] at hv
      split at hv
      · next w hw =>
        have hBa : CtxBound Γ vs a := fun x hx => hB x (by simp [occurs_free, hx])
        have hLa : LamsAt (.admitted O R.program) R.program GT σ Γ0 tys vs0 Γ a :=
          fun Δ ps b hm => hL Δ ps b (.letA hm)
        have hwt := tcva_eval_sub hO.toSoundRest (evalOk_of_sound hO).call m hGT hU hLa hRt hΓ hBa hag w hw
        refine ih _ b T _ m v h2 hT (fun Δ ps b hm => hL Δ ps b (.letV hU hm)) (hRt.cons y U w)
          (ctxV_cons hΓ y hwt)
          (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) U w)
          (headEnv_cons hE y fun ha => ?_) hv
        rw [tcE_erased' hU] at ha ⊢
        exact ih Γ a U vs m w (h1.resolve_left (by simp [ha])) hU hLa hRt hΓ hBa hE hw
      all_goals cases hv
    · next c a b =>
      split at h
      swap
      · cases h
      next U T1 T2 hU h1 h2 =>
      cases hU.symm.trans hT
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨he1, he2⟩, ha⟩, hb⟩ := h
      obtain rfl := ebeq_sound he1
      obtain rfl := ebeq_sound he2
      rw [eval] at hv
      split at hv
      · split at hv
        · exact ih Γ a _ vs m v ha h1 (hL.kid (by simp [valKids])) hRt hΓ
            (fun x hx => hB x (by simp [occurs_free, hx])) hE hv
        · exact ih Γ b _ vs m v hb h2 (hL.kid (by simp [valKids])) hRt hΓ
            (fun x hx => hB x (by simp [occurs_free, hx])) hE hv
      all_goals cases hv
    · next f es =>
      rw [eval] at hv
      split at hv
      · next xs hxs =>
        refine called (g := .DefinedFun f) (by simp [valKids]) (fun x hx => by simp [occurs_free, hx]) h hxs ?_
        simp only [calleeCall]
        have hb : ∀ l E, bind_types l [] E = [] := fun l _ => by cases l <;> simp [bind_types]
        rw [call] at hv ⊢
        simpa only [hb] using hv
      all_goals cases hv
    · next f es =>
      rw [eval_uninterpreted] at hv
      split at hv
      · next xs hxs =>
        refine called (g := .UninterpretedFun f) (by simp [valKids]) (fun x hx => by simp [occurs_free, hx]) h hxs ?_
        simp only [calleeCall]
        unfold callInterp at hv ⊢
        simpa only [hO.resolve_all, erase_all, List.map_nil] using hv
      all_goals cases hv
    · next f es =>
      split at h
      swap
      · cases h
      next Ts U As hf hAs =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨ha, hA⟩, hU⟩, hh⟩, hf'⟩ := h
      obtain rfl := ebeqs_sound hA
      simp only [appTy, Bool.and_eq_true] at ha
      obtain ⟨⟨htot, hd⟩, hn⟩ := ha
      obtain rfl : U = T := by
        simp only [tcE, hf, hAs] at hT
        split at hT
        · cases hT; rfl
        · cases hT
      rw [eval] at hv
      split at hv
      · next w hw =>
        split at hv
        · next xs hxs =>
          have hwt := ih Γ f _ vs m w hh hf (hL.kid (by simp [valKids])) hRt hΓ
            (fun x hx => hB x (by simp [occurs_free, hx])) hE hw
          have hx := tcvl_at hO hGT hag hRt hΓ (fun a ha x h => hB x (by
              simp [occurs_free, occurs_free_exprs_of_mem h ha])) (fun a ha => hL.kid (by simp [valKids, ha])) hAs hxs
          have he := param_types_unnamed As
          have hfs := arrows (fun a ha => by simp [valKids, ha]) (fun x hx => by simp [occurs_free, hx]) hf' hAs hxs
          have ht := has_type_result hO hTW (ps := As.map (.Param "")) (U := U) (dep := false)
            (by simp only [fnParts, hn, ite_true]) (hTW.detC _ _ (hwt []))
            (paramsTyped_of_contractArgs hO hTW (by rwa [he]) (by rwa [he]) (by rwa [he])) hv
          intro E
          simp only [Bool.false_eq_true, ite_false] at ht
          rw [has_type_sameClosed hTW hU _ E] at ht
          exact hTW.true_detC _ (by simp [Question.IsExt]) ht
        all_goals cases hv
      all_goals cases hv
    · cases h

include hTW in
/-- The expressions of `typedHeadB` have rich values, first-order ones or function values that Inox types, which
have values at first-order arguments. -/
theorem rich_head {V : List (Callee × List Ty × List Ty × Ty)} (hV : CallsT O R.program V) :
    Rich O R.program GT (typedHeadB R V GT) (HeadV O R) (HeadEnv O R) where
  fo _ _ h1 h2 := ⟨h2, .inl h1⟩
  nil := fun _ _ _ h => by simp [ibVarTy] at h
  bind _ _ _ _ _ _ hE hx hb := headEnv_bind hE hx hb
  trim _ _ _ hE := fun x T w hx hw => hE x T w hx (lookup_trim_ok hw).2
  eval σ Γ e T tys vs m v Γ0 vs0 hA hT hL hRt hag hV' hB hE hv := by
    simp only [typedHeadB, Bool.and_eq_true] at hA
    obtain ⟨h1, h2⟩ := hA
    have hT' : tcE R.ctors R.sorts GT σ Γ e = some T := hT
    rw [hT'] at h1
    have := tcva_eval_sub hO.toSoundRest (evalOk_of_sound hO).call m hGT hT hL hRt hV' hB hag v hv
    rw [tcE_erased' hT] at this
    exact ⟨this, .inr ⟨h1, typedHead_sound hO hTW hGT hV hag 200 Γ e T vs m v h2 hT hL hRt hV' hB hE hv⟩⟩
  app Ts U w xs hw hx := by
    have hfs : ArrowArgs (TypedV O R.program) Ts xs := hx.imp fun T v h ha => headV_arrow T v ha h
    have hx : TCVL O R.program Ts xs := by
      clear hw hfs
      induction hx with
      | nil => exact .nil
      | cons h _ ih => exact .cons h.1 ih
    obtain ⟨ha, ht⟩ := hw.2.resolve_left fun h => by simp [FoTy, foTy] at h
    simp only [appTy, Bool.and_eq_true] at ha
    exact funs_of_typed_args hO hTW ha.1.1 ha.1.2 ha.2 (hTW.detC _ _ (ht [])) hx hfs

end

end Inox.Joined
