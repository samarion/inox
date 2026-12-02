/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ExtEval

/-!
# Steps up to closures under calls

The steps of `Inox.Closures` rewrite through operands whose values they compare or apply. Where
the program doesn't compare functions and the sorts have no equalities of their own, a call of a
function whose body is a term of `safeP` keeps values related up to closures (`xr_eval`), so a
step may also rewrite an argument of such a call, and the body of a lambda that it is given
(`rewriteY`). The values that the steps give are then related with `XR` rather than `Ext`, and
the constraints, which are Booleans, keep their values (`RefinesB`).
-/

namespace Inox.ExtSteps

open Inox.Semantics Inox.Simplified Inox.Closures Inox.ExtEval

/-! ## The functions whose bodies keep values related -/

section
variable (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef)

/-- Whether the body of `f` is a term of `safeP` where the functions of `S` are those whose
bodies are. -/
def passes (S : List Id) (f : Id) : Bool :=
  match lookup_fun fns f with
  | .Ok (.FunDef _ _ ps b) => safeP (fun g => S.contains g) cs ss ps 100 b
  | _ => false

/-- `S` without the functions that don't pass, `k` times. -/
def shrink : Nat → List Id → List Id
  | 0, S => S
  | k + 1, S => shrink k (S.filter (passes cs ss fns S))

/-- The functions whose bodies are terms of `safeP` where these functions are those whose
bodies are, if the shrinking reaches such a set. -/
def okSet : List Id :=
  let S := shrink cs ss fns (fns.length + 1) (fns.map fun | .FunDef f _ _ _ => f)
  if S.all (passes cs ss fns S) then S else []

/-- The functions of `okSet`. -/
def okOf (f : Id) : Bool := (okSet cs ss fns).contains f

theorem okOf_sound : ∀ f, okOf cs ss fns f = true → ∀ f' tparams params body,
    lookup_fun fns f = .Ok (.FunDef f' tparams params body) →
      ∃ n, safeP (okOf cs ss fns) cs ss params n body = true := by
  intro f hf f' tparams params body hl
  unfold okOf okSet at hf ⊢
  simp only at hf ⊢
  split at hf
  · next hall =>
    simp only [hall, ↓reduceIte]
    refine ⟨100, ?_⟩
    have := List.all_eq_true.mp hall f (List.contains_iff_mem.mp hf)
    simp only [passes, hl] at this
    exact this
  · simp at hf

end

/-! ## Refinements up to closures -/

section
variable {O : Oracle} {P : Program} {ok : Id → Bool} {cs : List Constructor}
  {ss : List ADTSort}

variable (O P ok cs ss) in
/-- `t'` refines `t` up to closures, with `XR`: in every environment where the facts hold and
the variables of `G` have values related to those of their expressions, wherever `t` has a
value, `t'` has a related value with the same fuel. -/
def RefinesY (Fs : List Fact) (G : List (Id × Expr)) (t t' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env), (∀ f ∈ Fs, f.Holds O P fuel env) →
    GHolds (O := O) (P := P) G fuel env → Good O P ok cs ss fuel env env t t'

theorem refinesY_of {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : RefinesG (O := O) (P := P) Fs G t t') : RefinesY O P ok cs ss Fs G t t' :=
  fun fuel env hF hG v hv => by
    obtain ⟨v', hv', hx⟩ := h fuel env v hF hG hv
    exact ⟨v', hv', ext_xr hx⟩

theorem good_refl {fuel : Int} {env : Env} (e : Expr) : Good O P ok cs ss fuel env env e e :=
  fun v hv => ⟨v, hv, .refl v⟩

/-- A list where the term at the position `i` is rewritten into a related one. -/
theorem rel2_at {fuel : Int} {env : Env} {t t' : Expr}
    (h : Good O P ok cs ss fuel env env t t') :
    ∀ (i : Nat) (es post : List Expr), es.drop i = t :: post →
      Rel2 (Good O P ok cs ss fuel env env) es (es.take i ++ t' :: post)
  | _, [], _, hd => by simp at hd
  | 0, e :: es, post, hd => by
    simp only [List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact .cons h (forall₂_self fun e _ => good_refl e)
  | i + 1, e :: es, post, hd => by
    simp only [List.drop_succ_cons] at hd
    exact .cons (good_refl e) (rel2_at h i es post hd)

end

/-! ## The operands that keep refinements up to closures -/

section
variable {O : Oracle} {P : Program} {ok : Id → Bool} {cs : List Constructor}
  {ss : List ADTSort} {Fs : List Fact} {G : List (Id × Expr)}

theorem refinesY_Not {a a' : Expr} (h : RefinesY O P ok cs ss Fs G a a') :
    RefinesY O P ok cs ss Fs G (.Not a) (.Not a') :=
  fun fuel env hF hG => good_not (h fuel env hF hG)

theorem refinesY_Equals_1 (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
    (hNo : funEq P = false) {a a' b : Expr} (h : RefinesY O P ok cs ss Fs G a a') :
    RefinesY O P ok cs ss Fs G (.Equals a b) (.Equals a' b) :=
  fun fuel env hF hG => good_equals hO hEq hNo (h fuel env hF hG) (good_refl b)

theorem refinesY_Equals_2 (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
    (hNo : funEq P = false) {a b b' : Expr} (h : RefinesY O P ok cs ss Fs G b b') :
    RefinesY O P ok cs ss Fs G (.Equals a b) (.Equals a b') :=
  fun fuel env hF hG => good_equals hO hEq hNo (good_refl a) (h fuel env hF hG)

theorem refinesY_ADTSelector {a a' : Expr} {f : Id} (h : RefinesY O P ok cs ss Fs G a a') :
    RefinesY O P ok cs ss Fs G (.ADTSelector a f) (.ADTSelector a' f) :=
  fun fuel env hF hG => good_sel (h fuel env hF hG)

theorem refinesY_IsConstructor {a a' : Expr} {c : Id} (h : RefinesY O P ok cs ss Fs G a a') :
    RefinesY O P ok cs ss Fs G (.IsConstructor a c) (.IsConstructor a' c) :=
  fun fuel env hF hG => good_isCtor (h fuel env hF hG)

theorem refinesY_Implies_1 {a a' b : Expr} (h : RefinesY O P ok cs ss Fs G a a') :
    RefinesY O P ok cs ss Fs G (.Implies a b) (.Implies a' b) :=
  fun fuel env hF hG => good_implies (h fuel env hF hG) (good_refl b)

theorem refinesY_Implies_2 {a b b' : Expr} (h : RefinesY O P ok cs ss Fs G b b') :
    RefinesY O P ok cs ss Fs G (.Implies a b) (.Implies a b') :=
  fun fuel env hF hG => good_implies (good_refl a) (h fuel env hF hG)

theorem refinesY_Assume_1 {q q' a : Expr} (h : RefinesY O P ok cs ss Fs G q q') :
    RefinesY O P ok cs ss Fs G (.Assume q a) (.Assume q' a) :=
  fun fuel env hF hG => good_assume (h fuel env hF hG) (good_refl a)

theorem refinesY_Assume_2 {q a a' : Expr} (h : RefinesY O P ok cs ss Fs G a a') :
    RefinesY O P ok cs ss Fs G (.Assume q a) (.Assume q a') :=
  fun fuel env hF hG => good_assume (good_refl q) (h fuel env hF hG)

theorem refinesY_IfExpr_1 {c c' a b : Expr} (h : RefinesY O P ok cs ss Fs G c c') :
    RefinesY O P ok cs ss Fs G (.IfExpr c a b) (.IfExpr c' a b) :=
  fun fuel env hF hG => good_ite (h fuel env hF hG) (good_refl a) (good_refl b)

theorem refinesY_IfExpr_2 {c a a' b : Expr} (h : RefinesY O P ok cs ss Fs G a a') :
    RefinesY O P ok cs ss Fs G (.IfExpr c a b) (.IfExpr c a' b) :=
  fun fuel env hF hG => good_ite (good_refl c) (h fuel env hF hG) (good_refl b)

theorem refinesY_IfExpr_3 {c a b b' : Expr} (h : RefinesY O P ok cs ss Fs G b b') :
    RefinesY O P ok cs ss Fs G (.IfExpr c a b) (.IfExpr c a b') :=
  fun fuel env hF hG => good_ite (good_refl c) (good_refl a) (h fuel env hF hG)

theorem refinesY_And {t t' : Expr} {i : Nat} {es post : List Expr} (hd : es.drop i = t :: post)
    (h : RefinesY O P ok cs ss Fs G t t') :
    RefinesY O P ok cs ss Fs G (.And es) (.And (es.take i ++ t' :: post)) :=
  fun fuel env hF hG => good_and (rel2_at (h fuel env hF hG) i es post hd)

theorem refinesY_Or {t t' : Expr} {i : Nat} {es post : List Expr} (hd : es.drop i = t :: post)
    (h : RefinesY O P ok cs ss Fs G t t') :
    RefinesY O P ok cs ss Fs G (.Or es) (.Or (es.take i ++ t' :: post)) :=
  fun fuel env hF hG => good_or (rel2_at (h fuel env hF hG) i es post hd)

theorem refinesY_ADT (hO : O.Sound) {fns : List FunDef} {is : List Interpretation}
    {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm) {t t' : Expr} {i : Nat}
    {c : Id} {tps : List Ty} {es post : List Expr} (hnc : noInvCtor cs ss c = true)
    (htp : tps.all primParam = true) (hd : es.drop i = t :: post)
    (h : RefinesY O P ok cs ss Fs G t t') :
    RefinesY O P ok cs ss Fs G (.ADT c tps es) (.ADT c tps (es.take i ++ t' :: post)) :=
  fun fuel env hF hG => good_adt hO hP hnc htp (rel2_at (h fuel env hF hG) i es post hd)

variable (cs ss) in
/-- A lambda of `closedLam`, or a construction of a constructor of a sort without invariants with
primitive type arguments of such terms, `n` deep: a term whose value is the same up to closures
in every environment and with any fuel. -/
def closedV : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => closedLam e || match e with
    | .ADT c tps es => noInvCtor cs ss c && tps.all primParam && es.all (closedV n)
    | _ => false

theorem closedV_ok (hO : O.Sound) {fns : List FunDef} {is : List Interpretation}
    {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm) :
    ∀ (n : Nat) (e : Expr), closedV cs ss n e = true → ∀ (fuel : Int) (E : Env),
      ∃ w, eval O P fuel E e = .Ok w
  | 0, _, h, _, _ => by simp [closedV] at h
  | n + 1, e, h, fuel, E => by
    unfold closedV at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact closedLam_ok h fuel E
    · cases e with
      | ADT c tps es =>
        simp only [Bool.and_eq_true] at h
        have hl : ∀ es : List Expr, es.all (closedV cs ss n) = true →
            ∃ vs, eval_list O P fuel E es = .Ok vs := by
          intro es hs
          induction es with
          | nil => exact ⟨[], by rw [eval_list]⟩
          | cons a es ih =>
            simp only [List.all_cons, Bool.and_eq_true] at hs
            obtain ⟨w, hw⟩ := closedV_ok hO hP n a hs.1 fuel E
            obtain ⟨ws, hws⟩ := ih hs.2
            exact ⟨w :: ws, by rw [eval_list, hw, hws]⟩
        obtain ⟨vs, hvs⟩ := hl es h.2
        rw [eval, hvs]
        simp only
        rw [construct_noinv' hO hP h.1.1]
        exact ⟨_, rfl⟩
      | _ => simp at h

theorem closedV_ext (hO : O.Sound) {fns : List FunDef} {is : List Interpretation}
    {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm) :
    ∀ (n : Nat) (e : Expr), closedV cs ss n e = true → ∀ {fuel1 fuel2 : Int} {E1 E2 : Env}
      {w1 w2 : Value}, eval O P fuel1 E1 e = .Ok w1 → eval O P fuel2 E2 e = .Ok w2 →
        Ext O P w1 w2
  | 0, _, h, _, _, _, _, _, _, _, _ => by simp [closedV] at h
  | n + 1, e, h, fuel1, fuel2, E1, E2, w1, w2, h1, h2 => by
    unfold closedV at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact closedLam_ext hO h h1 h2
    · cases e with
      | ADT c tps es =>
        simp only [Bool.and_eq_true] at h
        have hl : ∀ es : List Expr, es.all (closedV cs ss n) = true → ∀ vs1 vs2,
            eval_list O P fuel1 E1 es = .Ok vs1 → eval_list O P fuel2 E2 es = .Ok vs2 →
              Exts O P vs1 vs2 := by
          intro es hs
          induction es with
          | nil =>
            intro vs1 vs2 h1 h2
            rw [eval_list] at h1 h2; cases h1; cases h2; exact .nil
          | cons a es ih =>
            intro vs1 vs2 h1 h2
            simp only [List.all_cons, Bool.and_eq_true] at hs
            rw [eval_list] at h1 h2
            cases ha1 : eval O P fuel1 E1 a with
            | Ok u1 =>
              rw [ha1] at h1
              cases ha2 : eval O P fuel2 E2 a with
              | Ok u2 =>
                rw [ha2] at h2
                cases hr1 : eval_list O P fuel1 E1 es with
                | Ok us1 =>
                  rw [hr1] at h1
                  cases hr2 : eval_list O P fuel2 E2 es with
                  | Ok us2 =>
                    rw [hr2] at h2
                    cases h1; cases h2
                    exact .cons (closedV_ext hO hP n a hs.1 ha1 ha2) (ih hs.2 us1 us2 hr1 hr2)
                  | _ => rw [hr2] at h2; cases h2
                | _ => rw [hr1] at h1; cases h1
              | _ => rw [ha2] at h2; cases h2
            | _ => rw [ha1] at h1; cases h1
        rw [eval] at h1 h2
        cases hv1 : eval_list O P fuel1 E1 es with
        | Ok vs1 =>
          rw [hv1] at h1
          cases hv2 : eval_list O P fuel2 E2 es with
          | Ok vs2 =>
            rw [hv2] at h2
            simp only at h1 h2
            rw [construct_noinv' hO hP h.1.1] at h1 h2
            cases h1; cases h2
            rw [resolve_prims hO h.1.2, resolve_prims hO h.1.2]
            exact .adt (hl es h.2 vs1 vs2 hv1 hv2)
          | _ => rw [hv2] at h2; cases h2
        | _ => rw [hv1] at h1; cases h1
      | _ => simp at h

variable (cs ss) in
/-- `letG` with the terms of `closedV`. -/
def letGY (x : Id) (v : Expr) (G : List (Id × Expr)) : List (Id × Expr) :=
  (if closedV cs ss 100 v then [(x, v)] else []) ++
    G.filter fun p => p.1 != x && closedV cs ss 100 p.2

variable (cs ss) in
/-- `lamG` with the terms of `closedV`. -/
def lamGY (ps : List Param) (G : List (Id × Expr)) : List (Id × Expr) :=
  G.filter fun p => !(param_ids ps).contains p.1 && closedV cs ss 100 p.2

theorem gHolds_letY (hO : O.Sound) {fns : List FunDef} {is : List Interpretation}
    {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm) {x : Id} {v : Expr}
    {fuel : Int} {env : Env} {vv : Value} (hv : eval O P fuel env v = .Ok vv)
    (hG : GHolds (O := O) (P := P) G fuel env) :
    GHolds (O := O) (P := P) (letGY cs ss x v G) fuel (env_bind env x vv) := by
  intro y e hye
  cases env with
  | Env tys vars =>
  simp only [letGY, List.mem_append, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
    ne_eq] at hye
  rcases hye with hye | ⟨hye, hyx, hc⟩
  · split at hye
    · next hc =>
      simp only [List.mem_singleton, Prod.mk.injEq] at hye
      obtain ⟨rfl, rfl⟩ := hye
      obtain ⟨w', hw'⟩ := closedV_ok hO hP 100 _ hc fuel (env_bind (.Env tys vars) y vv)
      exact ⟨vv, by simp [env_bind, env_vars, lookup_var], w', hw',
        closedV_ext hO hP 100 _ hc hv hw'⟩
    · simp at hye
  · obtain ⟨w, hw, w', hw', hx⟩ := hG y e hye
    obtain ⟨w'', hw''⟩ := closedV_ok hO hP 100 _ hc fuel (env_bind (.Env tys vars) x vv)
    refine ⟨w, ?_, w'', hw'', ext_trans hx (closedV_ext hO hP 100 _ hc hw' hw'')⟩
    simp only [env_bind, env_vars, lookup_var, hyx, dite_false] at hw ⊢
    exact hw

theorem refinesY_LetB (hO : O.Sound) {fns : List FunDef} {is : List Interpretation}
    {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm) {x : Id} {v b b' : Expr}
    (h : RefinesY O P ok cs ss [] (letGY cs ss x v G) b b') :
    RefinesY O P ok cs ss Fs G (.Let x v b) (.Let x v b') := by
  intro fuel env _ hG w hw
  simp only [eval] at hw ⊢
  cases hv : eval O P fuel env v with
  | Ok vv =>
    rw [hv] at hw
    simp only at hw ⊢
    exact h fuel _ (fun _ h => by simp at h) (gHolds_letY hO hP hv hG) w hw
  | _ => rw [hv] at hw; cases hw

/-- The variables of `G` that `lamG` keeps have values related to those of their expressions in
the environment of the body of a lambda, with any fuel. -/
theorem gHolds_lam (hO : O.Sound) {fns : List FunDef} {is : List Interpretation}
    {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm) {ps : List Param}
    {fuel fuel' : Int} {tys : List TypeBinding}
    {vars : List Binding} (hG : GHolds (O := O) (P := P) G fuel (.Env tys vars))
    {vs : List Value} {bs : List Binding} (hb : bind_all (param_ids ps) vs = .Ok bs) :
    GHolds (O := O) (P := P) (lamGY cs ss ps G) fuel' (.Env tys (append_env bs vars)) := by
  intro y e hye
  simp only [lamGY, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    contains_false] at hye
  obtain ⟨hye, hyi, hc⟩ := hye
  obtain ⟨u, hu, u', hu', hx⟩ := hG y e hye
  obtain ⟨u'', hu''⟩ := closedV_ok hO hP 100 _ hc fuel' (.Env tys (append_env bs vars))
  refine ⟨u, ?_, u'', hu'', ext_trans hx (closedV_ext hO hP 100 _ hc hu' hu'')⟩
  simp only [env_vars, lookup_append _ vs hb, hyi, ite_false] at hu ⊢
  exact hu

theorem refinesY_Lam (hO : O.Sound) {fns : List FunDef} {is : List Interpretation}
    {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm) {ps : List Param}
    {b b' : Expr} (h : RefinesY O P ok cs ss [] (lamGY cs ss ps G) b b') :
    RefinesY O P ok cs ss Fs G (.Lambda ps b) (.Lambda ps b') := by
  intro fuel env _ hG w hw
  simp only [eval] at hw ⊢
  cases hw
  cases env with
  | Env tys vars =>
  have key : ∀ fuel' vs a, apply O P fuel' (.ClosureV ps b (.Env tys vars)) vs = .Ok a →
      ∃ a', apply O P fuel' (.ClosureV ps b' (.Env tys vars)) vs = .Ok a' ∧
        XR O P ok cs ss a a' := by
    intro fuel' vs a ha
    simp only [apply] at ha ⊢
    split at ha
    · cases ha
    · next hf =>
      simp only [hf, dite_false]
      cases hb : bind_all (param_ids ps) vs with
      | Ok bs =>
        rw [hb] at ha
        simp only at ha ⊢
        exact h (fuel' - 1) _ (fun _ h => by simp at h) (gHolds_lam hO hP hG hb) a ha
      | _ => rw [hb] at ha; cases ha
  refine ⟨_, rfl, .clo (fun fuel vs ⟨a, ha⟩ => ?_) (fun fuel vs a a' ha ha' => ?_)⟩
  · obtain ⟨a', ha', _⟩ := key fuel vs a ha
    exact ⟨a', ha'⟩
  · obtain ⟨a'', ha'', hx⟩ := key fuel vs a ha
    rw [apply_det ha' ha'']
    exact hx

theorem refinesY_Forall (hO : O.Sound) {fns : List FunDef} {is : List Interpretation}
    {eqm : FunctionEquality} (hP : P = .Program fns cs ss is eqm) {ps : List Param}
    {b b' : Expr} (h : RefinesY O P ok cs ss [] (lamGY cs ss ps G) b b') :
    RefinesY O P ok cs ss Fs G (.Forall ps b) (.Forall ps b') := by
  intro fuel env _ hG
  apply good_forall hO (fun _ => rfl)
  intro vs x hx
  cases env with
  | Env tys vars =>
  simp only [instance_] at hx ⊢
  cases hb : bind_all (param_ids ps) vs with
  | Ok bs =>
    rw [hb] at hx
    simp only at hx ⊢
    obtain ⟨a', ha', he⟩ := h fuel _ (fun _ h => by simp at h) (gHolds_lam hO hP hG hb) _ hx
    rw [xr_bool he] at ha'
    exact ha'
  | _ => rw [hb] at hx; cases hx

section
variable (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) (hNo : funEq P = false)
  {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality}
  (hP : P = .Program fns cs ss is eqm)
  (hok : ∀ f, ok f = true → ∀ f' tparams params body,
    lookup_fun fns f = .Ok (.FunDef f' tparams params body) →
      ∃ n, safeP ok cs ss params n body = true)
include hO hEq hNo hP hok

theorem refinesY_Application {a a' : Expr} {es : List Expr}
    (h : RefinesY O P ok cs ss Fs G a a') :
    RefinesY O P ok cs ss Fs G (.Application a es) (.Application a' es) := by
  intro fuel env hF hG v hv
  simp only [eval] at hv ⊢
  cases h1 : eval O P fuel env a with
  | Ok F =>
    rw [h1] at hv
    obtain ⟨F', h1', hF'⟩ := h fuel env hF hG F h1
    rw [h1']
    cases h2 : eval_list O P fuel env es with
    | Ok vs =>
      rw [h2] at hv
      simp only at hv ⊢
      exact apply_xr (fun _ => xr_evalR hO hEq hNo hP hok (fuel - 1)) hF' hv
    | _ => rw [h2] at hv; cases hv
  | _ => rw [h1] at hv; cases hv

theorem refinesY_Call {t t' : Expr} {i : Nat} {f : Id} {es post : List Expr}
    (hf : ok f = true) (hd : es.drop i = t :: post) (h : RefinesY O P ok cs ss Fs G t t') :
    RefinesY O P ok cs ss Fs G (.FunctionInvocation f [] es)
      (.FunctionInvocation f [] (es.take i ++ t' :: post)) := by
  intro fuel env hF hG v hv
  simp only [eval] at hv ⊢
  cases h1 : eval_list O P fuel env es with
  | Ok vs =>
    rw [h1] at hv
    obtain ⟨vs', h1', hvs⟩ := good_list (rel2_at (h fuel env hF hG) i es post hd) vs h1
    rw [h1']
    exact call_xr hP hok (fun _ => xr_evalR hO hEq hNo hP hok (fuel - 1)) hf hvs hv
  | _ => rw [h1] at hv; cases hv

theorem refinesY_LetV {x : Id} {v v' b : Expr} {n : Nat}
    (hs : safeP ok cs ss [x] n b = true) (h : RefinesY O P ok cs ss Fs G v v') :
    RefinesY O P ok cs ss Fs G (.Let x v b) (.Let x v' b) := by
  intro fuel env hF hG w hw
  simp only [eval] at hw ⊢
  cases hv : eval O P fuel env v with
  | Ok vv =>
    rw [hv] at hw
    obtain ⟨vv', hv', he⟩ := h fuel env hF hG vv hv
    rw [hv']
    simp only at hw ⊢
    have hE : EnvXR O P ok cs ss [x] (env_bind env x vv) (env_bind env x vv') := by
      cases env with
      | Env tys vars =>
      refine ⟨fun y hy u hu => ?_, fun y hy u hu => ?_⟩
      · simp only [List.mem_singleton] at hy
        subst hy
        simp only [env_bind, env_vars, lookup_var, dite_true] at hu ⊢
        cases hu
        exact ⟨vv', rfl, he⟩
      · simp only [List.mem_singleton] at hy
        simpa [env_bind, env_vars, lookup_var, hy] using hu
    exact xr_eval hO hEq hNo hP hok fuel n [x] b _ _ hs hE w hw
  | _ => rw [hv] at hw; cases hw

end

end

/-! ## Rewriting up to closures under calls -/

section
variable (ok : Id → Bool) (cs : List Constructor) (ss : List ADTSort)

/-- `e` where the subterm at the position `p` is what `r` makes of it, through the operands of
`rewriteX` other than those of sets, and the arguments of calls of functions of `ok` without type
arguments, under the facts `Fs` and the variables `G` with the values of closed lambdas. -/
def rewriteY (r : List Fact → List (Id × Expr) → Expr → Option Expr) :
    List Fact → List (Id × Expr) → List Nat → Expr → Option Expr
  | Fs, G, [], e => r Fs G e
  | Fs, G, 1 :: p, .Not a => (rewriteY r Fs G p a).map .Not
  | Fs, G, 1 :: p, .Equals a b => (rewriteY r Fs G p a).map (.Equals · b)
  | Fs, G, 2 :: p, .Equals a b => (rewriteY r Fs G p b).map (.Equals a ·)
  | Fs, G, 1 :: p, .ADTSelector a f => (rewriteY r Fs G p a).map (.ADTSelector · f)
  | Fs, G, 1 :: p, .IsConstructor a c => (rewriteY r Fs G p a).map (.IsConstructor · c)
  | Fs, G, 1 :: p, .Application a es => (rewriteY r Fs G p a).map (.Application · es)
  | Fs, G, 1 :: p, .IfExpr c a b => (rewriteY r Fs G p c).map (.IfExpr · a b)
  | Fs, G, 2 :: p, .IfExpr c a b => (rewriteY r Fs G p a).map (.IfExpr c · b)
  | Fs, G, 3 :: p, .IfExpr c a b => (rewriteY r Fs G p b).map (.IfExpr c a ·)
  | _, G, 2 :: p, .Let x v b => (rewriteY r [] (letGY cs ss x v G) p b).map (.Let x v ·)
  | Fs, G, 1 :: 0 :: 1 :: p, .Let x v b =>
    if safeP ok cs ss [x] 100 b then (rewriteY r Fs G p v).map (.Let x · b) else none
  | _, G, 2 :: p, .Lambda ps b => (rewriteY r [] (lamGY cs ss ps G) p b).map (.Lambda ps ·)
  | Fs, G, 1 :: p, .Implies a b => (rewriteY r Fs G p a).map (.Implies · b)
  | Fs, G, 2 :: p, .Implies a b => (rewriteY r Fs G p b).map (.Implies a ·)
  | Fs, G, 1 :: p, .Assume q a => (rewriteY r Fs G p q).map (.Assume · a)
  | Fs, G, 2 :: p, .Assume q a => (rewriteY r Fs G p a).map (.Assume q ·)
  | _, G, 2 :: p, .Forall ps b => (rewriteY r [] (lamGY cs ss ps G) p b).map (.Forall ps ·)
  | Fs, G, (i + 1) :: p, .And es => (atIdx (rewriteY r Fs G p) i es).map .And
  | Fs, G, (i + 1) :: p, .Or es => (atIdx (rewriteY r Fs G p) i es).map .Or
  | Fs, G, (i + 1) :: p, .ADT c tps es =>
    if noInvCtor cs ss c && tps.all primParam then
      (atIdx (rewriteY r Fs G p) i es).map (.ADT c tps)
    else none
  | Fs, G, (i + 1) :: p, .FunctionInvocation f tps es =>
    if ok f && tps.isEmpty then (atIdx (rewriteY r Fs G p) i es).map (.FunctionInvocation f tps)
    else none
  | _, _, _, _ => none

end

section
variable {O : Oracle} {P : Program} {ok : Id → Bool} {cs : List Constructor}
  {ss : List ADTSort}
variable (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) (hNo : funEq P = false)
  {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality}
  (hP : P = .Program fns cs ss is eqm)
  (hok : ∀ f, ok f = true → ∀ f' tparams params body,
    lookup_fun fns f = .Ok (.FunDef f' tparams params body) →
      ∃ n, safeP ok cs ss params n body = true)
include hO hEq hNo hP hok

theorem rewriteY_refines {r : List Fact → List (Id × Expr) → Expr → Option Expr}
    (hr : ∀ Fs G t t', r Fs G t = some t' → RefinesY O P ok cs ss Fs G t t') :
    ∀ (Fs : List Fact) (G : List (Id × Expr)) (p : List Nat) (e e' : Expr),
      rewriteY ok cs ss r Fs G p e = some e' → RefinesY O P ok cs ss Fs G e e'
  | Fs, G, [], e, e', h => hr Fs G e e' (by simpa [rewriteY] using h)
  | Fs, G, i :: p, e, e', h => by
    unfold rewriteY at h
    split at h
    all_goals first
      | (obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
         obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
         have ih := rewriteY_refines hr _ _ _ _ _ ht'
         first
          | exact refinesY_And hd ih
          | exact refinesY_Or hd ih)
      | (obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
         have ih := rewriteY_refines hr _ _ _ _ _ ht
         first
          | exact refinesY_Implies_1 ih
          | exact refinesY_Implies_2 ih
          | exact refinesY_Assume_1 ih
          | exact refinesY_Assume_2 ih
          | exact refinesY_Forall hO hP ih
          | exact refinesY_Not ih
          | exact refinesY_Equals_1 hO hEq hNo ih
          | exact refinesY_Equals_2 hO hEq hNo ih
          | exact refinesY_ADTSelector ih
          | exact refinesY_IsConstructor ih
          | exact refinesY_Application hO hEq hNo hP hok ih
          | exact refinesY_IfExpr_1 ih
          | exact refinesY_IfExpr_2 ih
          | exact refinesY_IfExpr_3 ih
          | exact refinesY_LetB hO hP ih
          | exact refinesY_Lam hO hP ih)
      | (split at h
         · next hc =>
           obtain ⟨es', ht, rfl⟩ := Option.map_eq_some_iff.mp h
           obtain ⟨t, t', post, hd, ht', rfl⟩ := atIdx_some ht
           have ih := rewriteY_refines hr _ _ _ _ _ ht'
           simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
           first
            | exact refinesY_ADT hO hP hc.1 hc.2 hd ih
            | (obtain ⟨hc1, rfl⟩ := hc
               exact refinesY_Call hO hEq hNo hP hok hc1 hd ih)
         · cases h)
      | (split at h
         · next hc =>
           obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp h
           have ih := rewriteY_refines hr _ _ _ _ _ ht
           exact refinesY_LetV hO hEq hNo hP hok hc ih
         · cases h)
      | cases h
      | simp_all
termination_by _ _ p => p.length
decreasing_by all_goals (simp_wf; (try simp_all); (try omega))

end

/-! ## Unfolding a call to arguments that don't depend on its parameters -/

/-- Whether `a` is a variable other than those of `ps`, a literal, or a call without type
arguments to such terms, `n` deep: its value doesn't depend on the variables of `ps`. -/
def pureArg (ps : List Id) : Nat → Expr → Bool
  | _, .Variable y => !ps.contains y
  | _, .IntegerLiteral _ => true
  | _, .BooleanLiteral _ => true
  | n + 1, .FunctionInvocation _ [] es => es.all (pureArg ps n)
  | _, _ => false

/-- The lets of the variables `xs` to the expressions `as`, in order, over `b`. -/
def lets : List Id → List Expr → Expr → Expr
  | x :: xs, a :: as, b => .Let x a (lets xs as b)
  | _, _, b => b

/-- `unfold`: a call of a function of `ok` without type arguments, to arguments that don't depend
on its parameters, is the lets of its parameters to its arguments over its body. -/
def unfoldArgs (ok : Id → Bool) (fns : List FunDef) (t t' : Expr) : Bool :=
  match t with
  | .FunctionInvocation f [] args =>
    ok f && match lookup_fun fns f with
      | .Ok (.FunDef _ _ ps body) =>
        ps.length == args.length && decide ps.Nodup && args.all (pureArg ps 100) &&
          Inox.Lowered.exprEq 1000 (lets ps args body) t'
      | _ => false
  | _ => false

/-- `logic`: an assumption of `true` is its body. -/
def assumeTrueCheck (t t' : Expr) : Bool :=
  match t with
  | .Assume (.BooleanLiteral true) a => Inox.Lowered.exprEq 1000 a t'
  | _ => false

theorem assumeTrueCheck_refines {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : assumeTrueCheck t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold assumeTrueCheck at h
  split at h
  · next a =>
    rw [← Inox.Lowered.exprEq_eq _ _ _ h]
    simp only [eval, eval_bool] at hv
    exact hv
  · cases h

/-- The negation of `e`, through lets, `n` deep, without a double negation. -/
def negE : Nat → Expr → Expr
  | _, .Not a => a
  | n + 1, .Let x v b => .Let x v (negE n b)
  | _, e => .Not e

/-- `logic`: the negation of a disjunction is the conjunction of the negations. -/
def notOrCheck (t t' : Expr) : Bool :=
  match t with
  | .Not (.Or es) => Inox.Lowered.exprEq 1000 (.And (es.map (negE 100))) t'
  | _ => false

theorem negE_bool {O : Oracle} {P : Program} {fuel : Int} :
    ∀ (n : Nat) (env : Env) (e : Expr) (x : Bool), eval_bool O P fuel env e = .Ok x →
      eval_bool O P fuel env (negE n e) = .Ok (!x)
  | n, env, e, x, h => by
    unfold negE
    split
    · next a =>
      rw [eval_bool, eval] at h
      cases ha : eval_bool O P fuel env a with
      | Ok y =>
        rw [ha] at h
        simp only at h
        cases h
        simp
      | _ => rw [ha] at h; simp at h
    · next n x' v b =>
      rw [eval_bool, eval] at h ⊢
      cases hv : eval O P fuel env v with
      | Ok w =>
        simp only [hv] at h ⊢
        have := negE_bool (O := O) (P := P) (fuel := fuel) n _ b x (by rw [eval_bool]; exact h)
        rw [eval_bool] at this
        exact this
      | _ => simp [hv] at h
    · rw [eval_bool, eval, h]

theorem or_and_neg {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr) (y : Bool), eval_or O P fuel env es = .Ok (.BoolV y) →
      eval_and O P fuel env (es.map (negE 100)) = .Ok (.BoolV (!y))
  | [], y, h => by rw [eval_or] at h; cases h; rw [List.map_nil, eval_and]; rfl
  | e :: es, y, h => by
    rw [eval_or] at h
    rw [List.map_cons, eval_and]
    cases he : eval_bool O P fuel env e with
    | Ok b =>
      rw [he] at h
      rw [negE_bool 100 env e b he]
      cases b with
      | true => simp only [dite_true] at h; cases h; simp
      | false => simp only [Bool.false_eq_true, dite_false] at h; simp [or_and_neg es y h]
    | _ => rw [he] at h; cases h

theorem notOrCheck_refines {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : notOrCheck t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold notOrCheck at h
  split at h
  · next es =>
    rw [← Inox.Lowered.exprEq_eq _ _ _ h]
    simp only [eval] at hv ⊢
    cases ho : eval_bool O P fuel env (.Or es) with
    | Ok y =>
      rw [ho] at hv
      cases hv
      rw [eval_bool, eval] at ho
      cases hr : eval_or O P fuel env es with
      | Ok w =>
        rw [hr] at ho
        cases w <;> simp at ho
        cases ho
        exact or_and_neg es _ hr
      | _ => rw [hr] at ho; cases ho
    | _ => rw [ho] at hv; cases hv
  · cases h

/-- `logic`: the let of a variable to another one is its body where the variable is the other
one, for the bodies of `safeP` where it doesn't occur bound to anything else. -/
def letVarCheck (ok : Id → Bool) (cs : List Constructor) (ss : List ADTSort) (t t' : Expr) :
    Bool :=
  match t with
  | .Let x (.Variable z) b => safeP ok cs ss [] 200 b && ren [(x, z)] 1000 b t'
  | _ => false

/-- The bindings of `xs` to `vs`, each before the previous ones, before `w`. -/
def bindRev : List Id → List Value → List Binding → List Binding
  | x :: xs, v :: vs, w => bindRev xs vs (.Binding x v :: w)
  | _, _, w => w

theorem lookup_bindRev_out : ∀ (xs : List Id) (vs : List Value) (w : List Binding) (y : Id),
    y ∉ xs → lookup_var (bindRev xs vs w) y = lookup_var w y
  | [], _, w, y, _ => by simp [bindRev]
  | _ :: _, [], w, y, _ => by simp [bindRev]
  | x :: xs, v :: vs, w, y, hy => by
    simp only [List.mem_cons, not_or] at hy
    simp only [bindRev]
    rw [lookup_bindRev_out xs vs _ y hy.2]
    simp [lookup_var, hy.1]

theorem lookup_bindRev : ∀ (xs : List Id) (vs : List Value) (bs w : List Binding),
    xs.Nodup → bind_all xs vs = .Ok bs → ∀ y v, lookup_var bs y = .Ok v →
      lookup_var (bindRev xs vs w) y = .Ok v
  | [], [], bs, w, _, hb, y, v, hv => by
    simp [bind_all] at hb; subst hb; simp [lookup_var] at hv
  | [], _ :: _, _, _, _, hb, _, _, _ => by simp [bind_all] at hb
  | _ :: _, [], _, _, _, hb, _, _, _ => by simp [bind_all] at hb
  | x :: xs, u :: vs, bs, w, hnd, hb, y, v, hv => by
    simp only [bind_all] at hb
    cases hr : bind_all xs vs with
    | Ok bs' =>
      rw [hr] at hb
      cases hb
      simp only [List.nodup_cons] at hnd
      simp only [bindRev]
      by_cases hyx : y = x
      · subst hyx
        simp only [lookup_var, dite_true] at hv
        cases hv
        rw [lookup_bindRev_out xs vs _ y hnd.1]
        simp [lookup_var]
      · simp only [lookup_var, hyx, dite_false] at hv
        exact lookup_bindRev xs vs bs' _ hnd.2 hr y v hv
    | _ => rw [hr] at hb; cases hb

section
variable {O : Oracle} {P : Program}

theorem pureArg_inv {ps : List Id} {n : Nat} {a : Expr} (h : pureArg ps n a = true) :
    (∃ y, a = .Variable y ∧ y ∉ ps) ∨ (∃ i, a = .IntegerLiteral i) ∨
      (∃ b, a = .BooleanLiteral b) ∨
      (∃ m f es, n = m + 1 ∧ a = .FunctionInvocation f [] es ∧ es.all (pureArg ps m) = true) := by
  unfold pureArg at h
  split at h
  · simp_all
  · simp
  · simp
  · next f es => exact .inr (.inr (.inr ⟨_, f, es, rfl, rfl, h⟩))
  · cases h

/-- A term of `pureArg ps` has the same value where the variables other than those of `ps`
have the same values. -/
theorem pure_eval {ps : List Id} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (hag : ∀ y, y ∉ ps → lookup_var vars' y = lookup_var vars y) {fuel : Int} :
    ∀ (n : Nat) (a : Expr), pureArg ps n a = true →
      eval O P fuel (.Env tys' vars') a = eval O P fuel (.Env tys vars) a
  | n, a, h => by
    rcases pureArg_inv h with ⟨y, rfl, hy⟩ | ⟨i, rfl⟩ | ⟨b, rfl⟩ | ⟨m, f, es, rfl, rfl, h⟩
    · rw [eval, eval]; exact hag y hy
    · rw [eval, eval]
    · rw [eval, eval]
    · have hl : ∀ es : List Expr, es.all (pureArg ps m) = true →
          eval_list O P fuel (.Env tys' vars') es = eval_list O P fuel (.Env tys vars) es := by
        intro es
        induction es with
        | nil => intro _; rw [eval_list, eval_list]
        | cons a es ih =>
          intro h
          simp only [List.all_cons, Bool.and_eq_true] at h
          rw [eval_list, eval_list, pure_eval hag m a h.1, ih h.2]
      rw [eval, eval, hl es h]
      cases eval_list O P fuel (.Env tys vars) es with
      | Ok vs => exact call_tenv
      | _ => rfl
termination_by n => n

/-- The lets of parameters to arguments that don't depend on them have the value of the body
where the parameters are bound to the values of the arguments. -/
theorem lets_eval {allps : List Id} {tys : List TypeBinding} {fuel : Int} {body : Expr} :
    ∀ (ps : List Id) (args : List Expr) (vs : List Value) (vars vars' : List Binding),
      (∀ p ∈ ps, p ∈ allps) → ps.length = args.length → args.all (pureArg allps 100) = true →
      (∀ y, y ∉ allps → lookup_var vars' y = lookup_var vars y) →
      eval_list O P fuel (.Env tys vars) args = .Ok vs →
      eval O P fuel (.Env tys vars') (lets ps args body) =
        eval O P fuel (.Env tys (bindRev ps vs vars')) body
  | [], [], vs, vars, vars', _, _, _, _, hes => by
    rw [eval_list] at hes; cases hes; simp [lets, bindRev]
  | [], _ :: _, _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _, _, _ => by simp at hlen
  | p :: ps, a :: as, vs, vars, vars', hps, hlen, hpure, hag, hes => by
    simp only [List.all_cons, Bool.and_eq_true] at hpure
    rw [eval_list] at hes
    cases ha : eval O P fuel (.Env tys vars) a with
    | Ok v =>
      rw [ha] at hes
      simp only at hes
      cases hr : eval_list O P fuel (.Env tys vars) as with
      | Ok vs' =>
        rw [hr] at hes
        cases hes
        simp only [lets, bindRev]
        rw [eval, pure_eval hag 100 a hpure.1, ha]
        simp only [env_bind]
        refine lets_eval ps as vs' vars _ (fun q hq => hps q (List.mem_cons_of_mem _ hq))
          (by simpa using hlen) hpure.2 (fun y hy => ?_) hr
        have : y ≠ p := fun h => hy (h ▸ hps p List.mem_cons_self)
        simp only [lookup_var, this, dite_false]
        exact hag y hy
      | _ => rw [hr] at hes; cases hes
    | _ => rw [ha] at hes; cases hes

end


section
variable {O : Oracle} {P : Program} {ok : Id → Bool} {cs : List Constructor}
  {ss : List ADTSort}
variable (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) (hNo : funEq P = false)
  {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality}
  (hP : P = .Program fns cs ss is eqm)
  (hok : ∀ f, ok f = true → ∀ f' tparams params body,
    lookup_fun fns f = .Ok (.FunDef f' tparams params body) →
      ∃ n, safeP ok cs ss params n body = true)
include hO hEq hNo hP hok

/-- The lets of `letVarCheck` hold up to closures. -/
theorem letVarCheck_refines {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : letVarCheck ok cs ss t t' = true) : RefinesY O P ok cs ss Fs G t t' := by
  intro fuel env _ _ v hv
  unfold letVarCheck at h
  split at h
  · next x z b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨tys, vars⟩ := env
    rw [eval] at hv
    cases hz : eval O P fuel (.Env tys vars) (.Variable z) with
    | Ok w =>
      rw [hz] at hv
      simp only at hv
      have hz' : lookup_var vars z = .Ok w := by rw [eval] at hz; exact hz
      have hE : EnvR O P ok cs ss [(x, z)] [] (env_bind (.Env tys vars) x w) (.Env tys vars) :=
        ⟨fun _ _ _ hX => absurd hX (by simp), fun y y' hy _ u hu => by
          simp only [relV] at hy
          simp only [env_bind, env_vars, lookup_var] at hu ⊢
          by_cases hyx : y = x
          · subst hyx
            simp only [beq_self_eq_true, ite_true, beq_iff_eq] at hy
            subst hy
            simp only [dite_true] at hu
            cases hu; exact hz'
          · simp only [beq_iff_eq, hyx, ite_false, Bool.and_eq_true, bne_iff_ne, ne_eq] at hy
            simp only [hyx, dite_false] at hu
            rw [← hy.2]; exact hu⟩
      exact xr_evalR hO hEq hNo hP hok fuel 200 1000 [] [(x, z)] b t' _ _ h.1 h.2 hE v hv
    | _ => rw [hz] at hv; cases hv
  · cases h

/-- The unfoldings of `unfoldArgs` hold up to closures. -/
theorem unfoldArgs_refines {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : unfoldArgs ok fns t t' = true) : RefinesY O P ok cs ss Fs G t t' := by
  intro fuel env _ _ v hv
  unfold unfoldArgs at h
  split at h
  · next f args =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hf, h⟩ := h
    split at h
    · next f' tparams ps body hl =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hlen, hnd⟩, hpure⟩, heq⟩ := h
      have := Inox.Lowered.exprEq_eq _ _ _ heq
      subst this
      obtain ⟨tys, vars⟩ := env
      rw [eval] at hv
      cases hes : eval_list O P fuel (.Env tys vars) args with
      | Ok vs =>
        rw [hes] at hv
        simp only at hv
        have hx := xr_eval hO hEq hNo hP hok
        subst hP
        unfold call at hv
        split at hv
        · cases hv
        · simp only at hv
          rw [hl] at hv
          simp only at hv
          cases hb : bind_all ps vs with
          | Ok bs =>
            rw [hb] at hv
            simp only at hv
            obtain ⟨n, hn⟩ := hok f hf f' tparams ps body hl
            have hE : EnvXR O (.Program fns cs ss is eqm) ok cs ss ps
                (.Env (bind_types tparams [] (env_types (.Env tys vars))) bs)
                (.Env tys (bindRev ps vs vars)) :=
              ⟨fun y _ u hu => ⟨u, lookup_bindRev ps vs bs vars hnd hb y u hu, .refl u⟩,
               fun y _ u hu => lookup_bindRev ps vs bs vars hnd hb y u hu⟩
            obtain ⟨v', hv', hxr⟩ := hx (fuel - 1) n ps body _ _ hn hE v hv
            refine ⟨v', ?_, hxr⟩
            rw [lets_eval ps args vs vars vars (fun p hp => hp) hlen hpure (fun _ _ => rfl) hes]
            exact (Inox.Bridge.eval_mono_all hO (by omega) body _).ok hv'
          | _ => rw [hb] at hv; cases hv
      | _ => rw [hes] at hv; cases hv
    · cases h
  · cases h

end

/-! ## Steps up to closures under calls -/

/-- The subterm that the step `s` rewrites, with `leafX`, `unfoldArgs`, `letVarCheck`,
`assumeTrueCheck` or `notOrCheck`. -/
def leafY (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (s : Step)
    (Fs : List Fact) (G : List (Id × Expr)) (t : Expr) : Option Expr :=
  match leafX cs ss fns s Fs G t with
  | some t' => some t'
  | none =>
    if (s.rule == "unfold" && unfoldArgs (okOf cs ss fns) fns t s.result) ||
        (s.rule == "logic" && (letVarCheck (okOf cs ss fns) cs ss t s.result ||
          assumeTrueCheck t s.result || notOrCheck t s.result)) then some s.result
    else none

/-- `e` after the step `s0`, rewriting through the arguments of calls of functions whose bodies
keep values related (`okSet`), if it holds. -/
def stepY (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (Fs : List Fact)
    (e : Expr) (s0 : Step) : Option Expr :=
  let s := renameStep e s0
  rewriteY (okOf cs ss fns) cs ss (leafY cs ss fns s) Fs [] s.pos e

/-- `e` after the step `s0`, with `stepX`, else, where the program doesn't compare functions and
the sorts have no equalities of their own, with `stepY`. -/
def stepXY (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) (e : Expr) (s0 : Step) : Option Expr :=
  match stepX cs ss fns fe Fs e s0 with
  | some e1 => some e1
  | none => if !fe && noEq ss then stepY cs ss fns Fs e s0 else none

/-! ## Steps that only rename

A step that only renames the variables that its subterm binds isn't taken: the expression keeps
its names, and the results of the steps after it are renamed back. The renaming is only a
candidate for these results, each of which is checked, so it needs no proof. -/

/-- `e` where the variables of `σ`, bound or not, are renamed, through the operands of the
fragment of the steps, `n` deep. -/
def renameAll (σ : List (Id × Id)) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let r (x : Id) : Id := (σ.lookup x).getD x
    let rp : Param → Param := fun | .Param x T => .Param (r x) T
    let go := renameAll σ n
    match e with
    | .Variable x => .Variable (r x)
    | .Let x a b => .Let (r x) (go a) (go b)
    | .Lambda ps b => .Lambda (ps.map rp) (go b)
    | .Forall ps b => .Forall (ps.map rp) (go b)
    | .Application f es => .Application (go f) (es.map go)
    | .FunctionInvocation f tps es => .FunctionInvocation f tps (es.map go)
    | .ADT c tps es => .ADT c tps (es.map go)
    | .IsConstructor a c => .IsConstructor (go a) c
    | .ADTSelector a f => .ADTSelector (go a) f
    | .Not a => .Not (go a)
    | .UMinus a => .UMinus (go a)
    | .Plus a b => .Plus (go a) (go b)
    | .Minus a b => .Minus (go a) (go b)
    | .Times a b => .Times (go a) (go b)
    | .LessThan a b => .LessThan (go a) (go b)
    | .GreaterThan a b => .GreaterThan (go a) (go b)
    | .LessEquals a b => .LessEquals (go a) (go b)
    | .GreaterEquals a b => .GreaterEquals (go a) (go b)
    | .Equals a b => .Equals (go a) (go b)
    | .Implies a b => .Implies (go a) (go b)
    | .Assume a b => .Assume (go a) (go b)
    | .IfExpr c a b => .IfExpr (go c) (go a) (go b)
    | .And es => .And (es.map go)
    | .Or es => .Or (es.map go)
    | e => e

/-- The renaming of the variables of `e` into those of `t`, if `e` is `t` up to the names of
variables, through the operands of `renameAll`, `n` deep. -/
def alphaMap : Nat → Expr → Expr → Option (List (Id × Id))
  | 0, _, _ => none
  | n + 1, e, t =>
    let all (es ts : List Expr) : Option (List (Id × Id)) :=
      if es.length == ts.length then
        (es.zip ts).foldlM (fun acc (a, b) => (alphaMap n a b).map (· ++ acc)) []
      else none
    let pms (ps qs : List Param) : Option (List (Id × Id)) :=
      if ps.length == qs.length && (ps.zip qs).all (fun
          | (.Param _ T, .Param _ T') => Inox.Lowered.tyEq 100 T T') then
        some ((ps.zip qs).map fun | (.Param x _, .Param y _) => (x, y))
      else none
    match e, t with
    | .Variable x, .Variable y => some [(x, y)]
    | .Let x a b, .Let y a' b' => (all [a, b] [a', b']).map ((x, y) :: ·)
    | .Lambda ps b, .Lambda qs b' => (pms ps qs).bind fun σ => (all [b] [b']).map (σ ++ ·)
    | .Forall ps b, .Forall qs b' => (pms ps qs).bind fun σ => (all [b] [b']).map (σ ++ ·)
    | .Application f es, .Application g ts => all (f :: es) (g :: ts)
    | .FunctionInvocation f tps es, .FunctionInvocation g tps' ts =>
      if Inox.Lowered.exprEq 1000 (.FunctionInvocation f tps []) (.FunctionInvocation g tps' [])
      then all es ts else none
    | .ADT c tps es, .ADT c' tps' ts =>
      if Inox.Lowered.exprEq 1000 (.ADT c tps []) (.ADT c' tps' []) then all es ts else none
    | .IsConstructor a c, .IsConstructor b c' => if c == c' then all [a] [b] else none
    | .ADTSelector a f, .ADTSelector b f' => if f == f' then all [a] [b] else none
    | e, t =>
      match Inox.Lowered.kids e, Inox.Lowered.kids t with
      | some (i, es), some (j, ts) => if i == j then all es ts else none
      | _, _ => if Inox.Lowered.exprEq 1000 e t then some [] else none

/-- The renaming of the variables of the result of `s` into those of the subterm of `e` that it
rewrites, if the step only renames them. -/
def alphaStep (e : Expr) (s : Step) : Option (List (Id × Id)) :=
  (subAt s.pos e).bind fun t =>
    (alphaMap 1000 s.result t).bind fun σ =>
      let σ := σ.filter fun (x, y) => x != y
      if Inox.Lowered.exprEq 1000 (renameAll σ 1000 s.result) t then some σ else none

/-- The step `s0` with its result renamed with `σ`. -/
def renamedStep (σ : List (Id × Id)) (s0 : Step) : Step :=
  ⟨s0.rule, s0.pos, renameAll σ 1000 s0.result⟩

/-- `e` after the steps `steps`, with the renaming `σ` of their results, if each of them holds
(`stepXY`) or only renames. -/
def stepsApplyXY (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) : List (Id × Id) → List Step → Expr → Option Expr
  | _, [], e => some e
  | σ, s0 :: steps, e =>
    let s := renamedStep σ s0
    match stepXY cs ss fns fe Fs e s with
    | some e1 => stepsApplyXY cs ss fns fe Fs σ steps e1
    | none =>
      match alphaStep e s with
      | some σ' => stepsApplyXY cs ss fns fe Fs (σ' ++ σ) steps e
      | none => none

/-- `e` after the steps of `steps` that hold, with the renaming `σ` of their results, each where
those before it that hold have been taken. -/
def stepsPartialXY (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) : List (Id × Id) → List Step → Expr → Expr
  | _, [], e => e
  | σ, s0 :: steps, e =>
    let s := renamedStep σ s0
    match stepXY cs ss fns fe Fs e s with
    | some e1 => stepsPartialXY cs ss fns fe Fs σ steps e1
    | none =>
      match alphaStep e s with
      | some σ' => stepsPartialXY cs ss fns fe Fs (σ' ++ σ) steps e
      | none => stepsPartialXY cs ss fns fe Fs σ steps e

/-! ## The steps keep the Boolean values of the constraints -/

section
variable {O : Oracle} {P : Program}

variable (O P) in
/-- Wherever the facts hold and `t` has a Boolean value, `t'` has the same value with the same
fuel. -/
def RefinesB (Fs : List Fact) (t t' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (b : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
    eval O P fuel env t = .Ok (.BoolV b) → eval O P fuel env t' = .Ok (.BoolV b)

theorem refinesB_refl {Fs : List Fact} {t : Expr} : RefinesB O P Fs t t :=
  fun _ _ _ _ h => h

theorem refinesB_trans {Fs : List Fact} {a b c : Expr} (h1 : RefinesB O P Fs a b)
    (h2 : RefinesB O P Fs b c) : RefinesB O P Fs a c :=
  fun fuel env v hF hv => h2 fuel env v hF (h1 fuel env v hF hv)

theorem refinesB_of_X {Fs : List Fact} {t t' : Expr}
    (h : RefinesX (O := O) (P := P) Fs t t') : RefinesB O P Fs t t' := by
  intro fuel env b hF hv
  obtain ⟨v', hv', hx⟩ := h fuel env _ hF hv
  rw [hv', ext_bool hx]

theorem refinesB_of_Y {ok : Id → Bool} {cs : List Constructor} {ss : List ADTSort}
    {Fs : List Fact} {t t' : Expr} (h : RefinesY O P ok cs ss Fs [] t t') :
    RefinesB O P Fs t t' := by
  intro fuel env b hF hv
  obtain ⟨v', hv', hx⟩ := h fuel env hF (fun _ _ h => by simp at h) _ hv
  rw [hv', xr_bool hx]

variable {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality}

theorem leafY_refines (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none)
    (hNo : funEq P = false) (hP : P = .Program fns cs ss is eqm) (s : Step) :
    ∀ Fs G t t', leafY cs ss fns s Fs G t = some t' →
      RefinesY O P (okOf cs ss fns) cs ss Fs G t t' := by
  intro Fs G t t' h
  unfold leafY at h
  split at h
  · next t1 h1 =>
    cases h
    exact refinesY_of (leafX_refines hO hP hEq s Fs G t _ h1)
  · split at h
    · next hc =>
      cases h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with hc | ⟨_, (hc | hc) | hc⟩
      · exact unfoldArgs_refines hO hEq hNo hP (okOf_sound cs ss fns) hc.2
      · exact letVarCheck_refines hO hEq hNo hP (okOf_sound cs ss fns) hc
      · exact refinesY_of (refinesG_of (refinesX_of (assumeTrueCheck_refines hc)))
      · exact refinesY_of (refinesG_of (refinesX_of (notOrCheck_refines hc)))
    · cases h

theorem stepXY_refines (hO : O.Sound) (hP : P = .Program fns cs ss is eqm) {fe : Bool}
    (hfe : fe = false → funEq P = false) (Fs : List Fact) (s0 : Step) (e e1 : Expr)
    (h : stepXY cs ss fns fe Fs e s0 = some e1) : RefinesB O P Fs e e1 := by
  unfold stepXY at h
  split at h
  · next e2 h2 =>
    cases h
    exact refinesB_of_X (stepX_refines hO hP hfe Fs s0 e _ h2)
  · split at h
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hEq := fun c => (hP ▸ sort_equality_none (fs := fns) (is := is) (eqm := eqm) hc.2 c :
        sort_equality P c = none)
      have hNo := hfe hc.1
      unfold stepY at h
      exact refinesB_of_Y (rewriteY_refines hO hEq hNo hP (okOf_sound cs ss fns)
        (leafY_refines hO hEq hNo hP _) Fs [] _ e e1 h)
    · cases h

theorem stepsApplyXY_refines (hO : O.Sound) (hP : P = .Program fns cs ss is eqm) {fe : Bool}
    (hfe : fe = false → funEq P = false) (Fs : List Fact) :
    ∀ (σ : List (Id × Id)) (steps : List Step) (e e' : Expr),
      stepsApplyXY cs ss fns fe Fs σ steps e = some e' → RefinesB O P Fs e e'
  | _, [], e, e', h => by
    simp [stepsApplyXY] at h; subst h; exact refinesB_refl
  | σ, s0 :: steps, e, e', h => by
    simp only [stepsApplyXY] at h
    split at h
    · next e1 h1 =>
      exact refinesB_trans (stepXY_refines hO hP hfe Fs _ e e1 h1)
        (stepsApplyXY_refines hO hP hfe Fs σ steps e1 e' h)
    · split at h
      · exact stepsApplyXY_refines hO hP hfe Fs _ steps e e' h
      · cases h

theorem stepsPartialXY_refines (hO : O.Sound) (hP : P = .Program fns cs ss is eqm)
    {fe : Bool} (hfe : fe = false → funEq P = false) (Fs : List Fact) :
    ∀ (σ : List (Id × Id)) (steps : List Step) (e : Expr),
      RefinesB O P Fs e (stepsPartialXY cs ss fns fe Fs σ steps e)
  | _, [], e => refinesB_refl
  | σ, s0 :: steps, e => by
    simp only [stepsPartialXY]
    split
    · next e1 h1 =>
      exact refinesB_trans (stepXY_refines hO hP hfe Fs _ e e1 h1)
        (stepsPartialXY_refines hO hP hfe Fs σ steps e1)
    · split
      · exact stepsPartialXY_refines hO hP hfe Fs _ steps e
      · exact stepsPartialXY_refines hO hP hfe Fs σ steps e

end

/-! ## Expanding the lets of closed values -/

/-- The positions of the variable `x` in `e` where `rewriteY` reaches it, `n` deep. -/
def varPaths (x : Id) : Nat → Expr → List (List Nat)
  | 0, _ => []
  | n + 1, e =>
    let sub (i : Nat) (a : Expr) : List (List Nat) := (varPaths x n a).map (i :: ·)
    let subs (es : List Expr) : List (List Nat) :=
      (es.zipIdx.map fun (a, i) => sub (i + 1) a).flatten
    match e with
    | .Variable y => if y == x then [[]] else []
    | .Not a | .ADTSelector a _ | .IsConstructor a _ | .Application a _ => sub 1 a
    | .Equals a b | .Implies a b | .Assume a b => sub 1 a ++ sub 2 b
    | .IfExpr c a b => sub 1 c ++ sub 2 a ++ sub 3 b
    | .Let y v b => (varPaths x n v).map ([1, 0, 1] ++ ·) ++ (if y == x then [] else sub 2 b)
    | .Lambda ps b | .Forall ps b => if (param_ids ps).contains x then [] else sub 2 b
    | .And es | .Or es | .ADT _ _ es | .FunctionInvocation _ _ es => subs es
    | _ => []

/-- The steps that expand the variables of the lets of `e`, at the position `q`, into their
values, `n` deep. They are only candidates, which `stepXY` checks. -/
def expandSteps (q : List Nat) : Nat → Expr → List Step
  | 0, _ => []
  | n + 1, e =>
    let sub (i : Nat) (a : Expr) : List Step := expandSteps (q ++ [i]) n a
    let subs (es : List Expr) : List Step := (es.zipIdx.map fun (a, i) => sub (i + 1) a).flatten
    match e with
    | .Let x v b => ((varPaths x 100 b).map fun p => ⟨"expand", q ++ 2 :: p, v⟩) ++ sub 2 b
    | .Not a | .ADTSelector a _ | .IsConstructor a _ | .Application a _ => sub 1 a
    | .Equals a b | .Implies a b | .Assume a b => sub 1 a ++ sub 2 b
    | .IfExpr c a b => sub 1 c ++ sub 2 a ++ sub 3 b
    | .Lambda _ b | .Forall _ b => sub 2 b
    | .And es | .Or es | .ADT _ _ es | .FunctionInvocation _ _ es => subs es
    | _ => []

/-! ## A conjunction of a term and of the negation of its renaming -/

/-- Whether `b` is, under lets of variables other than those of `vs`, the negation of a renaming
of `a`. -/
def contraWith (vs : List Id) (a : Expr) : Expr → Bool
  | .Let m _ b => !vs.contains m && contraWith vs a b
  | .Not b => ren [] 1000 a b
  | _ => false

/-- Whether `e` is a conjunction of a term of `safeP` and of the negation of a renaming of it,
which is never `true` where only the variables of `vs` have values. -/
def contraAnd (ok : Id → Bool) (cs : List Constructor) (ss : List ADTSort) (vs : List Id) :
    Expr → Bool
  | .And es => es.any fun a => safeP ok cs ss [] 100 a && es.any (contraWith vs a)
  | _ => false

theorem contraWith_inv {vs : List Id} {a b : Expr} (h : contraWith vs a b = true) :
    (∃ m w b', b = .Let m w b' ∧ m ∉ vs ∧ contraWith vs a b' = true) ∨
      (∃ b0, b = .Not b0 ∧ ren [] 1000 a b0 = true) := by
  unfold contraWith at h
  split at h
  · next m w b' =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', contains_false] at h
    exact .inl ⟨m, w, b', rfl, h.1, h.2⟩
  · next b0 => exact .inr ⟨b0, rfl, h⟩
  · cases h

section
variable {O : Oracle} {P : Program} {ok : Id → Bool} {cs : List Constructor}
  {ss : List ADTSort}
variable (hO : O.Sound) (hEq : ∀ c, sort_equality P c = none) (hNo : funEq P = false)
  {fns : List FunDef} {is : List Interpretation} {eqm : FunctionEquality}
  (hP : P = .Program fns cs ss is eqm)
  (hok : ∀ f, ok f = true → ∀ f' tparams params body,
    lookup_fun fns f = .Ok (.FunDef f' tparams params body) →
      ∃ n, safeP ok cs ss params n body = true)
include hO hEq hNo hP hok

theorem contraWith_sound {vs : List Id} {a : Expr} {fuel : Int} {E1 : Env}
    (hE1 : ∀ y v, lookup_var (env_vars E1) y = .Ok v → y ∈ vs)
    (ha : safeP ok cs ss [] 100 a = true) (hva : eval O P fuel E1 a = .Ok (.BoolV true)) :
    ∀ (b : Expr) (E2 : Env), contraWith vs a b = true →
      (∀ y v, lookup_var (env_vars E1) y = .Ok v → lookup_var (env_vars E2) y = .Ok v) →
      eval O P fuel E2 b ≠ .Ok (.BoolV true)
  | b, E2, h, hag, hb => by
    rcases contraWith_inv h with ⟨m, w, b', hbe, h1, h⟩ | ⟨b0, rfl, h⟩
    · have hlt : sizeOf b' < sizeOf b := by rw [hbe]; simp; omega
      rw [hbe, eval] at hb
      cases hw : eval O P fuel E2 w with
      | Ok u =>
        rw [hw] at hb
        refine contraWith_sound hE1 ha hva b' _ h (fun y v hy => ?_) hb
        have hym : y ≠ m := fun hm => h1 (hm ▸ hE1 y v hy)
        obtain ⟨tys, vars⟩ := E2
        simp only [env_bind, env_vars, lookup_var, hym, dite_false]
        exact hag y v hy
      | _ => rw [hw] at hb; cases hb
    · have hE : EnvR O P ok cs ss [] [] E1 E2 :=
        ⟨fun _ _ _ hX => absurd hX (by simp), fun y y' hy _ v hv => by
          rw [relV_nil hy]; exact hag y v hv⟩
      obtain ⟨v', hv', hx⟩ :=
        xr_evalR hO hEq hNo hP hok fuel 100 1000 [] [] a b0 E1 E2 ha h hE _ hva
      rw [xr_bool hx] at hv'
      rw [eval, eval_bool, hv'] at hb
      simp at hb
termination_by b => sizeOf b

theorem contraAnd_sound {vs : List Id} {fuel : Int} {E : Env}
    (hE : ∀ y v, lookup_var (env_vars E) y = .Ok v → y ∈ vs) {e : Expr}
    (h : contraAnd ok cs ss vs e = true) : eval O P fuel E e ≠ .Ok (.BoolV true) := by
  intro he
  unfold contraAnd at h
  split at h
  · next es =>
    obtain ⟨a, haes, hab⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hab
    obtain ⟨b, hbes, hb⟩ := List.any_eq_true.mp hab.2
    rw [eval] at he
    exact contraWith_sound hO hEq hNo hP hok hE hab.1 (eval_and_true he a haes) b E hb
      (fun _ _ h => h) (eval_and_true he b hbes)
  · cases h

end

end Inox.ExtSteps
