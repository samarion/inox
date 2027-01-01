/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AlwaysValued
public import Inox.Joined.ApplyAdmitted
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
# Recursive functions that always have a value

`valuedIn` looks into the bodies of the functions that an expression calls, which doesn't end for a recursive
function. `recCallees` finds the functions of the program that have a value at all arguments of their
types by induction on one of these: each recursive call in the body (`recV`) is at a smaller argument there, a part of
the datatype value or tuple that the parameter holds, or an integer below it where the parameter is positive (`belowParam`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The variable `x` is at least one where the condition `e` has the value `b`. -/
def posIf (x : Id) : Bool → Expr → Bool
  | true, .GreaterThan (.Variable y) (.IntegerLiteral d) | true, .LessThan (.IntegerLiteral d) (.Variable y)
  | false, .LessEquals (.Variable y) (.IntegerLiteral d) | false, .GreaterEquals (.IntegerLiteral d) (.Variable y) =>
    y == x && decide (0 ≤ d)
  | true, .GreaterEquals (.Variable y) (.IntegerLiteral d) | true, .LessEquals (.IntegerLiteral d) (.Variable y)
  | false, .LessThan (.Variable y) (.IntegerLiteral d) | false, .GreaterThan (.IntegerLiteral d) (.Variable y) =>
    y == x && decide (1 ≤ d)
  | _, _ => false

/-- Whether the value of the expression is below that of the parameter, or only at most it, as the variables `Ps` are:
the integer that it is, for `i`, and the size of its value otherwise. -/
def belowParam (i : Bool) (K : Known) (Ps : List (Id × Bool)) : Expr → Option Bool
  | .Variable y => Ps.lookup y
  | .ADTSelector a _ | .TupleSelect a _ => if i then none else (belowParam i K Ps a).map fun _ => true
  | .Minus (.Variable y) (.IntegerLiteral c) =>
    if i && decide (0 < c) && (Ps.lookup y).isSome && K.trues.any (fun p => posIf y p.1 p.2) then some true else none
  | _ => none

/-- The expression has a value (`valuedIn`), where the calls of `f` at the type arguments `θ`, with arguments of the types
`As`, do if that of index `k` is `belowParam` the parameter. -/
def recV (W : List (Callee × List Ty × List Ty)) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (f : Id) (θ As : List Ty) (k : Nat) (i : Bool) (σ : List (Id × Ty)) :
    Nat → Known → List (Id × Bool) → List (Id × Ty) → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, K, Ps, Γ, e =>
    let ty := tcE cs ss GT σ Γ
    let V := fun K a => recV W fs cs ss GT f θ As k i σ n K Ps Γ a
    let B := fun K a => isTy .BooleanType (ty a) && V K a
    match e with
    | .Let y v b => V K v && match ty v with
      | some T => recV W fs cs ss GT f θ As k i σ n (K.keep (· != y))
          (((belowParam i K Ps v).map (y, ·)).toList ++ Ps.filter (·.1 != y)) ((y, T) :: Γ) b
      | none => false
    | .IfExpr c a b => B K c && V (K.assume true c) a && V (K.assume false c) b
    | .And es => inTurn B true K es
    | .Or es => inTurn B false K es
    | .Implies a b => B K a && B (K.assume true a) b
    | e => (match e with
      | .FunctionInvocation g tps es => g == f && ebeqs (erase_all (tps.map (esubst fun x => σ.lookup x))) θ &&
        es.all (V K) && (tcL cs ss GT σ Γ es).any (ebeqs As) &&
        (es[k]?).any (fun a => belowParam i K Ps a == some true)
      | _ => false) ||
      valuedIn W fs cs ss GT noRich 1000 false σ { K with vals := (valKids e).filter (V K) ++ K.vals } Γ e

/-- The functions of the program, at the type arguments of `GT`, that aren't of `W` and have values at all arguments of
their types where those of `W` do, by induction on one of these. -/
def recStep (W : List (Callee × List Ty × List Ty)) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) : List (Callee × List Ty × List Ty) :=
  GT.filterMap fun q => match q.1 with
    | .DefinedFun f => match lookup_fun fs f, findInst GT f q.2.1 with
      | .Ok (.FunDef _ tparams xs _ _ b), some (Ts, _) =>
        if !W.any (fun w => w.1 == .DefinedFun f && ebeqs w.2.1 q.2.1) && xs.length == Ts.length && decide xs.Nodup &&
          ebeqs (erase_all (q.2.1.map (esubst fun _ => none))) q.2.1 &&
          (List.range xs.length).any fun k => [false, true].any fun i =>
            recV (if tparams.isEmpty then W else W.filter (·.2.1.isEmpty)) fs cs ss GT f q.2.1 (erase_all Ts) k i
              (tparams.zip q.2.1) 1000 {} ((xs[k]?).map (·, false)).toList (xs.zip Ts) b
        then some (.DefinedFun f, q.2.1, erase_all Ts) else none
      | _, _ => none
    | _ => none

/-- `W` with the functions of the program that have values at all arguments of their types where those of `W` do, by
induction on one of these, those that others call first, `n` deep. -/
def recCallees (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) :
    Nat → List (Callee × List Ty × List Ty) → List (Callee × List Ty × List Ty)
  | 0, W => W
  | n + 1, W =>
    let N := recStep W fs cs ss GT
    if N.isEmpty then W else recCallees fs cs ss GT n (W ++ N)

section
variable {O : Oracle} {P : Program}

/-- What recursion on an argument decreases: the integer that it is, for `i`, or its size. -/
noncomputable def rank (i : Bool) (v : Value) : Nat :=
  if i then match v with
    | .IntV n => n.toNat
    | _ => 0
  else sizeOf v

/-- The values of the variables of `Ps` are below `r`, or at most it. -/
def PartsV (i : Bool) (r : Nat) (Ps : List (Id × Bool)) (vs : List Binding) : Prop :=
  ∀ y s, Ps.lookup y = some s → ∀ w, lookup_var vs y = .Ok w → rank i w ≤ r ∧ (s = true → rank i w < r)

theorem sizeOf_select : ∀ {fs : List Param} {xs : List Value} {f : Id} {r : Value},
    select_field fs xs f = .Ok r → sizeOf r < sizeOf xs
  | [], _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, _, h => by simp [select_field] at h
  | .Param g U :: fs, x :: xs, f, r, h => by
    simp only [select_field] at h
    split at h
    · cases h; simp only [List.cons.sizeOf_spec]; omega
    · have := sizeOf_select h
      simp only [List.cons.sizeOf_spec]; omega

theorem posIf_ok {tys : List TypeBinding} {vs : List Binding} {x : Id} {b : Bool} {e : Expr} (h : posIf x b e = true)
    {m : Int} (he : eval O P true m (.Env tys vs) e = .Ok (.BoolV b)) :
    ∃ n, lookup_var vs x = .Ok (.IntV n) ∧ 1 ≤ n := by
  unfold posIf at h
  split at h
  case h_9 => cases h
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hy, h⟩ := h
    rw [hy] at he
    simp only [eval, env_vars, arith_le] at he
    cases hv : lookup_var vs x with
    | Ok v =>
      cases v <;> simp [hv, arith_lt] at he
      exact ⟨_, rfl, by omega⟩
    | _ => simp [hv] at he

theorem sizeOf_nth : ∀ {xs : List Value} {i : Int} {r : Value}, nth xs i = .Ok r → sizeOf r < sizeOf xs
  | [], _, _, h => by simp [nth] at h
  | x :: xs, i, r, h => by
    rw [nth] at h
    split at h
    · cases h; simp only [List.cons.sizeOf_spec]; omega
    · have := sizeOf_nth h
      simp only [List.cons.sizeOf_spec]; omega

/-- The value of an expression that is `belowParam` the parameter is so. -/
theorem belowParam_ok {A : Ask} {i : Bool} {r : Nat} {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) {Ps : List (Id × Bool)} (hP : PartsV i r Ps vs) :
    ∀ {e : Expr} {s : Bool}, belowParam i K Ps e = some s → ∀ {m : Int} {v : Value},
      eval O P true m (.Env tys vs) e = .Ok v → rank i v ≤ r ∧ (s = true → rank i v < r) := by
  intro e
  fun_induction belowParam i K Ps e with
  | case1 y =>
    intro s h m v hv
    simp only [eval, env_vars] at hv
    exact hP y s h v hv
  | case2 a f hi => intro s h; cases h
  | case3 a f hi ih =>
    intro s h m v hv
    obtain ⟨s', h, -⟩ := Option.map_eq_some_iff.mp h
    have hi : i = false := by simpa using hi
    subst hi
    cases ha : eval O P true m (.Env tys vs) a with
    | Ok w =>
      obtain ⟨c, vtps, xs, k, s0, fs, rfl, -, hs⟩ := eval_select hv ha
      have h1 := (ih h ha).1
      have h2 := sizeOf_select hs
      simp only [rank, Bool.false_eq_true, ite_false, Value.ADTV.sizeOf_spec] at h1 ⊢
      exact ⟨by omega, fun _ => by omega⟩
    | _ => rw [eval, ha] at hv; cases hv
  | case4 a j hi => intro s h; cases h
  | case5 a j hi ih =>
    intro s h m v hv
    obtain ⟨s', h, -⟩ := Option.map_eq_some_iff.mp h
    have hi : i = false := by simpa using hi
    subst hi
    cases ha : eval O P true m (.Env tys vs) a with
    | Ok w =>
      rw [eval, ha] at hv
      cases w
      case TupleV =>
        have h1 := (ih h ha).1
        have h2 := sizeOf_nth hv
        simp only [rank, Bool.false_eq_true, ite_false, Value.TupleV.sizeOf_spec] at h1 ⊢
        exact ⟨by omega, fun _ => by omega⟩
      all_goals cases hv
    | _ => rw [eval, ha] at hv; cases hv
  | case6 y c hc =>
    intro s h m v hv
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
    obtain ⟨⟨⟨rfl, hc⟩, hy⟩, p, hp, hpp⟩ := hc
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hy
    obtain ⟨k, hk⟩ := hK.trues p hp
    obtain ⟨n, hn, h1⟩ := posIf_ok hpp hk
    have := (hP y t ht _ hn).1
    simp only [eval, env_vars, hn, arith_minus, Result.Ok.injEq] at hv
    subst hv
    simp only [rank, ite_true] at this ⊢
    exact ⟨by omega, fun _ => by omega⟩
  | case7 y c hc => intro s h; cases h
  | case8 e h1 h2 h3 h4 => intro s h; cases h

/-- The parameters of `belowParam` where a variable is bound to the value of an expression. -/
theorem partsV_let {A : Ask} {i : Bool} {r : Nat} {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) {Ps : List (Id × Bool)} (hP : PartsV i r Ps vs) {y : Id} {v : Expr} {m : Int} {w : Value}
    (hm : eval O P true m (.Env tys vs) v = .Ok w) :
    PartsV i r (((belowParam i K Ps v).map (y, ·)).toList ++ Ps.filter (·.1 != y)) (.Binding y w :: vs) := by
  intro x s hx u hu
  by_cases hxy : x = y
  · subst hxy
    simp only [lookup_var, dite_true, Result.Ok.injEq] at hu
    subst hu
    cases hb : belowParam i K Ps v with
    | none =>
      rw [hb] at hx
      exact absurd (List.mem_filter.mp (Inox.Lowered.mem_of_lookup (by simpa using hx))).2 (by simp)
    | some s' =>
      simp only [hb, Option.map_some, Option.toList_some, List.cons_append, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hx
      subst hx
      exact belowParam_ok hK hP hb hm
  · simp only [lookup_var, hxy, dite_false] at hu
    refine hP x s ?_ u hu
    have h1 : ∀ l : List (Id × Bool), (l.filter (·.1 != y)).lookup x = l.lookup x := fun l => by
      induction l with
      | nil => rfl
      | cons q l ih =>
        obtain ⟨z, t⟩ := q
        by_cases hz : z = y
        · subst hz; simp [List.lookup_cons, ih, show (x == z) = false by simpa using hxy]
        · simp [List.lookup_cons, ih, hz]
    cases hb : belowParam i K Ps v with
    | none => simpa [hb, h1] using hx
    | some s' => simpa [hb, h1, List.lookup_cons, show (x == y) = false by simpa using hxy] using hx

/-- The values of the expressions of a list, each. -/
theorem recArg_at {m : Int} {env : Env} : ∀ {es : List Expr} {xs : List Value} {k : Nat} {a : Expr},
    eval_list O P true m env es = .Ok xs → es[k]? = some a → ∃ v, xs[k]? = some v ∧ eval O P true m env a = .Ok v
  | [], _, _, _, _, h => by simp at h
  | e :: es, xs, k, a, h, ha => by
    rw [eval_list] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        cases h
        cases k with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha; exact ⟨v, by simp, hv⟩
        | succ k => simpa using recArg_at hws (by simpa using ha)
      all_goals cases h
    all_goals cases h

/-- An expression of `recV` has a value of its type, where the calls of `f` with a smaller argument of index `k` do. -/
theorem recV_sound [EvalAdmits (.admitted O P) P] [CollsOk (.admitted O P) O P] (hO : EvalOk O P)
    {W : List (Callee × List Ty × List Ty)} (hW : CallsV O P (fun T v => FoTy P T ∧ TCV O P T v) W)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {f : Id} {θ As : List Ty} {k : Nat} {i : Bool} {r : Nat}
    {σ : List (Id × Ty)} {tys : List TypeBinding} (hwt : ((∀ w ∈ W, w.2.1 = []) ∨ tys = []) ∧ (σ = [] → tys = []))
    (hag : TyAgree σ tys)
    (hf : ∀ (tps : List Ty) (xs : List Value), erase_all (tps.map (esubst fun x => σ.lookup x)) = θ → TCVL O P As xs →
      (∃ v, xs[k]? = some v ∧ rank i v < r) → ∃ n w, call O P true n f tps tys xs = .Ok w) :
    ∀ (n : Nat) (K : Known) (Ps : List (Id × Bool)) (Γ : List (Id × Ty)) (e : Expr) (vs : List Binding)
      {Γ0 : List (Id × Ty)} {vs0 : List Binding},
      recV W (pFs P) (pCs P) (pSs P) GT f θ As k i σ n K Ps Γ e = true →
      LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs → CtxV O P Γ vs → CtxBound Γ vs e →
      KnownV (.admitted O P) O P tys K vs → PartsV i r Ps vs → Val (.admitted O P) O P GT σ tys Γ vs e := by
  intro n
  induction n with
  | zero => intro K Ps Γ e vs Γ0 vs0 h; simp [recV] at h
  | succ n ih =>
    intro K Ps Γ e vs Γ0 vs0 h hL hRt hV hB hK hP
    -- it has a value, whose type is that of the expression
    suffices hv : ∃ v m, eval O P true m (.Env tys vs) e = .Ok v by
      obtain ⟨v, m, hm⟩ := hv
      refine ⟨v, ⟨m, hm⟩, fun T hT => ?_⟩
      have := tcva_eval_sub hO.rest hO.call m hGT hT hL hRt hV hB hag v hm
      rwa [tcE_erased' hT] at this
    have IH : ∀ {K : Known} {a : Expr}, KnownV (.admitted O P) O P tys K vs → a ∈ valKids e →
        recV W (pFs P) (pCs P) (pSs P) GT f θ As k i σ n K Ps Γ a = true → Val (.admitted O P) O P GT σ tys Γ vs a :=
      fun hK hk h => ih _ _ _ _ _ h (fun Δ ps b hm => hL Δ ps b (.kid hk hm)) hRt hV
        (fun x hx => hB x (occurs_kid hk hx)) hK hP
    have IB : ∀ {K : Known} {a : Expr}, KnownV (.admitted O P) O P tys K vs → a ∈ valKids e →
        (isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
          recV W (pFs P) (pCs P) (pSs P) GT f θ As k i σ n K Ps Γ a) = true →
        ∃ b m, eval O P true m (.Env tys vs) a = .Ok (.BoolV b) := fun hK hk h =>
      val_bool (Bool.and_eq_true_iff.mp h).1 (IH hK hk (Bool.and_eq_true_iff.mp h).2)
    unfold recV at h
    split at h
    · next y v b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hv, h⟩ := h
      split at h
      rotate_left
      · cases h
      next T hT =>
      obtain ⟨w, ⟨m, hm⟩, hw⟩ := ih _ _ _ _ _ hv
        (fun Δ ps b hm => hL Δ ps b (.letA hm)) hRt hV (fun x hx => hB x (by simp [occurs_free, hx])) hK hP
      obtain ⟨r', ⟨l, hl⟩, -⟩ := ih _ _ _ b (.Binding y w :: vs) h
        (fun Δ ps b hm => hL Δ ps b (.letV hT hm)) (hRt.cons y T w)
        (ctxV_cons hV y (by rw [tcE_erased' hT]; exact hw T hT))
        (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) T w)
        (knownV_keep hK fun x hx => by
          have hxy : x ≠ y := by simpa using hx
          simp [lookup_var, hxy])
        (partsV_let hK hP hm)
      refine ⟨r', max m l, ?_⟩
      rw [eval, eval_up hO (le_max_left m l) hm]
      exact eval_up hO (le_max_right m l) hl
    · next c t f' =>
      simp only [Bool.and_eq_true (_ && _)] at h
      obtain ⟨⟨hc, h1⟩, h2⟩ := h
      obtain ⟨b, m, hm⟩ := IB hK (by simp [valKids]) hc
      cases b
      · obtain ⟨w, ⟨l, hl⟩, -⟩ := IH (knownV_assume hK hm) (by simp [valKids]) h2
        refine ⟨w, max m l, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m l) hm, Bool.false_eq_true, dite_false]
        exact eval_up hO (le_max_right m l) hl
      · obtain ⟨v, ⟨k, hk⟩, -⟩ := IH (knownV_assume hK hm) (by simp [valKids]) h1
        refine ⟨v, max m k, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
        exact eval_up hO (le_max_right m k) hk
    · next es =>
      have H : ∀ (l : List Expr) (K : Known), KnownV (.admitted O P) O P tys K vs → (∀ a ∈ l, a ∈ es) →
          inTurn (fun K a => isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
            recV W (pFs P) (pCs P) (pSs P) GT f θ As k i σ n K Ps Γ a) true K l = true →
          ∃ v m, eval_and O P true m (.Env tys vs) l = .Ok v := by
        intro l
        induction l with
        | nil => exact fun _ _ _ _ => ⟨_, 0, by rw [eval_and]⟩
        | cons a l ih =>
          intro K hK hl h
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨b, m, hm⟩ := IB hK (by simpa [valKids] using hl a (.head _)) h1
          cases b
          · exact ⟨.BoolV false, m, by rw [eval_and]; simp [eval_bool, hm]⟩
          · obtain ⟨v, k, hk⟩ := ih _ (knownV_assume hK hm) (fun c hc => hl c (.tail _ hc)) h2
            refine ⟨v, max m k, ?_⟩
            rw [eval_and]
            simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
            exact (up_and hO (le_max_right m k) l) hk
      obtain ⟨v, m, hm⟩ := H es K hK (fun _ h => h) h
      exact ⟨v, m, by rw [eval]; exact hm⟩
    · next es =>
      have H : ∀ (l : List Expr) (K : Known), KnownV (.admitted O P) O P tys K vs → (∀ a ∈ l, a ∈ es) →
          inTurn (fun K a => isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
            recV W (pFs P) (pCs P) (pSs P) GT f θ As k i σ n K Ps Γ a) false K l = true →
          ∃ v m, eval_or O P true m (.Env tys vs) l = .Ok v := by
        intro l
        induction l with
        | nil => exact fun _ _ _ _ => ⟨_, 0, by rw [eval_or]⟩
        | cons a l ih =>
          intro K hK hl h
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨b, m, hm⟩ := IB hK (by simpa [valKids] using hl a (.head _)) h1
          cases b
          · obtain ⟨v, k, hk⟩ := ih _ (knownV_assume hK hm) (fun c hc => hl c (.tail _ hc)) h2
            refine ⟨v, max m k, ?_⟩
            rw [eval_or]
            simp only [eval_bool, eval_up hO (le_max_left m k) hm, Bool.false_eq_true, dite_false]
            exact (up_or hO (le_max_right m k) l) hk
          · exact ⟨.BoolV true, m, by rw [eval_or]; simp [eval_bool, hm]⟩
      obtain ⟨v, m, hm⟩ := H es K hK (fun _ h => h) h
      exact ⟨v, m, by rw [eval]; exact hm⟩
    · next a b =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨c, m, hm⟩ := IB hK (by simp [valKids]) h1
      cases c
      · exact ⟨_, m, by rw [eval]; simp [eval_bool, hm]; rfl⟩
      · obtain ⟨d, k, hk⟩ := IB (knownV_assume hK hm) (by simp [valKids]) h2
        refine ⟨.BoolV d, max m k, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m k) hm, eval_up hO (le_max_right m k) hk, dite_true]
    · rcases Bool.or_eq_true _ _ ▸ h with h | h
      · -- a recursive call
        split at h
        rotate_left
        · cases h
        next g tps es _ _ _ _ _ h =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.any_eq_true] at h
        obtain ⟨⟨⟨⟨rfl, hθ⟩, hes⟩, As', hAs, hA⟩, a, ha, hb⟩ := h
        obtain rfl := ebeqs_sound hA
        obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list hO (fun a ha => IH hK (by simpa [valKids] using ha) (hes a ha)) hAs
        obtain ⟨v, hv, hav⟩ := recArg_at hm ha
        obtain ⟨l, w, hl⟩ := hf tps xs (ebeqs_sound hθ) hx ⟨v, hv, (belowParam_ok hK hP hb hav).2 rfl⟩
        refine ⟨w, max m l, ?_⟩
        rw [eval, up_list hO (le_max_left _ _) es hm]
        exact (hO.call _ _ _ (le_max_right _ _) _ _ _ _).ok hl
      · obtain ⟨v, ⟨m, hm⟩, -⟩ := valuedIn_sound hO hW hGT rich_none 1000 false
          ⟨hwt.1.imp_left fun h => ⟨h, fun h => by cases h⟩, hwt.2⟩ hag _ Γ _ vs h hL hRt hV hB
          ⟨hK.funs, fun a ha => (List.mem_append.mp ha).elim (fun ha => by
            obtain ⟨ha, h⟩ := List.mem_filter.mp ha
            obtain ⟨v, ⟨m, hm⟩, -⟩ := IH hK ha h
            exact ⟨v, m, hm⟩) (hK.vals a), hK.trues, hK.lams, hK.calls, hK.tvals⟩ (fun h => by cases h)
        exact ⟨v, m, hm⟩

theorem lookup_param_at : ∀ {xs : List Id} {vs : List Value} {bs : List Binding} {k : Nat} {x : Id}, xs.Nodup →
    bind_all xs vs = .Ok bs → xs[k]? = some x → ∃ v, vs[k]? = some v ∧ lookup_var bs x = .Ok v
  | [], _, _, _, _, _, _, h => by simp at h
  | y :: xs, [], _, _, _, _, h, _ => by simp [bind_all] at h
  | y :: xs, v :: vs, bs, k, x, hd, h, hk => by
    simp only [bind_all] at h
    split at h
    · next bs' hbs =>
      cases h
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact ⟨v, by simp, by simp [lookup_var]⟩
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        obtain ⟨w, hw, hl⟩ := lookup_param_at (List.nodup_cons.mp hd).2 hbs hk
        have : x ≠ y := fun h => (List.nodup_cons.mp hd).1 (h ▸ List.mem_of_getElem? hk)
        exact ⟨w, by simpa using hw, by simp [lookup_var, this, hl]⟩
    all_goals cases h

/-- The functions of `recStep` have values at all arguments of their types. -/
theorem recStep_ok [EvalAdmits (.admitted O P) P] [CollsOk (.admitted O P) O P] (hO : EvalOk O P)
    {W : List (Callee × List Ty × List Ty)} (hW : CallsV O P (fun T v => FoTy P T ∧ TCV O P T v) W)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) :
    CallsV O P (fun T v => FoTy P T ∧ TCV O P T v) (recStep W (pFs P) (pCs P) (pSs P) GT) := by
  intro q hq xs hxs _
  obtain ⟨p, -, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  rotate_left
  · cases hq
  next f hpf =>
  split at hq
  rotate_left
  · cases hq
  next nm tparams ids ptys res b Ts U hg hfi =>
  obtain ⟨hc, hq⟩ := Option.ite_none_right_eq_some.mp hq
  cases hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨-, hl⟩, hnd⟩, hθ⟩, k, hk, i, -, hr⟩ := hc
  -- the program's own functions make closures that the semantics admits
  obtain ⟨hTO, hLb⟩ := lamsOk_call (A := .admitted O P) hGT hfi hg
  have hW' : CallsV O P (fun T v => FoTy P T ∧ TCV O P T v)
      (if tparams.isEmpty then W else W.filter (·.2.1.isEmpty)) := by
    split
    · exact hW
    · exact fun q hq => hW q (List.mem_filter.mp hq).1
  have hkx : ids[k]? = some ids[k] := List.getElem?_eq_getElem hk
  rw [hkx] at hr
  have H : ∀ (N : Nat) (σ : List (Id × Ty)) (tys : List TypeBinding) (tps : List Ty) (xs : List Value),
      TyAgree σ tys → erase_all (tps.map (esubst fun x => σ.lookup x)) = p.2.1 → TCVL O P (erase_all Ts) xs →
      (∃ v, xs[k]? = some v ∧ rank i v < N) → ∃ n w, call O P true n f tps tys xs = .Ok w := by
    intro N
    induction N with
    | zero => exact fun _ _ _ _ _ _ _ h => by obtain ⟨v, -, h⟩ := h; omega
    | succ N ihN =>
      intro σ tys tps xs hag hp hx ⟨v, hv, hvN⟩
      have hTO := hTO ((tyAgree_map hag tps).trans hp)
      obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (ids := ids) (vs := xs)
        ((hl.trans (erase_all_len Ts).symm).trans (tcvl_length hx))
      have hap : append_env bs [] = bs := by rw [append_env_list, List.append_nil]
      obtain ⟨r, ⟨m, hm⟩, -⟩ := recV_sound hO hW' hGT (r := rank i v)
        (tys := bind_types tparams tps tys)
        ⟨by
          cases tparams with
          | nil => exact .inr (by simp [bind_types])
          | cons => exact .inl fun w hw => List.isEmpty_iff.mp (List.mem_filter.mp hw).2, hTO.1⟩
        (hp ▸ tyAgree_bind hag tparams tps)
        (fun tps' xs' h1 h2 ⟨v', h3, h4⟩ => ihN _ _ tps' xs' (hp ▸ tyAgree_bind hag tparams tps) h1 h2 ⟨v', h3, by omega⟩)
        1000 {} _ (ids.zip Ts) b bs hr (hLb.root (.inr hTO)) rooted_self
        (by
          have := ctxV_bind (A := .admitted O P) (P := P) (ctxV_nil (vs := [])) (ids := ids) (Ts := Ts) hx hbs
          rwa [List.append_nil, hap] at this)
        (by
          have := CtxBound.bind (Γ := []) (vs := []) (b := b) hl hbs fun x _ _ => by
            simp [ibVarTy, lookup_var]
          rwa [List.append_nil, hap] at this)
        knownV_nil
        (fun y s hy w hw => by
          simp only [Option.map_some, Option.toList_some, List.lookup_cons, List.lookup_nil] at hy
          split at hy
          · next hy' =>
            cases hy
            rw [beq_iff_eq.mp hy'] at hw
            obtain ⟨v', h1, h2⟩ := lookup_param_at hnd hbs hkx
            cases hv.symm.trans h1
            cases hw.symm.trans h2
            exact ⟨le_refl _, fun h => by cases h⟩
          · cases hy)
      refine ⟨max m 0 + 1, r, ?_⟩
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      simp only [pFs] at hg
      have hn : ¬ (max m 0 + 1 ≤ 0) := by omega
      simp only [call, hn, hg, hbs, dite_false]
      exact eval_up hO (by omega) hm
  obtain ⟨v, hv⟩ : ∃ v, xs[k]? = some v := ⟨_, List.getElem?_eq_getElem (by
    rw [← tcvl_length hxs, erase_all_len, ← hl]; exact hk)⟩
  exact H _ [] [] p.2.1 xs tyAgree_nil (ebeqs_sound hθ) hxs ⟨v, hv, Nat.lt_succ_self _⟩

/-- The functions of `recCallees` have values at all arguments of their types, where those of `W` do. -/
theorem recCallees_ok [EvalAdmits (.admitted O P) P] [CollsOk (.admitted O P) O P] (hO : EvalOk O P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) : ∀ (n : Nat)
    {W : List (Callee × List Ty × List Ty)}, CallsV O P (fun T v => FoTy P T ∧ TCV O P T v) W →
    CallsV O P (fun T v => FoTy P T ∧ TCV O P T v) (recCallees (pFs P) (pCs P) (pSs P) GT n W)
  | 0, _, hW => hW
  | n + 1, W, hW => by
    unfold recCallees
    dsimp only
    split
    · exact hW
    · exact recCallees_ok hO hGT n (callsV_append hW (recStep_ok hO hW hGT))

end

end Inox.Joined
