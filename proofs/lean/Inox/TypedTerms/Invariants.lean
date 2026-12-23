/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Clauses
public import Inox.TypedTerms.Negation
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The invariant of a construction, from its fields

A term is of a datatype with an invariant where its fields are of their types and the invariant
holds of it. The predicates of the types are translated where the variables that they mention are of
their types, which the term isn't known to be before its invariant is known to hold. So the invariant
is read of the fields instead, which are: `atFields` puts variables of the names of the fields in the
place of their selections from the value, and decides which constructor it is of
(`feval_atFields`).

`invExpr` gives the predicate on the fields for the invariant function of a sort, and
`invariant_of_fields` proves that the invariant holds where the predicate does. An invariant that
uses the value itself, such as in a call that takes it, has none.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Semantics Inox.Lowered

/-- `e` is the variable `y`. -/
def isVar (y : Id) : Expr → Bool
  | .Variable x => decide (x = y)
  | _ => false

/-- `f` of both, where there are both. -/
def two (f : Expr → Expr → Expr) : Option Expr → Option Expr → Option Expr
  | some a, some b => some (f a b)
  | _, _ => none

mutual
/-- `e`, whose variables are `B` and the value `y` of the constructor `cn` with fields of the names
`ns`, with these names in the place of the selections of fields from `y`: none where it uses `y`
otherwise, or isn't made of the expressions below. -/
def atFields (cn y : Id) (ns : List Id) : List Id → Expr → Option Expr
  | B, .Variable x => if B.contains x then some (.Variable x) else none
  | _, .BooleanLiteral b => some (.BooleanLiteral b)
  | _, .IntegerLiteral i => some (.IntegerLiteral i)
  | _, .CharLiteral i => some (.CharLiteral i)
  | _, .UnitLiteral => some .UnitLiteral
  | _, .StringLiteral s => some (.StringLiteral s)
  | _, .BVLiteral s w x => some (.BVLiteral s w x)
  | _, .FractionLiteral n d => some (.FractionLiteral n d)
  | B, .ADTSelector e f =>
    if isVar y e then (if ns.contains f then some (.Variable f) else none)
    else (atFields cn y ns B e).map (.ADTSelector · f)
  | B, .IsConstructor e c =>
    if isVar y e then some (.BooleanLiteral (decide (c = cn)))
    else (atFields cn y ns B e).map (.IsConstructor · c)
  | B, .Let x v b =>
    if x = y ∨ ns.contains x = true then none else
    match atFields cn y ns B v, atFields cn y ns (x :: B) b with
    | some v', some b' => some (.Let x v' b')
    | _, _ => none
  | B, .Assume a b => two .Assume (atFields cn y ns B a) (atFields cn y ns B b)
  | B, .IfExpr c a b => match atFields cn y ns B c with
    | some (.BooleanLiteral true) => atFields cn y ns B a
    | some (.BooleanLiteral false) => atFields cn y ns B b
    | some c' => two (.IfExpr c') (atFields cn y ns B a) (atFields cn y ns B b)
    | none => none
  | B, .Implies a b => match atFields cn y ns B a with
    | some (.BooleanLiteral false) => some (.BooleanLiteral true)
    | a' => two .Implies a' (atFields cn y ns B b)
  | B, .Not a => (atFields cn y ns B a).map .Not
  | B, .UMinus a => (atFields cn y ns B a).map .UMinus
  | B, .And es => (atFieldsL cn y ns B es).map .And
  | B, .Or es => (atFieldsL cn y ns B es).map .Or
  | B, .FunctionInvocation g [] es => (atFieldsL cn y ns B es).map (.FunctionInvocation g [])
  | B, .Equals a b => two .Equals (atFields cn y ns B a) (atFields cn y ns B b)
  | B, .Plus a b => two .Plus (atFields cn y ns B a) (atFields cn y ns B b)
  | B, .Minus a b => two .Minus (atFields cn y ns B a) (atFields cn y ns B b)
  | B, .Times a b => two .Times (atFields cn y ns B a) (atFields cn y ns B b)
  | B, .Division a b => two .Division (atFields cn y ns B a) (atFields cn y ns B b)
  | B, .Remainder a b => two .Remainder (atFields cn y ns B a) (atFields cn y ns B b)
  | B, .Modulo a b => two .Modulo (atFields cn y ns B a) (atFields cn y ns B b)
  | B, .LessThan a b => two .LessThan (atFields cn y ns B a) (atFields cn y ns B b)
  | B, .GreaterThan a b => two .GreaterThan (atFields cn y ns B a) (atFields cn y ns B b)
  | B, .LessEquals a b => two .LessEquals (atFields cn y ns B a) (atFields cn y ns B b)
  | B, .GreaterEquals a b => two .GreaterEquals (atFields cn y ns B a) (atFields cn y ns B b)
  | _, _ => none
/-- `atFields` of each expression. -/
def atFieldsL (cn y : Id) (ns : List Id) : List Id → List Expr → Option (List Expr)
  | _, [] => some []
  | B, e :: es => match atFields cn y ns B e, atFieldsL cn y ns B es with
    | some e', some es' => some (e' :: es')
    | _, _ => none
end

section
variable {A : Asm} {G : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
  {cn y : Id} {ns : List Id} {n : Int}

/-- `E1` has the value of the constructor `cn` with the fields `vs` for `y`, and `E2` has these fields
for the names `ns`; both have the same values for the variables `B`. -/
structure AtRel (cs : List Constructor) (cn y : Id) (ns B : List Id) (E1 E2 : Env) : Prop where
  val : ∃ tps vs c0 s0 fields, lookup_var (env_vars E1) y = .Ok (.ADTV cn tps vs) ∧
    lookup_ctor cs cn = .Ok (.Constructor c0 s0 fields) ∧
      ∀ f ∈ ns, lookup_var (env_vars E2) f = select_field fields vs f
  same : ∀ x ∈ B, lookup_var (env_vars E1) x = lookup_var (env_vars E2) x

theorem env_vars_bind (E : Env) (x : Id) (v : Value) :
    env_vars (env_bind E x v) = .Binding x v :: env_vars E := by cases E; rfl

theorem AtRel.bind {B : List Id} {E1 E2 : Env} (h : AtRel cs cn y ns B E1 E2) {x : Id}
    (hy : x ≠ y) (hn : x ∉ ns) (v : Value) :
    AtRel cs cn y ns (x :: B) (env_bind E1 x v) (env_bind E2 x v) := by
  obtain ⟨⟨tps, vs, c0, s0, fields, h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨tps, vs, c0, s0, fields, ?_, h2, fun f hf => ?_⟩, fun z hz => ?_⟩
  · rw [env_vars_bind, lookup_var, dite_eq_right_of_eq_false (eq_false (Ne.symm hy))]; exact h1
  · have : f ≠ x := fun e => hn (e ▸ hf)
    rw [env_vars_bind, lookup_var, dite_eq_right_of_eq_false (eq_false this)]; exact h3 f hf
  · simp only [env_vars_bind, lookup_var]
    by_cases hzx : z = x
    · simp [hzx]
    · simp only [hzx, ↓reduceDIte]
      exact h4 z ((List.mem_cons.mp hz).resolve_left hzx)

theorem two_some {f : Expr → Expr → Expr} {a b : Option Expr} {e : Expr} (h : two f a b = some e) :
    ∃ a' b', a = some a' ∧ b = some b' ∧ f a' b' = e := by
  unfold two at h
  split at h
  · exact ⟨_, _, rfl, rfl, by simpa using h⟩
  · cases h

theorem isVar_eq {e : Expr} (h : isVar y e = true) : e = .Variable y := by
  unfold isVar at h
  split at h
  · exact congrArg _ (of_decide_eq_true h)
  · cases h

theorem boolA_congr {P : Program} {E1 E2 : Env} {a b : Expr}
    (h : fevalA A G O P n E1 a = fevalA A G O P n E2 b) :
    feval_boolA A G O P n E1 a = feval_boolA A G O P n E2 b := by
  rw [feval_boolA, feval_boolA, h]

/-- Calls of functions without type parameters read no types. -/
theorem fcallA_nil {P : Program} {f : Id} (t1 t2 : List TypeBinding) (vs : List Value) :
    fcallA A G O P n f [] t1 vs = fcallA A G O P n f [] t2 vs := by
  have : ∀ (xs : List Id) (t : List TypeBinding), bind_types xs [] t = [] := fun xs t => by
    cases xs <;> rfl
  rw [fcallA, fcallA]
  simp only [this]

mutual
/-- `atFields` keeps the value of an expression. -/
theorem feval_atFields : ∀ {e e' : Expr} {B : List Id} {E1 E2 : Env},
    atFields cn y ns B e = some e' → AtRel cs cn y ns B E1 E2 →
    fevalA A G O (.Program fs cs ss is fe ft) n E1 e =
      fevalA A G O (.Program fs cs ss is fe ft) n E2 e'
  | .Variable x, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    split at h <;> cases h
    next hx => simp only [fevalA]; exact hE.same x (by simpa using hx)
  | .BooleanLiteral _, e', B, E1, E2, h, hE | .IntegerLiteral _, e', B, E1, E2, h, hE
  | .CharLiteral _, e', B, E1, E2, h, hE | .UnitLiteral, e', B, E1, E2, h, hE
  | .StringLiteral _, e', B, E1, E2, h, hE | .BVLiteral _ _ _, e', B, E1, E2, h, hE
  | .FractionLiteral _ _, e', B, E1, E2, h, hE => by
    simp only [atFields, Option.some.injEq] at h
    subst h; simp only [fevalA]
  | .ADTSelector e f, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    split at h
    · next hv =>
      obtain rfl := isVar_eq hv
      split at h <;> cases h
      next hf =>
      obtain ⟨tps, vs, c0, s0, fields, h1, h2, h3⟩ := hE.val
      simp only [fevalA, h1, h2, h3 f (by simpa using hf)]
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, feval_atFields ha hE]
  | .IsConstructor e c, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    split at h
    · next hv =>
      obtain rfl := isVar_eq hv
      cases h
      obtain ⟨tps, vs, c0, s0, fields, h1, -⟩ := hE.val
      simp only [fevalA, h1]
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [fevalA, feval_atFields ha hE]
  | .Let x v b, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    split at h
    · cases h
    next hx =>
    simp only [not_or, Bool.not_eq_true] at hx
    split at h <;> cases h
    next v' b' hv hb =>
    simp only [fevalA, feval_atFields hv hE]
    split
    · exact feval_atFields hb (hE.bind hx.1 (by simpa using hx.2) _)
    · rfl
    · rfl
  | .Assume a b, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some h
    simp only [fevalA, boolA_congr (feval_atFields ha hE), feval_atFields hb hE]
  | .IfExpr c a b, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    split at h
    · next hc =>
      simp only [fevalA, boolA_congr (feval_atFields hc hE), feval_atFields h hE, feval_boolA,
        ↓reduceDIte]
    · next hc =>
      simp only [fevalA, boolA_congr (feval_atFields hc hE), feval_atFields h hE, feval_boolA,
        Bool.false_eq_true, ↓reduceDIte]
    · next c' _ _ hc =>
      obtain ⟨a', b', ha, hb, rfl⟩ := two_some h
      simp only [fevalA, boolA_congr (feval_atFields hc hE), feval_atFields ha hE,
        feval_atFields hb hE]
    · cases h
  | .Implies a b, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    split at h
    · next ha =>
      cases h
      simp only [fevalA, boolA_congr (feval_atFields ha hE), feval_boolA, Bool.false_eq_true,
        ↓reduceDIte]
    · obtain ⟨a', b', ha, hb, rfl⟩ := two_some h
      simp only [fevalA, boolA_congr (feval_atFields ha hE), boolA_congr (feval_atFields hb hE)]
  | .Not a, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [fevalA, boolA_congr (feval_atFields ha hE)]
  | .UMinus a, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [fevalA, feval_atFields ha hE]
  | .And es, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    obtain ⟨es', hs, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [fevalA, (feval_atFieldsL hs hE).2.1]
  | .Or es, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    obtain ⟨es', hs, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [fevalA, (feval_atFieldsL hs hE).2.2]
  | .FunctionInvocation g [] es, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    obtain ⟨es', hs, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [fevalA, (feval_atFieldsL hs hE).1, fcallA_nil (env_types E1) (env_types E2)]
  | .Equals a b, e', B, E1, E2, h, hE | .Plus a b, e', B, E1, E2, h, hE
  | .Minus a b, e', B, E1, E2, h, hE | .Times a b, e', B, E1, E2, h, hE
  | .Division a b, e', B, E1, E2, h, hE | .Remainder a b, e', B, E1, E2, h, hE
  | .Modulo a b, e', B, E1, E2, h, hE | .LessThan a b, e', B, E1, E2, h, hE
  | .GreaterThan a b, e', B, E1, E2, h, hE | .LessEquals a b, e', B, E1, E2, h, hE
  | .GreaterEquals a b, e', B, E1, E2, h, hE => by
    simp only [atFields] at h
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some h
    simp only [fevalA, feval_atFields ha hE, feval_atFields hb hE]
/-- `atFieldsL` keeps the values of the expressions. -/
theorem feval_atFieldsL : ∀ {es es' : List Expr} {B : List Id} {E1 E2 : Env},
    atFieldsL cn y ns B es = some es' → AtRel cs cn y ns B E1 E2 →
    feval_listA A G O (.Program fs cs ss is fe ft) n E1 es =
        feval_listA A G O (.Program fs cs ss is fe ft) n E2 es' ∧
      feval_andA A G O (.Program fs cs ss is fe ft) n E1 es =
        feval_andA A G O (.Program fs cs ss is fe ft) n E2 es' ∧
      feval_orA A G O (.Program fs cs ss is fe ft) n E1 es =
        feval_orA A G O (.Program fs cs ss is fe ft) n E2 es'
  | [], es', B, E1, E2, h, hE => by
    simp only [atFieldsL, Option.some.injEq] at h
    subst h; simp only [feval_listA, feval_andA, feval_orA, and_self]
  | e :: es, es', B, E1, E2, h, hE => by
    simp only [atFieldsL] at h
    split at h <;> cases h
    next e1 es1 he hes =>
    have h1 := feval_atFields he hE
    obtain ⟨h2, h3, h4⟩ := feval_atFieldsL hes hE
    refine ⟨?_, ?_, ?_⟩
    · simp only [feval_listA, h1, h2]
    · simp only [feval_andA, boolA_congr h1, h3]
    · simp only [feval_orA, boolA_congr h1, h4]
end

end

/-! ## The predicate of an invariant -/

/-- The predicate on the fields `ps` of the constructor `cn` for the invariant function `f`. -/
def invExpr (fs : List FunDef) (f cn : Id) (ps : List Param) : Option Expr :=
  match lookup_fun fs f with
  | .Ok (.FunDef _ _ [y] _ _ body) =>
    if (param_ids ps).Nodup then atFields cn y (param_ids ps) [] body else none
  | _ => none

/-- The bindings of the parameters `ps` to the values `vs`, the last one first, then `bs`. -/
def fieldBinds : List Binding → List Param → List Value → List Binding
  | bs, .Param x _ :: ps, v :: vs => fieldBinds (.Binding x v :: bs) ps vs
  | bs, _, _ => bs

/-- The variables of the parameters `ps`, of the kinds `ks` and of the types `As` of the query, whose
terms are `sel j`, `sel (j + 1)`, …, the last one first, then `ctx`. -/
def fieldCtx (sel : Nat → SmtTerm) : List CVar → Nat → List LK → List Param → List Ty → List CVar
  | ctx, j, k :: ks, .Param x T :: ps, A :: As =>
    fieldCtx sel (⟨x, k, T, A, sel j⟩ :: ctx) (j + 1) ks ps As
  | ctx, _, _, _, _ => ctx

theorem lookup_fieldBinds_out {f : Id} : ∀ {ps : List Param} {vs : List Value} {bs : List Binding},
    f ∉ param_ids ps → lookup_var (fieldBinds bs ps vs) f = lookup_var bs f
  | [], _, _, _ => by simp only [fieldBinds]
  | .Param _ _ :: _, [], _, _ => by simp only [fieldBinds]
  | .Param x T :: ps, v :: vs, bs, h => by
    simp only [param_ids, List.mem_cons, not_or] at h
    rw [fieldBinds, lookup_fieldBinds_out h.2, lookup_var,
      dite_eq_right_of_eq_false (eq_false h.1)]

theorem lookup_fieldBinds {f : Id} : ∀ {ps : List Param} {vs : List Value} {bs : List Binding},
    (param_ids ps).Nodup → ps.length = vs.length → f ∈ param_ids ps →
    lookup_var (fieldBinds bs ps vs) f = select_field ps vs f
  | [], _, _, _, _, h => by simp [param_ids] at h
  | .Param _ _ :: _, [], _, _, h, _ => by simp at h
  | .Param x T :: ps, v :: vs, bs, hn, hl, h => by
    simp only [param_ids, List.nodup_cons] at hn
    rw [fieldBinds, select_field]
    by_cases hx : x = f
    · subst hx
      simp [lookup_fieldBinds_out hn.1, lookup_var]
    · simp only [param_ids, List.mem_cons, Ne.symm hx, false_or] at h
      simp only [hx, ↓reduceDIte]
      exact lookup_fieldBinds hn.2 (by simpa using hl) h

section Sound
variable {O : Oracle}

theorem paramsTyped_length {P : Program} : ∀ {ps : List Param} {vs : List Value} {E : Env},
    ParamsTyped O P E vs ps → ps.length = vs.length
  | [], [], _, _ => rfl
  | .Param _ _ :: _, _ :: _, _, h => congrArg (· + 1) (paramsTyped_length h.2)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [ParamsTyped] at h

/-- The fields of a construction are the values of the variables of `fieldCtx`. -/
theorem ctxOk_fields [Bridge.FunTyping] [Bridge.FunCodes] {D : List Bridge.Data} {P : Program}
    {K : CMap} {C : Codes} {CT : DCodes} {M : SmtModel} {sel : Nat → SmtTerm}
    {tenv : List TypeBinding} :
    ∀ {ks : List LK} {ps : List Param} {As : List Ty} {ctx : List CVar} {bs : List Binding} {j : Nat}
      {vs ws : List Value}, CtxOk D O P K C CT M tenv ctx bs →
      ParamsTyped O P (.Env tenv bs) vs ps → VKs K C ks vs ws → VKs K C ks vs ws CT →
      List.Forall₂ (Bridge.HasV D) ws As →
      (∀ i w, ws[i]? = some w → __smtx_model_eval M (sel (j + i)) = Bridge.trV D w) →
      CtxOk D O P K C CT M tenv (fieldCtx sel ctx j ks ps As) (fieldBinds bs ps vs)
  | [], [], _, _, _, _, [], _, hc, _, _, _, _, _ => by simpa only [fieldCtx, fieldBinds] using hc
  | k :: ks, .Param x T :: ps, A :: As, ctx, bs, j, v :: vs, w :: ws, hc, hp, hk, hkc, .cons hA hAs,
      hs => by
    rw [fieldCtx, fieldBinds]
    refine ctxOk_fields (j := j + 1) ⟨rfl, ⟨w, hs 0 w rfl, hA, ⟨hp.1, hk.1⟩, hkc.1⟩, hc⟩ hp.2 hk.2 hkc.2
      hAs fun i w' hi => ?_
    rw [show j + 1 + i = j + (i + 1) by omega]
    exact hs (i + 1) w' (by simpa using hi)
  | [], _ :: _, _, _, _, _, [], _, _, h, _, _, _, _ | _ :: _, [], _, _, _, _, _ :: _, _, _, h, _, _, _, _
  | [], [], _, _, _, _, _ :: _, _, _, h, _, _, _, _ => by simp [ParamsTyped] at h
  | [], _ :: _, _, _, _, _, _ :: _, _, _, _, h, _, _, _ | _ :: _, _, _, _, _, _, [], _, _, _, h, _, _, _
  | _ :: _, _, _, _, _, _, _ :: _, [], _, _, h, _, _, _ => by simp [VKs] at h
  | _ :: _, _ :: _, [], _, _, _, _ :: _, _ :: _, _, _, _, _, h, _ => by cases h

/-- The invariant of a value holds where the predicate on its fields does. -/
theorem invariant_of_fields (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {fs : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality}
    {ft : FunctionTypes} {f cn c1 s1 : Id} {ps : List Param} {p : Expr}
    (hp : invExpr fs f cn ps = some p) (hc : lookup_ctor cs cn = .Ok (.Constructor c1 s1 ps))
    {vs : List Value} (hl : ps.length = vs.length) {tenv tenv' : List TypeBinding} {bs : List Binding}
    (h : Evs O (.Program fs cs ss is fe ft) (.Env tenv' (fieldBinds bs ps vs)) p (.BoolV true))
    (args tps : List Ty) :
    O.invariant_holds (.Program fs cs ss is fe ft) f args tenv (.ADTV cn tps vs) = true := by
  unfold invExpr at hp
  split at hp
  swap
  · cases hp
  next f1 tparams y _ _ body hf =>
  split at hp
  swap
  · cases hp
  next hn =>
  obtain ⟨n, h⟩ := h
  have hv : feval noGraph O (.Program fs cs ss is fe ft) (max n 0)
      (.Env (bind_types tparams args tenv) [.Binding y (.ADTV cn tps vs)]) body =
      .Ok (.BoolV true) := by
    refine Eq.trans (feval_atFields hp ⟨⟨tps, vs, c1, s1, ps, ?_, hc, fun g hg => ?_⟩, fun x hx => ?_⟩)
      (evs_mono hO (Int.le_max_left n 0) h)
    · simp [env_vars, lookup_var]
    · exact lookup_fieldBinds hn hl hg
    · cases hx
  have hcall : feval noGraph O (.Program fs cs ss is fe ft) (max n 0 + 1)
      (.Env tenv [.Binding "inv" (.ADTV cn tps vs)])
      (.FunctionInvocation f args [.Variable "inv"]) = .Ok (.BoolV true) := by
    have h0 : ¬ max n 0 + 1 ≤ 0 := by omega
    show fevalA _ _ _ _ _ _ _ = _
    simp only [fevalA, feval_listA, env_vars, env_types, lookup_var, ↓reduceDIte, fcallA, h0, hf,
      bind_all]
    rw [show max n 0 + 1 - 1 = max n 0 by omega]
    exact hv
  have hh := holds_of_feval hO hTW hcall
  exact hTW.answer_of_step (q := .invariant_holds _ _ _ _ _) fun qa hqa => by
    obtain ⟨E, hE, _, hs⟩ := (hTW.true_detC (.holds _ _ _) (by simp [Question.IsExt]) hh).unfold
    have hi := hs qa hqa.1 fun r γ e => hqa.2 r γ (hE r γ e)
    simp only [Oracle.rhsWith, decide_eq_true_eq] at hi ⊢
    obtain ⟨fuel, r, hr⟩ := hi
    exact ⟨fuel, r, by simpa [eval_with, eval_list_with, lookup_var, env_vars, env_types] using hr⟩

end Sound

end Inox.TypedTerms
