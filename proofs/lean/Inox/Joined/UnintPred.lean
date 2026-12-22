/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.TotalCalls

/-!
# Predicates that call uninterpreted functions, under total functions

`Inox.TypedTerms.build` concludes that a term is of a refinement where the predicate holds, from the
negations of the predicate (`Inox.TypedTerms.negs`), which it only has for predicates that call no
uninterpreted functions: such a call may have no value, and then neither the predicate nor its
negation holds. Where the functions of the input are total, these calls have values at arguments of
the types of their parameters (`unint_total`), and so have the expressions of integers and Booleans
over them (`kindU`, `kindU_ok`). `buildU` is `build` with the refinements by such predicates, and
`typsU` has the clauses that conclude the typings of the query from it.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-! ## The values of the calls -/

section Values
variable {O : Oracle}

/-- An application that has a value in the semantics has one in the evaluator of the proofs. -/
theorem fapply_of_apply (hO : O.Sound) (hRsp : O.Respects) {P PW : Program} (hTW : O.TypingWF PW)
    (hTP : O.TypingWF P) {n : Int} {f : Value} {vs : List Value} {a : Value}
    (ha : apply O P true n f vs = .Ok a) : ∃ m q, fapply noGraph O P m f vs = .Ok q := by
  let ids := param_ids (fnParams vs.length)
  have hnd : ids.Nodup := fnParams_nodup _
  obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ids) (vs := vs) (fnParams_length _)
  let env : Env := .Env [] (.Binding "f" f :: bs)
  let e : Expr := .Let "y" (.Application (.Variable "f") (ids.map .Variable)) (.BooleanLiteral true)
  have hlist : List.Forall₂ (fun x v => lookup_var (env_vars env) x = .Ok v) ids vs :=
    forall2_imp_mem (bind_lookups hnd hbs) fun x _ hx h => by
      simpa [env, env_vars, lookup_var, fnParams_ne hx, Ne.symm (fnParams_ne hx).1] using h
  have hev : eval O P true n env e = .Ok (.BoolV true) := by
    have hl : eval_list O P true n env (ids.map .Variable) = .Ok vs := eval_list_vars hlist
    simp only [e, env, eval, env_vars, lookup_var, dite_true]
    simp only [env] at hl
    rw [hl]
    simp only [ha]
  obtain ⟨m, hm⟩ := ftruth_of_holds hO hRsp hTW (hTP.holds_of_eval_true hO hev)
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by rfl)] at hm
  simp only [e] at hm
  rw [fevalA] at hm
  split at hm
  · next q hq =>
    rw [fevalA, fevalA] at hq
    simp only [env, env_vars, lookup_var, dite_true] at hq
    have hl := Inox.Lowered.feval_list_vars (G := noGraph) (O := O) (P := P) (n := m) hlist
    simp only [env] at hl
    simp only [hl] at hq
    exact ⟨m, q, hq⟩
  · simp [Inox.FMono.leafT] at hm
  · simp [Inox.FMono.leafT] at hm

/-- The values of a kind are of the type that it is the kind of. -/
theorem has_type_of_sk (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program} {env : Env}
    {T : Ty} {k : SK} {v : Value} (hT : skOf T = some k) (hv : k.has v) :
    O.has_type P env v T = true := by
  cases T <;> simp only [skOf, reduceCtorEq, Option.some.injEq] at hT <;> subst hT <;>
    obtain ⟨_, rfl⟩ := hv <;> exact (has_type_prim hO hTW (by simp)).mpr rfl

theorem paramsTyped_of_sk (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program} :
    ∀ {ps : List Param} {ks : List SK} {vs : List Value} {env : Env},
      (param_types ps).map skOf = ks.map some → SK.hasL ks vs → ParamsTyped O P env vs ps
  | [], [], [], _, _, _ => trivial
  | [], [], _ :: _, _, _, h => h.elim
  | [], _ :: _, _, _, h, _ => by simp [param_types] at h
  | .Param _ _ :: _, [], _, _, h, _ => by simp [param_types] at h
  | .Param x T :: ps, k :: ks, [], _, _, h => h.elim
  | .Param x T :: ps, k :: ks, v :: vs, env, h, hv => by
    simp only [param_types, List.map_cons, List.cons.injEq] at h
    exact ⟨has_type_of_sk hO hTW h.1 hv.1, paramsTyped_of_sk hO hTW h.2 hv.2⟩

/-- The kind of the values of the calls of the uninterpreted function `f` of the input at arguments
of the kinds `ks`, where the functions of the input are total. -/
def unintK (R : InputRead) (f : Id) (ks : List SK) : Option SK :=
  if R.total then
    match R.unintTys.find? fun p => decide (p.1 = f) && p.2.1.isEmpty with
    | some (_, _, T) => match fnParts T with
      | some (ps, U, _) => if (param_types ps).map skOf = ks.map some then tyK 32 [] U else none
      | none => none
    | none => none
  else none

/-- The calls of an uninterpreted function have values of the kind of `unintK`. -/
theorem unint_total (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {f : Id} {ks : List SK} {k : SK} (h : unintK R f ks = some k)
    {vs : List Value} (hvs : SK.hasL ks vs) :
    ∃ n v, unintEval O R.program n f vs = .Ok v ∧ k.has v := by
  unfold unintK at h
  split at h
  swap
  · cases h
  next htot =>
  split at h
  swap
  · cases h
  next f' tps T hfd =>
  split at h
  swap
  · cases h
  next ps U dep hparts =>
  split at h
  swap
  · cases h
  next hks =>
  have hc := List.find?_some hfd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
  obtain ⟨rfl, rfl⟩ := hc
  have hmem := List.mem_of_find?_eq_some hfd
  obtain ⟨ps0, b0, hi0⟩ := hit.1 _ _ hmem
  obtain ⟨i, hl⟩ : ∃ i, lookup_interpretation R.interps f' [] = .Ok i := by
    clear hfd hmem
    generalize R.interps = is at hi0
    induction is with
    | nil => cases hi0
    | cons j is ih =>
      cases j with
      | Interpretation g us ps1 b1 =>
        rw [lookup_interpretation]
        split
        · exact ⟨_, rfl⟩
        · next hne =>
          refine ih ((List.mem_cons.mp hi0).resolve_left fun he => hne ?_)
          cases he
          exact ⟨rfl, rfl⟩
  obtain ⟨hi, ps', b, rfl⟩ := lookup_interpretation_mem hl
  have ht := (hit.2 _ _ _ hmem [] ps' b hi rfl).2.1
  simp only [List.zip_nil_left, tyAt_nil] at ht
  have hpt : ParamsTyped O R.program (.Env [] []) vs ps := paramsTyped_of_sk hO hTW hks hvs
  obtain ⟨n, a, ha⟩ := has_of_parts hO hTW ⟨_, _, _, _, _, by
    rw [InputRead.program, htot]; rfl⟩ hparts ht hpt
  obtain ⟨m, q, hq⟩ := fapply_of_apply hO hRsp hTW hTW ha
  have hqT := has_type_result hO hTW hparts ht hpt (Inox.Truth.fapply_sound_guarded hO hTW hq)
  refine ⟨m, q, ?_, tyK_has hO hTW h hqT⟩
  have hpos : ¬ m ≤ 0 := by
    intro h0
    simp only [interpClosure] at hq
    rw [fapplyA] at hq
    simp [h0] at hq
  unfold unintEval
  simp only [hpos, ite_false, InputRead.program, hl]
  simp only [interpClosure] at hq
  rw [fapplyA] at hq
  simp only [hpos, dite_false, param_ids_interpParams] at hq
  split at hq
  · next bs hbs => rw [hbs]; simpa only [append_env_nil, InputRead.program] using hq
  · cases hq
  · cases hq

/-- A call of an uninterpreted function has the same value with more fuel. -/
theorem unintEval_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) {f : Id}
    {vs : List Value} {v : Value} (h : unintEval O P n f vs = .Ok v) :
    unintEval O P m f vs = .Ok v := by
  unfold unintEval at h ⊢
  split at h
  · cases h
  next hn =>
  rw [ite_eq_right (show ¬ m ≤ 0 by omega)]
  cases P with
  | Program fs cs ss is fe ft =>
    simp only at h ⊢
    split at h
    · split at h
      · exact evs_mono hO (by omega) h
      · cases h
      · cases h
    · cases h
    · cases h

end Values

/-! ## The values of the predicates -/

/-- The kind of the values of `e`, where the variables have values of the kinds `Γ`: it has one, in
the program of the input `R`. The calls of uninterpreted functions have values where the functions are
total, and the functions of `fk` everywhere. -/
def kindU (R : InputRead) (fk : GFK) : Nat → List (Id × SK) → Expr → Option SK
  | 0, _, _ => none
  | n + 1, Γ, e =>
    let is := fun k a => decide (kindU R fk n Γ a = some k)
    let all := fun k k' (es : List Expr) => if es.all (is k) then some k' else none
    match tk false fk Γ e with
    | some (k, _) => some k
    | none => match e with
      | .Not a => all .bool .bool [a]
      | .And es | .Or es => all .bool .bool es
      | .Implies a b => all .bool .bool [a, b]
      | .Equals a b => match kindU R fk n Γ a with
        | some k => all k .bool [a, b]
        | none => none
      | .IfExpr c a b => match kindU R fk n Γ a with
        | some k => if is .bool c then all k k [a, b] else none
        | none => none
      | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b => all .int .bool [a, b]
      | .Plus a b | .Minus a b | .Times a b => all .int .int [a, b]
      | .Let x v b => match kindU R fk n Γ v with
        | some k => kindU R fk n ((x, k) :: Γ) b
        | none => none
      | .UninterpretedCall f [] args => match allSome (fun a => (kindU R fk n Γ a).map ([·])) args with
        | some ks => unintK R f ks
        | none => none
      | .FunctionInvocation f [] args => match lookup_fun R.funs f,
            allSome (fun a => (kindU R fk n Γ a).map ([·])) args with
        | .Ok (.FunDef _ [] params _ _ body), some ks =>
          if params.length = ks.length then kindU R fk n (params.zip ks) body else none
        | _, _ => none
      | _ => none

section Preds
variable {O : Oracle}

theorem hasL_of_allSome {g : Expr → Option SK} {Q : Expr → Value → Prop} : ∀ {es : List Expr}
    {ks : List SK}, allSome (fun a => (g a).map ([·])) es = some ks →
    (∀ a k, g a = some k → ∃ v, Q a v ∧ k.has v) → ∃ vs, List.Forall₂ Q es vs ∧ SK.hasL ks vs
  | [], ks, h, _ => by simp only [allSome, Option.some.injEq] at h; subst h; exact ⟨[], .nil, trivial⟩
  | a :: es, ks, h, hg => by
    unfold allSome at h
    split at h
    · next l l' h1 h2 =>
      cases h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h1
      obtain ⟨v, hv, hkv⟩ := hg a k hk
      obtain ⟨vs, hvs, hks⟩ := hasL_of_allSome h2 hg
      exact ⟨v :: vs, .cons hv hvs, hkv, hks⟩
    · cases h

/-- The arguments of a call have values with the same fuel. -/
theorem evs_list (hO : O.Sound) {P : Program} {env : Env} : ∀ {as : List Expr} {vs : List Value},
    List.Forall₂ (Evs O P env) as vs →
      ∃ n, ∀ m, n ≤ m → feval_listA (asmC noGraph O P) noGraph O P m env as = .Ok vs
  | [], _, .nil => ⟨0, fun _ _ => by rw [feval_listA]⟩
  | a :: as, v :: vs, .cons ⟨n1, h1⟩ hs => by
    obtain ⟨n2, h2⟩ := evs_list hO hs
    refine ⟨max n1 n2, fun m hm => ?_⟩
    have h1' : fevalA (asmC noGraph O P) noGraph O P m env a = .Ok v :=
      evs_mono hO (Int.le_trans (Int.le_max_left n1 n2) hm) h1
    rw [feval_listA, h1', h2 m (Int.le_trans (Int.le_max_right n1 n2) hm)]

/-- An operator whose operands `a` and `b` have the values `va` and `vb`. -/
theorem evs_op2 (hO : O.Sound) {P : Program} {env : Env} {a b e : Expr} {va vb v : Value}
    (ha : Evs O P env a va) (hb : Evs O P env b vb)
    (h : ∀ n, feval noGraph O P n env a = .Ok va → feval noGraph O P n env b = .Ok vb →
      feval noGraph O P n env e = .Ok v) : Evs O P env e v := by
  obtain ⟨n1, h1⟩ := ha
  obtain ⟨n2, h2⟩ := hb
  exact ⟨max n1 n2, h _ (evs_mono hO (Int.le_max_left n1 n2) h1)
    (evs_mono hO (Int.le_max_right n1 n2) h2)⟩

theorem evs_or (hO : O.Sound) {P : Program} {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ b, Evs O P env e (.BoolV b)) → ∃ b, Evs O P env (.Or es) (.BoolV b)
  | [], _ => ⟨false, 0, by show fevalA _ _ _ _ _ _ _ = _; rw [fevalA, feval_orA]⟩
  | e :: es, h => by
    obtain ⟨b, h1⟩ := h e List.mem_cons_self
    obtain ⟨c, h2⟩ := evs_or hO fun e he => h e (List.mem_cons_of_mem _ he)
    refine ⟨b || c, evs_op2 hO h1 h2 fun n h1 h2 => ?_⟩
    replace h2 : fevalA (asmC noGraph O P) noGraph O P n env (.Or es) = _ := h2
    rw [fevalA] at h2
    show fevalA _ _ _ _ _ _ _ = _
    rw [fevalA, feval_orA, boolA_ok h1]
    cases b
    · simpa using h2
    · simp

theorem evs_ands (hO : O.Sound) {P : Program} {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ b, Evs O P env e (.BoolV b)) → ∃ b, Evs O P env (.And es) (.BoolV b)
  | [], _ => ⟨true, 0, by show fevalA _ _ _ _ _ _ _ = _; rw [fevalA, feval_andA]⟩
  | e :: es, h => by
    obtain ⟨b, h1⟩ := h e List.mem_cons_self
    obtain ⟨c, h2⟩ := evs_ands hO fun e he => h e (List.mem_cons_of_mem _ he)
    refine ⟨b && c, evs_op2 hO h1 h2 fun n h1 h2 => ?_⟩
    replace h2 : fevalA (asmC noGraph O P) noGraph O P n env (.And es) = _ := h2
    rw [fevalA] at h2
    show fevalA _ _ _ _ _ _ _ = _
    rw [fevalA, feval_andA, boolA_ok h1]
    cases b
    · simp
    · simpa using h2

/-- An expression has a value of the kind of `kindU`. -/
theorem kindU_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {fk : GFK} (hfk : fkOk false R.program fk = true) :
    ∀ (n : Nat) {Γ : List (Id × SK)} {e : Expr} {k : SK} {env : Env}, kindU R fk n Γ e = some k →
      EnvK Γ env → ∃ v, Evs O R.program env e v ∧ k.has v
  | 0, _, _, _, _, h, _ => by cases h
  | n + 1, Γ, e, k, env, h, hE => by
    have ih := fun {Γ e k env} => kindU_ok hO hRsp hTW hit hfk n (Γ := Γ) (e := e) (k := k) (env := env)
    have hb : ∀ {a}, kindU R fk n Γ a = some .bool → ∃ b, Evs O R.program env a (.BoolV b) := by
      intro a ha
      obtain ⟨_, hv, b, rfl⟩ := ih ha hE
      exact ⟨b, hv⟩
    have hi : ∀ {a}, kindU R fk n Γ a = some .int → ∃ i, Evs O R.program env a (.IntV i) := by
      intro a ha
      obtain ⟨_, hv, b, rfl⟩ := ih ha hE
      exact ⟨b, hv⟩
    unfold kindU at h
    simp only at h
    split at h
    · next m hk =>
      cases h
      obtain ⟨v, hv, hkv⟩ := tk_total hO hfk hk hE
      exact ⟨v, ⟨_, hv⟩, hkv⟩
    have hall : ∀ {es : List Expr} {k1 k2 : SK}, (if es.all (fun a => decide (kindU R fk n Γ a = some k1)) then
        some k2 else none) = some k → k2 = k ∧ ∀ a ∈ es, kindU R fk n Γ a = some k1 := by
      intro es k1 k2 h
      split at h
      · next hes => cases h; exact ⟨rfl, fun a ha => by simpa using List.all_eq_true.mp hes a ha⟩
      · cases h
    have hall2 : ∀ {a b : Expr} {k1 k2 : SK}, (if [a, b].all (fun a => decide (kindU R fk n Γ a = some k1)) then
        some k2 else none) = some k → k2 = k ∧ kindU R fk n Γ a = some k1 ∧
          kindU R fk n Γ b = some k1 := fun h =>
      ⟨(hall h).1, (hall h).2 _ (by simp), (hall h).2 _ (by simp)⟩
    have hint : ∀ {a b e : Expr} {k2 : SK} (f : Int → Int → Value), (∀ i j, k2.has (f i j)) →
        (∀ i j n, feval noGraph O R.program n env a = .Ok (.IntV i) →
          feval noGraph O R.program n env b = .Ok (.IntV j) →
          feval noGraph O R.program n env e = .Ok (f i j)) →
        (if [a, b].all (fun a => decide (kindU R fk n Γ a = some SK.int)) then some k2 else none) = some k →
        ∃ v, Evs O R.program env e v ∧ k.has v := by
      intro a b e k2 f hf he h
      obtain ⟨rfl, ha, hb⟩ := hall2 h
      obtain ⟨i, hi1⟩ := hi ha
      obtain ⟨j, hj⟩ := hi hb
      exact ⟨_, evs_op2 hO hi1 hj fun n => he i j n, hf i j⟩
    split at h
    · obtain ⟨rfl, ha⟩ := hall h
      obtain ⟨b, hv⟩ := hb (ha _ (List.mem_singleton_self _))
      exact ⟨_, evs_not hv, _, rfl⟩
    · obtain ⟨rfl, ha⟩ := hall h
      obtain ⟨b, hv⟩ := evs_ands hO fun a hm => hb (ha a hm)
      exact ⟨_, hv, _, rfl⟩
    · obtain ⟨rfl, ha⟩ := hall h
      obtain ⟨b, hv⟩ := evs_or hO fun a hm => hb (ha a hm)
      exact ⟨_, hv, _, rfl⟩
    · obtain ⟨rfl, h1, h2⟩ := hall2 h
      obtain ⟨a, ha⟩ := hb h1
      obtain ⟨b, hb⟩ := hb h2
      refine ⟨.BoolV (!a || b), evs_op2 hO ha hb fun n ha hb => ?_, _, rfl⟩
      show fevalA _ _ _ _ _ _ _ = _
      rw [fevalA, boolA_ok ha, boolA_ok hb]
      cases a <;> simp
    · split at h
      · next k1 _ =>
        obtain ⟨rfl, h1, h2⟩ := hall2 h
        obtain ⟨va, ha, hka⟩ := ih h1 hE
        obtain ⟨vb, hb, hkb⟩ := ih h2 hE
        cases k1 <;> obtain ⟨i, rfl⟩ := hka <;> obtain ⟨j, rfl⟩ := hkb
        all_goals
          refine ⟨.BoolV (decide (i = j)), evs_op2 hO ha hb fun n ha hb => ?_, _, rfl⟩
          show fevalA _ _ _ _ _ _ _ = _
          rw [fevalA, show fevalA _ _ _ _ _ _ _ = _ from ha, show fevalA _ _ _ _ _ _ _ = _ from hb]
          simp [hO.value_eq]
      · cases h
    · split at h
      · next k1 _ =>
        split at h
        · next hc =>
          simp only [decide_eq_true_eq] at hc
          obtain ⟨rfl, h1, h2⟩ := hall2 h
          obtain ⟨c, hc⟩ := hb hc
          obtain ⟨va, ha, hka⟩ := ih h1 hE
          obtain ⟨vb, hb, hkb⟩ := ih h2 hE
          cases c
          · refine ⟨vb, evs_op2 hO hc hb fun n hc hb => ?_, hkb⟩
            show fevalA _ _ _ _ _ _ _ = _
            rw [fevalA, boolA_ok hc]
            simpa using hb
          · refine ⟨va, evs_op2 hO hc ha fun n hc ha => ?_, hka⟩
            show fevalA _ _ _ _ _ _ _ = _
            rw [fevalA, boolA_ok hc]
            simpa using ha
        · cases h
      · cases h
    · refine hint (k2 := .bool) (fun i j => .BoolV (decide (i < j))) (fun _ _ => ⟨_, rfl⟩) (fun i j n ha hb => ?_) h
      show fevalA _ _ _ _ _ _ _ = _
      rw [fevalA, show fevalA _ _ _ _ _ _ _ = _ from ha, show fevalA _ _ _ _ _ _ _ = _ from hb]
      simp only [arith_lt]
    · refine hint (k2 := .bool) (fun i j => .BoolV (!decide (j < i))) (fun _ _ => ⟨_, rfl⟩) (fun i j n ha hb => ?_) h
      show fevalA _ _ _ _ _ _ _ = _
      rw [fevalA, show fevalA _ _ _ _ _ _ _ = _ from ha, show fevalA _ _ _ _ _ _ _ = _ from hb]
      simp only [arith_le, arith_lt]
    · refine hint (k2 := .bool) (fun i j => .BoolV (decide (j < i))) (fun _ _ => ⟨_, rfl⟩) (fun i j n ha hb => ?_) h
      show fevalA _ _ _ _ _ _ _ = _
      rw [fevalA, show fevalA _ _ _ _ _ _ _ = _ from ha, show fevalA _ _ _ _ _ _ _ = _ from hb]
      simp only [arith_lt]
    · refine hint (k2 := .bool) (fun i j => .BoolV (!decide (i < j))) (fun _ _ => ⟨_, rfl⟩) (fun i j n ha hb => ?_) h
      show fevalA _ _ _ _ _ _ _ = _
      rw [fevalA, show fevalA _ _ _ _ _ _ _ = _ from ha, show fevalA _ _ _ _ _ _ _ = _ from hb]
      simp only [arith_le, arith_lt]
    · refine hint (k2 := .int) (fun i j => .IntV (i + j)) (fun _ _ => ⟨_, rfl⟩) (fun i j n ha hb => ?_) h
      show fevalA _ _ _ _ _ _ _ = _
      rw [fevalA, show fevalA _ _ _ _ _ _ _ = _ from ha, show fevalA _ _ _ _ _ _ _ = _ from hb]
      simp only [arith_plus]
    · refine hint (k2 := .int) (fun i j => .IntV (i - j)) (fun _ _ => ⟨_, rfl⟩) (fun i j n ha hb => ?_) h
      show fevalA _ _ _ _ _ _ _ = _
      rw [fevalA, show fevalA _ _ _ _ _ _ _ = _ from ha, show fevalA _ _ _ _ _ _ _ = _ from hb]
      simp only [arith_minus]
    · refine hint (k2 := .int) (fun i j => .IntV (i * j)) (fun _ _ => ⟨_, rfl⟩) (fun i j n ha hb => ?_) h
      show fevalA _ _ _ _ _ _ _ = _
      rw [fevalA, show fevalA _ _ _ _ _ _ _ = _ from ha, show fevalA _ _ _ _ _ _ _ = _ from hb]
      simp only [arith_times]
    · split at h
      · next k1 h1 =>
        obtain ⟨va, ha, hka⟩ := ih h1 hE
        obtain ⟨vb, hb, hkb⟩ := ih h (envK_bind hE hka)
        exact ⟨vb, evs_let hO ha hb, hkb⟩
      · cases h
    · next f args _ =>
      split at h
      · next ks hks =>
        obtain ⟨vs, hvs, hkvs⟩ := hasL_of_allSome hks fun a k ha => ih ha hE
        obtain ⟨n1, hl⟩ := evs_list hO hvs
        obtain ⟨n2, v, hv, hkv⟩ := unint_total hO hRsp hTW hit h hkvs
        refine ⟨v, ⟨max n1 n2, ?_⟩, hkv⟩
        rw [feval_unint hO (hl _ (Int.le_max_left n1 n2))]
        exact unintEval_mono hO (Int.le_max_right n1 n2) hv
      · cases h
    · next f args _ =>
      split at h
      · next f0 params ptys res body ks hf hks =>
        split at h
        · next hlen =>
          obtain ⟨vs, hvs, hkvs⟩ := hasL_of_allSome hks fun a k ha => ih ha hE
          obtain ⟨n1, hl⟩ := evs_list hO hvs
          obtain ⟨bs, hbs, hE'⟩ := envK_bind_all (params := params) hkvs hlen
          obtain ⟨v, ⟨n2, hv⟩, hkv⟩ := ih h (hE' [])
          refine ⟨v, ⟨max n1 (max n2 0 + 1), ?_⟩, hkv⟩
          show fevalA _ _ _ _ _ _ _ = _
          rw [fevalA, hl _ (Int.le_max_left _ _)]
          simp only
          unfold fcallA
          rw [dite_eq_right (show ¬ max n1 (max n2 0 + 1) ≤ 0 by omega)]
          simp only [InputRead.program, hf, hbs, bind_types]
          have hle : n2 ≤ max n1 (max n2 0 + 1) - 1 := by omega
          exact evs_mono hO hle hv
        · cases h
      · cases h
    · cases h

end Preds

/-! ## The conclusions of typings -/

/-- The conditions of a value of a refinement whose predicate is of the kind of Booleans by `kd`: that
its negation holds. -/
def predAlts (c : BuildSig) (kd : List (Id × SK) → Expr → Option SK) (rec : Alts) : Alts :=
  fun _ tenv ctx z T A => match T with
  | .RefinementType y U p =>
    let ctx' := ⟨y, .any, U, A, z⟩ :: ctx
    if kd (ctxK tenv ctx') p = some .bool then match (c.pr tenv ctx' (.Not p)).head? with
      | some t => (rec true tenv ctx z U A).map (· ++ [t])
      | none => []
    else []
  | _ => []

/-- `buildStep`, with `predAlts` where it has nothing. -/
def buildStepU (c : BuildSig) (kd : List (Id × SK) → Expr → Option SK) (rec : Alts) : Alts :=
  fun full tenv ctx z T A => match buildStep c rec full tenv ctx z T A with
  | [] => predAlts c kd rec full tenv ctx z T A
  | l => l

/-- `build`, with the steps of `buildStepU`. -/
def buildU (c : BuildSig) (kd : List (Id × SK) → Expr → Option SK) : Nat → Alts
  | 0 => fun _ _ _ _ _ _ => []
  | n + 1 => fun full tenv ctx z T A =>
    (if full then [] else symAlts c tenv z T A) ++
      buildStepU c kd (buildU c kd n) full tenv ctx z T A

/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols, each from
the conditions of `alts` (`Inox.TypedTerms.buildClauses`). -/
def altsClauses (c : BuildSig) (alts : Alts) (ks : List SmtTerm) : List SmtTerm :=
  (c.tys.map (·.1)).eraseDups.flatMap fun g =>
    match c.tys.find? (·.1 == g), c.sigs.find? (fun s => s.name == g) with
    | some (_, k, T), some s => match s.params.map Prod.snd with
      | [B] =>
        if !s.prop && realFreeT c.data && noRealT B && anyTo k B && c.allC T then
          ks.flatMap fun z =>
            if decide (__smtx_typeof z = trT c.data B) && decide (__smtx_typeof z ≠ .None) then
              (alts (!kindLe .any k) [] [] z T B).filterMap fun L =>
                let t := orAll (L.filter (!refuted ·)) (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)
                if __smtx_typeof t = .Bool then some t else none
            else []
        else []
      | _ => []
    | _, _ => []

section Build
variable [FunTyping] {c : BuildSig} {O : Oracle} {P : Program} {C : Codes} {CT : DCodes}
  {M : SmtModel}

/-- What a kind that `kd` gives says: the expression has a value of it. -/
def KindsOk (O : Oracle) (P : Program) (kd : List (Id × SK) → Expr → Option SK) : Prop :=
  ∀ Γ e k env, kd Γ e = some k → EnvK Γ env → ∃ v, Evs O P env e v ∧ k.has v

/-- The conditions of `predAlts` are sound where those under them are. -/
theorem predAlts_ok (hO : O.Sound) (hTW : O.TypingWF P)
    (hpr : PredEvalOk c.data O P c.names C CT M c.pr) {kd : List (Id × SK) → Expr → Option SK}
    (hkd : KindsOk O P kd) {rec : Alts} (hrec : RecOk c.data O P c.names C CT M rec) :
    RecOk c.data O P c.names C CT M (predAlts c kd rec) := by
  intro full tenv ctx bs z T A L hc hz hL
  unfold predAlts at hL
  split at hL
  swap
  · cases hL
  next y U p =>
  simp only at hL
  split at hL
  swap
  · cases hL
  next hk =>
  split at hL
  swap
  · cases hL
  next t ht =>
  obtain ⟨L1, hL1, rfl⟩ := List.mem_map.mp hL
  rcases hrec _ _ _ _ _ _ _ _ hc hz hL1 with ⟨g, hg, hgt⟩ | ⟨v, w, he, hf, hT, hr⟩
  · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
  have hc' : CtxOk c.data O P c.names C CT M tenv
      (⟨y, .any, U, A, z⟩ :: ctx) (.Binding y v :: bs) :=
    ⟨rfl, ⟨w, he, hf rfl, ⟨hT, hr⟩, hr⟩, hc⟩
  obtain ⟨_, ⟨m, hm⟩, b, rfl⟩ := hkd _ _ _ _ hk (ctxK_ok hO hTW hc')
  cases b with
  | true =>
    exact .inr ⟨v, w, he, fun _ => hf rfl,
      (has_type_ref hO hTW).mpr ⟨hT, holds_of_feval hO hTW hm⟩, hr⟩
  | false =>
    obtain ⟨m, hm⟩ := evs_not ⟨m, hm⟩
    exact .inl ⟨t, List.mem_append_right _ (List.mem_singleton_self _),
      hpr tenv _ _ _ hc' ⟨m, Inox.FMono.ftruth_of_bool hm⟩ t (List.mem_of_mem_head? ht)⟩

variable {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}

/-- What `buildU` gives is sound at every depth. -/
theorem buildU_ok (hO : O.Sound)
    (hTW : O.TypingWF (.Program c.funs c.ctors c.sorts is fe ft)) (hty : LogosTyping)
    (hwf : model_wf M) (hD : DataOk c.data)
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    {kd : List (Id × SK) → Expr → Option SK}
    (hkd : KindsOk O (.Program c.funs c.ctors c.sorts is fe ft) kd) {Pq : Program} {G : Graph}
    {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names (CF T)
        (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C) (hcalls : CallsOk G O Pq c.data c.sigs 1 M) : ∀ n,
    RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (buildU c kd n) ∧
    RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
      (buildStepU c kd (buildU c kd n)) := by
  have hstep : ∀ {rec}, RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M rec →
      RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (buildStepU c kd rec) := by
    intro rec hrec full tenv ctx bs z T A L hc hz hL
    unfold buildStepU at hL
    split at hL
    · exact predAlts_ok hO hTW hpr hkd hrec _ _ _ _ _ _ _ _ hc hz hL
    · exact buildStep_ok hO hTW hty hwf hD hfk hpr hrec _ _ _ _ _ _ _ _ hc hz hL
  intro n
  induction n with
  | zero =>
    have h0 : RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (buildU c kd 0) := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
    exact ⟨h0, hstep h0⟩
  | succ n ih =>
    have h1 : RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (buildU c kd (n + 1)) := by
      intro full tenv ctx bs z T A L hc hz hL0
      rcases List.mem_append.mp hL0 with hL | hL
      · split at hL
        · cases hL
        · next hf =>
          rw [Bool.not_eq_true] at hf
          subst hf
          exact symAlts_ok hO hTW hG hle hcalls hz hL
      · exact ih.2 _ _ _ _ _ _ _ _ hc hz hL
    exact ⟨h1, hstep h1⟩

open Classical in
/-- The clauses of conditions that are sound hold in the models where the typing symbols of the query
are those of its types. -/
theorem altsClauses_sound (hty : LogosTyping) (hwf : model_wf M)
    (hS : SigOk c.data c.sigs) {alts : Alts} (halts : RecOk c.data O P c.names C CT M alts)
    {Pq : Program} {G : Graph}
    {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O P c.names (CF T) (.Env [] []) k T))
    (hallC : ∀ T, c.allC T = true → CF T = C)
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) (ks : List SmtTerm) :
    ∀ t ∈ altsClauses c alts ks, __smtx_model_eval M t = .Boolean true := by
  intro t ht
  obtain ⟨g, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  next g1 k T s hf hs =>
  split at ht
  swap
  · cases ht
  next B hB =>
  split at ht
  swap
  · cases ht
  next hok =>
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨hprop, hR⟩, hflat⟩, hk⟩, hall⟩ := hok
  obtain ⟨z, -, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  next hzt =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hzt
  obtain ⟨L, hL, ht⟩ := List.mem_filterMap.mp ht
  simp only at ht
  split at ht
  swap
  · cases ht
  next hb =>
  cases ht
  have hsS := List.mem_of_find?_eq_some hs
  have hname : s.name = g := by simpa using List.find?_some hs
  have hBf : FragTy c.data B := by
    have : B ∈ s.params.map Prod.snd := by rw [hB]; exact List.mem_cons_self
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
    exact hS.params s hsS p hp
  have hT := hty.1 M z hwf hzt.2
  rw [hzt.1] at hT
  obtain ⟨w, hw, he⟩ := typed_inv1 hS.data (realFreeT_of hR) hBf (noRealT_sound hflat) hT.1 hT.2
  refine orAll_true hty hwf hb (Or.imp_left holds_not_refuted ?_)
  refine (halts _ [] [] [] z T B L trivial ⟨w, hw, he⟩ hL).imp_right
    fun ⟨v, w', he', hf', hT', hr⟩ => ?_
  have hGg := hG _ _ _ _ hf
  rw [← hname, hallC T hall] at hGg
  have hVK : VK c.names C k v w' := by
    by_cases hk1 : kindLe .any k = true
    · exact kindLe_sound (k := .any) hk1 hr
    · exact vk_of_anyTo k B v w' (hf' (by simpa using hk1)) hk hr
  have hcall : fcall G O Pq 1 s.name [] [] [w] = .Ok (.BoolV true) := by
    rw [fcall_graph hGg (by decide)]
    unfold typingGS
    exact congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_true
      (show ∃ v', trV c.data v' = trV c.data w ∧ TypingAt O _ c.names C (.Env [] []) k T v'
        from ⟨w', he'.symm.trans he, typingAt_of ⟨v, hT', hVK⟩⟩))
  have happ := hcalls.1 s hsS hprop [] [w] _ (by rw [hB]; exact .cons hw .nil) hcall
  rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)
      = spine (.UConst (nm s.name) (s.toDef c.data).ty) [z] from rfl,
    eval_spine M _ _ rfl]
  simp only [List.map_cons, List.map_nil, he]
  simp only [List.map_cons, List.map_nil] at happ
  rw [happ]
  rfl

end Build

/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols of the
query: those of `builtX`, and under total functions also those of the refinements whose predicates call
uninterpreted functions. -/
def typsX (R : InputRead) (r : TermSteps) (L : Link) (ks : List SmtTerm) : List SmtTerm :=
  if R.total && !R.unintTys.isEmpty then
    let c := linkBuild R r L
    let kd := kindU R c.fk 32
    altsClauses c (buildStepU c kd (buildU c kd 12)) ks
  else builtX R r L ks

/-- The clauses of `typsX` hold in the models that agree with the evaluation, where the graph
interprets the typing symbols by `typingGS`. -/
theorem typsX_hold [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).ctors
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (ks : List SmtTerm) :
    ∀ c ∈ typsX R r L ks, __smtx_model_eval M c = SmtValue.Boolean true := by
  unfold typsX
  split
  swap
  · exact builtX_hold hO hTW hty hsrc hP hG hL hM hw ks
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hS := sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2
  have hkd : KindsOk O R.program (kindU R (fkOf false R.program) 32) := fun _ _ _ _ h hE =>
    kindU_ok hO hRsp hTW hit (fkOf_ok false _) 32 h hE
  exact altsClauses_sound (c := linkBuild R r L) hty hw hS
    (buildU_ok (c := linkBuild R r L) hO hTW hty hw hS.data (fkOf_ok false _) hpr hkd hG
      fnCodes_le (hM.1 1) 12).2
    hG (fun _ h => fnCodes_none h) (hM.1 1) ks

theorem typsX_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    typsX { R with interps := is } r L = typsX R r L := by
  funext ks
  have hk : ∀ fk n Γ e, kindU { R with interps := is } fk n Γ e = kindU R fk n Γ e := by
    intro fk n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro Γ e
      simp only [kindU, ih]
      rfl
  have hk' : ∀ fk, kindU { R with interps := is } fk 32 = kindU R fk 32 := fun fk =>
    funext fun _ => funext fun _ => hk _ _ _ _
  have hb : linkBuild { R with interps := is } r L = linkBuild R r L := by
    unfold linkBuild
    rw [linkPredEval_interps]
    rfl
  simp only [typsX, hb, hk', builtX_interps]

end Inox.Joined
