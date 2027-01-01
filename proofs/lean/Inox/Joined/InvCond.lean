/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.ClassOk
public import Inox.Quotient.Equal
public import Inox.Quotient.Judge
public import Inox.ClosedTyping
public import Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Invariants as conditions on the fields of constructions

The invariant of a sort often only reads the constructor and some fields of its argument, through literals, the
Boolean connectives, comparisons and the arithmetic of integers: `case Elem(_, n) => n >= 0`. `toCond` reads such a
body as a condition on the fields (`Inox.Certify.ICond`), which evaluates as the body does where the argument is
the construction (`fevalA_toCond`), without a graph that answers selections. So the invariant holds of a
construction where its condition holds of the fields (`invHolds_of_cond`), and its condition holds of the fields of
the constructions that satisfy it (`cond_of_call`). The condition only reads the fields that it selects
(`eval_congr`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Certify

mutual
/-- The condition that the expression `e` is, of the fields of the value of the variable `x`, if it is one. -/
def toCond (x : Id) : Expr → Option ICond
  | .BooleanLiteral b => some (.bool b)
  | .IntegerLiteral i => some (.int i)
  | .IsConstructor (.Variable y) d => if y = x then some (.isC d) else none
  | .ADTSelector (.Variable y) f => if y = x then some (.sel f) else none
  | .IfExpr a b e => match toCond x a, toCond x b, toCond x e with
    | some a, some b, some e => some (.ite a b e)
    | _, _, _ => none
  | .Not a => (toCond x a).map .not
  | .Implies a b => match toCond x a, toCond x b with
    | some a, some b => some (.imp a b)
    | _, _ => none
  | .And es => toCondAnd x es
  | .Or es => toCondOr x es
  | .LessThan a b => match toCond x a, toCond x b with
    | some a, some b => some (.lt a b)
    | _, _ => none
  | .GreaterThan a b => match toCond x a, toCond x b with
    | some a, some b => some (.gt a b)
    | _, _ => none
  | .LessEquals a b => match toCond x a, toCond x b with
    | some a, some b => some (.le a b)
    | _, _ => none
  | .GreaterEquals a b => match toCond x a, toCond x b with
    | some a, some b => some (.ge a b)
    | _, _ => none
  | .Plus a b => match toCond x a, toCond x b with
    | some a, some b => some (.plus a b)
    | _, _ => none
  | .Minus a b => match toCond x a, toCond x b with
    | some a, some b => some (.minus a b)
    | _, _ => none
  | .Times a b => match toCond x a, toCond x b with
    | some a, some b => some (.times a b)
    | _, _ => none
  | .UMinus a => (toCond x a).map .neg
  | _ => none
/-- `toCond` of a conjunction, as nested conjunctions that end in `true`. -/
def toCondAnd (x : Id) : List Expr → Option ICond
  | [] => some (.bool true)
  | e :: es => match toCond x e, toCondAnd x es with
    | some a, some b => some (.and a b)
    | _, _ => none
/-- `toCond` of a disjunction, as nested disjunctions that end in `false`. -/
def toCondOr (x : Id) : List Expr → Option ICond
  | [] => some (.bool false)
  | e :: es => match toCond x e, toCondOr x es with
    | some a, some b => some (.or a b)
    | _, _ => none
end

/-- The names of the fields. -/
def invFields (ps : List Param) : List Id := ps.map fun | .Param f _ => f

theorem field_select : ∀ (ps : List Param) (xs : List Value) (f : Id),
    ICond.field (invFields ps) xs f = select_field ps xs f
  | [], _, _ => rfl
  | .Param _ _ :: _, [], _ => rfl
  | .Param g _ :: ps, v :: xs, f => by
    simp only [invFields, List.map_cons, ICond.field, select_field]
    split
    · rfl
    · exact field_select ps xs f

theorem ICond.toB_eq {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env} {e : Expr} {r : Result Value}
    (h : fevalA A G O P n env e = r) : feval_boolA A G O P n env e = ICond.toB r := by
  rw [feval_boolA, h]
  rcases r with v | _ | _
  · cases v <;> rfl
  · rfl
  · rfl

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env} {x c : Id} {θ : List Ty}
  {xs : List Value} {ps : List Param}

mutual
/-- **A body that `toCond` reads evaluates as its condition**, where the variable is a construction and no graph
answers selections. -/
theorem fevalA_toCond (hG : ∀ f, G.sel f = none) (hx : lookup_var (env_vars env) x = .Ok (.ADTV c θ xs))
    (hc : ∃ k s, lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps)) :
    ∀ (e : Expr) {i : ICond}, toCond x e = some i → fevalA A G O P n env e = i.eval c (invFields ps) xs := by
  intro e i he
  cases e <;> (try simp only [toCond, reduceCtorEq] at he)
  case BooleanLiteral b => cases he; rw [fevalA]; rfl
  case IntegerLiteral k => cases he; rw [fevalA]; rfl
  case IsConstructor a d =>
    obtain ⟨y, rfl⟩ : ∃ y, a = .Variable y := by cases a <;> simp_all [toCond]
    simp only [toCond] at he
    split at he
    · next hy =>
      cases he; subst hy
      rw [fevalA, fevalA, hx]; rfl
    · cases he
  case ADTSelector a f =>
    obtain ⟨y, rfl⟩ : ∃ y, a = .Variable y := by cases a <;> simp_all [toCond]
    simp only [toCond] at he
    split at he
    · next hy =>
      cases he; subst hy
      obtain ⟨k, s, hk⟩ := hc
      rw [fevalA_select, fevalA, hx]
      obtain ⟨fs, cs, ss, is, fe, ft⟩ := P
      simp only [Quotient.ctors] at hk
      simp only [Graph.select, hG, selectField, hk, ICond.eval, field_select]
    · cases he
  case IfExpr a b e =>
    split at he
    · next a' b' e' ha hb he' =>
      cases he
      rw [fevalA, ICond.toB_eq (fevalA_toCond hG hx hc a ha), fevalA_toCond hG hx hc b hb, fevalA_toCond hG hx hc e he']
      rfl
    · cases he
  case Not a =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp he
    rw [fevalA, ICond.toB_eq (fevalA_toCond hG hx hc a ha)]
    rfl
  case Implies a b =>
    split at he
    · next a' b' ha hb =>
      cases he
      rw [fevalA, ICond.toB_eq (fevalA_toCond hG hx hc a ha), ICond.toB_eq (fevalA_toCond hG hx hc b hb)]
      rfl
    · cases he
  case And es => rw [fevalA]; exact fevalA_toCondAnd hG hx hc es he
  case Or es => rw [fevalA]; exact fevalA_toCondOr hG hx hc es he
  case LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
    split at he
    · next a' b' ha hb =>
      cases he
      rw [fevalA, fevalA_toCond hG hx hc a ha, fevalA_toCond hG hx hc b hb]
      rfl
    · cases he
  case Plus a b | Minus a b | Times a b =>
    split at he
    · next a' b' ha hb =>
      cases he
      rw [fevalA, fevalA_toCond hG hx hc a ha, fevalA_toCond hG hx hc b hb]
      rfl
    · cases he
  case UMinus a =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp he
    rw [fevalA, fevalA_toCond hG hx hc a ha]
    rfl
/-- `fevalA_toCond` of a conjunction. -/
theorem fevalA_toCondAnd (hG : ∀ f, G.sel f = none) (hx : lookup_var (env_vars env) x = .Ok (.ADTV c θ xs))
    (hc : ∃ k s, lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps)) :
    ∀ (es : List Expr) {i : ICond}, toCondAnd x es = some i →
      feval_andA A G O P n env es = i.eval c (invFields ps) xs
  | [], _, he => by cases he; rw [feval_andA]; rfl
  | e :: es, _, he => by
    simp only [toCondAnd] at he
    split at he
    · next a b ha hb =>
      cases he
      rw [feval_andA, ICond.toB_eq (fevalA_toCond hG hx hc e ha), fevalA_toCondAnd hG hx hc es hb]
      rfl
    · cases he
/-- `fevalA_toCond` of a disjunction. -/
theorem fevalA_toCondOr (hG : ∀ f, G.sel f = none) (hx : lookup_var (env_vars env) x = .Ok (.ADTV c θ xs))
    (hc : ∃ k s, lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps)) :
    ∀ (es : List Expr) {i : ICond}, toCondOr x es = some i →
      feval_orA A G O P n env es = i.eval c (invFields ps) xs
  | [], _, he => by cases he; rw [feval_orA]; rfl
  | e :: es, _, he => by
    simp only [toCondOr] at he
    split at he
    · next a b ha hb =>
      cases he
      rw [feval_orA, ICond.toB_eq (fevalA_toCond hG hx hc e ha), fevalA_toCondOr hG hx hc es hb]
      rfl
    · cases he
end

end

/-! ## Invariants that are conditions -/

section
variable {O : Oracle} {P : Program} {c k s i : Id} {ps : List Param} {f : Id} {ftps : List Id} {x : Id}
  {Us : List Ty} {U : Ty} {b : Expr} {ic : ICond}

/-- **The invariant holds of a construction where its condition holds of the fields.** -/
theorem invHolds_of_cond (hO : O.Sound) (hk : lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps))
    {n0 : Id} {tps0 : List Id} {eq0 : Option Id}
    (hs : lookup_sort (Quotient.sorts P) s = .Ok (.Sort n0 tps0 (some i) eq0))
    (hi : lookup_fun (Quotient.funs P) i = .Ok (.FunDef f ftps [x] Us U b)) (hb : toCond x b = some ic)
    {θ : List Ty} (hθ : erase_all θ = θ) {xs : List Value}
    (hv : ic.eval c (invFields ps) xs = .Ok (.BoolV true)) : Quotient.InvHolds O P c θ xs := by
  intro k' s' fs n tparams inv eq hk' hs'
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  refine ⟨θ, [], 1, .BoolV true, by rw [Quotient.tag, resolve_all_empty hO, hθ], ?_, .inl rfl⟩
  obtain ⟨funs, ctors, sorts, is, fe, ft⟩ := P
  simp only [Quotient.funs] at hi
  have h0 : noGraph i = none := rfl
  rw [fcallA, h0]
  simp only [hi, bind_all, Int.reduceLE, dite_false]
  rw [fevalA_toCond (c := c) (θ := θ) (xs := xs) (fun _ => rfl) (by simp [env_vars, lookup_var]) ⟨k, s, hk⟩ b hb]
  exact hv

/-- **The condition of an invariant gives what its call gives**, on a construction. -/
theorem cond_of_call (hk : lookup_ctor (Quotient.ctors P) c = .Ok (.Constructor k s ps))
    (hi : lookup_fun (Quotient.funs P) i = .Ok (.FunDef f ftps [x] Us U b)) (hb : toCond x b = some ic)
    {θ tps : List Ty} {tys : List TypeBinding} {xs : List Value} {m : Int} {r : Value}
    (h : fcall noGraph O P m i tps tys [.ADTV c θ xs] = .Ok r) : ic.eval c (invFields ps) xs = .Ok r := by
  obtain ⟨funs, ctors, sorts, is, fe, ft⟩ := P
  simp only [Quotient.funs] at hi
  have h0 : noGraph i = none := rfl
  rw [fcallA, h0] at h
  split at h
  · cases h
  · simp only [hi, bind_all] at h
    rw [fevalA_toCond (c := c) (θ := θ) (xs := xs) (fun _ => rfl) (by simp [env_vars, lookup_var]) ⟨k, s, hk⟩ b hb] at h
    exact h

end

/-! ## What the conditions read -/

/-- **A condition gives the same of fields that it selects alike.** -/
theorem eval_congr {c : Id} {fs : List Id} {xs ys : List Value} :
    ∀ (i : ICond), (∀ f ∈ i.sels, ICond.field fs xs f = ICond.field fs ys f) → i.eval c fs xs = i.eval c fs ys := by
  intro i h
  induction i with
  | bool _ | int _ | isC _ => rfl
  | sel f => exact h f (by simp [ICond.sels])
  | ite a b e iha ihb ihe =>
    simp only [ICond.sels, List.mem_append] at h
    simp only [ICond.eval, iha fun f hf => h f (.inl (.inl hf)), ihb fun f hf => h f (.inl (.inr hf)),
      ihe fun f hf => h f (.inr hf)]
  | not a iha | neg a iha =>
    simp only [ICond.sels] at h
    simp only [ICond.eval, iha h]
  | imp a b iha ihb | and a b iha ihb | or a b iha ihb | lt a b iha ihb | gt a b iha ihb | le a b iha ihb
  | ge a b iha ihb | plus a b iha ihb | minus a b iha ihb | times a b iha ihb =>
    simp only [ICond.sels, List.mem_append] at h
    simp only [ICond.eval, iha fun f hf => h f (.inl hf), ihb fun f hf => h f (.inr hf)]

/-- The first position of the field `f` among the fields `fs`. -/
def fieldPos : List Id → Id → Option Nat
  | [], _ => none
  | g :: fs, f => if g = f then some 0 else (fieldPos fs f).map (· + 1)

/-- The selection of the field `f` is the field at its first position, of fields as many as `fs`. -/
theorem field_pos : ∀ {fs : List Id} {xs : List Value} {f : Id}, xs.length = fs.length →
    ICond.field fs xs f = match fieldPos fs f with
      | some j => match xs[j]? with
        | some v => .Ok v
        | none => .Stuck
      | none => .Stuck
  | [], [], _, _ => rfl
  | g :: fs, v :: xs, f, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [ICond.field, fieldPos]
    split
    · rfl
    · rw [field_pos hl]
      cases fieldPos fs f <;> simp

/-- Fields as many as `fs` that are the same at the first position of `f` give the same selection of `f`. -/
theorem field_congr {fs : List Id} {xs ys : List Value} {f : Id} (hx : xs.length = fs.length)
    (hy : ys.length = fs.length) (h : ∀ j, fieldPos fs f = some j → xs[j]? = ys[j]?) :
    ICond.field fs xs f = ICond.field fs ys f := by
  rw [field_pos hx, field_pos hy]
  cases hj : fieldPos fs f with
  | none => rfl
  | some j => simp only [h j hj]

theorem fieldPos_lt : ∀ {fs : List Id} {f : Id} {j : Nat}, fieldPos fs f = some j → j < fs.length
  | [], _, _, h => by simp [fieldPos] at h
  | g :: fs, f, j, h => by
    simp only [fieldPos] at h
    split at h
    · cases h; simp
    · obtain ⟨j', h', rfl⟩ := Option.map_eq_some_iff.mp h
      have := fieldPos_lt h'
      simp only [List.length_cons]
      omega

/-! ## Boolean conditions -/

/-- A Boolean condition gives a Boolean where it has a value. -/
theorem eval_isBool {c : Id} {fs : List Id} {xs : List Value} :
    ∀ {i : ICond} {v : Value}, i.isBool = true → i.eval c fs xs = .Ok v → ∃ b, v = .BoolV b
  | .bool _, _, _, h | .isC _, _, _, h => by cases h; exact ⟨_, rfl⟩
  | .not a, v, _, h => by
    simp only [ICond.eval] at h
    split at h <;> cases h; exact ⟨_, rfl⟩
  | .imp a b, v, _, h => by
    simp only [ICond.eval] at h
    split at h
    · split at h
      · split at h <;> cases h; exact ⟨_, rfl⟩
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h
  | .lt a b, v, _, h | .gt a b, v, _, h | .le a b, v, _, h | .ge a b, v, _, h => by
    simp only [ICond.eval, ICond.cmp] at h
    split at h
    · split at h
      · split at h <;> cases h; exact ⟨_, rfl⟩
      · cases h
      · cases h
    · cases h
    · cases h
  | .ite a b e, v, hb, h => by
    simp only [ICond.isBool, Bool.and_eq_true] at hb
    simp only [ICond.eval] at h
    split at h
    · split at h
      · exact eval_isBool hb.1 h
      · exact eval_isBool hb.2 h
    · cases h
    · cases h
  | .and a b, v, hb, h => by
    simp only [ICond.isBool] at hb
    simp only [ICond.eval] at h
    split at h
    · split at h
      · exact eval_isBool hb h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h
  | .or a b, v, hb, h => by
    simp only [ICond.isBool] at hb
    simp only [ICond.eval] at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact eval_isBool hb h
    · cases h
    · cases h
  | .int _, _, h, _ | .sel _, _, h, _ | .plus _ _, _, h, _ | .minus _ _, _, h, _ | .times _ _, _, h, _
  | .neg _, _, h, _ => by simp [ICond.isBool] at h

end Inox.Joined
