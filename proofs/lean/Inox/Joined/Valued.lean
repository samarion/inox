/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Reflect
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Expressions of the input that always have a value

A term of the query that a rule about function values reads may be the call of a function of the
input. The query says what such a call gives only where it gives a value. `classOf` checks that an
expression has one wherever its variables do: it is made of variables, literals, lambdas, tuples
and their components, lets, conditionals, arithmetic, comparisons, and calls of functions whose bodies are such
expressions, up to a depth. An operation on numbers or on Booleans needs them for its operands, so
the check follows which expressions are ones, and which are tuples (`ValClass`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Lowered

/-- What the check knows of a value: it is an integer, a Boolean, a tuple of components of
classes, or any value. -/
inductive ValClass where
  | int | bool | any
  | tuple (cs : List ValClass)
  deriving Inhabited

namespace ValClass

mutual
/-- Whether two classes are the same. -/
def eqB : ValClass → ValClass → Bool
  | .int, .int | .bool, .bool | .any, .any => true
  | .tuple cs, .tuple ds => eqBs cs ds
  | _, _ => false
/-- `eqB` position by position. -/
def eqBs : List ValClass → List ValClass → Bool
  | [], [] => true
  | c :: cs, d :: ds => eqB c d && eqBs cs ds
  | _, _ => false
end

mutual
theorem eqB_iff : ∀ {c d : ValClass}, eqB c d = true ↔ c = d
  | .int, d | .bool, d | .any, d => by cases d <;> simp [eqB]
  | .tuple cs, d => by cases d <;> simp [eqB, eqBs_iff]
theorem eqBs_iff : ∀ {cs ds : List ValClass}, eqBs cs ds = true ↔ cs = ds
  | [], ds => by cases ds <;> simp [eqBs]
  | c :: cs, ds => by cases ds <;> simp [eqBs, eqB_iff, eqBs_iff]
end

instance : DecidableEq ValClass := fun _ _ => decidable_of_iff _ eqB_iff

mutual
/-- The value `v` is of the class. -/
def Is : ValClass → Value → Prop
  | .int, v => ∃ i, v = .IntV i
  | .bool, v => ∃ b, v = .BoolV b
  | .any, _ => True
  | .tuple cs, v => ∃ vs, v = .TupleV vs ∧ AreAll cs vs
/-- The values are of the classes, position by position. -/
def AreAll : List ValClass → List Value → Prop
  | [], [] => True
  | c :: cs, v :: vs => Is c v ∧ AreAll cs vs
  | _, _ => False
end

mutual
/-- The class of the values of a kind. -/
def ofKind : LK → ValClass
  | .int => .int
  | .bool => .bool
  | .tuple ks | .tupd _ ks => .tuple (ofKinds ks)
  | _ => .any
/-- The class of the values of each kind. -/
def ofKinds : List LK → List ValClass
  | [] => []
  | k :: ks => ofKind k :: ofKinds ks
end

mutual
theorem is_ofKind {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {k : LK} {v : Value}, Has T Cd k v → (ofKind k).Is v
  | .tuple ks, v, h => by
    obtain ⟨vs, rfl⟩ : ∃ vs, v = .TupleV vs := by cases h <;> exact ⟨_, rfl⟩
    exact ⟨vs, rfl, are_ofKinds h⟩
  | .tupd _ ks, _, .tupd h => ⟨_, rfl, are_ofKinds h⟩
  | k, v, h => by
    unfold ofKind
    split
    · cases h; exact ⟨_, rfl⟩
    · cases h; exact ⟨_, rfl⟩
    · obtain ⟨vs, rfl⟩ : ∃ vs, v = .TupleV vs := by cases h <;> exact ⟨_, rfl⟩
      exact ⟨vs, rfl, are_ofKinds h⟩
    · cases h with | tupd h => exact ⟨_, rfl, are_ofKinds h⟩
    · trivial
theorem are_ofKinds {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {ks : List LK} {vs : List Value}, Has T Cd (.tuple ks) (.TupleV vs) → AreAll (ofKinds ks) vs
  | [], _, .tupleNil => trivial
  | _ :: _, _, .tupleCons h hr => ⟨is_ofKind h, are_ofKinds hr⟩
end

/-- The class of the component `i` of a tuple of components of the classes. -/
def nth : List ValClass → Int → Option ValClass
  | [], _ => none
  | c :: cs, i => if i = 1 then some c else nth cs (i - 1)

theorem nth_is : ∀ {cs : List ValClass} {vs : List Value} {i : Int} {c : ValClass},
    AreAll cs vs → nth cs i = some c → ∃ v, Inox.Semantics.nth vs i = .Ok v ∧ c.Is v
  | [], _, _, _, _, h => by simp [nth] at h
  | _ :: _, [], _, _, h, _ => h.elim
  | c :: cs, v :: vs, i, d, h, hn => by
    unfold nth at hn
    unfold Inox.Semantics.nth
    split at hn
    · next hi => cases hn; exact ⟨v, by simp [hi], h.1⟩
    · next hi => simpa [hi] using nth_is h.2 hn

theorem areAll_of {α : Type} {g : α → ValClass} : ∀ {as : List α} {vs : List Value},
    List.Forall₂ (fun a v => (g a).Is v) as vs → AreAll (as.map g) vs
  | [], [], .nil => trivial
  | _ :: _, _ :: _, .cons h hs => ⟨h, areAll_of hs⟩

end ValClass

/-- The class of the value that the expression `e` has wherever the variables of `Γ` have values of
their classes, where `F` gives the parameters and the bodies of functions, in at most `n` steps of
the check, if the check finds that it has one. -/
def classOf (F : Id → Option (List Id × Expr)) : Nat → List (Id × ValClass) → Expr →
    Option ValClass
  | 0, _, _ => none
  | n + 1, Γ, e => match e with
    | .Variable x => Γ.lookup x
    | .IntegerLiteral _ => some .int
    | .BooleanLiteral _ => some .bool
    | .Lambda _ _ | .StringLiteral _ => some .any
    | .Let x a b => (classOf F n Γ a).bind fun c => classOf F n ((x, c) :: Γ) b
    | .Plus a b | .Minus a b | .Times a b =>
      if classOf F n Γ a = some .int ∧ classOf F n Γ b = some .int then some .int else none
    | .UMinus a => if classOf F n Γ a = some .int then some .int else none
    | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
      if classOf F n Γ a = some .int ∧ classOf F n Γ b = some .int then some .bool else none
    | .Equals a b =>
      if (classOf F n Γ a = some .int ∧ classOf F n Γ b = some .int) ∨
        (classOf F n Γ a = some .bool ∧ classOf F n Γ b = some .bool) then some .bool else none
    | .Not a => if classOf F n Γ a = some .bool then some .bool else none
    | .And es | .Or es =>
      if es.all (fun e => decide (classOf F n Γ e = some .bool)) then some .bool else none
    | .IfExpr c a b =>
      if classOf F n Γ c = some .bool then
        (classOf F n Γ a).bind fun k => (classOf F n Γ b).map fun k' => if k = k' then k else .any
      else none
    | .Tuple es =>
      if es.all (fun e => (classOf F n Γ e).isSome) then
        some (.tuple (es.map fun e => (classOf F n Γ e).getD .any))
      else none
    | .TupleSelect a i => match classOf F n Γ a with
      | some (.tuple cs) => ValClass.nth cs i
      | _ => none
    | .FunctionInvocation f _ es => match F f with
      | some (ps, b) =>
        if es.all (fun e => (classOf F n Γ e).isSome) ∧ ps.length = es.length then
          classOf F n (ps.zip (es.map fun e => (classOf F n Γ e).getD .any)) b
        else none
      | none => none
    | _ => none

variable {G : Graph} {O : Oracle} {P : Program}

/-- The variables of `Γ` have values of their classes. -/
def ClassEnv (Γ : List (Id × ValClass)) (env : Env) : Prop :=
  ∀ x c, Γ.lookup x = some c → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ c.Is v

/-- The expression has a value of the class `c`, with some fuel. -/
def HasClass (G : Graph) (O : Oracle) (P : Program) (env : Env) (e : Expr) (c : ValClass) : Prop :=
  ∃ n v, feval G O P n env e = .Ok v ∧ c.Is v

theorem feval_list_le (hO : O.Sound) {n m : Int} (h : n ≤ m) {es : List Expr} {env : Env}
    {vs : List Value} (hvs : feval_list G O P n env es = .Ok vs) :
    feval_list G O P m env es = .Ok vs :=
  eval_tuple_inv ((feval_mono_all hO h (.Tuple es) env).ok (by rw [fevalA, hvs]))

theorem hasClass_both (hO : O.Sound) {env : Env} {a b : Expr} {c d : ValClass}
    (ha : HasClass G O P env a c) (hb : HasClass G O P env b d) :
    ∃ n va vb, feval G O P n env a = .Ok va ∧ c.Is va ∧ feval G O P n env b = .Ok vb ∧ d.Is vb := by
  obtain ⟨n, va, h1, h2⟩ := ha
  obtain ⟨m, vb, h3, h4⟩ := hb
  exact ⟨max n m, va, vb, (feval_mono_all hO (Int.le_max_left n m) a env).ok h1, h2,
    (feval_mono_all hO (Int.le_max_right n m) b env).ok h3, h4⟩

/-- Expressions that have values have them with the same fuel. -/
theorem hasClass_list (hO : O.Sound) {env : Env} {g : Expr → ValClass} : ∀ {es : List Expr},
    (∀ e ∈ es, HasClass G O P env e (g e)) →
      ∃ n vs, feval_list G O P n env es = .Ok vs ∧ List.Forall₂ (fun e v => (g e).Is v) es vs
  | [], _ => ⟨0, [], by rw [feval_listA], .nil⟩
  | e :: es, h => by
    obtain ⟨n, v, hv, hc⟩ := h e (.head _)
    obtain ⟨m, vs, hvs, hl⟩ := hasClass_list hO fun e' he' => h e' (.tail _ he')
    refine ⟨max n m, v :: vs, ?_, .cons hc hl⟩
    rw [feval_listA, (feval_mono_all hO (Int.le_max_left n m) e env).ok hv,
      feval_list_le hO (Int.le_max_right n m) hvs]

/-- Parameters bound to values of classes. -/
theorem classEnv_bind {g : Expr → ValClass} : ∀ {ps : List Id} {es : List Expr} {vs : List Value},
    List.Forall₂ (fun e v => (g e).Is v) es vs → ps.length = es.length →
      ∃ bs, bind_all ps vs = .Ok bs ∧ ClassEnv (ps.zip (es.map g)) (.Env [] bs)
  | [], _, _, .nil, _ => ⟨[], by simp [bind_all], fun _ _ h => by simp at h⟩
  | p :: ps, e :: es, v :: vs, .cons h hs, hl => by
    obtain ⟨bs, hbs, hE⟩ := classEnv_bind (ps := ps) hs (by simpa using hl)
    refine ⟨.Binding p v :: bs, by simp [bind_all, hbs], fun x c hx => ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at hx
    simp only [env_vars, lookup_var]
    by_cases hxp : x = p
    · subst hxp
      simp only [beq_self_eq_true, Option.some.injEq] at hx
      exact ⟨v, by simp, hx ▸ h⟩
    · rw [beq_false_of_ne hxp] at hx
      obtain ⟨w, hw, hc⟩ := hE x c hx
      exact ⟨w, by simp only [env_vars] at hw; simp [hxp, hw], hc⟩

theorem feval_bool_ok {n : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval G O P n env e = .Ok (.BoolV b)) : feval_bool G O P n env e = .Ok b := by
  rw [feval_boolA, h]

/-- Conjunctions and disjunctions of Booleans have values. -/
theorem hasClass_junction (hO : O.Sound) {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, HasClass G O P env e .bool) →
      HasClass G O P env (.And es) .bool ∧ HasClass G O P env (.Or es) .bool
  | [], _ => ⟨⟨0, _, by rw [fevalA, feval_andA], ⟨true, rfl⟩⟩, ⟨0, _, by rw [fevalA, feval_orA], ⟨false, rfl⟩⟩⟩
  | e :: es, h => by
    obtain ⟨h1, h2⟩ := hasClass_junction hO fun e' he' => h e' (.tail _ he')
    constructor
    · obtain ⟨n, _, _, ha, ⟨a, rfl⟩, hb, ⟨b, rfl⟩⟩ := hasClass_both hO (h e (.head _)) h1
      rw [fevalA] at hb
      refine ⟨n, .BoolV (a && b), ?_, _, rfl⟩
      rw [fevalA, feval_andA, feval_bool_ok ha]
      cases a
      · simp
      · simpa using hb
    · obtain ⟨n, _, _, ha, ⟨a, rfl⟩, hb, ⟨b, rfl⟩⟩ := hasClass_both hO (h e (.head _)) h2
      rw [fevalA] at hb
      refine ⟨n, .BoolV (a || b), ?_, _, rfl⟩
      rw [fevalA, feval_orA, feval_bool_ok ha]
      cases a
      · simpa using hb
      · simp

theorem eq_some_getD {α : Type} {o : Option α} {d : α} (h : o.isSome = true) :
    o = some (o.getD d) := by
  cases o
  · cases h
  · rfl

/-- An expression that `classOf` accepts has a value of its class wherever its variables have ones
of theirs. -/
theorem classOf_val (hO : O.Sound) {F : Id → Option (List Id × Expr)} (hF : Defines G P F) :
    ∀ {n : Nat} {Γ : List (Id × ValClass)} {e : Expr} {c : ValClass}, classOf F n Γ e = some c →
      ∀ {env : Env}, ClassEnv Γ env → HasClass G O P env e c
  | 0, _, _, _, h, _, _ => by simp [classOf] at h
  | n + 1, Γ, e, c, h, env, hE => by
    have ih : ∀ {Γ : List (Id × ValClass)} {e : Expr} {c : ValClass}, classOf F n Γ e = some c →
      ∀ {env : Env}, ClassEnv Γ env → HasClass G O P env e c := fun h _ hE => classOf_val hO hF h hE
    have arith : ∀ {a b : Expr}, classOf F n Γ a = some .int ∧ classOf F n Γ b = some .int →
        ∃ m i j, feval G O P m env a = .Ok (.IntV i) ∧ feval G O P m env b = .Ok (.IntV j) := by
      intro a b h
      obtain ⟨m, _, _, ha, ⟨i, rfl⟩, hb, ⟨j, rfl⟩⟩ := hasClass_both hO (ih h.1 hE) (ih h.2 hE)
      exact ⟨m, i, j, ha, hb⟩
    unfold classOf at h
    split at h
    · obtain ⟨v, hv, hc⟩ := hE _ _ h
      exact ⟨0, v, by rw [fevalA]; exact hv, hc⟩
    · cases h; exact ⟨0, _, by rw [fevalA], _, rfl⟩
    · cases h; exact ⟨0, _, by rw [fevalA], _, rfl⟩
    · cases h; exact ⟨0, _, by rw [fevalA], trivial⟩
    · cases h; exact ⟨0, _, by rw [fevalA], trivial⟩
    · next x a b =>
      obtain ⟨ca, ha, hb⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨n1, va, h1, hca⟩ := ih ha hE
      obtain ⟨n2, vb, h2, hcb⟩ := ih hb (env := env_bind env x va) fun y d hy => by
        cases env
        simp only [env_bind, env_vars, lookup_var]
        simp only [List.lookup_cons] at hy
        by_cases hyx : y = x
        · subst hyx
          simp only [beq_self_eq_true, Option.some.injEq] at hy
          exact ⟨va, by simp, hy ▸ hca⟩
        · rw [beq_false_of_ne hyx] at hy
          obtain ⟨w, hw, hc⟩ := hE y d hy
          exact ⟨w, by simp only [env_vars] at hw; simp [hyx, hw], hc⟩
      refine ⟨max n1 n2, vb, ?_, hcb⟩
      rw [fevalA, (feval_mono_all hO (Int.le_max_left n1 n2) a env).ok h1]
      exact (feval_mono_all hO (Int.le_max_right n1 n2) b _).ok h2
    iterate 3
      split at h
      · next hc =>
        cases h
        obtain ⟨m, i, j, ha, hb⟩ := arith hc
        exact ⟨m, _, by rw [fevalA]; simp only [ha, hb, arith_plus, arith_minus, arith_times]; rfl,
          _, rfl⟩
      · cases h
    · split at h
      · next hc =>
        cases h
        obtain ⟨m, _, ha, ⟨i, rfl⟩⟩ := ih hc hE
        exact ⟨m, _, by rw [fevalA]; simp only [ha, arith_neg]; rfl, _, rfl⟩
      · cases h
    iterate 4
      split at h
      · next hc =>
        cases h
        obtain ⟨m, i, j, ha, hb⟩ := arith hc
        exact ⟨m, _, by rw [fevalA]; simp only [ha, hb, arith_le, arith_lt]; rfl, _, rfl⟩
      · cases h
    · split at h
      swap
      · cases h
      next hc =>
      cases h
      rcases hc with hc | hc
      · obtain ⟨m, i, j, ha, hb⟩ := arith hc
        exact ⟨m, .BoolV (decide (i = j)), by
          rw [fevalA]; simp only [ha, hb]; rw [hO.value_eq]; simp, _, rfl⟩
      · obtain ⟨m, _, _, ha, ⟨i, rfl⟩, hb, ⟨j, rfl⟩⟩ :=
          hasClass_both hO (ih hc.1 hE) (ih hc.2 hE)
        exact ⟨m, .BoolV (decide (i = j)), by
          rw [fevalA]; simp only [ha, hb]; rw [hO.value_eq]; simp, _, rfl⟩
    · split at h
      · next hc =>
        cases h
        obtain ⟨m, _, ha, ⟨i, rfl⟩⟩ := ih hc hE
        exact ⟨m, _, by rw [fevalA, feval_bool_ok ha], _, rfl⟩
      · cases h
    · split at h
      · next hc =>
        cases h
        exact (hasClass_junction hO fun e he =>
          ih (of_decide_eq_true (List.all_eq_true.mp hc e he)) hE).1
      · cases h
    · split at h
      · next hc =>
        cases h
        exact (hasClass_junction hO fun e he =>
          ih (of_decide_eq_true (List.all_eq_true.mp hc e he)) hE).2
      · cases h
    · next q a b =>
      split at h
      swap
      · cases h
      next hc =>
      obtain ⟨ka, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨kb, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨m0, _, hq, ⟨t, rfl⟩⟩ := ih hc hE
      obtain ⟨m, va, vb, h1, h2, h3, h4⟩ := hasClass_both hO (ih ha hE) (ih hb hE)
      have hq := feval_bool_ok ((feval_mono_all hO (Int.le_max_left m0 m) q env).ok hq)
      have h1 := (feval_mono_all hO (Int.le_max_right m0 m) a env).ok h1
      have h3 := (feval_mono_all hO (Int.le_max_right m0 m) b env).ok h3
      cases t
      · refine ⟨max m0 m, vb, by rw [fevalA, hq]; simpa using h3, ?_⟩
        split
        · next hk => exact hk ▸ h4
        · trivial
      · refine ⟨max m0 m, va, by rw [fevalA, hq]; simpa using h1, ?_⟩
        split
        · exact h2
        · trivial
    · split at h
      swap
      · cases h
      next hc =>
      cases h
      obtain ⟨m, vs, hvs, hcs⟩ := hasClass_list hO (g := fun e => (classOf F n Γ e).getD .any)
        fun e he => ih (eq_some_getD (List.all_eq_true.mp hc e he)) hE
      exact ⟨m, _, by rw [fevalA, hvs], vs, rfl, ValClass.areAll_of hcs⟩
    · next a i =>
      split at h
      swap
      · cases h
      next cs hc =>
      obtain ⟨m, _, hv, vs, rfl, hcs⟩ := ih hc hE
      obtain ⟨v, hn, hcv⟩ := ValClass.nth_is hcs h
      exact ⟨m, v, by rw [fevalA, hv]; exact hn, hcv⟩
    · next f tps es =>
      split at h
      swap
      · cases h
      next ps b hf =>
      split at h
      swap
      · cases h
      next hc =>
      obtain ⟨m, vs, hvs, hcs⟩ := hasClass_list hO (g := fun e => (classOf F n Γ e).getD .any)
        fun e he => ih (eq_some_getD (List.all_eq_true.mp hc.1 e he)) hE
      obtain ⟨bs, hbs, hE'⟩ := classEnv_bind hcs hc.2
      obtain ⟨k0, v0, hv0, hcv⟩ := ih h hE'
      obtain ⟨k, hk, hv⟩ := call_of_val hO hF hf hbs hv0 m tps (env_types env)
      exact ⟨k, v0, by rw [fevalA, feval_list_le hO hk hvs]; exact hv, hcv⟩
    · cases h

end Inox.Joined
