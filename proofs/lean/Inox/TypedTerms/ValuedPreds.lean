/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Negation
import Inox.ExprEq

/-!
# Predicates with calls that are known to have values

`negs` reads the predicates of the fragment of `tk`, whose expressions always have values. Other
expressions may have none, such as the applications of a function value, but are known to have one
where the query says so. `negsA` reads the predicates that are made of these, given as the list `V`:
where one doesn't hold, one of the predicates that it gives does (`negsA_ok`).
-/

namespace Inox.TypedTerms

open Inox.Bridge Inox.Semantics Inox.Lowered

set_option linter.unusedSectionVars false

/-- The kind of the operation `e` of the variables `a`, `b` and `c` of the kinds of `Γ`. -/
def opK (Γ : List (Id × SK)) (e : Expr) : Option SK := (tk false [] Γ e).map (·.1)

/-- The kind of the operation `op` of an operand of the kind `ka`. -/
def un (op : Expr → Expr) (ka : Option SK) : Option SK :=
  ka.bind fun ka => opK [("a", ka)] (op (.Variable "a"))

/-- The kind of the operation `op` of operands of the kinds `ka` and `kb`. -/
def bin (op : Expr → Expr → Expr) (ka kb : Option SK) : Option SK :=
  ka.bind fun ka => kb.bind fun kb =>
    opK [("a", ka), ("b", kb)] (op (.Variable "a") (.Variable "b"))

mutual
/-- The kind of the value of `e`, where the expressions of `V` have values of their kinds and the
variables those of `Γ`. -/
def valA (fk : GFK) (V : List (Expr × SK)) (Γ : List (Id × SK)) (e : Expr) : Option SK :=
  match tk false fk Γ e with
  | some (k, _) => some k
  | none => match V.find? fun p => exprBeq p.1 e with
    | some (_, k) => some k
    | none => match e with
      | .Not a => un .Not (valA fk V Γ a)
      | .Equals a b => bin .Equals (valA fk V Γ a) (valA fk V Γ b)
      | .Implies a b => bin .Implies (valA fk V Γ a) (valA fk V Γ b)
      | .LessThan a b => bin .LessThan (valA fk V Γ a) (valA fk V Γ b)
      | .LessEquals a b => bin .LessEquals (valA fk V Γ a) (valA fk V Γ b)
      | .GreaterThan a b => bin .GreaterThan (valA fk V Γ a) (valA fk V Γ b)
      | .GreaterEquals a b => bin .GreaterEquals (valA fk V Γ a) (valA fk V Γ b)
      | .Plus a b => bin .Plus (valA fk V Γ a) (valA fk V Γ b)
      | .Minus a b => bin .Minus (valA fk V Γ a) (valA fk V Γ b)
      | .Times a b => bin .Times (valA fk V Γ a) (valA fk V Γ b)
      | .And es => if allB fk V Γ es then some .bool else none
      | .Or es => if allB fk V Γ es then some .bool else none
      | _ => none
/-- The expressions are all of Booleans. -/
def allB (fk : GFK) (V : List (Expr × SK)) (Γ : List (Id × SK)) : List Expr → Bool
  | [] => true
  | e :: es => decide (valA fk V Γ e = some .bool) && allB fk V Γ es
end

/-- Predicates of which one holds where `e` doesn't, to the depth `n`, where the expressions of `V`
have values. -/
def negsA (nt : Bool) (fs : List FunDef) (fk : GFK) (V : List (Expr × SK)) :
    Nat → List (Id × SK) → Expr → Option (List Expr)
  | 0, _, _ => none
  | n + 1, Γ, e =>
    if valA fk V Γ e = some .bool then some [.Not e]
    else match e with
      | .Assume a b => match negsA nt fs fk V n Γ a, negsA nt fs fk V n Γ b with
        | some l, some l' => some (l ++ l')
        | _, _ => none
      | .And es => allSome (negsA nt fs fk V n Γ) es
      | .Implies c b => match valA fk V Γ c, negsA nt fs fk V n Γ b with
        | some .bool, some l => some (l.map fun q => .And [c, q])
        | _, _ => none
      | _ => negs nt fs fk (n + 1) Γ e

section
variable {O : Oracle} {P : Program} {fk : GFK} {V : List (Expr × SK)} {Γ : List (Id × SK)} {env : Env}

/-- The expressions of `V` have values of their kinds. -/
def Valued (O : Oracle) (P : Program) (env : Env) (V : List (Expr × SK)) : Prop :=
  ∀ p ∈ V, ∃ v, Evs O P env p.1 v ∧ p.2.has v

theorem fkOk_nil (P : Program) : fkOk false P [] = true := rfl

theorem opK_ok (hO : O.Sound) {Δ : List (Id × SK)} {e : Expr} {k : SK} (h : opK Δ e = some k)
    {E : Env} (hE : EnvK Δ E) : ∃ v, Evs O P E e v ∧ k.has v := by
  obtain ⟨⟨k', n⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨v, hv, hk⟩ := tk_total hO (fkOk_nil P) h1 hE
  exact ⟨v, ⟨_, hv⟩, hk⟩

theorem evs_var {E : Env} {x : Id} {v : Value} (h : lookup_var (env_vars E) x = .Ok v) (n : Int) :
    feval noGraph O P n E (.Variable x) = .Ok v := by
  show fevalA _ _ _ _ _ _ _ = _
  rw [fevalA, h]

/-- An operation has the value that it has of variables of the values of its operands. -/
theorem un_ok (hO : O.Sound) {op : Expr → Expr}
    (hop : ∀ (n : Int) (E E' : Env) (a a' : Expr), feval noGraph O P n E a = feval noGraph O P n E' a' →
      feval noGraph O P n E (op a) = feval noGraph O P n E' (op a'))
    {a : Expr} {ka k : SK} {v : Value} (ha : Evs O P env a v) (hka : ka.has v)
    (h : opK [("a", ka)] (op (.Variable "a")) = some k) : ∃ w, Evs O P env (op a) w ∧ k.has w := by
  obtain ⟨n, ha⟩ := ha
  let E : Env := .Env [] [.Binding "a" v]
  have hE : EnvK [("a", ka)] E := by
    intro x j hx
    simp only [List.lookup_cons, List.lookup_nil] at hx
    split at hx
    · next hxa =>
      cases hx
      rw [beq_iff_eq] at hxa
      subst hxa
      exact ⟨v, by simp [E, env_vars, lookup_var], hka⟩
    · cases hx
  obtain ⟨w, ⟨m, hm⟩, hw⟩ := opK_ok (P := P) hO h hE
  refine ⟨w, ⟨max n m, ?_⟩, hw⟩
  rw [hop _ env E a (.Variable "a") ((evs_mono hO (Int.le_max_left n m) ha).trans
    (evs_var (by simp [E, env_vars, lookup_var]) _).symm)]
  exact evs_mono hO (Int.le_max_right n m) hm

/-- `un_ok` for operations of two operands. -/
theorem bin_ok (hO : O.Sound) {op : Expr → Expr → Expr}
    (hop : ∀ (n : Int) (E E' : Env) (a a' b b' : Expr),
      feval noGraph O P n E a = feval noGraph O P n E' a' →
      feval noGraph O P n E b = feval noGraph O P n E' b' →
      feval noGraph O P n E (op a b) = feval noGraph O P n E' (op a' b'))
    {a b : Expr} {ka kb k : SK} {v u : Value} (ha : Evs O P env a v) (hka : ka.has v)
    (hb : Evs O P env b u) (hkb : kb.has u)
    (h : opK [("a", ka), ("b", kb)] (op (.Variable "a") (.Variable "b")) = some k) :
    ∃ w, Evs O P env (op a b) w ∧ k.has w := by
  obtain ⟨n, ha⟩ := ha
  obtain ⟨n', hb⟩ := hb
  let E : Env := .Env [] [.Binding "a" v, .Binding "b" u]
  have hE : EnvK [("a", ka), ("b", kb)] E := by
    intro x j hx
    simp only [List.lookup_cons, List.lookup_nil] at hx
    split at hx
    · next hxa =>
      cases hx
      rw [beq_iff_eq] at hxa
      subst hxa
      exact ⟨v, by simp [E, env_vars, lookup_var], hka⟩
    · split at hx
      · next hxb =>
        cases hx
        rw [beq_iff_eq] at hxb
        subst hxb
        exact ⟨u, by simp [E, env_vars, lookup_var], hkb⟩
      · cases hx
  obtain ⟨w, ⟨m, hm⟩, hw⟩ := opK_ok (P := P) hO h hE
  let N := max (max n n') m
  refine ⟨w, ⟨N, ?_⟩, hw⟩
  rw [hop _ env E a (.Variable "a") b (.Variable "b")
    ((evs_mono hO (show n ≤ N by omega) ha).trans
      (evs_var (by simp [E, env_vars, lookup_var]) _).symm)
    ((evs_mono hO (show n' ≤ N by omega) hb).trans
      (evs_var (by simp [E, env_vars, lookup_var]) _).symm)]
  exact evs_mono hO (show m ≤ N by omega) hm

/-- Conjunctions and disjunctions of Booleans have values. -/
theorem evs_bools (hO : O.Sound) : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ b, Evs O P env e (.BoolV b)) →
      (∃ b, Evs O P env (.And es) (.BoolV b)) ∧ ∃ b, Evs O P env (.Or es) (.BoolV b)
  | [], _ => ⟨⟨true, 0, by show fevalA _ _ _ _ _ _ _ = _; rw [fevalA, feval_andA]⟩,
      ⟨false, 0, by show fevalA _ _ _ _ _ _ _ = _; rw [fevalA, feval_orA]⟩⟩
  | e :: es, h => by
    obtain ⟨b, n, h1⟩ := h e List.mem_cons_self
    obtain ⟨⟨c, m, h2⟩, ⟨d, m', h3⟩⟩ := evs_bools hO fun e he => h e (List.mem_cons_of_mem _ he)
    let N := max (max n m) m'
    have h1 := boolA_ok (evs_mono hO (show n ≤ N by omega) h1)
    have h2 : fevalA (asmC noGraph O P) noGraph O P N env (.And es) = _ :=
      evs_mono hO (show m ≤ N by omega) h2
    have h3 : fevalA (asmC noGraph O P) noGraph O P N env (.Or es) = _ :=
      evs_mono hO (show m' ≤ N by omega) h3
    rw [fevalA] at h2
    rw [fevalA] at h3
    refine ⟨⟨b && c, N, ?_⟩, ⟨b || d, N, ?_⟩⟩ <;> show fevalA _ _ _ _ _ _ _ = _
    · rw [fevalA, feval_andA, h1]; cases b <;> simp [h2]
    · rw [fevalA, feval_orA, h1]; cases b <;> simp [h3]

variable (hO : O.Sound) (hfk : fkOk false P fk = true)
  (hV : Valued O P env V) (hE : EnvK Γ env)
include hO hfk hV hE

mutual
/-- An expression of the kind `k` by `valA` has a value of it. -/
theorem valA_ok : ∀ (e : Expr) {k : SK}, valA fk V Γ e = some k →
    ∃ v, Evs O P env e v ∧ k.has v
  | e, k, h => by
    have un' : ∀ {op : Expr → Expr} {a : Expr}, (∀ {k}, valA fk V Γ a = some k →
        ∃ v, Evs O P env a v ∧ k.has v) → un op (valA fk V Γ a) = some k →
        (∀ (n : Int) (E E' : Env) (a a' : Expr),
          feval noGraph O P n E a = feval noGraph O P n E' a' →
          feval noGraph O P n E (op a) = feval noGraph O P n E' (op a')) →
        ∃ v, Evs O P env (op a) v ∧ k.has v := fun ih h hop => by
      obtain ⟨ka, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, hk⟩ := ih ha
      exact un_ok hO hop hv hk h
    have bin' : ∀ {op : Expr → Expr → Expr} {a b : Expr}, (∀ {k}, valA fk V Γ a = some k →
        ∃ v, Evs O P env a v ∧ k.has v) → (∀ {k}, valA fk V Γ b = some k →
        ∃ v, Evs O P env b v ∧ k.has v) → bin op (valA fk V Γ a) (valA fk V Γ b) = some k →
        (∀ (n : Int) (E E' : Env) (a a' b b' : Expr),
          feval noGraph O P n E a = feval noGraph O P n E' a' →
          feval noGraph O P n E b = feval noGraph O P n E' b' →
          feval noGraph O P n E (op a b) = feval noGraph O P n E' (op a' b')) →
        ∃ v, Evs O P env (op a b) v ∧ k.has v := fun iha ihb h hop => by
      obtain ⟨ka, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨kb, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, hk⟩ := iha ha
      obtain ⟨u, hu, hk'⟩ := ihb hb
      exact bin_ok hO hop hv hk hu hk' h
    rw [valA.eq_def] at h
    split at h
    · next k' n hk =>
      cases h
      obtain ⟨v, hv, hkv⟩ := tk_total hO hfk hk hE
      exact ⟨v, ⟨_, hv⟩, hkv⟩
    split at h
    · next e' k' hf =>
      cases h
      have := exprBeq_eq _ _ (List.find?_some (p := fun p : Expr × SK => exprBeq p.1 e) hf)
      subst this
      exact hV _ (List.mem_of_find?_eq_some hf)
    split at h
    · next a _ _ =>
      exact un' (valA_ok a) h fun n E E' a a' ha => by
        change fevalA _ _ _ _ _ _ _ = fevalA _ _ _ _ _ _ _ at ha
        show fevalA _ _ _ _ _ _ _ = fevalA _ _ _ _ _ _ _
        simp only [fevalA, feval_boolA, ha]
    iterate 9
      · next a b _ _ =>
        exact bin' (valA_ok a) (valA_ok b) h fun n E E' a a' b b' ha hb => by
          change fevalA _ _ _ _ _ _ _ = fevalA _ _ _ _ _ _ _ at ha hb
          show fevalA _ _ _ _ _ _ _ = fevalA _ _ _ _ _ _ _
          first
          | simp only [fevalA, ha, hb]; done
          | simp only [fevalA, feval_boolA, ha, hb]
    · next es _ _ =>
      split at h
      · next hb =>
        cases h
        obtain ⟨b, hb⟩ := (evs_bools hO (allB_ok es hb)).1
        exact ⟨_, hb, b, rfl⟩
      · cases h
    · next es _ _ =>
      split at h
      · next hb =>
        cases h
        obtain ⟨b, hb⟩ := (evs_bools hO (allB_ok es hb)).2
        exact ⟨_, hb, b, rfl⟩
      · cases h
    · cases h
theorem allB_ok : ∀ (es : List Expr), allB fk V Γ es = true →
    ∀ e ∈ es, ∃ b, Evs O P env e (.BoolV b)
  | [], _, _, h => by cases h
  | e :: es, h, e', he => by
    simp only [allB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp he with he | he
    · obtain ⟨_, hv, b, rfl⟩ := valA_ok e h.1
      rw [he]
      exact ⟨b, hv⟩
    · exact allB_ok es h.2 e' he
end

end

/-- One of the predicates of `negsA` holds, unless the predicate does. -/
theorem negsA_ok {O : Oracle} (hO : O.Sound) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    {fk : GFK} (hfk : fkOk false (.Program fs cs ss is fe ft) fk = true) {nt : Bool}
    {V : List (Expr × SK)} {Γ : List (Id × SK)} {env : Env}
    (hV : Valued O (.Program fs cs ss is fe ft) env V) (hE : EnvK Γ env)
    (hnt : nt = true → env_types env = []) :
    ∀ (n : Nat) {e : Expr} {l : List Expr}, negsA nt fs fk V n Γ e = some l →
      Evs O (.Program fs cs ss is fe ft) env e (.BoolV true) ∨
        ∃ q ∈ l, Evs O (.Program fs cs ss is fe ft) env q (.BoolV true)
  | 0, _, _, h => by cases h
  | n + 1, e, l, h => by
    have ih := fun {e l} => negsA_ok hO hfk hV hE hnt n (e := e) (l := l)
    have hbool : ∀ {c}, valA fk V Γ c = some .bool →
        ∃ b, Evs O (.Program fs cs ss is fe ft) env c (.BoolV b) := fun h => by
      obtain ⟨v, hv, b, rfl⟩ := valA_ok hO hfk hV hE _ h
      exact ⟨b, hv⟩
    unfold negsA at h
    split at h
    · next hk =>
      cases h
      obtain ⟨b, hb⟩ := hbool hk
      cases b
      · exact .inr ⟨_, List.mem_singleton_self _, evs_not hb⟩
      · exact .inl hb
    · split at h
      · -- an assumption
        next a b _ =>
        split at h
        · next l1 l2 h1 h2 =>
          cases h
          rcases ih h1 with ha | ⟨q, hq, hqv⟩
          · rcases ih h2 with hb | ⟨q, hq, hqv⟩
            · left
              obtain ⟨n1, ha⟩ := ha
              obtain ⟨n2, hb⟩ := hb
              refine ⟨max n1 n2, ?_⟩
              show fevalA _ _ _ _ _ _ _ = _
              rw [fevalA, boolA_ok (evs_mono hO (Int.le_max_left n1 n2) ha)]
              simpa using evs_mono hO (Int.le_max_right n1 n2) hb
            · exact .inr ⟨q, List.mem_append_right _ hq, hqv⟩
          · exact .inr ⟨q, List.mem_append_left _ hq, hqv⟩
        · cases h
      · -- a conjunction
        next es _ =>
        by_cases hall : ∀ e ∈ es, Evs O (.Program fs cs ss is fe ft) env e (.BoolV true)
        · exact .inl (evs_and hO hall)
        · simp only [not_forall] at hall
          obtain ⟨e, he, hne⟩ := hall
          obtain ⟨l', hl', hsub⟩ := allSome_spec h e he
          rcases ih hl' with h | ⟨q, hq, hqv⟩
          · exact absurd h hne
          · exact .inr ⟨q, hsub hq, hqv⟩
      · -- an implication
        next c b _ =>
        split at h
        · next l1 hc h1 =>
          cases h
          obtain ⟨b0, hcv⟩ := hbool hc
          cases b0
          · left
            obtain ⟨n1, hcv⟩ := hcv
            refine ⟨n1, ?_⟩
            show fevalA _ _ _ _ _ _ _ = _
            rw [fevalA, boolA_ok hcv]; simp
          · rcases ih h1 with hb | ⟨q, hq, hqv⟩
            · left
              obtain ⟨n1, hcv⟩ := hcv
              obtain ⟨n2, hb⟩ := hb
              refine ⟨max n1 n2, ?_⟩
              show fevalA _ _ _ _ _ _ _ = _
              rw [fevalA, boolA_ok (evs_mono hO (Int.le_max_left n1 n2) hcv),
                boolA_ok (evs_mono hO (Int.le_max_right n1 n2) hb)]
              simp
            · exact .inr ⟨_, List.mem_map_of_mem hq, evs_and2 hO hcv hqv⟩
        · cases h
      · exact negs_ok hO hfk _ h hE hnt

end Inox.TypedTerms
