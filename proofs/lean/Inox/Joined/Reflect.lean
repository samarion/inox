/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamRuns
import Inox.Lowered.CheckSound
import Inox.Lowered.Total
import Inox.ExprEq

/-!
# Where a lowered expression has a value only if the input has one

An expression of the input that has a value is lowered to one that has it too (`LinkSim.low`).
The converse is false: the lowering drops the value of an unused let, so `let x = 1 / 0 in y` is
lowered to `y`, and it lowers an error to any expression. So the lowered body of a function or of
a lambda may have a value where the body of the input has none.

`reflB` accepts pairs of an expression and one that it is lowered to for which the converse holds
(`reflB_sound`): each operand that the evaluation of the input reads can't get stuck (`totalB`),
or has its lowering read as well (`readsB`), with `reflB` again. It follows calls into the bodies
of the functions, and takes that applications of function values reflect (`AppRefl`), which the
graph of the link gives. The weakest premise about a let is that its value has one wherever the
lowered expression does, and this is what `reflB` asks of it.
-/

namespace Inox.Lowered

open Inox.Semantics Inox.Encoded Inox.FMono

set_option linter.unusedSectionVars false

/-! ## The operations of two operands -/

/-- An operation that evaluates both of its operands, by a number that says which. -/
def binOp : Expr → Option (Nat × Expr × Expr)
  | .Plus a b => some (0, a, b)
  | .Minus a b => some (1, a, b)
  | .Times a b => some (2, a, b)
  | .LessThan a b => some (3, a, b)
  | .GreaterThan a b => some (4, a, b)
  | .LessEquals a b => some (5, a, b)
  | .GreaterEquals a b => some (6, a, b)
  | .Division a b => some (7, a, b)
  | .Remainder a b => some (8, a, b)
  | .Modulo a b => some (9, a, b)
  | _ => none

/-- The Boolean value of a comparison. -/
def cmpV : Result Bool → Result Value
  | .Ok r => .Ok (.BoolV r)
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

/-- The operation of the number `i` of `binOp`. -/
def opOf : Nat → Value → Value → Result Value
  | 0, a, b => arith_plus a b
  | 1, a, b => arith_minus a b
  | 2, a, b => arith_times a b
  | 3, a, b => cmpV (arith_lt a b)
  | 4, a, b => cmpV (arith_lt b a)
  | 5, a, b => cmpV (arith_le a b)
  | 6, a, b => cmpV (arith_le b a)
  | 7, a, b => arith_div a b
  | 8, a, b => arith_rem a b
  | _, a, b => arith_mod a b

theorem binOp_eval {e a b : Expr} {i : Nat} (h : binOp e = some (i, a, b)) (A : Asm) (G : Graph)
    (O : Oracle) (P : Program) (n : Int) (env : Env) :
    fevalA A G O P n env e = match fevalA A G O P n env a with
      | .Ok va => match fevalA A G O P n env b with
        | .Ok vb => opOf i va vb
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  cases e <;> simp only [binOp, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> rw [fevalA] <;> rfl

/-- The operations of integers other than divisions have values. -/
theorem opOf_int {i : Nat} (hi : i < 7) (x y : Int) : ∃ v, opOf i (.IntV x) (.IntV y) = .Ok v := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  all_goals first
    | exact ⟨_, rfl⟩
    | omega

/-- The operand that the lowering completes with the unit of its operation, as Logos reads it. -/
def dropUnit : Expr → Expr
  | .Plus a (.IntegerLiteral _) | .Times a (.IntegerLiteral _) => a
  | e => e

/-- The conclusion of an implication of `true`. -/
def ofTrue : Expr → Option Expr
  | .Implies (.BooleanLiteral true) x => some x
  | _ => none

theorem ofTrue_eq {e x : Expr} (h : ofTrue e = some x) : e = .Implies (.BooleanLiteral true) x := by
  unfold ofTrue at h
  split at h
  · cases h; rfl
  · cases h

/-- The operand of a negation. -/
def ofNot : Expr → Option Expr
  | .Not x => some x
  | _ => none

theorem ofNot_eq {e x : Expr} (h : ofNot e = some x) : e = .Not x := by
  cases e <;> simp_all [ofNot]

/-! ## What an expression reads -/

/-- The evaluation of `e` has a value only if that of `a` has one. -/
def readsB (a : Expr) : Expr → Bool
  | e@(.Not b) | e@(.UMinus b) | e@(.IfExpr b _ _) | e@(.Implies b _) =>
    Inox.exprBeq a e || readsB a b
  | e@(.Assume b c) | e@(.Equals b c) | e@(.Plus b c) | e@(.Minus b c) | e@(.Times b c)
  | e@(.LessThan b c) | e@(.GreaterThan b c) | e@(.LessEquals b c) | e@(.GreaterEquals b c)
  | e@(.Division b c) | e@(.Remainder b c) | e@(.Modulo b c) =>
    Inox.exprBeq a e || readsB a b || readsB a c
  | e => Inox.exprBeq a e

section Val
variable {G : Graph} {O : Oracle} {P : Program} {env : Env}

/-- The expression `e` has a value in `env`, with some fuel. -/
def HasVal (G : Graph) (O : Oracle) (P : Program) (env : Env) (e : Expr) : Prop :=
  ∃ n v, feval G O P n env e = .Ok v

theorem binOp_vals {e a b : Expr} {i : Nat} (h : binOp e = some (i, a, b)) {n : Int} {v : Value}
    (hv : feval G O P n env e = .Ok v) :
    ∃ va vb, feval G O P n env a = .Ok va ∧ feval G O P n env b = .Ok vb ∧
      opOf i va vb = .Ok v := by
  rw [binOp_eval h] at hv
  split at hv
  · next va ha =>
    split at hv
    · next vb hb => exact ⟨va, vb, ha, hb, hv⟩
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem bool_val {n : Int} {e : Expr} {b : Bool} (h : feval_bool G O P n env e = .Ok b) :
    feval G O P n env e = .Ok (.BoolV b) := by
  rw [feval_boolA] at h
  split at h
  · split at h
    · next hv => cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem val_bool' {n : Int} {e : Expr} {b : Bool} (h : feval G O P n env e = .Ok (.BoolV b)) :
    feval_bool G O P n env e = .Ok b := by
  rw [feval_boolA, h]

theorem equals_vals {a b : Expr} {n : Int} {v : Value}
    (hv : feval G O P n env (.Equals a b) = .Ok v) :
    ∃ va vb r, feval G O P n env a = .Ok va ∧ feval G O P n env b = .Ok vb ∧
      O.value_eq P n va vb = .Ok r := by
  rw [fevalA] at hv
  split at hv
  · next va ha =>
    split at hv
    · next vb hb =>
      split at hv
      · next r hr => exact ⟨va, vb, r, ha, hb, hr⟩
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem not_val {a : Expr} {n : Int} {v : Value} (hv : feval G O P n env (.Not a) = .Ok v) :
    ∃ b, feval G O P n env a = .Ok (.BoolV b) := by
  rw [fevalA] at hv
  split at hv
  · next b hb => exact ⟨b, bool_val hb⟩
  · cases hv
  · cases hv

theorem uminus_val {a : Expr} {n : Int} {v : Value} (hv : feval G O P n env (.UMinus a) = .Ok v) :
    ∃ w, feval G O P n env a = .Ok w := by
  rw [fevalA] at hv
  split at hv
  · next w hw => exact ⟨w, hw⟩
  · cases hv
  · cases hv

theorem ite_val {c a b : Expr} {n : Int} {v : Value}
    (hv : feval G O P n env (.IfExpr c a b) = .Ok v) :
    ∃ x, feval G O P n env c = .Ok (.BoolV x) ∧
      feval G O P n env (if x then a else b) = .Ok v := by
  rw [fevalA] at hv
  split at hv
  · next x hx =>
    refine ⟨x, bool_val hx, ?_⟩
    cases x <;> simpa using hv
  · cases hv
  · cases hv

theorem assume_val {c a : Expr} {n : Int} {v : Value}
    (hv : feval G O P n env (.Assume c a) = .Ok v) :
    feval G O P n env c = .Ok (.BoolV true) ∧ feval G O P n env a = .Ok v := by
  rw [fevalA] at hv
  split at hv
  · next x hx =>
    split at hv
    · next hb => subst hb; exact ⟨bool_val hx, hv⟩
    · cases hv
  · cases hv
  · cases hv

theorem implies_val {a b : Expr} {n : Int} {v : Value}
    (hv : feval G O P n env (.Implies a b) = .Ok v) :
    ∃ x, feval G O P n env a = .Ok (.BoolV x) ∧
      (x = true → ∃ y, feval G O P n env b = .Ok (.BoolV y)) := by
  rw [fevalA] at hv
  split at hv
  · next x hx =>
    refine ⟨x, bool_val hx, fun hb => ?_⟩
    subst hb
    simp only [↓reduceDIte] at hv
    split at hv
    · next y hy => exact ⟨y, bool_val hy⟩
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem and_val {a : Expr} {es : List Expr} {n : Int} {v : Value}
    (hv : feval G O P n env (.And (a :: es)) = .Ok v) :
    ∃ x, feval G O P n env a = .Ok (.BoolV x) ∧
      (x = true → feval G O P n env (.And es) = .Ok v) := by
  rw [fevalA, feval_andA] at hv
  split at hv
  · next x hx =>
    refine ⟨x, bool_val hx, fun hb => ?_⟩
    subst hb
    rw [fevalA]
    simpa using hv
  · cases hv
  · cases hv

theorem or_val {a : Expr} {es : List Expr} {n : Int} {v : Value}
    (hv : feval G O P n env (.Or (a :: es)) = .Ok v) :
    ∃ x, feval G O P n env a = .Ok (.BoolV x) ∧
      (x = false → feval G O P n env (.Or es) = .Ok v) := by
  rw [fevalA, feval_orA] at hv
  split at hv
  · next x hx =>
    refine ⟨x, bool_val hx, fun hb => ?_⟩
    subst hb
    rw [fevalA]
    simpa using hv
  · cases hv
  · cases hv

theorem readsB_sound {a : Expr} : ∀ {e : Expr}, readsB a e = true → HasVal G O P env e →
    HasVal G O P env a := by
  intro e
  induction e using readsB.induct with
  | case1 b ih | case2 b ih | case3 b _ _ ih | case4 b _ ih =>
    intro h hv
    simp only [readsB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Inox.exprBeq_eq _ _ h ▸ hv
    · obtain ⟨n, v, hv⟩ := hv
      refine ih h ?_
      first
        | exact ⟨n, _, (not_val hv).choose_spec⟩
        | exact ⟨n, _, (uminus_val hv).choose_spec⟩
        | exact ⟨n, _, (ite_val hv).choose_spec.1⟩
        | exact ⟨n, _, (implies_val hv).choose_spec.1⟩
  | case17 e =>
    intro h hv
    unfold readsB at h
    split at h <;> first
      | exact Inox.exprBeq_eq _ _ h ▸ hv
      | simp_all
  | _ b c ihb ihc =>
    intro h hv
    simp only [readsB, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact Inox.exprBeq_eq _ _ h ▸ hv
    all_goals
      obtain ⟨n, v, hv⟩ := hv
      first | refine ihb h ?_ | refine ihc h ?_
      first
        | exact ⟨n, _, (binOp_vals rfl hv).choose_spec.choose_spec.1⟩
        | exact ⟨n, _, (binOp_vals rfl hv).choose_spec.choose_spec.2.1⟩
        | exact ⟨n, _, (assume_val hv).1⟩
        | exact ⟨n, _, (assume_val hv).2⟩
        | exact ⟨n, _, (equals_vals hv).choose_spec.choose_spec.choose_spec.1⟩
        | exact ⟨n, _, (equals_vals hv).choose_spec.choose_spec.choose_spec.2.1⟩

/-- The functions that `F` gives, with their parameters and bodies, are those of `P`, which the
graph `G` doesn't answer. -/
def Defines (G : Graph) (P : Program) (F : Id → Option (List Id × Expr)) : Prop :=
  ∀ f ps b, F f = some (ps, b) → G f = none ∧ match P with
    | .Program fs _ _ _ _ _ => ∃ f0 Ts U, lookup_fun fs f = .Ok (.FunDef f0 [] ps Ts U b)

theorem call_body {F : Id → Option (List Id × Expr)} (hF : Defines G P F) {f : Id} {ps : List Id}
    {b : Expr} (hf : F f = some (ps, b)) {n : Int} {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {v : Value} (h : fcall G O P n f tps tenv vs = .Ok v) :
    ∃ bs, bind_all ps vs = .Ok bs ∧ HasVal G O P (.Env [] bs) b := by
  obtain ⟨hG, hl⟩ := hF f ps b hf
  cases P with
  | Program fs _ _ _ _ _ =>
  obtain ⟨f0, Ts, U, hl⟩ := hl
  rw [fcallA] at h
  split at h
  · cases h
  simp only [hG, hl] at h
  split at h
  · next bs hbs => exact ⟨bs, hbs, _, _, by simpa only [bind_types] using h⟩
  · cases h
  · cases h

theorem call_of_val (hO : O.Sound) {F : Id → Option (List Id × Expr)} (hF : Defines G P F)
    {f : Id} {ps : List Id} {b : Expr} (hf : F f = some (ps, b)) {vs : List Value}
    {bs : List Binding} (hbs : bind_all ps vs = .Ok bs) {k : Int} {v : Value}
    (hv : feval G O P k (.Env [] bs) b = .Ok v) (n : Int) (tps : List Ty)
    (tenv : List TypeBinding) : ∃ m, n ≤ m ∧ fcall G O P m f tps tenv vs = .Ok v := by
  obtain ⟨hG, hl⟩ := hF f ps b hf
  cases P with
  | Program fs _ _ _ _ _ =>
  obtain ⟨f0, Ts, U, hl⟩ := hl
  refine ⟨max (max k n) 0 + 1, by omega, ?_⟩
  rw [fcallA, dite_eq_right (by omega)]
  simp only [hG, hl, hbs, bind_types]
  exact (feval_mono_all hO (by omega) b _).ok hv

theorem call_of_body (hO : O.Sound) {F : Id → Option (List Id × Expr)} (hF : Defines G P F)
    {f : Id} {ps : List Id} {b : Expr} (hf : F f = some (ps, b)) {vs : List Value}
    {bs : List Binding} (hbs : bind_all ps vs = .Ok bs) (h : HasVal G O P (.Env [] bs) b)
    (n : Int) (tps : List Ty) (tenv : List TypeBinding) :
    ∃ m v, n ≤ m ∧ fcall G O P m f tps tenv vs = .Ok v := by
  obtain ⟨k, v, hv⟩ := h
  obtain ⟨m, hm, h⟩ := call_of_val hO hF hf hbs hv n tps tenv
  exact ⟨m, v, hm, h⟩

end Val

/-! ## The check -/

/-- **Whether `e` has a value wherever `e'`, which it is lowered to, has one**, in at most `n`
steps, where `F` and `F'` give the parameters and the bodies of the functions of the input and of
the lowered program, and the function values that the functions of `K` apply reflect
(`reflB_sound`). -/
def reflB (S : LSig) (K : Id → Bool) (F F' : Id → Option (List Id × Expr)) :
    Nat → (Id → Option (Expr × LK)) → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, e' =>
    let lc := lowersCheck S 1000
    let re := reflB S K F F' n
    let args (Γ : Id → Option (Expr × LK)) (es es' : List Expr) (ks : List LK) : Bool :=
      decide (es.length = es'.length) && (es.zip es').all (fun p => re Γ p.1 p.2) &&
        lc Γ (.Tuple es) (.Tuple es') (.tuple ks)
    let int2 (a b a' b' : Expr) : Bool :=
      re Γ a a' && lc Γ a a' .int && re Γ b b' && lc Γ b b' .int
    totalB 1000 Γ e .any ||
    (match ofTrue e' with
      | some x => re Γ e x
      | none => false) ||
    (match binOp e, binOp e' with
      | some (i, a, b), some (j, a', b') =>
        (decide (i < 7) && (int2 a b a' b' || int2 a b a' (dropUnit b'))) ||
        (decide (i = j) && re Γ a a' && lc Γ a a' .prim && re Γ b b' && lc Γ b b' .prim)
      | _, _ => false) ||
    match e, e' with
    | .Variable x, _ => (Γ x).isSome
    | .Let x a b, e' =>
      (match findVar x 1000 b e' with
        | some a' => (totalB 1000 Γ a .any || (readsB a' e' && re Γ a a')) &&
          [LK.int, .real, .prim, .any].any fun k =>
            lc Γ a a' k && re (bindCtx Γ x (some (a', k))) b e'
        | none => false) ||
      (totalB 1000 Γ a .any && re (bindCtx Γ x none) b e')
    | .Not a, e' =>
      (match ofNot e' with
        | some a' => re Γ a a' && lc Γ a a' .prim
        | none => false) ||
      match binOp a, binOp e' with
      | some (i, x, y), some (_, x', y') => decide (3 ≤ i) && decide (i < 7) && int2 x y x' y'
      | _, _ => false
    | .UMinus a, .UMinus a' => re Γ a a' && lc Γ a a' .int
    | .Equals a b, .Equals a' b' =>
      re Γ a a' && lc Γ a a' .prim && re Γ b b' && lc Γ b b' .prim
    | .IfExpr c a b, .IfExpr c' a' b' => re Γ c c' && lc Γ c c' .prim && re Γ a a' && re Γ b b'
    | .Assume c a, .Assume c' a' => re Γ c c' && lc Γ c c' .prim && re Γ a a'
    | .Implies a b, .Implies a' b' =>
      re Γ a a' && lc Γ a a' .prim && re Γ b b' && lc Γ b b' .prim
    | .Implies a b, .Or [na, b'] =>
      re Γ (.Not a) na && lc Γ (.Not a) na .prim && re Γ b b' && lc Γ b b' .prim
    | .And [], _ | .Or [], _ => true
    | .And (a :: es), .And (a' :: es') =>
      re Γ a a' && lc Γ a a' .prim && re Γ (.And es) (.And es')
    | .Or (a :: es), .Or (a' :: es') =>
      re Γ a a' && lc Γ a a' .prim && re Γ (.Or es) (.Or es')
    | .FunctionInvocation f _ es, .FunctionInvocation g _ es' =>
      match S.funs f, F f, F' g with
      | some (_, ks, _), some (ps, b), some (ys, b') =>
        args Γ es es' ks && decide ys.Nodup && decide (ps.length = es.length) &&
          re (Inox.Joined.lamBodyCtx (fun _ => none) ps ys ks) b b'
      | _, _, _ => false
    | .Application f es, .FunctionInvocation g _ (f' :: es') =>
      match S.apps g with
      | some (ks, _) => re Γ f f' && lc Γ f f' (.code g) && args Γ es es' ks && K g
      | none => false
    | .Application (.Variable x) es, .Application f' es' =>
      match Γ x with
      | some (_, .fn h m) => match S.apps h with
        | some (ks, _) => re Γ (.Variable x) f' && lc Γ (.Variable x) f' (.fn h m) &&
            args Γ es es' ks && K h && decide (ks.length = m)
        | none => false
      | _ => false
    | _, _ => false

section Sound
variable {G : Graph} {O : Oracle} {P Ps : Program} {S : LSig} {C : Codes} {Cd : Id → Value → Prop}
  {CT : DCodes} {K : Id → Bool} {F F' : Id → Option (List Id × Expr)}

/-- The graph `G` answers the codes of the function values that the functions of `K` apply only
where their applications have values. -/
def AppRefl (K : Id → Bool) (G : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Id → Value → Prop)
    (CT : DCodes) : Prop :=
  ∀ g ks k, S.apps g = some (ks, k) → K g = true → ∃ gg, G g = some gg ∧
    ∀ w, Cd g w → ∀ w', (∀ ps b e, w = .ClosureV ps b e →
      ∃ j B, w' = .IntV j ∧ codesAt CT g C j = some B ∧ B w) →
    ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
    ∀ r, gg (w' :: vs') = .Ok r → ∃ n v, fapply noGraph O Ps n w vs = .Ok v

/-- Two values with some fuel are values with the same fuel. -/
theorem hasVal_both (hO : O.Sound) {env : Env} {a b : Expr} (ha : HasVal G O P env a)
    (hb : HasVal G O P env b) :
    ∃ n va vb, feval G O P n env a = .Ok va ∧ feval G O P n env b = .Ok vb := by
  obtain ⟨n, va, hva⟩ := ha
  obtain ⟨m, vb, hvb⟩ := hb
  exact ⟨max n m, va, vb, (feval_mono_all hO (by omega) a env).ok hva,
    (feval_mono_all hO (by omega) b env).ok hvb⟩

/-- An expression has one value, whatever the fuel. -/
theorem val_uniq (hO : O.Sound) {env : Env} {a : Expr} {n m : Int} {v w : Value}
    (h : feval G O P n env a = .Ok v) (h' : feval G O P m env a = .Ok w) : v = w := by
  have h1 := (feval_mono_all hO (Int.le_max_left n m) a env).ok h
  have h2 := (feval_mono_all hO (Int.le_max_right n m) a env).ok h'
  rw [h1] at h2
  cases h2
  rfl

variable (hO : O.Sound) (hsim : LinkSim G O P Ps S C Cd CT)

include hO hsim in
/-- An expression and its lowering, where both have values, have values that relate. -/
theorem low_rel {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (hl : lowersCheck S 1000 Γ e e' k = true) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (ht : env_types env = [])
    {n m : Int} {v v' : Value} (h : feval noGraph O Ps n env e = .Ok v)
    (h' : feval G O P m env' e' = .Ok v') : Has S.kinds Cd k v ∧ VK S.cmap C k v v' CT := by
  obtain ⟨hk, w, hw, B', hB'⟩ := hsim.low ((lowers_sound _ _).1 _ _ _ _ hl) hE ht n v h
  cases val_uniq hO (hB' B' le_rfl) h'
  exact ⟨hk, hw⟩

include hO hsim in
/-- `low_rel` at the kind of primitive values: they are the same. -/
theorem low_prim {Γ : Id → Option (Expr × LK)} {e e' : Expr}
    (hl : lowersCheck S 1000 Γ e e' .prim = true) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (ht : env_types env = [])
    {n m : Int} {v v' : Value} (h : feval noGraph O Ps n env e = .Ok v)
    (h' : feval G O P m env' e' = .Ok v') : v' = v ∧ IsPrim v = true := by
  obtain ⟨hk, hw⟩ := low_rel hO hsim hl hE ht h h'
  have hp := has_primLike rfl hk
  exact ⟨vk_primLike_eq rfl hw, hp⟩

include hO hsim in
/-- An expression of integers has one. -/
theorem low_int {Γ : Id → Option (Expr × LK)} {e e' : Expr}
    (hl : lowersCheck S 1000 Γ e e' .int = true) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (ht : env_types env = [])
    {n m : Int} {v v' : Value} (h : feval noGraph O Ps n env e = .Ok v)
    (h' : feval G O P m env' e' = .Ok v') : ∃ i, v = .IntV i := by
  obtain ⟨hk, -⟩ := low_rel hO hsim hl hE ht h h'
  cases hk
  exact ⟨_, rfl⟩

theorem dropUnit_val {env : Env} {b : Expr} (h : HasVal G O P env b) :
    HasVal G O P env (dropUnit b) := by
  obtain ⟨n, v, h⟩ := h
  unfold dropUnit
  split
  · obtain ⟨_, _, h1, -⟩ := binOp_vals rfl h; exact ⟨n, _, h1⟩
  · obtain ⟨_, _, h1, -⟩ := binOp_vals rfl h; exact ⟨n, _, h1⟩
  · exact ⟨n, v, h⟩

theorem list_vals (hO : O.Sound) {env env' : Env} : ∀ {es es' : List Expr},
    es.length = es'.length → (∀ p ∈ es.zip es', HasVal G O P env' p.2 → HasVal noGraph O Ps env p.1) →
    ∀ {n : Int} {vs' : List Value}, feval_list G O P n env' es' = .Ok vs' →
    ∃ m vs, feval_list noGraph O Ps m env es = .Ok vs ∧ vs.length = es.length
  | [], [], _, _, _, _, _ => ⟨0, [], by rw [feval_listA], rfl⟩
  | [], _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _ => by simp at hl
  | e :: es, e' :: es', hl, hp, n, vs', h => by
    rw [feval_listA] at h
    split at h
    · next v' hv' =>
      split at h
      · next ws' hws' =>
        obtain ⟨m, vs, hvs, hlen⟩ := list_vals hO (by simpa using hl)
          (fun p hq => hp p (List.mem_cons_of_mem _ hq)) hws'
        obtain ⟨k, v, hv⟩ := hp (e, e') List.mem_cons_self ⟨n, v', hv'⟩
        refine ⟨max m k, v :: vs, ?_, by simp [hlen]⟩
        rw [feval_listA, (feval_mono_all hO (by omega) e env).ok hv,
          (Inox.FMono.le_eval_list fun a _ => feval_mono_all hO (Int.le_max_left m k) a env).ok hvs]
      · cases h
      · cases h
    · cases h
    · cases h

theorem tuple_val {env : Env} {es : List Expr} {n : Int} {vs : List Value}
    (h : feval_list G O P n env es = .Ok vs) :
    feval G O P n env (.Tuple es) = .Ok (.TupleV vs) := by
  rw [fevalA, h]

variable (hF : Defines noGraph Ps F) (hF' : Defines G P F') (hA : AppRefl K G O Ps S C Cd CT)

include hO hsim hF hF' hA in
/-- **An expression that `reflB` accepts has a value wherever the one it is lowered to does.** -/
theorem reflB_sound : ∀ (n : Nat) {Γ : Id → Option (Expr × LK)} {e e' : Expr},
    reflB S K F F' n Γ e e' = true → ∀ {B : Int} {env env' : Env},
    EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT → env_types env = [] →
    HasVal G O P env' e' → HasVal noGraph O Ps env e := by
  intro n
  induction n with
  | zero => intro _ _ _ h; simp [reflB] at h
  | succ n ih =>
  intro Γ e e' h B env env' hE ht hv
  have tot : ∀ {a : Expr}, totalB 1000 Γ a .any = true → HasVal noGraph O Ps env a := fun ha =>
    let ⟨v, hv, _⟩ := total_ok (envOk_all hE).has (totalB_sound ha) 0
    ⟨0, v, hv⟩
  -- two integer operands
  have ints : ∀ {a b a' b' : Expr}, reflB S K F F' n Γ a a' = true →
      lowersCheck S 1000 Γ a a' .int = true → reflB S K F F' n Γ b b' = true →
      lowersCheck S 1000 Γ b b' .int = true → HasVal G O P env' a' → HasVal G O P env' b' →
      ∃ m x y, feval noGraph O Ps m env a = .Ok (.IntV x) ∧
        feval noGraph O Ps m env b = .Ok (.IntV y) := by
    intro a b a' b' h1 h2 h3 h4 ⟨_, _, ha'⟩ ⟨_, _, hb'⟩
    obtain ⟨m, va, vb, hva, hvb⟩ := hasVal_both hO (ih h1 hE ht ⟨_, _, ha'⟩) (ih h3 hE ht ⟨_, _, hb'⟩)
    obtain ⟨x, rfl⟩ := low_int hO hsim h2 hE ht hva ha'
    obtain ⟨y, rfl⟩ := low_int hO hsim h4 hE ht hvb hb'
    exact ⟨m, x, y, hva, hvb⟩
  -- a primitive operand
  have prims : ∀ {a a' : Expr} {m : Int} {v : Value}, reflB S K F F' n Γ a a' = true →
      lowersCheck S 1000 Γ a a' .prim = true → feval G O P m env' a' = .Ok v →
      ∃ m, feval noGraph O Ps m env a = .Ok v ∧ IsPrim v = true := by
    intro a a' m v h1 h2 ha'
    obtain ⟨m', w, hw⟩ := ih h1 hE ht ⟨_, _, ha'⟩
    obtain ⟨rfl, hp⟩ := low_prim hO hsim h2 hE ht hw ha'
    exact ⟨m', hw, hp⟩
  have two : ∀ {a b : Expr} {m m' : Int} {va vb : Value}, feval noGraph O Ps m env a = .Ok va →
      feval noGraph O Ps m' env b = .Ok vb → feval noGraph O Ps (max m m') env a = .Ok va ∧
        feval noGraph O Ps (max m m') env b = .Ok vb := fun ha hb =>
    ⟨(feval_mono_all hO (Int.le_max_left _ _) _ env).ok ha,
      (feval_mono_all hO (Int.le_max_right _ _) _ env).ok hb⟩
  -- the arguments of a call
  have argsV : ∀ {es es' : List Expr} {ks : List LK} {m : Int} {vs' : List Value},
      (decide (es.length = es'.length) && (es.zip es').all (fun p => reflB S K F F' n Γ p.1 p.2) &&
        lowersCheck S 1000 Γ (.Tuple es) (.Tuple es') (.tuple ks)) = true →
      feval_list G O P m env' es' = .Ok vs' → ∃ m vs, feval_list noGraph O Ps m env es = .Ok vs ∧
        vs.length = es.length ∧ Has S.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs S.cmap C ks vs vs' CT := by
    intro es es' ks m vs' h hvs'
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨k, vs, hvs, hlen⟩ := list_vals hO h1 (fun p hp => ih (h2 p hp) hE ht) hvs'
    obtain ⟨hH, hK⟩ := low_rel hO hsim h3 hE ht (tuple_val hvs) (tuple_val hvs')
    exact ⟨k, vs, hvs, hlen, hH, by simpa only [VK] using hK⟩
  simp only [reflB, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h
  · exact tot h
  · split at h
    · next x hx =>
      cases ofTrue_eq hx
      obtain ⟨m, v, hv⟩ := hv
      obtain ⟨b, hb, hx⟩ := implies_val hv
      rw [fevalA] at hb
      cases hb
      obtain ⟨y, hy⟩ := hx rfl
      exact ih h hE ht ⟨m, _, hy⟩
    · cases h
  · split at h
    swap
    · cases h
    next i a b j a' b' hb hb' =>
    obtain ⟨m, v, hv⟩ := hv
    obtain ⟨va, vb, hva, hvb, hop⟩ := binOp_vals hb' hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have fin : ∀ {b1 : Expr}, i < 7 → HasVal G O P env' b1 →
        (((reflB S K F F' n Γ a a' = true ∧ lowersCheck S 1000 Γ a a' .int = true) ∧
          reflB S K F F' n Γ b b1 = true) ∧ lowersCheck S 1000 Γ b b1 .int = true) →
        HasVal noGraph O Ps env e := by
      intro b1 hi hv1 ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      obtain ⟨k, x, y, hx, hy⟩ := ints h1 h2 h3 h4 ⟨_, _, hva⟩ hv1
      obtain ⟨w, hw⟩ := opOf_int hi x y
      exact ⟨k, w, by rw [binOp_eval hb, hx, hy]; exact hw⟩
    rcases h with ⟨hi, h | h⟩ | ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩
    · exact fin hi ⟨_, _, hvb⟩ h
    · exact fin hi (dropUnit_val ⟨_, _, hvb⟩) h
    · obtain ⟨m1, hx, -⟩ := prims h1 h2 hva
      obtain ⟨m2, hy, -⟩ := prims h3 h4 hvb
      obtain ⟨hx, hy⟩ := two hx hy
      exact ⟨_, v, by rw [binOp_eval hb, hx, hy]; exact hop⟩
  · split at h
    · -- a variable
      next x =>
      obtain ⟨⟨y, k⟩, hx⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨v, hv, -⟩ := hE x y k hx
      exact ⟨0, v, by rw [fevalA]; exact hv⟩
    · -- a let
      next x a b =>
      have fin : ∀ {va : Value} {m : Int}, feval noGraph O Ps m env a = .Ok va →
          HasVal noGraph O Ps (env_bind env x va) b → HasVal noGraph O Ps env (.Let x a b) := by
        intro va m hva ⟨m', v, hv⟩
        refine ⟨max m m', v, ?_⟩
        rw [fevalA, (feval_mono_all hO (Int.le_max_left m m') a env).ok hva]
        exact (feval_mono_all hO (Int.le_max_right m m') b _).ok hv
      have htb : ∀ va, env_types (env_bind env x va) = [] := by
        intro va; cases env; simpa [env_bind, env_types] using ht
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨h1, h2⟩
      · split at h
        swap
        · cases h
        next a' _ =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h
        obtain ⟨h1, k, -, h2, h3⟩ := h
        obtain ⟨m, va, hva⟩ : HasVal noGraph O Ps env a := by
          rcases h1 with h1 | ⟨h1, h4⟩
          · exact tot h1
          · exact ih h4 hE ht (readsB_sound h1 hv)
        obtain ⟨hk, va', hvk, B', hB'⟩ :=
          hsim.low ((lowers_sound _ _).1 _ _ _ _ h2) hE ht m va hva
        exact fin hva (ih h3 (envOk_letIn (envOk_mono hE (Int.le_max_left B B')) hk hvk
          fun f hf => hB' f (by omega)) (htb va) hv)
      · obtain ⟨m, va, hva⟩ := tot h1
        exact fin hva (ih h2 (envOk_letDrop hE) (htb va) hv)
    · -- a negation
      next a =>
      have fin : ∀ {m : Int} {x : Bool}, feval noGraph O Ps m env a = .Ok (.BoolV x) →
          HasVal noGraph O Ps env (.Not a) := fun ha =>
        ⟨_, _, by rw [fevalA, val_bool' ha]⟩
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · split at h
        swap
        · cases h
        next a' ha' =>
        cases ofNot_eq ha'
        simp only [Bool.and_eq_true] at h
        obtain ⟨m, v, hv⟩ := hv
        obtain ⟨x, hx⟩ := not_val hv
        obtain ⟨m', hx, -⟩ := prims h.1 h.2 hx
        exact fin hx
      · split at h
        swap
        · cases h
        next i x y j x' y' hb hb' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨h3, h7⟩, ⟨⟨h1, h2⟩, h4⟩, h5⟩ := h
        obtain ⟨m, v, hv⟩ := hv
        obtain ⟨va, vb, hva, hvb, -⟩ := binOp_vals hb' hv
        obtain ⟨k, i1, i2, hx, hy⟩ := ints h1 h2 h4 h5 ⟨_, _, hva⟩ ⟨_, _, hvb⟩
        obtain ⟨r, hr⟩ : ∃ r, opOf i (.IntV i1) (.IntV i2) = .Ok (.BoolV r) := by
          rcases i with _ | _ | _ | _ | _ | _ | _ | i
          all_goals first
            | omega
            | exact ⟨_, rfl⟩
        exact fin (m := k) (x := r) (by rw [binOp_eval hb, hx, hy]; exact hr)
    · -- a negated number
      next a a' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨m, v, hv⟩ := hv
      obtain ⟨w, hw⟩ := uminus_val hv
      obtain ⟨m', u, hu⟩ := ih h.1 hE ht ⟨_, _, hw⟩
      obtain ⟨i, rfl⟩ := low_int hO hsim h.2 hE ht hu hw
      exact ⟨m', _, by rw [fevalA, hu]; rfl⟩
    · -- an equality
      next a b a' b' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      obtain ⟨m, v, hv⟩ := hv
      obtain ⟨va, vb, r, hva, hvb, hr⟩ := equals_vals hv
      obtain ⟨m1, hx, hp⟩ := prims h1 h2 hva
      obtain ⟨m2, hy, hq⟩ := prims h3 h4 hvb
      have hx := (feval_mono_all hO (show m1 ≤ max m (max m1 m2) by omega) a env).ok hx
      have hy := (feval_mono_all hO (show m2 ≤ max m (max m1 m2) by omega) b env).ok hy
      refine ⟨max m (max m1 m2), .BoolV r, ?_⟩
      have hr' := (Inox.Bridge.value_eq_mono_all hO (P := P) (show m ≤ max m (max m1 m2) by omega) va vb).ok hr
      rw [fevalA, hx, hy]
      simp only [value_eq_prims hO (Ps := Ps) (P := P) hp, hr']
    · -- a conditional
      next c a b c' a' b' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      obtain ⟨m, v, hv⟩ := hv
      obtain ⟨x, hx, hv⟩ := ite_val hv
      obtain ⟨m1, hx, -⟩ := prims h1 h2 hx
      obtain ⟨m2, w, hw⟩ : HasVal noGraph O Ps env (if x then a else b) := by
        cases x
        · simpa using ih h4 hE ht ⟨_, _, hv⟩
        · simpa using ih h3 hE ht ⟨_, _, hv⟩
      obtain ⟨hx, hw⟩ := two hx hw
      refine ⟨max m1 m2, w, ?_⟩
      rw [fevalA, val_bool' hx]
      cases x <;> simpa using hw
    · -- an assumption
      next c a c' a' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, v, hv⟩ := hv
      obtain ⟨hx, hv⟩ := assume_val hv
      obtain ⟨m1, hx, -⟩ := prims h1 h2 hx
      obtain ⟨m2, w, hw⟩ := ih h3 hE ht ⟨_, _, hv⟩
      obtain ⟨hx, hw⟩ := two hx hw
      exact ⟨_, w, by rw [fevalA, val_bool' hx]; simpa using hw⟩
    · -- an implication
      next a b a' b' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      obtain ⟨m, v, hv⟩ := hv
      obtain ⟨x, hx, hy⟩ := implies_val hv
      obtain ⟨m1, hx, -⟩ := prims h1 h2 hx
      cases x with
      | false => exact ⟨_, .BoolV true, by rw [fevalA, val_bool' hx]; simp⟩
      | true =>
        obtain ⟨y, hy⟩ := hy rfl
        obtain ⟨m2, hy, -⟩ := prims h3 h4 hy
        obtain ⟨hx, hy⟩ := two hx hy
        exact ⟨_, .BoolV y, by rw [fevalA, val_bool' hx]; simp [val_bool' hy]⟩
    · -- an implication, as a disjunction
      next a b na b' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      obtain ⟨m, v, hv⟩ := hv
      obtain ⟨x, hx, hy⟩ := or_val hv
      obtain ⟨m1, hx, -⟩ := prims h1 h2 hx
      obtain ⟨z, hz⟩ := not_val hx
      rw [fevalA, val_bool' hz] at hx
      cases hx
      cases z with
      | false => exact ⟨_, .BoolV true, by rw [fevalA, val_bool' hz]; simp⟩
      | true =>
        obtain ⟨y, hy, -⟩ := or_val (hy rfl)
        obtain ⟨m2, hy, -⟩ := prims h3 h4 hy
        obtain ⟨hz, hy⟩ := two hz hy
        exact ⟨_, .BoolV y, by rw [fevalA, val_bool' hz]; simp [val_bool' hy]⟩
    · exact ⟨0, _, by rw [fevalA, feval_andA]⟩
    · exact ⟨0, _, by rw [fevalA, feval_orA]⟩
    · -- a conjunction
      next a es a' es' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, v, hv⟩ := hv
      obtain ⟨x, hx, hr⟩ := and_val hv
      obtain ⟨m1, hx, -⟩ := prims h1 h2 hx
      cases x with
      | false => exact ⟨_, .BoolV false, by rw [fevalA, feval_andA, val_bool' hx]; simp⟩
      | true =>
        obtain ⟨m2, w, hw⟩ := ih h3 hE ht ⟨_, _, hr rfl⟩
        obtain ⟨hx, hw⟩ := two hx hw
        rw [fevalA] at hw
        exact ⟨_, w, by rw [fevalA, feval_andA, val_bool' hx]; simpa using hw⟩
    · -- a disjunction
      next a es a' es' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨m, v, hv⟩ := hv
      obtain ⟨x, hx, hr⟩ := or_val hv
      obtain ⟨m1, hx, -⟩ := prims h1 h2 hx
      cases x with
      | true => exact ⟨_, .BoolV true, by rw [fevalA, feval_orA, val_bool' hx]; simp⟩
      | false =>
        obtain ⟨m2, w, hw⟩ := ih h3 hE ht ⟨_, _, hr rfl⟩
        obtain ⟨hx, hw⟩ := two hx hw
        rw [fevalA] at hw
        exact ⟨_, w, by rw [fevalA, feval_orA, val_bool' hx]; simpa using hw⟩
    · -- a call
      next f tps es g tps' es' =>
      split at h
      swap
      · cases h
      next g0 ks k0 ps b ys b' _ hf hg =>
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨⟨ha, hnd⟩, hlen⟩, hb⟩ := h
      simp only [decide_eq_true_eq] at hnd hlen
      obtain ⟨m, v, hv⟩ := hv
      rw [fevalA] at hv
      split at hv
      rotate_left
      · cases hv
      · cases hv
      next vs' hvs' =>
      obtain ⟨m1, vs, hvs, hl, hH, hK⟩ := argsV ha hvs'
      obtain ⟨bs', hbs', hv'⟩ := call_body hF' hg hv
      obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ps) (vs := vs) (by rw [hlen, hl])
      have hE' : EnvOk G O P S.cmap C S.kinds Cd B
          (Inox.Joined.lamBodyCtx (fun _ => none) ps ys ks) (.Env [] (append_env bs []))
          (.Env [] (append_env bs' [])) CT :=
        Inox.Joined.envOk_lamBody (tys := []) (tys' := []) (vars1 := []) (vars2 := [])
          (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hnd hH hK hbs hbs'
      rw [Inox.Joined.append_env_nil, Inox.Joined.append_env_nil] at hE'
      obtain ⟨m2, w, hle, hw⟩ := call_of_body hO hF hf hbs (ih hb hE' rfl hv') m1 tps (env_types env)
      refine ⟨m2, w, ?_⟩
      rw [fevalA, (Inox.FMono.le_eval_list fun a _ => feval_mono_all hO hle a env).ok hvs]
      exact hw
    · -- an application
      next f es g tps' f' es' =>
      split at h
      swap
      · cases h
      next ks k0 hg =>
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, ha⟩, hk⟩ := h
      obtain ⟨m, v, hv⟩ := hv
      rw [fevalA] at hv
      split at hv
      rotate_left
      · cases hv
      · cases hv
      next vs0 hvs0 =>
      obtain ⟨w', vs', rfl, hw', hvs'⟩ : ∃ w' vs', vs0 = w' :: vs' ∧
          feval G O P m env' f' = .Ok w' ∧ feval_list G O P m env' es' = .Ok vs' := by
        rw [feval_listA] at hvs0
        split at hvs0
        · next w' hw' =>
          split at hvs0
          · next vs' hvs' => cases hvs0; exact ⟨w', vs', rfl, hw', hvs'⟩
          · cases hvs0
          · cases hvs0
        · cases hvs0
        · cases hvs0
      obtain ⟨m1, vs, hvs, hl, hH, hK⟩ := argsV ha hvs'
      obtain ⟨m2, w, hw⟩ := ih h1 hE ht ⟨_, _, hw'⟩
      obtain ⟨hHw, hKw⟩ := low_rel hO hsim h2 hE ht hw hw'
      cases hHw with
      | code hc =>
      obtain ⟨gg, hgg, hA⟩ := hA g ks k0 hg hk
      rw [fcallA] at hv
      split at hv
      · cases hv
      simp only [hgg] at hv
      obtain ⟨m3, r, hr⟩ := hA w hc w' (fun ps b e hw => by
        subst hw
        obtain ⟨_, _, _, j, B, he, hw', hj, hB⟩ := vk_code_clo hKw
        cases he
        exact ⟨j, B, hw', hj, hB⟩) vs vs' hH hK v hv
      refine ⟨max m3 (max m1 m2), r, ?_⟩
      rw [fevalA, (feval_mono_all hO (show m2 ≤ max m3 (max m1 m2) by omega) f env).ok hw]
      simp only [(Inox.FMono.le_eval_list fun a _ =>
        feval_mono_all hO (show m1 ≤ max m3 (max m1 m2) by omega) a env).ok hvs]
      exact (fapply_mono_all hO (Int.le_max_left _ _) w vs).ok hr
    · -- an application of a function value that is lowered to a closure
      next x es f' es' _ =>
      split at h
      swap
      · cases h
      next h0 m0 _ =>
      split at h
      swap
      · cases h
      next ks k0 hg =>
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, ha⟩, hk⟩, hm0⟩ := h
      have hm0 := of_decide_eq_true hm0
      obtain ⟨m, v, hv⟩ := hv
      rw [fevalA] at hv
      split at hv
      rotate_left
      · cases hv
      · cases hv
      next w' hw' =>
      split at hv
      rotate_left
      · cases hv
      · cases hv
      next vs' hvs' =>
      obtain ⟨m1, vs, hvs, hl, hH, hK⟩ := argsV ha hvs'
      obtain ⟨m2, w, hw⟩ := ih h1 hE ht ⟨_, _, hw'⟩
      obtain ⟨hHw, hKw⟩ := low_rel hO hsim h2 hE ht hw hw'
      cases hHw with
      | fn hc =>
      obtain ⟨gg, hgg, hA⟩ := hA h0 ks k0 hg hk
      simp only [VK] at hKw
      obtain ⟨j, qs, hr, rfl, hnd, hlen⟩ := hKw
      rw [fapply_mkClo hgg hnd j (by have := vks_length hK; omega) (fapply_mkClo_fuel hv)] at hv
      obtain ⟨m3, r, hr⟩ := hA w hc _ (fun ps b e hw => by
        subst hw
        cases hr with
        | mk hj hB => exact ⟨_, _, rfl, hj, hB⟩) vs vs' hH hK v hv
      refine ⟨max m3 (max m1 m2), r, ?_⟩
      rw [fevalA, (feval_mono_all hO (show m2 ≤ max m3 (max m1 m2) by omega) _ env).ok hw]
      simp only [(Inox.FMono.le_eval_list fun a _ =>
        feval_mono_all hO (show m1 ≤ max m3 (max m1 m2) by omega) a env).ok hvs]
      exact (fapply_mono_all hO (Int.le_max_left _ _) w vs).ok hr
    · cases h

end Sound

end Inox.Lowered

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge

/-- The parameters of the function values that `g` applies are of kinds that values lowered to one
value are the same at, or function values of the same results: of the type that their code is
taken at. -/
def appReflB (R : InputRead) (L : Link) (g : Id) : Bool :=
  match L.appTy R g with
  | some (.FunctionType Ts _) => Ts.all fun T => match paramKind L.τ (L.elemData R) L.fg (L.cg R) T with
    | .int | .prim | .bool => true
    | .code h | .fn h _ => tyBeq (erase (L.dTy R h)) (erase T)
    | _ => false
  | _ => false

section
variable [FunTyping] {cd : Ty → Value → Int}

/-- Arguments of the types of `appReflB` that are lowered to one value are of one class. -/
theorem relTs_of_reflB {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    (hC : ClassCodes O R.program cd) : ∀ {Ts : List Ty} {xs vs us vs' : List Value},
    (Ts.all fun T => match paramKind L.τ (L.elemData R) L.fg (L.cg R) T with
      | .int | .prim | .bool => true
      | .code h | .fn h _ => tyBeq (erase (L.dTy R h)) (erase T)
      | _ => false) = true →
    Has (L.sig R).kinds (CodeTy O R L) (.tuple (Ts.map (paramKind L.τ (L.elemData R) L.fg (L.cg R)))) (.TupleV xs) →
    Has (L.sig R).kinds (CodeTy O R L) (.tuple (Ts.map (paramKind L.τ (L.elemData R) L.fg (L.cg R)))) (.TupleV vs) →
    VKs (L.sig R).cmap (codesT O R.program cd) (Ts.map (paramKind L.τ (L.elemData R) L.fg (L.cg R))) xs us (linkCT O cd R L) →
    canonDs us = canonDs vs' →
    VKs (L.sig R).cmap (codesT O R.program cd) (Ts.map (paramKind L.τ (L.elemData R) L.fg (L.cg R))) vs vs' (linkCT O cd R L) →
    List.Forall₂ (fun x T => SelfT O R.program (erase T) x) xs Ts →
    RelTs (CSame O R.program) (erase_all Ts) xs vs
  | [], xs, vs, _, _, _, hx, hv, _, _, _, _ => by
    cases hx; cases hv; trivial
  | T :: Ts, xs, vs, us, vs', hT, hx, hv, h1, hs, h2, hself => by
    simp only [List.map_cons] at hx hv h1 h2
    cases hx with
    | @tupleCons _ _ x xs hx hxs =>
    cases hv with
    | @tupleCons _ _ v vs hv hvs =>
    cases hself with
    | cons hr hrs =>
    cases us with
    | nil => simp [VKs] at h1
    | cons u us =>
    cases vs' with
    | nil => simp [canonDs] at hs
    | cons v' vs' =>
    simp only [canonDs, List.cons.injEq] at hs
    obtain ⟨hs, hss⟩ := hs
    simp only [VKs] at h1 h2
    simp only [List.all_cons, Bool.and_eq_true] at hT
    simp only [erase_all, RelTs]
    refine ⟨?_, relTs_of_reflB hO hC hT.2 hxs hvs h1.2 hss h2.2 hrs⟩
    have prim : (paramKind L.τ (L.elemData R) L.fg (L.cg R) T).primLike = true →
        CSame O R.program (erase T) x v := by
      intro hk
      have hpx := has_primLike hk hx
      have hpv := has_primLike hk hv
      have hu := vk_primLike_eq hk h1.1
      have hv' := vk_primLike_eq hk h2.1
      have : x = v := by
        rw [hu, hv'] at hs
        rwa [canonD_prim hpx, canonD_prim hpv] at hs
      subst this
      exact .step (cstep_self hr)
    have fn : ∀ h, (paramKind L.τ (L.elemData R) L.fg (L.cg R) T = .code h ∨
        ∃ n, paramKind L.τ (L.elemData R) L.fg (L.cg R) T = .fn h n) → tyBeq (erase (L.dTy R h)) (erase T) = true →
        CSame O R.program (erase T) x v := by
      intro h hk he
      have hcx : CodeTy O R L h x := by
        rcases hk with hk | ⟨n, hk⟩ <;> rw [hk] at hx <;> cases hx <;> assumption
      have hcv : CodeTy O R L h v := by
        rcases hk with hk | ⟨n, hk⟩ <;> rw [hk] at hv <;> cases hv <;> assumption
      have huv : u = v' := by
        obtain ⟨_, _, _, rfl⟩ := clo_of_code hcx
        have hu : (∃ j, u = .IntV j) ∨ ∃ h ps j, u = mkClo h ps j := by
          have h1 := h1.1
          rcases hk with hk | ⟨n, hk⟩
          · rw [hk] at h1
            obtain ⟨_, _, _, j, _, _, rfl, -⟩ := vk_code_clo h1
            exact .inl ⟨j, rfl⟩
          · rw [hk] at h1
            obtain ⟨j, ps, -, rfl, -⟩ := h1
            exact .inr ⟨_, ps, j, rfl⟩
        rcases hu with ⟨j, rfl⟩ | ⟨h, ps, j, rfl⟩
        · exact (eq_int_of_canonD hs).symm
        · exact (eq_clo_of_canonD hs).symm
      subst huv
      have hty : ∀ {w}, CodeTy O R L h w → TCV O R.program (erase (L.dTy R h)) w :=
        fun ⟨_, hT', hp, _⟩ => by simpa only [Link.dTy, hT', Option.getD_some] using hp.2
      have := csame_of_vk hC hk h1.1 h2.1 (clo_of_code hcx) (clo_of_code hcv) (hty hcx) (hty hcv)
      rwa [tyBeq_eq _ _ he] at this
    have hT := hT.1
    split at hT
    · next hk => exact prim (by rw [hk]; rfl)
    · next hk => exact prim (by rw [hk]; rfl)
    · next hk => exact prim (by rw [hk]; rfl)
    · next h hk => exact fn h (.inl hk) hT
    · next h n hk => exact fn h (.inr ⟨n, hk⟩) hT
    · cases hT

/-- **The graph of the link answers the codes of function values only where their applications have
values.** -/
theorem appRefl_link {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    (hD : Decides O R.program) (hTW : O.TypingWF R.program) (hC : ClassCodes O R.program cd) {D : List Data} :
    AppRefl (appReflB R L) (appGraph cd O R L (codesT O R.program cd) D) O R.program (L.sig R) (codesT O R.program cd)
      (CodeTy O R L) (linkCT O cd R L) := by
  intro g ks k hg hK
  unfold appReflB at hK
  split at hK
  swap
  · cases hK
  next Ts U hT =>
  have hks : ks = Ts.map (paramKind L.τ (L.elemData R) L.fg (L.cg R)) := by
    replace hg := (sig_apps_inv hg).2
    simp only [hT, Option.bind_some, funKinds, Option.map_some] at hg
    simp only [Option.some.injEq, Prod.mk.injEq] at hg
    exact hg.1.symm
  subst hks
  refine ⟨_, by simp only [appGraph, hT]; rfl, fun w hw w' hww vs vs' hH hV r hr => ?_⟩
  obtain ⟨ps, b, e, rfl⟩ := clo_of_code hw
  obtain ⟨j, B, rfl, hj, hB⟩ := hww ps b e rfl
  obtain ⟨T, hT', hp, -⟩ := hw
  cases hT.symm.trans hT'
  have hjT : TypedCodeOf O R.program cd (.FunctionType Ts U) (.ClosureV ps b e) j :=
    ⟨by simpa only [Link.dTy, hT, Option.getD_some] using codeOf_codesAt hj hB, hp.2⟩
  obtain ⟨_, hr⟩ := wrapF_ok hr
  obtain ⟨w0, r0, xs, hbw, -, -, ⟨n, hn⟩, -, -, hS, hHx, us, hse, hVx⟩ := appFun_okA hr
  have hwv := hbw.csame hC hjT
  simp only [erase] at hwv
  obtain ⟨m, a, ha, -⟩ := csame_apply hO hTW hwv
    (relTs_of_reflB hO hC hK hHx hH hVx hse hV hS) hn
  exact ⟨m, a, fapply_of_apply hO hD ha⟩

end

end Inox.Joined
