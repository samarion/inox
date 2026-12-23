/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.SameUpto
import Inox.Joined.TypedEval
import Inox.Local
import Inox.MonoAll
import Inox.Quant
import Inox.Scoped
import Inox.EncodedBack

/-!
# Steps inside of the arguments of calls

A simplification may rewrite the body of a function value that a term passes to a call, a
constructor or a let. The function value before and the one after are then only the same as far as
applications tell (`sameR`, from `same-upto` of `semantics.md`), and what the call gives for them is
the same because functions are congruent: they take arguments that are the same to results that are
(`TakesSame`, the statement of `congruent_of_takesSame`).

The theorems compare what terms evaluate to (`SameVal`: both have no value, or both have one, and
these are the same). They hold for arguments of any types.

* `sameVal_lambda`: lambdas whose bodies have the same values at the arguments of their types.
* `sameVal_strict`: any operation whose operands are evaluated first (`Strict`), at operands that
  have the same values, if the closure of the operation is congruent.
* `sameVal_let`, `sameVal_let_body`, `sameVal_if`, `sameVal_assume`: the terms that aren't of this
  form.
* `sameVal_bool`, `sameVal_truth`: at the root, the terms hold and fail alike.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- Both have no value, with any fuel, or both have one, and these are the same at every depth. -/
def SameVal (O : Oracle) (P : Program) (r r' : Int → Result Value) : Prop :=
  (∀ m x, r m ≠ .Ok x ∧ r' m ≠ .Ok x) ∨
    ∃ m x y, r m = .Ok x ∧ r' m = .Ok y ∧ ∀ n, sameR O P n x y

/-- More fuel keeps the values. -/
def Up {α : Type} (r : Int → Result α) : Prop := ∀ {m k x}, m ≤ k → r m = .Ok x → r k = .Ok x

theorem Up.unique {α : Type} {r : Int → Result α} (h : Up r) {m k : Int} {x y : α}
    (hx : r m = .Ok x) (hy : r k = .Ok y) : x = y := by
  have h1 := h (Int.le_max_left m k) hx
  have h2 := h (Int.le_max_right m k) hy
  rw [h1] at h2; cases h2; rfl

section
variable {O : Oracle} {P : Program}

/-- `SameVal` from what each side has at its own fuel. -/
theorem sameVal_mk {r r' : Int → Result Value} (hr : Up r) (hr' : Up r')
    (h : ∀ m x, r m = .Ok x → ∃ k y, r' k = .Ok y ∧ ∀ n, sameR O P n x y)
    (h' : ∀ m y, r' m = .Ok y → ∃ k x, r k = .Ok x) : SameVal O P r r' := by
  by_cases hx : ∃ m x, r m = .Ok x
  · obtain ⟨m, x, hx⟩ := hx
    obtain ⟨k, y, hy, hs⟩ := h m x hx
    exact .inr ⟨max m k, x, y, hr (Int.le_max_left ..) hx, hr' (Int.le_max_right ..) hy, hs⟩
  · refine .inl fun m x => ⟨fun e => hx ⟨m, x, e⟩, fun e => ?_⟩
    obtain ⟨k, y, hy⟩ := h' m x e
    exact hx ⟨k, y, hy⟩

/-- What `SameVal` says of a value of the first side. -/
theorem SameVal.left {r r' : Int → Result Value} (hr : Up r) (h : SameVal O P r r') {m : Int}
    {x : Value} (hx : r m = .Ok x) : ∃ k y, r' k = .Ok y ∧ ∀ n, sameR O P n x y := by
  rcases h with h | ⟨k, x', y, h1, h2, hs⟩
  · exact absurd hx (h m x).1
  · cases hr.unique hx h1; exact ⟨k, y, h2, hs⟩

/-- What `SameVal` says of a value of the second side. -/
theorem SameVal.right {r r' : Int → Result Value} (hr' : Up r') (h : SameVal O P r r') {m : Int}
    {y : Value} (hy : r' m = .Ok y) : ∃ k x, r k = .Ok x ∧ ∀ n, sameR O P n x y := by
  rcases h with h | ⟨k, x, y', h1, h2, hs⟩
  · exact absurd hy (h m y).2
  · cases hr'.unique hy h2; exact ⟨k, x, h1, hs⟩

/-- Sides that have the same values as others, with other fuel. -/
theorem SameVal.congr {r r' s s' : Int → Result Value} (hs : Up s) (hs' : Up s')
    (h1 : ∀ x, (∃ m, r m = .Ok x) ↔ ∃ m, s m = .Ok x)
    (h2 : ∀ x, (∃ m, r' m = .Ok x) ↔ ∃ m, s' m = .Ok x) (h : SameVal O P r r') :
    SameVal O P s s' := by
  rcases h with h | ⟨m, x, y, hx, hy, hxy⟩
  · refine .inl fun m x => ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨k, hk⟩ := (h1 x).2 ⟨m, e⟩; exact (h k x).1 hk
    · obtain ⟨k, hk⟩ := (h2 x).2 ⟨m, e⟩; exact (h k x).2 hk
  · obtain ⟨k, hk⟩ := (h1 x).1 ⟨m, hx⟩
    obtain ⟨l, hl⟩ := (h2 y).1 ⟨m, hy⟩
    exact .inr ⟨max k l, x, y, hs (Int.le_max_left ..) hk, hs' (Int.le_max_right ..) hl, hxy⟩

/-- What the steps ask of the oracle, which any answers to the questions of a sound one keep
(`evalOk_withAnswers`): the equality of values, and evaluation that is monotone in the fuel. -/
structure EvalOk (O : Oracle) (P : Program) : Prop where
  rest : O.SoundRest
  eval : ∀ {n m : Int}, n ≤ m → ∀ e env, Le (eval O P true n env e) (eval O P true m env e)
  apply : ∀ {n m : Int}, n ≤ m → ∀ f vs, Le (apply O P true n f vs) (apply O P true m f vs)
  call : CallMono O P

theorem evalOk_of_sound (hO : O.Sound) : EvalOk O P where
  rest := hO.toSoundRest
  eval h e env := eval_mono_all hO h e env
  apply h f vs := Inox.Bridge.apply_mono_all hO h f vs
  call := callMono_of_sound hO

theorem evalOk_withAnswers (hO : O.Sound) (qa : Question → Bool) : EvalOk (O.withAnswers qa) P where
  rest := Oracle.soundRest_withAnswers hO.toSoundRest qa
  eval h e env := by rw [← Inox.QEquiv.eval_with_eq]; exact Inox.BridgeWith.eval_mono_all hO h e env
  apply h f vs := by rw [← Inox.QEquiv.apply_with_eq]; exact Inox.BridgeWith.apply_mono_all hO h f vs
  call := callMono_withAnswers hO qa

theorem eval_le (hO : EvalOk O P) {m k : Int} {env : Env} {e : Expr} {v : Value} (hm : m ≤ k)
    (h : eval O P true m env e = .Ok v) : eval O P true k env e = .Ok v :=
  (hO.eval hm e env).ok h

theorem list_le (hO : EvalOk O P) {m k : Int} {env : Env} (hm : m ≤ k) (es : List Expr)
    {xs : List Value} (h : eval_list O P true m env es = .Ok xs) :
    eval_list O P true k env es = .Ok xs :=
  (le_list fun a _ => hO.eval hm a env).ok h

theorem up_eval (hO : EvalOk O P) (E : Env) (e : Expr) : Up fun m => eval O P true m E e :=
  fun h => eval_le hO h

theorem up_eval_list (hO : EvalOk O P) (E : Env) (es : List Expr) :
    Up fun m => eval_list O P true m E es := fun h => list_le hO h es

/-! ## Operands -/

/-- Lists of terms that have the same values, position by position, have values together, and these
are the same. -/
theorem sameVal_list (hO : EvalOk O P) {E E' : Env} : ∀ {es es' : List Expr},
    List.Forall₂ (fun e e' => SameVal O P (fun m => eval O P true m E e)
      (fun m => eval O P true m E' e')) es es' →
    (∀ m xs, eval_list O P true m E es ≠ .Ok xs ∧ eval_list O P true m E' es' ≠ .Ok xs) ∨
      ∃ m xs ys, eval_list O P true m E es = .Ok xs ∧ eval_list O P true m E' es' = .Ok ys ∧
        ∀ n, List.Forall₂ (sameR O P n) xs ys
  | _, _, .nil => .inr ⟨0, [], [], by rw [eval_list], by rw [eval_list], fun _ => .nil⟩
  | e :: es, e' :: es', .cons h t => by
    have cons : ∀ {E : Env} {e : Expr} {es : List Expr} {m : Int} {xs : List Value},
        eval_list O P true m E (e :: es) = .Ok xs → ∃ y ys, eval O P true m E e = .Ok y ∧
          eval_list O P true m E es = .Ok ys := by
      intro E e es m xs hx
      rw [eval_list] at hx
      cases h1 : eval O P true m E e <;> rw [h1] at hx <;> try cases hx
      cases h2 : eval_list O P true m E es <;> rw [h2] at hx <;> cases hx
      exact ⟨_, _, rfl, rfl⟩
    rcases h with h | ⟨m, x, y, hx, hy, hxy⟩
    · refine .inl fun m xs => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨y, _, hy, _⟩ := cons hx; exact (h m y).1 hy
      · obtain ⟨y, _, hy, _⟩ := cons hx; exact (h m y).2 hy
    · rcases sameVal_list hO t with t | ⟨k, xs, ys, hxs, hys, hs⟩
      · refine .inl fun m xs => ⟨fun hx => ?_, fun hx => ?_⟩
        · obtain ⟨_, y, _, hy⟩ := cons hx; exact (t m y).1 hy
        · obtain ⟨_, y, _, hy⟩ := cons hx; exact (t m y).2 hy
      · refine .inr ⟨max m k, x :: xs, y :: ys, ?_, ?_, fun n => .cons (hxy n) (hs n)⟩
        · rw [eval_list, eval_le hO (Int.le_max_left ..) hx, list_le hO (Int.le_max_right ..) es hxs]
        · rw [eval_list, eval_le hO (Int.le_max_left ..) hy, list_le hO (Int.le_max_right ..) es' hys]

/-- An operation of `k` operands that evaluates them first, and then only reads the types of the
environment. -/
structure Strict (O : Oracle) (P : Program) (k : Nat) (op : List Expr → Expr) : Prop where
  operands : ∀ {fuel E es v}, es.length = k → eval O P true fuel E (op es) = .Ok v →
    ∃ vs, eval_list O P true fuel E es = .Ok vs
  only : ∀ {fuel tys vars vars' es es' vs}, es.length = k → es'.length = k →
    eval_list O P true fuel (.Env tys vars) es = .Ok vs →
    eval_list O P true fuel (.Env tys vars') es' = .Ok vs →
    eval O P true fuel (.Env tys vars) (op es) = eval O P true fuel (.Env tys vars') (op es')

theorem param_ids_length : ∀ ps : List Param, (param_ids ps).length = ps.length
  | [] => by simp [param_ids]
  | .Param _ _ :: ps => by simp [param_ids, param_ids_length ps]

theorem append_env_list : ∀ bs vars : List Binding, append_env bs vars = bs ++ vars
  | [], _ => by rw [append_env]; rfl
  | b :: bs, vars => by rw [append_env, append_env_list bs vars]; rfl

/-- Distinct parameters have the values that they are bound to. -/
theorem lookup_args (vars : List Binding) : ∀ {ids : List Id} {vs : List Value}
    {bs : List Binding}, ids.Nodup → bind_all ids vs = .Ok bs →
    List.Forall₂ (fun x v => lookup_var (bs ++ vars) x = .Ok v) ids vs
  | [], [], _, _, h => by cases h; exact .nil
  | [], _ :: _, _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, _, h => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, hn, h => by
    rw [bind_all] at h
    cases hb : bind_all ids vs with
    | Ok cs =>
      rw [hb] at h; cases h
      obtain ⟨hx, hn⟩ := List.nodup_cons.1 hn
      refine .cons (by simp [lookup_var]) ?_
      have key : ∀ {l : List Id} {ws : List Value},
          List.Forall₂ (fun x v => lookup_var (cs ++ vars) x = .Ok v) l ws → x ∉ l →
          List.Forall₂ (fun y w => lookup_var (.Binding x v :: cs ++ vars) y = .Ok w) l ws := by
        intro l ws hl
        induction hl with
        | nil => exact fun _ => .nil
        | cons h _ ih =>
          intro hm
          refine .cons ?_ (ih fun hm' => hm (.tail _ hm'))
          rw [List.cons_append, lookup_var, dite_eq_right (by rintro rfl; exact hm (.head _)), h]
      exact key (lookup_args vars hn hb) hx
    | _ => rw [hb] at h; cases h

theorem eval_list_args {fuel : Int} {E : Env} {ids : List Id} {vs : List Value}
    (h : List.Forall₂ (fun x v => lookup_var (env_vars E) x = .Ok v) ids vs) :
    eval_list O P true fuel E (ids.map .Variable) = .Ok vs := by
  induction h with
  | nil => rw [List.map_nil, eval_list]
  | cons h _ ih => rw [List.map_cons, eval_list, eval, h, ih]

/-- What a closure gives is what its body evaluates to. -/
theorem apply_body {m : Int} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vars bs : List Binding} {vs : List Value} (hm : 0 ≤ m) (hb : bind_all (param_ids ps) vs = .Ok bs) :
    apply O P true (m + 1) (.ClosureV ps b (.Env tys vars)) vs =
      eval O P true m (.Env tys (bs ++ vars)) b := by
  rw [apply, dite_eq_right (by omega), hb]
  simp only [append_env_list, show m + 1 - 1 = m by omega]

/-- A closure has a value where its body does. -/
theorem apply_iff (hO : EvalOk O P) {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vars bs : List Binding} {vs : List Value} (hb : bind_all (param_ids ps) vs = .Ok bs) (x : Value) :
    (∃ m, apply O P true m (.ClosureV ps b (.Env tys vars)) vs = .Ok x) ↔
      ∃ m, eval O P true m (.Env tys (bs ++ vars)) b = .Ok x := by
  constructor
  · rintro ⟨m, h⟩
    rw [apply] at h
    split at h
    · cases h
    · rw [hb] at h; simp only [append_env_list] at h; exact ⟨_, h⟩
  · rintro ⟨m, h⟩
    exact ⟨max m 0 + 1, by rw [apply_body (Int.le_max_right ..) hb]; exact eval_le hO (Int.le_max_left ..) h⟩

theorem up_apply (hO : EvalOk O P) (f : Value) (vs : List Value) : Up fun m => apply O P true m f vs :=
  fun hm h => (hO.apply hm f vs).ok h

/-! ## Operations -/

/-- The closure of an operation gives what the operation does. -/
theorem strict_apply (hO : EvalOk O P) {k : Nat} {op : List Expr → Expr} (hop : Strict O P k op)
    {ps : List Param} (hn : (param_ids ps).Nodup) (hk : ps.length = k) {tys : List TypeBinding}
    {vars vars0 : List Binding} {es : List Expr} (hes : es.length = k) {m : Int} {vs : List Value}
    (hv : eval_list O P true m (.Env tys vars) es = .Ok vs) (x : Value) :
    (∃ m, apply O P true m (.ClosureV ps (op ((param_ids ps).map .Variable)) (.Env tys vars0)) vs =
      .Ok x) ↔ ∃ m, eval O P true m (.Env tys vars) (op es) = .Ok x := by
  have hl : ∀ {es : List Expr} {vs : List Value}, eval_list O P true m (.Env tys vars) es = .Ok vs →
      es.length = vs.length := by
    intro es
    induction es with
    | nil => intro vs h; rw [eval_list] at h; cases h; rfl
    | cons e es ih =>
      intro vs h
      rw [eval_list] at h
      cases h1 : eval O P true m (.Env tys vars) e <;> rw [h1] at h <;> try cases h
      cases h2 : eval_list O P true m (.Env tys vars) es <;> rw [h2] at h <;> cases h
      simp [ih h2]
  have hlen : (param_ids ps).length = vs.length := by rw [param_ids_length, hk, ← hes, hl hv]
  obtain ⟨bs, hb⟩ := bind_all_ok hlen
  have he : ∀ n, eval_list O P true n (.Env tys (bs ++ vars0)) ((param_ids ps).map .Variable) = .Ok vs :=
    fun n => eval_list_args (lookup_args vars0 hn hb)
  have hk' : ((param_ids ps).map Expr.Variable).length = k := by simp [param_ids_length, hk]
  rw [apply_iff hO hb]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨max n m, by
      rw [hop.only hes hk' (list_le hO (Int.le_max_right ..) es hv) (he _)]
      exact eval_le hO (Int.le_max_left ..) h⟩
  · rintro ⟨n, h⟩
    exact ⟨max n m, by
      rw [← hop.only hes hk' (list_le hO (Int.le_max_right ..) es hv) (he _)]
      exact eval_le hO (Int.le_max_left ..) h⟩

/-- A closure that Inox says is congruent takes arguments that are the same to results that are. -/
theorem takesSame_of_congruent {P' : Program} (hTW : O.TypingWF P') {ps : List Param} {b : Expr}
    {e : Env} (h : O.congruent P (.ClosureV ps b e) = true) : TakesSame O P ps b e := by
  have h := (hTW.answer ⟨_, hTW.true_detC (.congruent P (.ClosureV ps b e))
    (by simp [Question.IsExt]) h⟩).symm.trans h
  simp only [Oracle.rhsWith, decide_eq_true_eq] at h
  intro vs ws hv hw hs
  have h := h vs ws
  have hs' : ∀ n, all_same_upto_with O O.answer P n vs ws = true := fun n => by
    rw [all_same_upto_with_answer]
    by_cases hn : 0 < n
    · exact all_same_iff.2 (hs n hn)
    · exact all_same_iff.2 ((hs 1 (by omega)).imp fun _ _ _ => same_zero (by omega) _ _)
  simp only [Oracle.answer, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', hv, hw,
    decide_eq_true_eq, Bool.and_self, Bool.true_and, decide_eq_false_iff_not, apply_with_answer', same_upto_with_answer] at h
  rcases h with h | h | ⟨m, x, y, ⟨h1, h2⟩, h3⟩
  · exact absurd hs' h
  · exact .inl h
  · exact .inr ⟨m, x, y, h1, h2, h3⟩

/-- The types that a closure asks Inox for of its arguments. -/
abbrev askedTys (O : Oracle) (tys : List TypeBinding) (ps : List Param) : List Ty :=
  erase_all (O.resolve_all tys (param_types ps))

/-- Operands that have the same values, of the types `ps`, may replace each other in an operation
whose closure is congruent. -/
theorem sameVal_strict (hO : EvalOk O P) {k : Nat} {op : List Expr → Expr} (hop : Strict O P k op)
    {ps : List Param} (hn : (param_ids ps).Nodup) (hk : ps.length = k) {tys : List TypeBinding}
    {vars vars' vars0 : List Binding}
    (hC : TakesSame O P ps (op ((param_ids ps).map .Variable)) (.Env tys vars0))
    {es es' : List Expr} (hes : es.length = k)
    (hs : List.Forall₂ (fun e e' => SameVal O P (fun m => eval O P true m (.Env tys vars) e)
      (fun m => eval O P true m (.Env tys vars') e')) es es')
    (hT : ∀ m vs, eval_list O P true m (.Env tys vars) es = .Ok vs →
      O.have_types P (.Env [] []) vs (askedTys O tys ps) = true)
    (hT' : ∀ m vs, eval_list O P true m (.Env tys vars') es' = .Ok vs →
      O.have_types P (.Env [] []) vs (askedTys O tys ps) = true) :
    SameVal O P (fun m => eval O P true m (.Env tys vars) (op es))
      (fun m => eval O P true m (.Env tys vars') (op es')) := by
  have hes' : es'.length = k := by rw [← hs.length_eq, hes]
  rcases sameVal_list hO hs with h | ⟨m, xs, ys, hx, hy, h⟩
  · refine .inl fun m x => ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨vs, hv⟩ := hop.operands hes e; exact (h m vs).1 hv
    · obtain ⟨vs, hv⟩ := hop.operands hes' e; exact (h m vs).2 hv
  · exact SameVal.congr (up_eval hO _ _) (up_eval hO _ _) (strict_apply hO hop hn hk hes hx)
      (strict_apply hO hop hn hk hes' hy) (hC xs ys (hT m xs hx) (hT' m ys hy) fun n _ => h n)

end

/-! ## The operations that evaluate their operands first -/

/-- Operations of one operand. -/
inductive Op1 : (Expr → Expr) → Prop where
  | UMinus : Op1 .UMinus
  | BVNot : Op1 .BVNot
  | BVUnsignedToSigned : Op1 .BVUnsignedToSigned
  | BVSignedToUnsigned : Op1 .BVSignedToUnsigned
  | BVToInt : Op1 .BVToInt
  | FPUMinus : Op1 .FPUMinus
  | FPAbs : Op1 .FPAbs
  | FPToReal : Op1 .FPToReal
  | FPIsZero : Op1 .FPIsZero
  | FPIsInfinite : Op1 .FPIsInfinite
  | FPIsNaN : Op1 .FPIsNaN
  | FPIsNegative : Op1 .FPIsNegative
  | FPIsPositive : Op1 .FPIsPositive
  | FPIsNormal : Op1 .FPIsNormal
  | FPIsSubnormal : Op1 .FPIsSubnormal
  | StringLength : Op1 .StringLength
  | Not : Op1 .Not
  | IsConstructor (c : Id) : Op1 (.IsConstructor · c)
  | ADTSelector (f : Id) : Op1 (.ADTSelector · f)
  | TupleSelect (i : Int) : Op1 (.TupleSelect · i)
  | BVNarrowingCast (w : Int) : Op1 (.BVNarrowingCast · w)
  | BVWideningCast (w : Int) : Op1 (.BVWideningCast · w)
  | IntToBV (w : Int) (s : Bool) : Op1 (.IntToBV w s)
  | FPFromBinary (e s : Int) : Op1 (.FPFromBinary e s)

/-- Operations of two operands. -/
inductive Op2 : (Expr → Expr → Expr) → Prop where
  | Equals : Op2 .Equals
  | StringConcat : Op2 .StringConcat
  | Plus : Op2 .Plus
  | Minus : Op2 .Minus
  | Times : Op2 .Times
  | Division : Op2 .Division
  | Remainder : Op2 .Remainder
  | Modulo : Op2 .Modulo
  | LessThan : Op2 .LessThan
  | GreaterThan : Op2 .GreaterThan
  | LessEquals : Op2 .LessEquals
  | GreaterEquals : Op2 .GreaterEquals
  | BVAnd : Op2 .BVAnd
  | BVOr : Op2 .BVOr
  | BVXor : Op2 .BVXor
  | BVShiftLeft : Op2 .BVShiftLeft
  | BVAShiftRight : Op2 .BVAShiftRight
  | BVLShiftRight : Op2 .BVLShiftRight
  | FPEquals : Op2 .FPEquals
  | FPMax : Op2 .FPMax
  | FPMin : Op2 .FPMin
  | FPRound : Op2 .FPRound
  | Sqrt : Op2 .Sqrt
  | FPLessThan : Op2 .FPLessThan
  | FPGreaterThan : Op2 .FPGreaterThan
  | FPLessEquals : Op2 .FPLessEquals
  | FPGreaterEquals : Op2 .FPGreaterEquals
  | SetAdd : Op2 .SetAdd
  | ElementOfSet : Op2 .ElementOfSet
  | SubsetOf : Op2 .SubsetOf
  | SetIntersection : Op2 .SetIntersection
  | SetUnion : Op2 .SetUnion
  | SetDifference : Op2 .SetDifference
  | BagAdd : Op2 .BagAdd
  | MultiplicityInBag : Op2 .MultiplicityInBag
  | BagIntersection : Op2 .BagIntersection
  | BagUnion : Op2 .BagUnion
  | BagDifference : Op2 .BagDifference
  | MapApply : Op2 .MapApply
  | FPCast (e s : Int) : Op2 (.FPCast e s)
  | FPToBV (w : Int) (s : Bool) : Op2 (.FPToBV w s)

/-- Operations of three operands. -/
inductive Op3 : (Expr → Expr → Expr → Expr) → Prop where
  | SubString : Op3 .SubString
  | FPAdd : Op3 .FPAdd
  | FPSub : Op3 .FPSub
  | FPMul : Op3 .FPMul
  | FPDiv : Op3 .FPDiv
  | MapUpdated : Op3 .MapUpdated
  | MapMerge : Op3 .MapMerge

/-- An operation of one operand, of a list. -/
def ofOp1 (c : Expr → Expr) : List Expr → Expr
  | [a] => c a
  | _ => .Error

/-- An operation of two operands, of a list. -/
def ofOp2 (c : Expr → Expr → Expr) : List Expr → Expr
  | [a, b] => c a b
  | _ => .Error

/-- An operation of three operands, of a list. -/
def ofOp3 (c : Expr → Expr → Expr → Expr) : List Expr → Expr
  | [a, b, d] => c a b d
  | _ => .Error

/-- An application, of its function and its arguments. -/
def ofApp : List Expr → Expr
  | f :: es => .Application f es
  | _ => .Error

section
variable {O : Oracle} {P : Program}

theorem list_nil {n : Int} {E : Env} {vs : List Value} :
    eval_list O P true n E [] = .Ok vs ↔ vs = [] := by
  rw [eval_list]; simp [eq_comm]

theorem evals_cons {n : Int} {E : Env} {e : Expr} {es : List Expr} {vs : List Value} :
    eval_list O P true n E (e :: es) = .Ok vs ↔
      ∃ x xs, eval O P true n E e = .Ok x ∧ eval_list O P true n E es = .Ok xs ∧ vs = x :: xs := by
  rw [eval_list]
  cases eval O P true n E e <;> simp
  cases eval_list O P true n E es <;> simp [eq_comm]

theorem strict1 {c : Expr → Expr} (h : Op1 c) : Strict O P 1 (ofOp1 c) := by
  constructor
  · intro fuel E es v hes hv
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hes
    cases ha : eval O P true fuel E a with
    | Ok x => exact ⟨[x], evals_cons.2 ⟨x, [], ha, list_nil.2 rfl, rfl⟩⟩
    | _ => cases h <;> (rw [ofOp1, eval] at hv; simp [eval_int, eval_string, eval_bool, ha] at hv)
  · intro fuel tys vars vars' es es' vs hes hes' hv hv'
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hes
    obtain ⟨a', rfl⟩ := List.length_eq_one_iff.1 hes'
    simp only [evals_cons, list_nil] at hv hv'
    obtain ⟨x, _, ha, rfl, rfl⟩ := hv
    obtain ⟨_, _, ha', rfl, e⟩ := hv'
    cases e
    cases h <;> (rw [ofOp1, ofOp1, eval, eval]; simp only [eval_int, eval_string, eval_bool, ha, ha'])

theorem strict2 {c : Expr → Expr → Expr} (h : Op2 c) : Strict O P 2 (ofOp2 c) := by
  constructor
  · intro fuel E es v hes hv
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hes
    cases ha : eval O P true fuel E a with
    | Ok x =>
      cases hb : eval O P true fuel E b with
      | Ok y => exact ⟨[x, y], evals_cons.2 ⟨x, _, ha, evals_cons.2 ⟨y, [], hb, list_nil.2 rfl, rfl⟩, rfl⟩⟩
      | _ =>
        cases h <;> (rw [ofOp2, eval] at hv; simp only [eval_string, eval_rm, eval_set, eval_bag, ha, hb] at hv) <;>
          first
          | cases hv
          | (repeat' split at hv) <;> simp_all
    | _ =>
      cases h <;> (rw [ofOp2, eval] at hv; simp [eval_string, eval_rm, eval_set, eval_bag, ha] at hv)
  · intro fuel tys vars vars' es es' vs hes hes' hv hv'
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hes
    obtain ⟨a', b', rfl⟩ := List.length_eq_two.1 hes'
    simp only [evals_cons, list_nil] at hv hv'
    obtain ⟨x, _, ha, ⟨y, _, hb, rfl, rfl⟩, rfl⟩ := hv
    obtain ⟨_, _, ha', ⟨_, _, hb', rfl, rfl⟩, e⟩ := hv'
    cases e
    cases h <;> (rw [ofOp2, ofOp2, eval, eval]
                 simp only [eval_string, eval_rm, eval_set, eval_bag, ha, ha', hb, hb'])

theorem strict3 {c : Expr → Expr → Expr → Expr} (h : Op3 c) : Strict O P 3 (ofOp3 c) := by
  constructor
  · intro fuel E es v hes hv
    obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.1 hes
    cases ha : eval O P true fuel E a with
    | Ok x =>
      cases hb : eval O P true fuel E b with
      | Ok y =>
        cases hd : eval O P true fuel E d with
        | Ok z =>
          exact ⟨[x, y, z], evals_cons.2 ⟨x, _, ha, evals_cons.2 ⟨y, _, hb,
            evals_cons.2 ⟨z, [], hd, list_nil.2 rfl, rfl⟩, rfl⟩, rfl⟩⟩
        | _ =>
          cases h <;> (rw [ofOp3, eval] at hv; simp only [eval_int, eval_string, eval_rm, eval_set, ha, hb, hd] at hv) <;>
            first
            | cases hv
            | (repeat' split at hv) <;> simp_all
      | _ =>
        cases h <;> (rw [ofOp3, eval] at hv; simp only [eval_int, eval_string, eval_rm, eval_set, ha, hb] at hv) <;>
          first
          | cases hv
          | (repeat' split at hv) <;> simp_all
    | _ => cases h <;> (rw [ofOp3, eval] at hv; simp [eval_string, eval_rm, eval_set, ha] at hv)
  · intro fuel tys vars vars' es es' vs hes hes' hv hv'
    obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.1 hes
    obtain ⟨a', b', d', rfl⟩ := List.length_eq_three.1 hes'
    simp only [evals_cons, list_nil] at hv hv'
    obtain ⟨x, _, ha, ⟨y, _, hb, ⟨z, _, hd, rfl, rfl⟩, rfl⟩, rfl⟩ := hv
    obtain ⟨_, _, ha', ⟨_, _, hb', ⟨_, _, hd', rfl, rfl⟩, rfl⟩, e⟩ := hv'
    cases e
    cases h <;> (rw [ofOp3, ofOp3, eval, eval]
                 simp only [eval_int, eval_string, eval_rm, eval_set, ha, ha', hb, hb', hd, hd'])

/-- The operations of any number of operands. -/
inductive OpN : (List Expr → Expr) → Prop where
  | call (f : Id) (tps : List Ty) : OpN (.FunctionInvocation f tps)
  | uninterpreted (f : Id) (tps : List Ty) : OpN (.UninterpretedCall f tps)
  | adt (c : Id) (tps : List Ty) : OpN (.ADT c tps)
  | tuple : OpN .Tuple
  | set (T : Ty) : OpN (.FiniteSet · T)

theorem strictN {c : List Expr → Expr} (h : OpN c) (k : Nat) : Strict O P k c := by
  constructor
  · intro fuel E es v _ hv
    cases hs : eval_list O P true fuel E es with
    | Ok xs => exact ⟨xs, rfl⟩
    | _ => cases h <;> (rw [eval] at hv; simp [hs] at hv)
  · intro fuel tys vars vars' es es' vs _ _ hv hv'
    cases h
    case adt => rw [eval, eval]; simp only [hv, hv']; rw [construct, construct]; simp only [env_types]
    all_goals (rw [eval, eval]; simp only [hv, hv', env_types])

theorem strict_app (k : Nat) : Strict O P (k + 1) ofApp := by
  constructor
  · intro fuel E es v hes hv
    obtain ⟨f, es, rfl⟩ := List.exists_cons_of_length_eq_add_one hes
    rw [ofApp, eval] at hv
    cases hf : eval O P true fuel E f <;> rw [hf] at hv <;> try cases hv
    cases hs : eval_list O P true fuel E es <;> rw [hs] at hv <;> try cases hv
    exact ⟨_, evals_cons.2 ⟨_, _, hf, hs, rfl⟩⟩
  · intro fuel tys vars vars' es es' vs hes hes' hv hv'
    obtain ⟨f, es, rfl⟩ := List.exists_cons_of_length_eq_add_one hes
    obtain ⟨f', es', rfl⟩ := List.exists_cons_of_length_eq_add_one hes'
    obtain ⟨x, xs, hf, hs, rfl⟩ := evals_cons.1 hv
    obtain ⟨_, _, hf', hs', e⟩ := evals_cons.1 hv'
    cases e
    rw [ofApp, ofApp, eval, eval, hf, hs, hf', hs']

/-- The entries of a bag or a map, of a list of their parts. -/
def pairsOf : List Expr → List ExprPair
  | a :: b :: es => .ExprPair a b :: pairsOf es
  | _ => []

/-- A map, of its default and the parts of its entries. -/
def ofMap (K V : Ty) : List Expr → Expr
  | d :: es => .FiniteMap (pairsOf es) d K V
  | _ => .Error

theorem length_pairs {k : Nat} {es : List Expr} (h : es.length = 2 * (k + 1)) :
    ∃ a b l, es = a :: b :: l ∧ l.length = 2 * k := by
  match es, h with
  | a :: b :: l, h => exact ⟨a, b, l, rfl, by simp only [List.length_cons] at h; omega⟩
  | [_], h => simp only [List.length_cons, List.length_nil] at h; omega
  | [], h => simp only [List.length_nil] at h; omega

theorem bag_operands {fuel : Int} {E : Env} : ∀ {k : Nat} {es : List Expr} {acc r : List BagEntry},
    es.length = 2 * k → eval_bag_entries O P true fuel E acc (pairsOf es) = .Ok r →
    ∃ vs, eval_list O P true fuel E es = .Ok vs
  | 0, es, _, _, hk, _ => by
    rw [List.length_eq_zero_iff.1 (by omega : es.length = 0)]; exact ⟨[], list_nil.2 rfl⟩
  | k + 1, es, acc, r, hk, h => by
    obtain ⟨a, b, l, rfl, hl⟩ := length_pairs hk
    rw [pairsOf, eval_bag_entries, eval_int] at h
    cases ha : eval O P true fuel E a <;> rw [ha] at h <;> try cases h
    cases hb : eval O P true fuel E b <;> rw [hb] at h <;> try cases h
    next v w =>
    cases w <;> try cases h
    next n =>
    simp only at h
    cases hc : bag_set O P fuel acc v n <;> rw [hc] at h <;> try cases h
    obtain ⟨vs, hv⟩ := bag_operands hl h
    exact ⟨_, evals_cons.2 ⟨_, _, ha, evals_cons.2 ⟨_, _, hb, hv, rfl⟩, rfl⟩⟩

theorem map_operands {fuel : Int} {E : Env} : ∀ {k : Nat} {es : List Expr} {acc r : List MapEntry},
    es.length = 2 * k → eval_map_entries O P true fuel E acc (pairsOf es) = .Ok r →
    ∃ vs, eval_list O P true fuel E es = .Ok vs
  | 0, es, _, _, hk, _ => by
    rw [List.length_eq_zero_iff.1 (by omega : es.length = 0)]; exact ⟨[], list_nil.2 rfl⟩
  | k + 1, es, acc, r, hk, h => by
    obtain ⟨a, b, l, rfl, hl⟩ := length_pairs hk
    rw [pairsOf, eval_map_entries] at h
    cases ha : eval O P true fuel E a <;> rw [ha] at h <;> try cases h
    cases hb : eval O P true fuel E b <;> rw [hb] at h <;> try cases h
    next v w =>
    simp only at h
    cases hc : map_put O P fuel acc v w <;> rw [hc] at h <;> try cases h
    obtain ⟨vs, hv⟩ := map_operands hl h
    exact ⟨_, evals_cons.2 ⟨_, _, ha, evals_cons.2 ⟨_, _, hb, hv, rfl⟩, rfl⟩⟩

theorem entries_only {fuel : Int} {E E' : Env} : ∀ {k : Nat} {es es' : List Expr} {vs : List Value},
    es.length = 2 * k → es'.length = 2 * k → eval_list O P true fuel E es = .Ok vs →
    eval_list O P true fuel E' es' = .Ok vs →
    (∀ acc, eval_bag_entries O P true fuel E acc (pairsOf es) =
      eval_bag_entries O P true fuel E' acc (pairsOf es')) ∧
    ∀ acc, eval_map_entries O P true fuel E acc (pairsOf es) =
      eval_map_entries O P true fuel E' acc (pairsOf es')
  | 0, es, es', _, hk, hk', _, _ => by
    rw [List.length_eq_zero_iff.1 (by omega : es.length = 0),
      List.length_eq_zero_iff.1 (by omega : es'.length = 0)]
    exact ⟨fun acc => by simp only [pairsOf, eval_bag_entries],
      fun acc => by simp only [pairsOf, eval_map_entries]⟩
  | k + 1, es, es', vs, hk, hk', h, h' => by
    obtain ⟨a, b, l, rfl, hl⟩ := length_pairs hk
    obtain ⟨a', b', l', rfl, hl'⟩ := length_pairs hk'
    simp only [evals_cons] at h h'
    obtain ⟨x, _, ha, ⟨y, ys, hb, hs, rfl⟩, rfl⟩ := h
    obtain ⟨_, _, ha', ⟨_, _, hb', hs', rfl⟩, e⟩ := h'
    cases e
    obtain ⟨h1, h2⟩ := entries_only hl hl' hs hs'
    exact ⟨fun acc => by
      rw [pairsOf, pairsOf, eval_bag_entries, eval_bag_entries, eval_int, eval_int, ha, hb, ha', hb']
      simp only [h1], fun acc => by
      rw [pairsOf, pairsOf, eval_map_entries, eval_map_entries, ha, hb, ha', hb']
      simp only [h2]⟩

theorem strict_bag (k : Nat) (T : Ty) : Strict O P (2 * k) (fun es => .FiniteBag (pairsOf es) T) := by
  constructor
  · intro fuel E es v hes hv
    rw [eval] at hv
    cases hs : eval_bag_entries O P true fuel E [] (pairsOf es) with
    | Ok xs => exact bag_operands hes hs
    | _ => rw [hs] at hv; cases hv
  · intro fuel tys vars vars' es es' vs hes hes' hv hv'
    rw [eval, eval, (entries_only hes hes' hv hv').1]
    simp only [env_types]

theorem strict_map (k : Nat) (K V : Ty) : Strict O P (2 * k + 1) (ofMap K V) := by
  constructor
  · intro fuel E es v hes hv
    obtain ⟨d, es, rfl⟩ := List.exists_cons_of_length_eq_add_one hes
    rw [ofMap, eval] at hv
    cases hs : eval_map_entries O P true fuel E [] (pairsOf es) <;> rw [hs] at hv <;> try cases hv
    cases hd : eval O P true fuel E d <;> rw [hd] at hv <;> cases hv
    obtain ⟨vs, h⟩ := map_operands (k := k) (by simpa using hes) hs
    exact ⟨_, evals_cons.2 ⟨_, _, hd, h, rfl⟩⟩
  · intro fuel tys vars vars' es es' vs hes hes' hv hv'
    obtain ⟨d, es, rfl⟩ := List.exists_cons_of_length_eq_add_one hes
    obtain ⟨d', es', rfl⟩ := List.exists_cons_of_length_eq_add_one hes'
    obtain ⟨x, xs, hd, hs, rfl⟩ := evals_cons.1 hv
    obtain ⟨_, _, hd', hs', e⟩ := evals_cons.1 hv'
    cases e
    rw [ofMap, ofMap, eval, eval, hd, hd',
      (entries_only (k := k) (by simpa using hes) (by simpa using hes') hs hs').2]
    simp only [env_types]

end

section
variable {O : Oracle} {P : Program}

/-! ## Lets -/

/-- The closure of the body of a let gives what the let does. -/
theorem let_apply (hO : EvalOk O P) {x : Id} {T : Ty} {e b : Expr} {tys : List TypeBinding}
    {vars : List Binding} {m : Int} {v : Value} (hv : eval O P true m (.Env tys vars) e = .Ok v)
    (y : Value) :
    (∃ m, apply O P true m (.ClosureV [.Param x T] b (.Env tys vars)) [v] = .Ok y) ↔
      ∃ m, eval O P true m (.Env tys vars) (.Let x e b) = .Ok y := by
  rw [apply_iff hO (bs := [.Binding x v]) (by simp [param_ids, bind_all])]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨max n m, ?_⟩
    rw [eval, eval_le hO (Int.le_max_right ..) hv]
    exact eval_le hO (Int.le_max_left ..) h
  · rintro ⟨n, h⟩
    rw [eval] at h
    cases hw : eval O P true n (.Env tys vars) e with
    | Ok w =>
      rw [hw] at h
      cases Up.unique (up_eval hO _ _) hv hw
      exact ⟨n, h⟩
    | _ => rw [hw] at h; cases h

/-- Values that are the same, of the type `T`, may replace each other in a let whose body is a
congruent closure of the variable. -/
theorem sameVal_let (hO : EvalOk O P) {x : Id} {T : Ty} {e e' b : Expr} {tys : List TypeBinding}
    {vars : List Binding} (hC : TakesSame O P [.Param x T] b (.Env tys vars))
    (hs : SameVal O P (fun m => eval O P true m (.Env tys vars) e)
      (fun m => eval O P true m (.Env tys vars) e'))
    (hT : ∀ m v, eval O P true m (.Env tys vars) e = .Ok v →
      O.have_types P (.Env [] []) [v] (askedTys O tys [.Param x T]) = true)
    (hT' : ∀ m v, eval O P true m (.Env tys vars) e' = .Ok v →
      O.have_types P (.Env [] []) [v] (askedTys O tys [.Param x T]) = true) :
    SameVal O P (fun m => eval O P true m (.Env tys vars) (.Let x e b))
      (fun m => eval O P true m (.Env tys vars) (.Let x e' b)) := by
  have none : ∀ {e : Expr} {m : Int} {y : Value},
      eval O P true m (.Env tys vars) (.Let x e b) = .Ok y →
      ∃ v, eval O P true m (.Env tys vars) e = .Ok v := by
    intro e m y h
    rw [eval] at h
    cases hw : eval O P true m (.Env tys vars) e with
    | Ok w => exact ⟨w, rfl⟩
    | _ => rw [hw] at h; cases h
  rcases hs with h | ⟨m, v, w, hv, hw, h⟩
  · refine .inl fun m y => ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨v, hv⟩ := none e; exact (h m v).1 hv
    · obtain ⟨v, hv⟩ := none e; exact (h m v).2 hv
  · exact SameVal.congr (up_eval hO _ _) (up_eval hO _ _) (let_apply hO hv) (let_apply hO hw)
      (hC [v] [w] (hT m v hv) (hT' m w hw) fun n _ => .cons (h n) .nil)

/-- A step in the body of a let. -/
theorem sameVal_let_body (hO : EvalOk O P) {x : Id} {e b b' : Expr} {tys : List TypeBinding}
    {vars vars' : List Binding}
    (he : ∀ m, eval O P true m (.Env tys vars) e = eval O P true m (.Env tys vars') e)
    (hs : ∀ m v, eval O P true m (.Env tys vars) e = .Ok v →
      SameVal O P (fun m => eval O P true m (.Env tys (.Binding x v :: vars)) b)
        (fun m => eval O P true m (.Env tys (.Binding x v :: vars')) b')) :
    SameVal O P (fun m => eval O P true m (.Env tys vars) (.Let x e b))
      (fun m => eval O P true m (.Env tys vars') (.Let x e b')) := by
  by_cases hv : ∃ m v, eval O P true m (.Env tys vars) e = .Ok v
  · obtain ⟨m, v, hv⟩ := hv
    refine SameVal.congr (up_eval hO _ _) (up_eval hO _ _) (fun y => ?_) (fun y => ?_) (hs m v hv)
    · rw [← let_apply hO (T := .UnitType) hv, apply_iff hO (bs := [.Binding x v]) (by simp [param_ids, bind_all])]
      rfl
    · rw [he] at hv
      rw [← let_apply hO (T := .UnitType) hv, apply_iff hO (bs := [.Binding x v]) (by simp [param_ids, bind_all])]
      rfl
  · refine .inl fun m y => ⟨fun h => ?_, fun h => ?_⟩ <;> dsimp only at h
    · rw [eval] at h
      cases hw : eval O P true m (.Env tys vars) e with
      | Ok w => exact hv ⟨m, w, hw⟩
      | _ => rw [hw] at h; cases h
    · rw [eval, ← he] at h
      cases hw : eval O P true m (.Env tys vars) e with
      | Ok w => exact hv ⟨m, w, hw⟩
      | _ => rw [hw] at h; cases h

/-! ## Function values -/

theorem mem_bkeys {z : Id} : ∀ {bs : List Binding}, z ∈ Inox.Scoped.bkeys bs →
    ∃ b ∈ bs, Inox.Canon.key b = z
  | [], h => by simp [Inox.Scoped.bkeys] at h
  | .Binding x v :: bs, h => by
    rw [Inox.Scoped.bkeys] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, .head _, rfl⟩
    · obtain ⟨b, hb, e⟩ := mem_bkeys h; exact ⟨b, .tail _ hb, e⟩

/-- Lambdas whose bodies have the same values at the arguments of their types are the same. -/
theorem sameVal_lambda (hO : EvalOk O P) {ps ps' : List Param} {b b' : Expr} {tys : List TypeBinding}
    {vars vars' : List Binding} (hl : ps.length = ps'.length)
    (h : ∀ vs bs bs', O.have_types P (.Env [] []) vs (askedTys O tys ps) = true →
      bind_all (param_ids ps) vs = .Ok bs → bind_all (param_ids ps') vs = .Ok bs' →
      SameVal O P (fun m => eval O P true m (.Env tys (bs ++ vars)) b)
        (fun m => eval O P true m (.Env tys (bs' ++ vars')) b')) :
    SameVal O P (fun m => eval O P true m (.Env tys vars) (.Lambda ps b))
      (fun m => eval O P true m (.Env tys vars') (.Lambda ps' b')) := by
  have cap : ∀ {ps : List Param} {b : Expr} {vars bs : List Binding} {vs : List Value},
      bind_all (param_ids ps) vs = .Ok bs → ∀ m,
      eval O P true m (.Env tys (bs ++ env_vars (capture (.Env tys vars) (.Lambda ps b)))) b =
        eval O P true m (.Env tys (bs ++ vars)) b := by
    intro ps b vars bs vs hb m
    refine Inox.Local.eval_local ((Inox.Local.agree_capture (.Lambda ps b) tys vars).append bs
      fun z hz hk => ?_) m
    have hm : z ∉ param_ids ps := by
      rw [← Inox.Scoped.bind_all_keys hb]
      intro hz'
      obtain ⟨b, hb, e⟩ := mem_bkeys hz'
      exact hk b hb e
    have hm : mem_id z (param_ids ps) = false :=
      Bool.eq_false_iff.2 fun e => hm (Inox.Canon.mem_id_iff.1 e)
    rw [occurs_free]
    simp [hm, hz]
  have cap : ∀ {ps : List Param} {b : Expr} {vars bs : List Binding} {vs : List Value},
      bind_all (param_ids ps) vs = .Ok bs → ∀ x,
      (∃ m, apply O P true m (.ClosureV ps b (capture (.Env tys vars) (.Lambda ps b))) vs = .Ok x) ↔
        ∃ m, eval O P true m (.Env tys (bs ++ vars)) b = .Ok x := by
    intro ps b vars bs vs hb x
    have h := apply_iff hO (P := P) (b := b) (tys := tys)
      (vars := env_vars (capture (.Env tys vars) (.Lambda ps b))) hb x
    simp only [cap hb] at h
    exact h
  refine .inr ⟨0, .ClosureV ps b (capture (.Env tys vars) (.Lambda ps b)),
    .ClosureV ps' b' (capture (.Env tys vars') (.Lambda ps' b')), by simp only [eval], by simp only [eval],
    fun n => ?_⟩
  by_cases hn : n ≤ 0
  · exact same_zero hn _ _
  refine (same_clo (by omega)).2 ⟨⟨_, _, _, rfl⟩, fun vs hv => ?_⟩
  by_cases hlen : (param_ids ps).length = vs.length
  · obtain ⟨bs, hb⟩ := bind_all_ok hlen
    obtain ⟨bs', hb'⟩ := bind_all_ok (ids := param_ids ps') (vs := vs)
      (by rw [param_ids_length, ← hl, ← hlen, param_ids_length])
    have h := h vs bs bs' hv hb hb'
    have := SameVal.congr (up_apply hO (.ClosureV ps b (capture (.Env tys vars) (.Lambda ps b))) vs)
      (up_apply hO (.ClosureV ps' b' (capture (.Env tys vars') (.Lambda ps' b'))) vs)
      (fun x => (cap hb x).symm) (fun x => (cap hb' x).symm) h
    rcases this with h | ⟨m, x, y, h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨m, x, y, h1, h2, h3 _⟩
  · have stuck : ∀ {ps : List Param} {b : Expr} {vars : List Binding},
        (param_ids ps).length ≠ vs.length → ∀ m x,
        apply O P true m (.ClosureV ps b (.Env tys vars)) vs ≠ .Ok x := by
      intro ps b vars hne m x h
      rw [apply] at h
      split at h
      · cases h
      · cases hb : bind_all (param_ids ps) vs with
        | Ok bs => exact hne (Inox.Encoded.bind_all_len hb)
        | _ => rw [hb] at h; cases h
    exact .inl fun m x => ⟨stuck hlen m x, stuck (by rwa [param_ids_length, ← hl, ← param_ids_length]) m x⟩

/-! ## At the root -/

/-- Terms that have the same values are the same Boolean together. -/
theorem sameVal_bool (hO : EvalOk O P) {r r' : Int → Result Value} (hr : Up r) (hr' : Up r')
    (h : SameVal O P r r') (b : Bool) : (∃ m, r m = .Ok (.BoolV b)) ↔ ∃ m, r' m = .Ok (.BoolV b) := by
  have key : ∀ {x y : Value}, (∀ n, sameR O P n x y) → (x = .BoolV b ↔ y = .BoolV b) := by
    intro x y hs
    have hs := hs 1
    constructor
    · rintro rfl
      obtain ⟨m, hm⟩ := (same_value_eq (T := .BooleanType) (by omega) rfl).1 hs
      rw [hO.rest.value_eq] at hm
      cases y <;> simp at hm
      exact congrArg _ hm.symm
    · rintro rfl
      rw [sameR, same_upto.eq_def, dite_eq_right (by omega)] at hs
      cases x <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at hs <;> try split at hs
      all_goals first
        | (obtain ⟨m, hm⟩ := hs; done)
        | (simp only [decide_eq_true_eq] at hs
           obtain ⟨m, hm⟩ := hs
           rw [hO.rest.value_eq] at hm
           simp at hm)
        | (obtain ⟨m, hm⟩ := hs
           rw [hO.rest.value_eq] at hm
           simp at hm)
      exact congrArg _ hm
  constructor
  · rintro ⟨m, hx⟩
    obtain ⟨k, y, hy, hs⟩ := h.left hr hx
    exact ⟨k, by rw [hy, (key hs).1 rfl]⟩
  · rintro ⟨m, hy⟩
    obtain ⟨k, x, hx, hs⟩ := h.right hr' hy
    exact ⟨k, by rw [hx, (key hs).2 rfl]⟩

/-- Values that are the same hold and fail together. -/
theorem same_truth (hO : EvalOk O P) {x y : Value} (h : ∀ n, sameR O P n x y) :
    value_holds O P x = value_holds O P y ∧ value_fails O P x = value_fails O P y := by
  have hb : ∀ b, x = .BoolV b ↔ y = .BoolV b := fun b => by
    have := sameVal_bool hO (r := fun _ => .Ok x) (r' := fun _ => .Ok y) (fun _ h => h)
      (fun _ h => h) (.inr ⟨0, x, y, rfl, rfl, h⟩) b
    simpa using this
  have h := h 1
  rw [sameR, same_upto.eq_def, dite_eq_right (by omega)] at h
  cases x with
  | BoolV b => rw [(hb b).1 rfl]; exact ⟨rfl, rfl⟩
  | PropV e E =>
    cases y <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    exact h
  | _ =>
    cases y with
    | BoolV b => cases (hb b).2 rfl
    | PropV e E =>
      simp only [decide_eq_true_eq, Bool.false_eq_true] at h
      try split at h
      all_goals first
        | (obtain ⟨m, hm⟩ := h; done)
        | (simp only [decide_eq_true_eq] at h
           obtain ⟨m, hm⟩ := h
           rw [hO.rest.value_eq] at hm
           simp at hm)
        | (obtain ⟨m, hm⟩ := h
           rw [hO.rest.value_eq] at hm
           simp at hm)
    | _ => exact ⟨rfl, rfl⟩

/-- Terms that have the same values hold together, and fail together. -/
theorem sameVal_truth (hO : EvalOk O P) {r r' : Int → Result Value} (hr : Up r) (hr' : Up r')
    (h : SameVal O P r r') :
    ((∃ m x, r m = .Ok x ∧ value_holds O P x = true) ↔
      ∃ m x, r' m = .Ok x ∧ value_holds O P x = true) ∧
    ((∃ m x, r m = .Ok x ∧ value_fails O P x = true) ↔
      ∃ m x, r' m = .Ok x ∧ value_fails O P x = true) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rintro ⟨m, x, hx, ht⟩
  · obtain ⟨k, y, hy, hs⟩ := h.left hr hx; exact ⟨k, y, hy, by rw [← (same_truth hO hs).1, ht]⟩
  · obtain ⟨k, y, hy, hs⟩ := h.right hr' hx; exact ⟨k, y, hy, by rw [(same_truth hO hs).1, ht]⟩
  · obtain ⟨k, y, hy, hs⟩ := h.left hr hx; exact ⟨k, y, hy, by rw [← (same_truth hO hs).2, ht]⟩
  · obtain ⟨k, y, hy, hs⟩ := h.right hr' hx; exact ⟨k, y, hy, by rw [(same_truth hO hs).2, ht]⟩

/-! ## Conditionals and connectives -/

/-- A value of a scalar type has the same value as itself. -/
theorem sameVal_lit (hO : EvalOk O P) {r r' : Int → Result Value} {T : Ty} {v : Value}
    (hv : baseV T v = true) (h : r 0 = .Ok v) (h' : r' 0 = .Ok v) : SameVal O P r r' :=
  .inr ⟨0, v, v, h, h', fun _ => sameR_base hO.rest hv⟩

/-- A step in a conditional: the branches only need the same values where the condition sends to
them. -/
theorem sameVal_if (hO : EvalOk O P) {E E' : Env} {c c' a a' b b' : Expr}
    (hc : SameVal O P (fun m => eval O P true m E c) (fun m => eval O P true m E' c'))
    (ha : (∃ m, eval O P true m E c = .Ok (.BoolV true)) →
      SameVal O P (fun m => eval O P true m E a) (fun m => eval O P true m E' a'))
    (hb : (∃ m, eval O P true m E c = .Ok (.BoolV false)) →
      SameVal O P (fun m => eval O P true m E b) (fun m => eval O P true m E' b')) :
    SameVal O P (fun m => eval O P true m E (.IfExpr c a b))
      (fun m => eval O P true m E' (.IfExpr c' a' b')) := by
  have iff : ∀ {E : Env} {c a b : Expr} {v : Bool} {m : Int}, eval O P true m E c = .Ok (.BoolV v) →
      ∀ x, (∃ m, eval O P true m E (if v = true then a else b) = .Ok x) ↔
        ∃ m, eval O P true m E (.IfExpr c a b) = .Ok x := by
    intro E c a b v m hv x
    constructor
    · rintro ⟨n, h⟩
      refine ⟨max n m, ?_⟩
      rw [eval, eval_bool, eval_le hO (Int.le_max_right ..) hv]
      have := eval_le hO (Int.le_max_left n m) h
      cases v <;> simpa using this
    · rintro ⟨n, h⟩
      rw [eval, eval_bool] at h
      cases hw : eval O P true n E c with
      | Ok w =>
        cases Up.unique (up_eval hO _ _) hv hw
        rw [hw] at h
        exact ⟨n, by cases v <;> simpa using h⟩
      | _ => rw [hw] at h; cases h
  have bool : ∀ {E : Env} {c a b : Expr} {m : Int} {x : Value},
      eval O P true m E (.IfExpr c a b) = .Ok x → ∃ v, eval O P true m E c = .Ok (.BoolV v) := by
    intro E c a b m x h
    rw [eval, eval_bool] at h
    cases hw : eval O P true m E c with
    | Ok w =>
      rw [hw] at h
      cases w <;> first | exact ⟨_, rfl⟩ | cases h
    | _ => rw [hw] at h; cases h
  by_cases hv : ∃ v m, eval O P true m E c = .Ok (.BoolV v)
  · obtain ⟨v, m, hv⟩ := hv
    obtain ⟨m', hv'⟩ := (sameVal_bool hO (up_eval hO _ _) (up_eval hO _ _) hc v).1 ⟨m, hv⟩
    refine SameVal.congr (up_eval hO _ _) (up_eval hO _ _) (iff hv) (iff hv') ?_
    cases v
    · exact hb ⟨m, hv⟩
    · exact ha ⟨m, hv⟩
  · refine .inl fun m x => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨v, h⟩ := bool h; exact hv ⟨v, m, h⟩
    · obtain ⟨v, h⟩ := bool h
      obtain ⟨k, h⟩ := (sameVal_bool hO (up_eval hO _ _) (up_eval hO _ _) hc v).2 ⟨m, h⟩
      exact hv ⟨v, k, h⟩

/-- A step in an assumption. -/
theorem sameVal_assume (hO : EvalOk O P) {E E' : Env} {c c' a a' : Expr}
    (hc : SameVal O P (fun m => eval O P true m E c) (fun m => eval O P true m E' c'))
    (ha : (∃ m, eval O P true m E c = .Ok (.BoolV true)) →
      SameVal O P (fun m => eval O P true m E a) (fun m => eval O P true m E' a')) :
    SameVal O P (fun m => eval O P true m E (.Assume c a))
      (fun m => eval O P true m E' (.Assume c' a')) := by
  have e : ∀ {E : Env} {c a : Expr} (m : Int),
      eval O P true m E (.Assume c a) = eval O P true m E (.IfExpr c a .Error) := by
    intro E c a m
    rw [eval, eval]
    cases eval_bool O P true m E c with
    | Ok b => cases b <;> simp [eval]
    | _ => rfl
  simp only [e]
  exact sameVal_if hO hc ha fun _ => .inl fun m x => by simp [eval]

/-- A step in the body of an assumption of a proposition. -/
theorem sameVal_propAssume (hO : EvalOk O P) {E : Env} {c a a' : Expr}
    (ha : SameVal O P (fun m => eval O P true m E a) (fun m => eval O P true m E a')) :
    SameVal O P (fun m => eval O P true m E (.PropAssume c a))
      (fun m => eval O P true m E (.PropAssume c a')) := by
  by_cases h : O.assumption_holds P (capture E c) c = true
  · refine SameVal.congr (up_eval hO _ _) (up_eval hO _ _) (fun x => ?_) (fun x => ?_) ha <;>
      simp [eval, h]
  · refine .inl fun m x => ?_
    by_cases h' : O.assumption_fails P (capture E c) c = true <;> simp [eval, h, h']

/-- A step in a negation. -/
theorem sameVal_not (hO : EvalOk O P) {E E' : Env} {a a' : Expr}
    (h : SameVal O P (fun m => eval O P true m E a) (fun m => eval O P true m E' a')) :
    SameVal O P (fun m => eval O P true m E (.Not a)) (fun m => eval O P true m E' (.Not a')) := by
  have inv : ∀ {E : Env} {a : Expr} {m : Int} {x : Value}, eval O P true m E (.Not a) = .Ok x →
      ∃ b, x = .BoolV (!b) ∧ eval O P true m E a = .Ok (.BoolV b) := by
    intro E a m x h
    rw [eval, eval_bool] at h
    cases hw : eval O P true m E a with
    | Ok w =>
      rw [hw] at h
      cases w <;> first | (cases h; exact ⟨_, rfl, rfl⟩) | cases h
    | _ => rw [hw] at h; cases h
  refine sameVal_mk (up_eval hO _ _) (up_eval hO _ _) (fun m x hx => ?_) (fun m y hy => ?_)
  · obtain ⟨b, rfl, hb⟩ := inv hx
    obtain ⟨k, hk⟩ := (sameVal_bool hO (up_eval hO _ _) (up_eval hO _ _) h b).1 ⟨m, hb⟩
    dsimp only at hk
    exact ⟨k, _, by rw [eval, eval_bool, hk], fun _ => sameR_base (T := .BooleanType) hO.rest rfl⟩
  · obtain ⟨b, rfl, hb⟩ := inv hy
    obtain ⟨k, hk⟩ := (sameVal_bool hO (up_eval hO _ _) (up_eval hO _ _) h b).2 ⟨m, hb⟩
    dsimp only at hk
    exact ⟨k, _, by rw [eval, eval_bool, hk]⟩

/-- A step in an implication, whose conclusion only needs the same values where its hypothesis
holds. -/
theorem sameVal_implies (hO : EvalOk O P) {E E' : Env} {c c' a a' : Expr}
    (hc : SameVal O P (fun m => eval O P true m E c) (fun m => eval O P true m E' c'))
    (ha : (∃ m, eval O P true m E c = .Ok (.BoolV true)) →
      SameVal O P (fun m => eval O P true m E a) (fun m => eval O P true m E' a')) :
    SameVal O P (fun m => eval O P true m E (.Implies c a))
      (fun m => eval O P true m E' (.Implies c' a')) := by
  have e : ∀ {E : Env} {c a : Expr} (m : Int), eval O P true m E (.Implies c a) =
      eval O P true m E (.IfExpr c (.Not (.Not a)) (.BooleanLiteral true)) := by
    intro E c a m
    have nn : eval O P true m E (.Not (.Not a)) = match eval_bool O P true m E a with
        | .Ok b => .Ok (.BoolV b)
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel := by
      rw [eval, eval_bool, eval]
      cases eval_bool O P true m E a <;> simp
    conv => lhs; rw [eval]
    conv => rhs; rw [eval]
    cases eval_bool O P true m E c with
    | Ok b =>
      cases b
      · simp [eval]
      · simp only [dite_true, nn]
        cases eval_bool O P true m E a <;> rfl
    | _ => rfl
  simp only [e]
  exact sameVal_if hO hc (fun h => sameVal_not hO (sameVal_not hO (ha h)))
    fun _ => sameVal_lit hO (T := .BooleanType) (v := .BoolV true) rfl (by rw [eval]) (by rw [eval])

/-- A conjunction is a conditional on its first part. -/
theorem eval_and_cons {E : Env} {e : Expr} {es : List Expr} (m : Int) :
    eval O P true m E (.And (e :: es)) =
      eval O P true m E (.IfExpr e (.And es) (.BooleanLiteral false)) := by
  conv => lhs; rw [eval, eval_and]
  conv => rhs; rw [eval]
  cases eval_bool O P true m E e with
  | Ok b => cases b <;> simp [eval]
  | _ => rfl

/-- A disjunction is a conditional on its first part. -/
theorem eval_or_cons {E : Env} {e : Expr} {es : List Expr} (m : Int) :
    eval O P true m E (.Or (e :: es)) =
      eval O P true m E (.IfExpr e (.BooleanLiteral true) (.Or es)) := by
  conv => lhs; rw [eval, eval_or]
  conv => rhs; rw [eval]
  cases eval_bool O P true m E e with
  | Ok b => cases b <;> simp [eval]
  | _ => rfl

/-- Steps in the parts of a conjunction. -/
theorem sameVal_and (hO : EvalOk O P) {E E' : Env} : ∀ {es es' : List Expr},
    List.Forall₂ (fun e e' => SameVal O P (fun m => eval O P true m E e)
      (fun m => eval O P true m E' e')) es es' →
    SameVal O P (fun m => eval O P true m E (.And es)) (fun m => eval O P true m E' (.And es'))
  | _, _, .nil => sameVal_lit hO (T := .BooleanType) (v := .BoolV true) rfl
      (by simp only [eval, eval_and]) (by simp only [eval, eval_and])
  | e :: es, e' :: es', .cons h t => by
    simp only [eval_and_cons]
    exact sameVal_if hO h (fun _ => sameVal_and hO t)
      fun _ => sameVal_lit hO (T := .BooleanType) (v := .BoolV false) rfl (by rw [eval]) (by rw [eval])

/-- Steps in the parts of a disjunction. -/
theorem sameVal_or (hO : EvalOk O P) {E E' : Env} : ∀ {es es' : List Expr},
    List.Forall₂ (fun e e' => SameVal O P (fun m => eval O P true m E e)
      (fun m => eval O P true m E' e')) es es' →
    SameVal O P (fun m => eval O P true m E (.Or es)) (fun m => eval O P true m E' (.Or es'))
  | _, _, .nil => sameVal_lit hO (T := .BooleanType) (v := .BoolV false) rfl
      (by simp only [eval, eval_or]) (by simp only [eval, eval_or])
  | e :: es, e' :: es', .cons h t => by
    simp only [eval_or_cons]
    exact sameVal_if hO h
      (fun _ => sameVal_lit hO (T := .BooleanType) (v := .BoolV true) rfl (by rw [eval]) (by rw [eval]))
      fun _ => sameVal_or hO t

/-- A step in a part of a conjunction, where the parts before it are true. -/
theorem sameVal_and_at (hO : EvalOk O P) {E : Env} {a a' : Expr} : ∀ {es : List Expr} {i : Nat},
    es[i]? = some a →
    (∀ e ∈ es, SameVal O P (fun m => eval O P true m E e) (fun m => eval O P true m E e)) →
    ((∀ e ∈ es.take i, ∃ m, eval O P true m E e = .Ok (.BoolV true)) →
      SameVal O P (fun m => eval O P true m E a) (fun m => eval O P true m E a')) →
    SameVal O P (fun m => eval O P true m E (.And es)) (fun m => eval O P true m E (.And (es.set i a')))
  | [], _, h, _, _ => by simp at h
  | e :: es, 0, h, hs, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact sameVal_and hO (.cons (ha (by simp)) (List.forall₂_same.2 fun e he => hs e (.tail _ he)))
  | e :: es, i + 1, h, hs, ha => by
    simp only [List.set_cons_succ, eval_and_cons]
    refine sameVal_if hO (hs e (.head _)) (fun ht => ?_)
      fun _ => sameVal_lit hO (T := .BooleanType) (v := .BoolV false) rfl (by rw [eval]) (by rw [eval])
    refine sameVal_and_at hO (by simpa using h) (fun e he => hs e (.tail _ he)) fun hb => ha ?_
    intro d hd
    rcases List.mem_cons.1 (List.take_succ_cons ▸ hd) with rfl | hd
    · exact ht
    · exact hb d hd

/-- A step in a part of a disjunction, where the parts before it are false. -/
theorem sameVal_or_at (hO : EvalOk O P) {E : Env} {a a' : Expr} : ∀ {es : List Expr} {i : Nat},
    es[i]? = some a →
    (∀ e ∈ es, SameVal O P (fun m => eval O P true m E e) (fun m => eval O P true m E e)) →
    ((∀ e ∈ es.take i, ∃ m, eval O P true m E e = .Ok (.BoolV false)) →
      SameVal O P (fun m => eval O P true m E a) (fun m => eval O P true m E a')) →
    SameVal O P (fun m => eval O P true m E (.Or es)) (fun m => eval O P true m E (.Or (es.set i a')))
  | [], _, h, _, _ => by simp at h
  | e :: es, 0, h, hs, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact sameVal_or hO (.cons (ha (by simp)) (List.forall₂_same.2 fun e he => hs e (.tail _ he)))
  | e :: es, i + 1, h, hs, ha => by
    simp only [List.set_cons_succ, eval_or_cons]
    refine sameVal_if hO (hs e (.head _))
      (fun _ => sameVal_lit hO (T := .BooleanType) (v := .BoolV true) rfl (by rw [eval]) (by rw [eval]))
      fun ht => ?_
    refine sameVal_or_at hO (by simpa using h) (fun e he => hs e (.tail _ he)) fun hb => ha ?_
    intro d hd
    rcases List.mem_cons.1 (List.take_succ_cons ▸ hd) with rfl | hd
    · exact ht
    · exact hb d hd

end

end Inox.Joined
