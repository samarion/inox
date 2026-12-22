/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Encoded
import Inox.FMono
import Inox.Lowered.Mk
import Inox.ExprEq
import Inox.NormalForm

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

section Calls
variable {G : Graph} {O : Oracle}

theorem fcall_inv {Am : Asm} {Q : Program} {f : Id} {tparams params : List Id} {body : Expr}
    (hG : G f = none) (h : FunIn f tparams params body Q) {fuel : Int} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {v : Value}
    (hc : fcallA Am G O Q fuel f tps tenv vs = .Ok v) :
    0 < fuel ∧ ∃ bs, bind_all params vs = .Ok bs ∧
      fevalA Am G O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body = .Ok v := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [fcallA] at hc
  by_cases hf : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
    cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hf), hG] at hc
    simp only [h] at hc
    split at hc
    · next bs hbs => exact ⟨by omega, bs, hbs, hc⟩
    · cases hc
    · cases hc

theorem fcall_fun {Am : Asm} {Q : Program} {f : Id} {tparams params : List Id} {body : Expr}
    (hG : G f = none) (h : FunIn f tparams params body Q) {fuel : Int} (hf : 0 < fuel)
    (tps : List Ty) (tenv : List TypeBinding) {vs : List Value} {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) :
    fcallA Am G O Q fuel f tps tenv vs =
      fevalA Am G O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hG]
  simp only [h, hbs]

theorem eval_tuple_inv {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {es : List Expr}
    {vs : List Value} (h : fevalA Am G O Q fuel env (.Tuple es) = .Ok (.TupleV vs)) :
    feval_listA Am G O Q fuel env es = .Ok vs := by
  simp only [fevalA] at h
  split at h
  · next ws hws => cases h; exact hws
  · cases h
  · cases h

theorem eval_bool_ok {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval_boolA Am G O Q fuel env e = .Ok b) : fevalA Am G O Q fuel env e = .Ok (.BoolV b) := by
  rw [feval_boolA] at h
  split at h
  · next v hv =>
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem feval_and_bool {Am : Asm} {Q : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {v : Value}, feval_andA Am G O Q fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], _, h => by rw [feval_andA] at h; cases h; exact ⟨_, rfl⟩
  | _ :: es, _, h => by
    rw [feval_andA] at h
    split at h
    · split at h
      · exact feval_and_bool es h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h

theorem feval_or_bool {Am : Asm} {Q : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {v : Value}, feval_orA Am G O Q fuel env es = .Ok v → ∃ b, v = .BoolV b
  | [], _, h => by rw [feval_orA] at h; cases h; exact ⟨_, rfl⟩
  | _ :: es, _, h => by
    rw [feval_orA] at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact feval_or_bool es h
    · cases h
    · cases h

/-- Expressions whose values are Booleans, by their heads: conjunctions, disjunctions, negations
and Boolean literals. -/
def boolHead : Expr → Bool
  | .And _ | .Or _ | .Not _ | .BooleanLiteral _ => true
  | _ => false

theorem boolHead_bool {Am : Asm} {Q : Program} {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (hh : boolHead e = true) (h : fevalA Am G O Q fuel env e = .Ok v) : ∃ b, v = .BoolV b := by
  cases e with
  | And es => simp only [fevalA] at h; exact feval_and_bool _ h
  | Or es => simp only [fevalA] at h; exact feval_or_bool _ h
  | Not a => obtain ⟨b, -, rfl⟩ := not_ok' h; exact ⟨_, rfl⟩
  | BooleanLiteral b => simp only [fevalA] at h; cases h; exact ⟨_, rfl⟩
  | _ => simp [boolHead] at hh
where
  not_ok' {e : Expr} {v : Value} (h : fevalA Am G O Q fuel env (.Not e) = .Ok v) :
      ∃ b, fevalA Am G O Q fuel env e = .Ok (.BoolV b) ∧ v = .BoolV (!b) := by
    simp only [fevalA] at h
    split at h
    · next b hb => cases h; exact ⟨b, eval_bool_ok hb, rfl⟩
    · cases h
    · cases h

theorem fapply_closure {Am : Asm} {Q : Program} {fuel : Int} {w : Value} {vs : List Value} {v : Value}
    (h : fapplyA Am G O Q fuel w vs = .Ok v) :
    0 < fuel ∧ ∃ ps b e, w = .ClosureV ps b e := by
  cases w with
  | ClosureV ps b e =>
    cases e with
    | Env tys vars =>
    refine ⟨?_, ps, b, _, rfl⟩
    rw [fapplyA] at h
    split at h
    · cases h
    · omega
  | _ => simp [fapplyA] at h

theorem zip_lookup_eval {Am : Asm} {Q : Program} {fuel : Int} {env : Env} :
    ∀ (ps : List Id) (es : List Expr) {vs : List Value} {bs : List Binding},
      feval_listA Am G O Q fuel env es = .Ok vs → bind_all ps vs = .Ok bs → ∀ p e,
        (ps.zip es).lookup p = some e → ∃ w, lookup_var bs p = .Ok w ∧
          fevalA Am G O Q fuel env e = .Ok w
  | [], _, _, _, _, _, p, e, h => by simp at h
  | _ :: _, [], _, _, _, _, p, e, h => by simp at h
  | q :: ps, a :: es, vs, bs, hl, hb, p, e, h => by
    rw [feval_listA] at hl
    split at hl
    · next w hw =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [bind_all] at hb
        split at hb
        · next rest hrest =>
          cases hb
          by_cases hpq : p = q
          · subst hpq
            simp at h
            subst h
            exact ⟨w, by simp [lookup_var], hw⟩
          · rw [List.zip_cons_cons, List.lookup, beq_false_of_ne hpq] at h
            obtain ⟨w', h1, h2⟩ := zip_lookup_eval ps es hws hrest p e h
            exact ⟨w', by simp [lookup_var, hpq, h1], h2⟩
        all_goals cases hb
      all_goals cases hl
    all_goals cases hl

/-- The expression at the position `i` of `es`, from 1, as `nth` finds a value. -/
def nthE : List Expr → Int → Option Expr
  | [], _ => none
  | e :: es, i => if i = 1 then some e else nthE es (i - 1)

theorem nth_eval {Am : Asm} {Q : Program} {fuel : Int} {env : Env} :
    ∀ (es : List Expr) {vs : List Value} {i : Int} {e : Expr} {v : Value},
      feval_listA Am G O Q fuel env es = .Ok vs → nthE es i = some e → nth vs i = .Ok v →
        fevalA Am G O Q fuel env e = .Ok v
  | [], _, _, _, _, _, he, _ => by simp [nthE] at he
  | a :: es, vs, i, e, v, hl, he, hn => by
    rw [feval_listA] at hl
    split at hl
    · next w hw =>
      split at hl
      · next ws hws =>
        cases hl
        simp only [nthE] at he
        rw [nth] at hn
        by_cases hi : i = 1
        · simp only [hi, ↓reduceIte, Option.some.injEq, ↓reduceDIte, Result.Ok.injEq] at he hn
          subst he; subst hn; exact hw
        · simp only [hi, ↓reduceIte, ↓reduceDIte] at he hn
          exact nth_eval es hws he hn
      all_goals cases hl
    all_goals cases hl

end Calls

mutual
/-- A type without type parameters, which resolves to itself in any environment. -/
def closedTy : Ty → Bool
  | .TypeParameter _ => false
  | .TupleType ts => closedTys ts
  | .SetType u | .BagType u => closedTy u
  | .MapType u w => closedTy u && closedTy w
  | .FunctionType ts u => closedTys ts && closedTy u
  | .ADTType _ ts => closedTys ts
  | .RefinementType _ u _ => closedTy u
  | .PiType _ _ | .SigmaType _ _ => false
  | _ => true
/-- `closedTy` of each type. -/
def closedTys : List Ty → Bool
  | [] => true
  | t :: ts => closedTy t && closedTys ts
end

mutual
theorem resolve_closed {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {t : Ty}, closedTy t = true → O.resolve tenv t = t
  | .TypeParameter _, h => by simp [closedTy] at h
  | .TupleType ts, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_all_closed hO tenv h]
  | .SetType u, h => by rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_closed hO tenv h]
  | .BagType u, h => by rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_closed hO tenv h]
  | .MapType u w, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy, Bool.and_eq_true] at h
    rw [resolve_closed hO tenv h.1, resolve_closed hO tenv h.2]
  | .FunctionType ts u, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy, Bool.and_eq_true] at h
    rw [resolve_all_closed hO tenv h.1, resolve_closed hO tenv h.2]
  | .ADTType _ ts, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_all_closed hO tenv h]
  | .RefinementType _ u _, h => by
    rw [hO.resolve]; dsimp only; simp only [closedTy] at h; rw [resolve_closed hO tenv h]
  | .PiType _ _, h => by simp [closedTy] at h
  | .SigmaType _ _, h => by simp [closedTy] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]
theorem resolve_all_closed {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {ts : List Ty}, closedTys ts = true → O.resolve_all tenv ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: ts, h => by
    simp only [closedTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]; dsimp only; rw [resolve_closed hO tenv h.1, resolve_all_closed hO tenv h.2]
end

mutual
/-- The type `T` where the type parameters have the types `Θ`. -/
def instTy (Θ : List (Id × Ty)) : Ty → Ty
  | .TypeParameter a => (Θ.lookup a).getD (.TypeParameter a)
  | .TupleType ts => .TupleType (instTys Θ ts)
  | .SetType u => .SetType (instTy Θ u)
  | .BagType u => .BagType (instTy Θ u)
  | .MapType u w => .MapType (instTy Θ u) (instTy Θ w)
  | .FunctionType ts u => .FunctionType (instTys Θ ts) (instTy Θ u)
  | .ADTType c ts => .ADTType c (instTys Θ ts)
  | .RefinementType x u p => .RefinementType x (instTy Θ u) p
  | T => T
/-- `instTy` of each type. -/
def instTys (Θ : List (Id × Ty)) : List Ty → List Ty
  | [] => []
  | t :: ts => instTy Θ t :: instTys Θ ts
end

mutual
/-- A type that is closed where the type parameters have the types `Θ` resolves to it there. -/
theorem resolve_instTy {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)} {tenv : List TypeBinding}
    (hT : ∀ a u, Θ.lookup a = some u → O.resolve tenv (.TypeParameter a) = u) :
    ∀ {t : Ty}, closedTy (instTy Θ t) = true → O.resolve tenv t = instTy Θ t
  | .TypeParameter a, h => by
    simp only [instTy] at h ⊢
    cases hl : Θ.lookup a with
    | none => simp [hl, closedTy] at h
    | some u => exact hT a u hl
  | .TupleType ts, h => by
    simp only [instTy, closedTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_all_instTys hO hT h]
  | .SetType u, h => by
    simp only [instTy, closedTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_instTy hO hT h]
  | .BagType u, h => by
    simp only [instTy, closedTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_instTy hO hT h]
  | .MapType u w, h => by
    simp only [instTy, closedTy, Bool.and_eq_true] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_instTy hO hT h.1, resolve_instTy hO hT h.2]
  | .FunctionType ts u, h => by
    simp only [instTy, closedTy, Bool.and_eq_true] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_all_instTys hO hT h.1, resolve_instTy hO hT h.2]
  | .ADTType _ ts, h => by
    simp only [instTy, closedTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_all_instTys hO hT h]
  | .RefinementType _ u _, h => by
    simp only [instTy, closedTy] at h ⊢
    rw [hO.resolve]; dsimp only; rw [resolve_instTy hO hT h]
  | .PiType _ _, h => by simp [instTy, closedTy] at h
  | .SigmaType _ _, h => by simp [instTy, closedTy] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]; simp only [instTy]
theorem resolve_all_instTys {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)}
    {tenv : List TypeBinding}
    (hT : ∀ a u, Θ.lookup a = some u → O.resolve tenv (.TypeParameter a) = u) :
    ∀ {ts : List Ty}, closedTys (instTys Θ ts) = true → O.resolve_all tenv ts = instTys Θ ts
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, h => by
    simp only [instTys, closedTys, Bool.and_eq_true] at h ⊢
    rw [hO.resolve_all]; dsimp only
    rw [resolve_instTy hO hT h.1, resolve_all_instTys hO hT h.2]
end

/-- The erasure of the type `T` where it is closed, at which collections are stored. -/
def closedErase (T : Ty) : Option Ty := if closedTy T = true then some (erase T) else none

/-- The kinds of primitive elements of sets and of keys and values of maps: the integers, the
Booleans, the reals, and the bit-vectors of the signedness `s` and of the width `w`. The equality
of the semantics compares values of the same kind only. -/
inductive PK where
  | int
  | bool
  | real
  | bv (s : Bool) (w : Int)
  | str
deriving DecidableEq

/-- The value `v` is a primitive value of the kind `p`. -/
def PK.ofV : PK → Value → Prop
  | .int, v => ∃ i, v = .IntV i
  | .bool, v => ∃ b, v = .BoolV b
  | .real, v => ∃ n d, v = .RealV n d
  | .bv s w, v => ∃ x, v = .BVV s w x
  | .str, v => ∃ xs, v = .StringV xs

/-- The lists `xs` and `xs'` are related by `R`, position by position. -/
def Pw (R : Value → Value → Prop) : List Value → List Value → Prop
  | [], [] => True
  | x :: xs, x' :: xs' => R x x' ∧ Pw R xs xs'
  | _, _ => False

/-- The entries `xs` and `xs'` of maps are related position by position, their keys by `Rk` and
their values by `Rw`. -/
def PwE (Rk Rw : Value → Value → Prop) : List MapEntry → List MapEntry → Prop
  | [], [] => True
  | .MapEntry a b :: xs, .MapEntry a' b' :: xs' => Rk a a' ∧ Rw b b' ∧ PwE Rk Rw xs xs'
  | _, _ => False

/-- The code of a rounding mode, in the order of SMT-LIB and of the semantics: the bit-vector of 3
bits that the abstraction of what Logos doesn't read makes it (`Inox/Opaque.lean`). -/
def rmCode : RoundingMode → Int
  | .RNE => 0
  | .RNA => 1
  | .RTP => 2
  | .RTN => 3
  | .RTZ => 4

/-- The expression of the input of a rounding mode. -/
def rmExpr : RoundingMode → Expr
  | .RNE => .RoundNearestTiesToEven
  | .RNA => .RoundNearestTiesToAway
  | .RTP => .RoundTowardPositive
  | .RTN => .RoundTowardNegative
  | .RTZ => .RoundTowardZero

/-- The comparisons of floating-point numbers of the input. -/
inductive FpCmp where
  | eq | lt | gt | le | ge
  deriving DecidableEq, Repr

/-- The expression of the input of a comparison. -/
def FpCmp.expr : FpCmp → Expr → Expr → Expr
  | .eq => .FPEquals
  | .lt => .FPLessThan
  | .gt => .FPGreaterThan
  | .le => .FPLessEquals
  | .ge => .FPGreaterEquals

/-- What a comparison evaluates to, of the values of its operands, in the semantics. -/
def FpCmp.sem : FpCmp → Value → Value → Result Value
  | .eq, a, b => fp_rel .FPEqRel a b
  | .lt, a, b => fp_rel .FPLtRel a b
  | .gt, a, b => fp_rel .FPLtRel b a
  | .le, a, b => fp_rel .FPLeRel a b
  | .ge, a, b => fp_rel .FPLeRel b a

/-- The expression of the input of a test of the class of a floating-point number. -/
def fpClassExpr : FPClass → Expr → Expr
  | .ZeroClass => .FPIsZero
  | .InfiniteClass => .FPIsInfinite
  | .NaNClass => .FPIsNaN
  | .NegativeClass => .FPIsNegative
  | .PositiveClass => .FPIsPositive
  | .NormalClass => .FPIsNormal
  | .SubnormalClass => .FPIsSubnormal

/-- Boolean equality on floating-point classes. -/
def fpClassEqB : FPClass → FPClass → Bool
  | .ZeroClass, .ZeroClass => true
  | .InfiniteClass, .InfiniteClass => true
  | .NaNClass, .NaNClass => true
  | .NegativeClass, .NegativeClass => true
  | .PositiveClass, .PositiveClass => true
  | .NormalClass, .NormalClass => true
  | .SubnormalClass, .SubnormalClass => true
  | _, _ => false

theorem fpClassEqB_eq {a b : FPClass} (h : fpClassEqB a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- The rounding mode of a code (`rmCode`). -/
def rmOfCode : Int → Option RoundingMode
  | 0 => some .RNE
  | 1 => some .RNA
  | 2 => some .RTP
  | 3 => some .RTN
  | 4 => some .RTZ
  | _ => none

theorem rmOfCode_rmCode (m : RoundingMode) : rmOfCode (rmCode m) = some m := by
  cases m <;> rfl

/-- The operations of the input on a floating-point number without a rounding mode. -/
inductive FpU where
  | neg | abs
  deriving DecidableEq, Repr

def FpU.expr : FpU → Expr → Expr
  | .neg => .FPUMinus
  | .abs => .FPAbs

def FpU.op : FpU → Int → Int → Int → Int
  | .neg => fp_neg
  | .abs => fp_abs

/-- The operations of the input on two floating-point numbers without a rounding mode. -/
inductive FpB where
  | min | max
  deriving DecidableEq, Repr

def FpB.expr : FpB → Expr → Expr → Expr
  | .min => .FPMin
  | .max => .FPMax

def FpB.op : FpB → FPOp
  | .min => .FPMinOp
  | .max => .FPMaxOp

/-- The operations of the input on a floating-point number with a rounding mode. -/
inductive FpRU where
  | sqrt | rti
  deriving DecidableEq, Repr

def FpRU.expr : FpRU → Expr → Expr → Expr
  | .sqrt => .Sqrt
  | .rti => .FPRound

def FpRU.op : FpRU → RoundingMode → Int → Int → Int → Int
  | .sqrt => fp_sqrt
  | .rti => fp_round_integral

/-- The operations of the input on two floating-point numbers with a rounding mode. -/
inductive FpRB where
  | add | sub | mul | div
  deriving DecidableEq, Repr

def FpRB.expr : FpRB → Expr → Expr → Expr → Expr
  | .add => .FPAdd
  | .sub => .FPSub
  | .mul => .FPMul
  | .div => .FPDiv

def FpRB.op : FpRB → FPOp
  | .add => .FPAddOp
  | .sub => .FPSubOp
  | .mul => .FPMulOp
  | .div => .FPDivOp

/-- An operation on floating-point numbers of the format `e`, `s`, which the input's are lowered
to calls of a function of Logos that stands for it on the bits of its operands, and on the code of
its rounding mode (`Inox/Opaque.lean`): a comparison, a test of a class, and the operations whose
results are floating-point numbers of the format. -/
inductive FpFn where
  | cmp (c : FpCmp) (e s : Int)
  | cls (c : FPClass) (e s : Int)
  | un (u : FpU) (e s : Int)
  | bin (b : FpB) (e s : Int)
  | run (u : FpRU) (e s : Int)
  | rbin (b : FpRB) (e s : Int)
  | fma (e s : Int)
  /-- the conversion of the floating-point numbers of the format `e2`, `s2` to the format -/
  | cast (e s e2 s2 : Int)
  /-- the conversion of the bit-vectors of the signedness `sg` and of the width `w` -/
  | ofBv (sg : Bool) (w e s : Int)
  /-- the conversion of the real numbers to the format -/
  | ofReal (e s : Int)
  /-- the floating-point number of bits of the format -/
  | fromBits (e s : Int)
  /-- the real number of a floating-point number of the format -/
  | toReal (e s : Int)
  /-- the conversion of a floating-point number of the format to the bit-vectors of the signedness
  `sg` and of the width `w`, which saturates, as Inox's semantics has it -/
  | toBv (sg : Bool) (w e s : Int)

/-- Boolean equality on `FpFn`. -/
def fpFnEqB : FpFn → FpFn → Bool
  | .cmp c e s, .cmp c' e' s' => decide (c = c') && e == e' && s == s'
  | .cls c e s, .cls c' e' s' => fpClassEqB c c' && e == e' && s == s'
  | .un u e s, .un u' e' s' => decide (u = u') && e == e' && s == s'
  | .bin b e s, .bin b' e' s' => decide (b = b') && e == e' && s == s'
  | .run u e s, .run u' e' s' => decide (u = u') && e == e' && s == s'
  | .rbin b e s, .rbin b' e' s' => decide (b = b') && e == e' && s == s'
  | .fma e s, .fma e' s' => e == e' && s == s'
  | .cast e s e2 s2, .cast e' s' e2' s2' => e == e' && s == s' && e2 == e2' && s2 == s2'
  | .ofBv sg w e s, .ofBv sg' w' e' s' => sg == sg' && w == w' && e == e' && s == s'
  | .ofReal e s, .ofReal e' s' => e == e' && s == s'
  | .fromBits e s, .fromBits e' s' => e == e' && s == s'
  | .toReal e s, .toReal e' s' => e == e' && s == s'
  | .toBv sg w e s, .toBv sg' w' e' s' => sg == sg' && w == w' && e == e' && s == s'
  | _, _ => false

theorem fpFnEqB_eq {a b : FpFn} (h : fpFnEqB a b = true) : a = b := by
  cases a <;> cases b <;>
    simp only [fpFnEqB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h <;>
    try contradiction
  all_goals first
    | (obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl)
    | (obtain ⟨⟨hc, rfl⟩, rfl⟩ := h; rw [fpClassEqB_eq hc])
    | (obtain ⟨rfl, rfl⟩ := h)
    | (obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h; rfl)

/-- The types of the parameters of the function of Logos that stands for an operation on
floating-point numbers: the bit-vectors of the code of its rounding mode and of the bits of its
operands. -/
def FpFn.params : FpFn → List Ty
  | .cmp _ e s | .bin _ e s => List.replicate 2 (.BVType false (e + s))
  | .cls _ e s | .un _ e s => List.replicate 1 (.BVType false (e + s))
  | .run _ e s => .BVType false 3 :: List.replicate 1 (.BVType false (e + s))
  | .rbin _ e s => .BVType false 3 :: List.replicate 2 (.BVType false (e + s))
  | .fma e s => .BVType false 3 :: List.replicate 3 (.BVType false (e + s))
  | .cast _ _ e2 s2 => .BVType false 3 :: List.replicate 1 (.BVType false (e2 + s2))
  | .ofBv _ w _ _ => .BVType false 3 :: List.replicate 1 (.BVType false w)
  | .ofReal _ _ => [.BVType false 3, .RealType]
  | .fromBits e s | .toReal e s => List.replicate 1 (.BVType false (e + s))
  | .toBv _ _ e s => .BVType false 3 :: List.replicate 1 (.BVType false (e + s))

/-- The type of the result of the function of Logos that stands for an operation on
floating-point numbers. -/
def FpFn.ret : FpFn → Ty
  | .cmp _ _ _ | .cls _ _ _ => .BooleanType
  | .un _ e s | .bin _ e s | .run _ e s | .rbin _ e s | .fma e s | .cast e s _ _ | .ofBv _ _ e s
  | .ofReal e s | .fromBits e s => .BVType false (e + s)
  | .toReal _ _ => .RealType
  | .toBv _ w _ _ => .BVType false w

/-- The bit-vector of the bits `x` of a floating-point number of the format `e`, `s`, where they
are bits of the format. -/
def fpBits (e s x : Int) : Result Value :=
  if 0 < e + s ∧ 0 ≤ x ∧ x < 2 ^ (e + s).toNat then .Ok (.BVV false (e + s) x) else .Stuck

/-- The bit-vector of the bits of the conversion of `v` to the format `e`, `s`. -/
def fpCastBits (m : RoundingMode) (e s : Int) (v : Value) : Result Value :=
  match fp_cast m e s v with
  | .Ok r => fpBits e s r
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

/-- The bounds of the saturation of the conversion of a floating-point number to the bit-vectors
of the signedness `sg` and of the width `w`, as Inox prints it: the lower bound, and the upper bound
plus one. -/
def fpToBvLo (sg : Bool) (w : Int) : Int := if sg then 0 - pow2 (w - 1) else 0
def fpToBvHi (sg : Bool) (w : Int) : Int := if sg then pow2 (w - 1) else pow2 w

/-- The integer that Inox's semantics converts the floating-point number of the bits `x` of the
format `e`, `s` to, as a bit-vector of the signedness `sg` and of the width `w`: saturated to the
bounds of the bit-vectors, and `0` for NaN. -/
def fpToInt (m : RoundingMode) (sg : Bool) (w e s x : Int) : Int :=
  fp_to_int m e s x (fpToBvLo sg w) (fpToBvHi sg w - 1)

/-- The conversion of `a`, a floating-point number of the format `e`, `s`, to the bit-vectors of
the signedness `sg` and of the width `w`, as Inox prints it: SMT-LIB leaves the conversion of NaN,
of infinities and of the numbers out of range unspecified, so the conversion of SMT-LIB is guarded
by the saturation of Inox's semantics, with the bounds as bit-vectors of `w + 2` bits converted to
the format. -/
def fpToBvEnc (w : Int) (sg : Bool) (e s : Int) (r a : Expr) : Expr :=
  .IfExpr (.FPIsNaN a) (.BVLiteral sg w 0)
    (.IfExpr (.FPGreaterEquals (.FPRound r a)
        (.FPCast e s (rmExpr .RTP) (.BVLiteral true (w + 2) (fpToBvHi sg w % pow2 (w + 2)))))
      (.BVLiteral sg w ((fpToBvHi sg w - 1) % pow2 w))
      (.IfExpr (.FPLessThan (.FPRound r a)
          (.FPCast e s (rmExpr .RTN) (.BVLiteral true (w + 2) (fpToBvLo sg w % pow2 (w + 2)))))
        (.BVLiteral sg w (fpToBvLo sg w % pow2 w))
        (.FPToBV w sg r a)))

/-- The unsigned bit-vector of the bits `x` of the width `w`, where they are bits of the width. -/
def bvBits (w x : Int) : Result Value :=
  if 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat then .Ok (.BVV false w x) else .Stuck

/-- The real number of the floating-point number of the bits `x` of the format `e`, `s`, as the
semantics converts it. -/
def fpToReal (e s x : Int) : Result Value :=
  if (fp_nan e s x) = true ∨ (fp_inf e s x) = true then .Stuck else
    match fp_rat e s x with
    | .Rat n d => real n d

/-- What the function of Logos that stands for an operation on floating-point numbers evaluates
to: the operation on the floating-point numbers of the bits of its arguments, with the rounding
mode of the code of its first one where it has one. -/
def FpFn.graph : FpFn → List Value → Result Value
  | .cmp c e s, [.BVV _ _ x, .BVV _ _ y] => c.sem (.FPV e s x) (.FPV e s y)
  | .cls c e s, [.BVV _ _ x] => fp_class c (.FPV e s x)
  | .un u e s, [.BVV _ _ x] => fpBits e s (u.op e s x)
  | .bin b e s, [.BVV _ _ x, .BVV _ _ y] => fpBits e s (fp_op b.op .RNE e s x y)
  | .run u e s, [.BVV _ _ c, .BVV _ _ x] => match rmOfCode c with
    | some m => fpBits e s (u.op m e s x)
    | none => .Stuck
  | .rbin b e s, [.BVV _ _ c, .BVV _ _ x, .BVV _ _ y] => match rmOfCode c with
    | some m => fpBits e s (fp_op b.op m e s x y)
    | none => .Stuck
  | .fma e s, [.BVV _ _ c, .BVV _ _ x, .BVV _ _ y, .BVV _ _ z] => match rmOfCode c with
    | some m => fpBits e s (fp_fma m e s x y z)
    | none => .Stuck
  | .cast e s e2 s2, [.BVV _ _ c, .BVV _ _ x] => match rmOfCode c with
    | some m => fpCastBits m e s (.FPV e2 s2 x)
    | none => .Stuck
  | .ofBv sg w e s, [.BVV _ _ c, .BVV _ _ x] => match rmOfCode c with
    | some m => fpCastBits m e s (.BVV sg w x)
    | none => .Stuck
  | .ofReal e s, [.BVV _ _ c, .RealV n d] => match rmOfCode c with
    | some m => fpCastBits m e s (.RealV n d)
    | none => .Stuck
  | .fromBits e s, [.BVV _ _ x] => fpBits e s (fp_canonical e s x)
  | .toReal e s, [.BVV _ _ x] => fpToReal e s x
  | .toBv sg w e s, [.BVV _ _ c, .BVV _ _ x] => match rmOfCode c with
    | some m => bvBits w (fpToInt m sg w e s x % pow2 w)
    | none => .Stuck
  | _, _ => .Stuck

/-- The kinds of values that the relation follows: integers, which a trailing `+ 0` keeps,
primitive values, whose equality is that of the values whatever the program, any value,
tuples, of the arguments of calls, values of the datatype `s`, whose fields are of their
kinds, codes of the function values whose applications call `g`, values of an
uninterpreted sort of the input, which are integers lowered to the construction of the
constructor `c` of a datatype that wraps them, and sets and maps of elements of any kinds. -/
inductive LK where
  | int
  | prim
  | any
  | tuple (ks : List LK)
  | data (s : Id)
  | code (g : Id)
  | wrap (c : Id)
  /-- the Booleans -/
  | bool
  /-- sets of elements of the kind `e`, of the stored type of the erasure `A` where it is known,
  related to what they are lowered to by their members -/
  | mset (A : Option Ty) (e : LK)
  /-- maps of keys of the kind `k` to values of the kind `w`, of stored types of the erasures `A`
  and `B` where they are known, related to what they are lowered to by their lookups -/
  | mmap (A B : Option Ty) (k w : LK)
  /-- bit-vectors of the signedness `s` and of the width `w`, whose bits are below `2 ^ w` -/
  | bv (s : Bool) (w : Int)
  /-- characters, lowered to the unsigned bit-vectors of 16 bits of their codes -/
  | char
  /-- the reals -/
  | real
  /-- the value of the unit type, lowered to the empty tuple -/
  | unit
  /-- signed bit-vectors of the width `w`, lowered to their unsigned bits: the parameters and
  the results of functions -/
  | sbv (w : Int)
  /-- function values of the code kind of `h`, lowered to closures of `n` parameters that apply
  them through `h` (`mkClo`) -/
  | fn (h : Id) (n : Nat)
  /-- floating-point numbers of `e` exponent bits and `s` significand bits, lowered to the
  unsigned bit-vectors of their `e + s` bits -/
  | fp (e s : Int)
  /-- rounding modes, lowered to the unsigned bit-vectors of 3 bits of their codes (`rmCode`) -/
  | rm
  /-- strings, of characters of codes below `196608`, lowered to themselves -/
  | str
  /-- tuples of components of the kinds `ks`, lowered to the constructions of the constructor
  `c` of a datatype of the lowered program, the fields of which are the components -/
  | tupd (c : Id) (ks : List LK)

/-- The equality of stored types that may be unknown. -/
def optTyEq : Option Ty → Option Ty → Bool
  | none, none => true
  | some A, some B => tyBeq A B
  | _, _ => false

theorem optTyEq_eq : ∀ {A B : Option Ty}, optTyEq A B = true → A = B
  | none, none, _ => rfl
  | some A, some B, h => by rw [tyBeq_eq A B h]
  | none, some _, h | some _, none, h => by simp [optTyEq] at h

mutual
/-- The equality of kinds. -/
def LK.eqB : LK → LK → Bool
  | .int, .int | .prim, .prim | .any, .any | .bool, .bool | .char, .char | .unit, .unit
  | .real, .real | .str, .str => true
  | .tuple ks, .tuple ks' => LK.eqBs ks ks'
  | .tupd c ks, .tupd c' ks' => c == c' && LK.eqBs ks ks'
  | .data s, .data s' | .code s, .code s' | .wrap s, .wrap s' => s == s'
  | .mset A e, .mset A' e' => optTyEq A A' && LK.eqB e e'
  | .mmap A B k w, .mmap A' B' k' w' =>
    optTyEq A A' && optTyEq B B' && LK.eqB k k' && LK.eqB w w'
  | .bv s w, .bv s' w' => s == s' && w == w'
  | .sbv w, .sbv w' => w == w'
  | .fn h n, .fn h' n' => h == h' && n == n'
  | .fp e s, .fp e' s' => e == e' && s == s'
  | .rm, .rm => true
  | _, _ => false
/-- The equality of lists of kinds. -/
def LK.eqBs : List LK → List LK → Bool
  | [], [] => true
  | k :: ks, k' :: ks' => LK.eqB k k' && LK.eqBs ks ks'
  | _, _ => false
end

mutual
theorem LK.eqB_eq : ∀ (a b : LK), LK.eqB a b = true → a = b
  | .int, b, h | .prim, b, h | .any, b, h | .bool, b, h | .data _, b, h | .code _, b, h
  | .wrap _, b, h | .bv _ _, b, h
  | .char, b, h | .unit, b, h | .sbv _, b, h | .fn _ _, b, h | .real, b, h | .fp _ _, b, h
  | .rm, b, h | .str, b, h => by
    cases b <;> simp_all [LK.eqB]
  | .tuple ks, b, h => by
    cases b with
    | tuple ks' => rw [LK.eqBs_eq ks ks' (by simpa [LK.eqB] using h)]
    | _ => simp [LK.eqB] at h
  | .tupd c ks, b, h => by
    cases b with
    | tupd c' ks' =>
      simp only [LK.eqB, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, LK.eqBs_eq ks ks' h.2]
    | _ => simp [LK.eqB] at h
  | .mset A e, b, h => by
    cases b with
    | mset A' e' =>
      simp only [LK.eqB, Bool.and_eq_true] at h
      rw [optTyEq_eq h.1, LK.eqB_eq e e' h.2]
    | _ => simp [LK.eqB] at h
  | .mmap A B k w, b, h => by
    cases b with
    | mmap A' B' k' w' =>
      simp only [LK.eqB, Bool.and_eq_true] at h
      rw [optTyEq_eq h.1.1.1, optTyEq_eq h.1.1.2, LK.eqB_eq k k' h.1.2, LK.eqB_eq w w' h.2]
    | _ => simp [LK.eqB] at h
theorem LK.eqBs_eq : ∀ (ks ks' : List LK), LK.eqBs ks ks' = true → ks = ks'
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by
    simp only [LK.eqBs, Bool.and_eq_true] at h
    rw [LK.eqB_eq k k' h.1, LK.eqBs_eq ks ks' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [LK.eqBs] at h
end

/-- The kinds of keys that merges of maps are lowered for: primitive values and wrapped
integers. -/
def LK.key : LK → Bool
  | .int | .bool | .real | .bv _ _ | .str | .wrap _ => true
  | _ => false

/-- The kinds of keys that the parameter of the quantifier of a function that merges maps ranges
over: wrapped integers. -/
def LK.isWrap : LK → Bool
  | .wrap _ => true
  | _ => false

theorem LK.key_of_isWrap {e : LK} (h : e.isWrap = true) : e.key = true := by
  cases e <;> simp_all [LK.isWrap, LK.key]

/-- Whether a lowered key type `T` of a map-merge function matches the kind `kk` of keys: a
primitive type its primitive kind, and a datatype without type arguments wrapped integers. -/
def mergeKeyMatch : Ty → LK → Bool
  | .IntegerType, .int | .BooleanType, .bool | .RealType, .real => true
  | .BVType s w, .bv s' w' => s == s' && w == w'
  | .ADTType _ [], .wrap _ => true
  | _, _ => false

/-- The erased type of the values of the primitive kind `p`. -/
def PK.ty : PK → Ty
  | .int => .IntegerType
  | .bool => .BooleanType
  | .real => .RealType
  | .bv s w => .BVType s w
  | .str => .StringType

/-- The stored type `A'` of a set, or of the keys or the values of a map, erases to `A` where that
is known, as Inox's typing asks. -/
def StoredAt (A : Option Ty) (A' : Ty) : Prop := ∀ T, A = some T → erase A' = T

/-- `StoredAt` of the type `T` where the type parameters have the types `Θ`, as a check. -/
def storedAtB (Θ : List (Id × Ty)) (A : Option Ty) (T : Ty) : Bool :=
  A.isNone || optTyEq (closedErase (instTy Θ T)) A

theorem storedAt_resolve {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)}
    {tenv : List TypeBinding}
    (hT : ∀ a u, Θ.lookup a = some u → O.resolve tenv (.TypeParameter a) = u) {A : Option Ty}
    {T : Ty} (h : storedAtB Θ A T = true) : StoredAt A (O.resolve tenv T) := by
  intro U hU
  subst hU
  simp only [storedAtB, Option.isNone_some, Bool.false_or] at h
  have h := optTyEq_eq h
  unfold closedErase at h
  split at h
  · next hc => rw [resolve_instTy hO hT hc]; exact Option.some.inj h
  · cases h

/-- The elements `xs` of a set, or the keys of a map, are distinct where all are primitive, as
Inox's typing asks: the equality of the semantics compares primitive values as values. -/
def PDistinct (xs : List Value) : Prop := (∀ x ∈ xs, eq_prim x = true) → xs.Nodup

/-- The keys of the entries of a map, as the semantics lists them. -/
abbrev entryKeys (xs : List MapEntry) : List Value := map_keys xs

section Lookups
open Classical

/-- The entries of `l` whose key is of the class `v` (of the normal form `v`). -/
noncomputable def keyCls (v : Value) (l : List MapEntry) : List MapEntry :=
  l.filter fun e => decide (canonD (entryKey e) = v)

/-- The value of the first of the entries `C`, or `d` without entries: what a lookup of a key finds,
where `C` are the entries of its class. -/
noncomputable def clsVal (d : Value) (C : List MapEntry) : Value := C.head?.elim d entryVal

/-- What a lookup of the key `a` finds in the entries `es`, or `d`. -/
noncomputable def mget (es : List MapEntry) (d a : Value) : Value := clsVal d (keyCls (canonD a) es)

theorem mem_keyCls {v : Value} {l : List MapEntry} {e : MapEntry} :
    e ∈ keyCls v l ↔ e ∈ l ∧ canonD (entryKey e) = v := by
  simp [keyCls]

end Lookups

theorem entryKeys_eq_map : ∀ xs : List MapEntry,
    entryKeys xs = xs.map fun | .MapEntry k _ => k
  | [] => by simp [map_keys]
  | .MapEntry k _ :: xs => by simp [map_keys, entryKeys_eq_map xs]

/-- The kind at the position `i` of `ks`, from 1, as `nth` finds a value. -/
def nthK : List LK → Int → Option LK
  | [], _ => none
  | k :: ks, i => if i = 1 then some k else nthK ks (i - 1)

/-- The `i`th name (from 1). -/
def nthI : List Id → Int → Option Id
  | [], _ => none
  | f :: fs, i => if i = 1 then some f else nthI fs (i - 1)

/-- The value `v` is of the kind `k`, where the constructors of `T` construct values of their
datatypes from fields of their kinds. -/
inductive Has (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop) :
    LK → Value → Prop where
  | int (n : Int) : Has T Cd .int (.IntV n)
  | prim {v : Value} (h : IsPrim v = true) : Has T Cd .prim v
  | any (v : Value) : Has T Cd .any v
  | tupleNil : Has T Cd (.tuple []) (.TupleV [])
  | tupleCons {k : LK} {ks : List LK} {v : Value} {vs : List Value} (h : Has T Cd k v)
      (hr : Has T Cd (.tuple ks) (.TupleV vs)) : Has T Cd (.tuple (k :: ks)) (.TupleV (v :: vs))
  | data {s c : Id} {tps : List Ty} {ks : List LK} {vs : List Value} (hc : T c = some (s, tps, ks))
      (h : Has T Cd (.tuple ks) (.TupleV vs)) : Has T Cd (.data s) (.ADTV c tps vs)
  | code {g : Id} {v : Value} (h : Cd g v) : Has T Cd (.code g) v
  | wrap {c : Id} (i : Int) : Has T Cd (.wrap c) (.IntV i)
  | bool (b : Bool) : Has T Cd .bool (.BoolV b)
  /-- a set of elements of the kind `e`, of a stored type of the erasure of the kind (`StoredAt`),
  whose elements are distinct where they are primitive (`PDistinct`) -/
  | mset {e : LK} {A : Option Ty} {A' : Ty} {xs : List Value} (h : ∀ x ∈ xs, Has T Cd e x)
      (hA : StoredAt A A') (hn : PDistinct xs) : Has T Cd (.mset A e) (.SetV A' xs)
  /-- a map of keys of the kind `k` and values of the kind `w`, of stored types of the erasures of
  the kind, whose keys are distinct where they are primitive -/
  | mmap {k w : LK} {A B : Option Ty} {A' B' : Ty} {xs : List MapEntry} {d : Value}
      (hk : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k a)
      (hw : ∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd w b)
      (hd : Has T Cd w d) (hA : StoredAt A A') (hB : StoredAt B B')
      (hn : PDistinct (entryKeys xs)) : Has T Cd (.mmap A B k w) (.MapV A' B' xs d)
  | bv {s : Bool} {w x : Int} (h : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) :
      Has T Cd (.bv s w) (.BVV s w x)
  | char {c : Int} (h : 0 ≤ c ∧ c < 65536) : Has T Cd .char (.CharV c)
  | unit : Has T Cd .unit .UnitV
  /-- the reals, which the semantics reduces: fractions of a positive denominator, reduced -/
  | real {n d : Int} (h : 0 < d ∧ Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1) :
      Has T Cd .real (.RealV n d)
  | sbv {w x : Int} (h : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat) : Has T Cd (.sbv w) (.BVV true w x)
  | fn {h : Id} {n : Nat} {v : Value} (hc : Cd h v) : Has T Cd (.fn h n) v
  | fp {e s x : Int} (h : 0 ≤ x ∧ x < 2 ^ (e + s).toNat) (hc : fp_canonical e s x = x) :
      Has T Cd (.fp e s) (.FPV e s x)
  | rm (m : RoundingMode) : Has T Cd .rm (.RoundingModeV m)
  | str {xs : List Int} (h : ∀ c ∈ xs, 0 ≤ c ∧ c < 196608) : Has T Cd .str (.StringV xs)
  | tupd {c : Id} {ks : List LK} {vs : List Value} (h : Has T Cd (.tuple ks) (.TupleV vs)) :
      Has T Cd (.tupd c ks) (.TupleV vs)

/-- The kinds that `VK` takes as `VR`: other than tuples and uninterpreted sorts. -/
def LK.plain : LK → Bool
  | .tuple _ | .wrap _ | .mset _ _ | .mmap _ _ _ _ | .char | .unit | .sbv _
  | .fn _ _ | .fp _ _ | .rm | .tupd _ _ => false
  | _ => true

/-- The kinds of the integers and of the Booleans, that `VK` takes as `VR`, whose primitive
values are lowered to themselves. -/
def LK.primLike : LK → Bool
  | .int | .prim | .bool => true
  | _ => false

mutual
/-- The kind `k` is in the kind `k'`: a tuple of components of kinds that `VK` takes as `VR` is
of any value, and tuples, sets and maps of kinds in others are in those of the others. -/
def Sub : LK → LK → Bool
  | .int, .int | .int, .prim | .int, .any | .prim, .prim | .prim, .any | .any, .any => true
  | .data s, .data s' => s == s'
  | .data _, .any => true
  | .code g, .code g' => g == g'
  | .code _, .any => true
  | .wrap c, .wrap c' => c == c'
  | .bool, .bool | .bool, .prim | .bool, .any => true
  | .mset A e, .mset A' e' => (optTyEq A A' || A'.isNone) && Sub e e'
  | .mmap A B k w, .mmap A' B' k' w' =>
    (optTyEq A A' || A'.isNone) && (optTyEq B B' || B'.isNone) && Sub k k' && Sub w w'
  | .bv s w, .bv s' w' => s == s' && w == w'
  | .bv _ _, .prim | .bv _ _, .any => true
  | .real, .real | .real, .prim | .real, .any => true
  | .str, .str | .str, .prim | .str, .any => true
  | .char, .char | .unit, .unit => true
  | .sbv w, .sbv w' => w == w'
  | .fn h n, .fn h' n' => h == h' && n == n'
  | .fp e s, .fp e' s' => e == e' && s == s'
  | .rm, .rm => true
  | .tuple ks, .any => ks.all LK.plain
  | .tuple ks, .tuple ks' => Subs ks ks'
  | .tupd c ks, .tupd c' ks' => c == c' && Subs ks ks'
  | _, _ => false
/-- `Sub` at each position. -/
def Subs : List LK → List LK → Bool
  | [], [] => true
  | k :: ks, k' :: ks' => Sub k k' && Subs ks ks'
  | _, _ => false
end

/-- A stored type of the erasure `A` is of the erasure `A'`, which is the same or unknown. -/
theorem storedAt_sub {A A' : Option Ty} (h : optTyEq A A' = true ∨ A'.isNone = true) {B : Ty}
    (hB : StoredAt A B) : StoredAt A' B := by
  rcases h with h | h
  · rwa [← optTyEq_eq h]
  · intro T hT; simp [hT] at h

mutual
theorem has_sub {T : Id → Option (Id × List Ty × List LK)} : ∀ {k k' : LK}, Sub k k' = true →
    ∀ {v : Value}, Has T Cd k v → Has T Cd k' v
  | .tuple ks, k', hs, v, h => by
    cases k' <;> simp [Sub] at hs
    · exact .any v
    · cases v with
      | TupleV vs => exact has_subs hs h
      | _ => cases h
  | .tupd c ks, k', hs, v, h => by
    cases k' <;> simp [Sub] at hs
    obtain ⟨rfl, hs⟩ := hs
    cases h with | tupd h => exact .tupd (has_subs hs h)
  | .mset A e, k', hs, v, h => by
    cases k' <;> simp [Sub] at hs
    cases h with
    | mset h hA hn => exact .mset (fun x hx => has_sub hs.2 (h x hx)) (storedAt_sub (by simpa using hs.1) hA) hn
  | .mmap A B k w, k', hs, v, h => by
    cases k' <;> simp [Sub] at hs
    cases h with
    | mmap hk hw hd hA hB hn =>
      exact .mmap (fun a b hx => has_sub hs.1.2 (hk a b hx)) (fun a b hx => has_sub hs.2 (hw a b hx))
        (has_sub hs.2 hd) (storedAt_sub (by simpa using hs.1.1.1) hA)
        (storedAt_sub (by simpa using hs.1.1.2) hB) hn
  | .int, k', hs, v, h | .prim, k', hs, v, h | .any, k', hs, v, h | .wrap _, k', hs, v, h
  | .bool, k', hs, v, h | .bv _ _, k', hs, v, h | .real, k', hs, v, h | .char, k', hs, v, h
  | .unit, k', hs, v, h | .sbv _, k', hs, v, h | .fp _ _, k', hs, v, h | .rm, k', hs, v, h
  | .str, k', hs, v, h | .data _, k', hs, v, h | .code _, k', hs, v, h | .fn _ _, k', hs, v, h => by
    cases k' <;> simp [Sub] at hs
    all_goals first
      | exact h
      | exact .any v
      | (cases h; exact .prim rfl)
      | (subst hs; exact h)
      | (obtain ⟨rfl, rfl⟩ := hs; exact h)
theorem has_subs {T : Id → Option (Id × List Ty × List LK)} : ∀ {ks ks' : List LK},
    Subs ks ks' = true → ∀ {vs : List Value}, Has T Cd (.tuple ks) (.TupleV vs) →
      Has T Cd (.tuple ks') (.TupleV vs)
  | [], [], _, _, h => h
  | _ :: _, _ :: _, hs, _, h => by
    simp only [Subs, Bool.and_eq_true] at hs
    cases h with | tupleCons h hr => exact .tupleCons (has_sub hs.1 h) (has_subs hs.2 hr)
  | [], _ :: _, hs, _, _ | _ :: _, [], hs, _, _ => by simp [Subs] at hs
end

/-- What the lowering does with the names of the input: each function with the function that
it is lowered to, the kinds of its parameters and the kind of its result, each constructor
with the constructor that it is lowered to, and each field with its field. -/
structure LSig where
  funs : Id → Option (Id × List LK × LK)
  ctors : Id → Option Id
  fields : Id → Option Id
  /-- the datatype of each constructor, with the type arguments of its values, without
  refinements, and the kinds of its fields at these type arguments -/
  kinds : Id → Option (Id × List Ty × List LK) := fun _ => none
  /-- the datatype of each field, with its kind -/
  fieldKinds : Id → Option (Id × LK) := fun _ => none
  /-- the parameter of the invariant of each constructor of a sort with an invariant, its fields
  and the body of the invariant -/
  invs : Id → Option (Id × List Param × Expr) := fun _ => none
  /-- the sorts without type parameters whose values the link relates to values of their
  datatypes as such, where they witness parameters of quantifiers -/
  dsorts : Id → Bool := fun _ => false
  /-- the type arguments, without their refinements, of the instance of each sort of `dsorts` -/
  dtargs : Id → List Ty := fun _ => []
  /-- the kinds of the arguments and of the result of each function that applications of
  function values are lowered to, whose first argument is the code of the function value -/
  apps : Id → Option (List LK × LK) := fun _ => none
  /-- the uninterpreted functions of the input that calls without type arguments call, with
  the function of no parameters of Logos that gives the code of their interpretation and the
  function that applications of function values of that code call -/
  unints : Id → Option (Id × Id) := fun _ => none
  /-- the parameters and the body of each function of the input that the lowering inlines -/
  inl : Id → Option (List Id × Expr) := fun _ => none
  /-- the type parameters of each function of the input that the lowering inlines at an
  instance -/
  inlT : Id → Option (List Id) := fun _ => none
  /-- the constructor and the datatype that wrap the integers of each type parameter -/
  wraps : Id → Option (Id × Id) := fun _ => none
  /-- the types of the type parameters in scope: those of the instance of the function whose
  body is lowered -/
  tenv : List (Id × Ty) := []
  /-- the type arguments of the one instance of each function of the input with type
  parameters that the lowering lowers at an instance -/
  finst : Id → Option (List Ty) := fun _ => none
  /-- the uninterpreted functions of the input that calls with type arguments call, with the
  type arguments of the one instance of the calls, the function of no parameters of Logos that
  gives the code of its interpretation, and the function that applications of function values of
  that code call -/
  unintsT : Id → Option (List Ty × Id × Id) := fun _ => none
  /-- the uninterpreted functions of the input without type arguments whose calls the lowering
  guards by the typing of the code of their interpretation: the typing symbol of the query of that
  code, which holds of it (`hUn`) -/
  utyp : Id → Option Id := fun _ => none
  /-- the uninterpreted functions of the input without type arguments whose refined results the
  lowering also guards by their typing: the typing symbol of the query of the integers or the
  Booleans that they refine, which holds of their results (`hRef`) -/
  rtyp : Id → Option Id := fun _ => none
  /-- the typing symbols of the query that hold of the results of each uninterpreted function of the
  input without type arguments, by which the lowering guards its calls (`hUn`) -/
  restyp : Id → Id → Bool := fun _ _ => false
  /-- the kinds whose values each typing symbol of the query holds of, whatever expression gives
  them: those of its type, where Inox types every value of the kind (`ValTypOk`) -/
  valKinds : Id → List LK := fun _ => []
  /-- the functions of the input whose calls are lowered to calls of a free function of the
  program of Logos that the graph answers as the function of the input (`hGF`), with the kinds of
  its parameters and of its result, integers and Booleans -/
  gfuns : Id → Option (Id × List LK × LK) := fun _ => none
  /-- the typing symbols of the program of Logos of integers, with the types of the input whose
  typing at integers the graph answers them by (`hTI`) -/
  tysI : Id → Option Ty := fun _ => none
  /-- the uninterpreted functions of the input without type arguments whose results are refined,
  with the parameters and the result of the refinement and the refinement, which the lowering
  assumes of their calls -/
  urefs : List (Id × List Id × Id × Expr) := []
  /-- the functions of `funs` whose bodies are lowered without assuming refinements of results
  of calls, which the lowering of these refinements calls -/
  rfuns : Id → Option (Id × List LK × LK) := fun _ => none
  /-- the functions of the lowered program that merges of maps are lowered to calls of, which
  evaluate to the merge of their arguments (`MergeOk`), at the key kinds that their quantifiers
  range over -/
  merges : Id → LK → Bool := fun _ _ => false
  /-- the functions of the lowered program that constant maps are lowered to calls of, which
  evaluate to the constant map of their argument (`ConstOk`) -/
  consts : Id → Bool := fun _ => false
  /-- the functions of the lowered program that operations on floating-point numbers are lowered
  to calls of, which evaluate to the operation on the floating-point numbers of the bits of
  their arguments (`FpOk`) -/
  fps : Id → Option FpFn := fun _ => none
  /-- the function of the lowered program that merges of maps of the given key and value kinds
  are lowered to calls of -/
  mergeOf : LK → LK → Option Id := fun _ _ => none
  /-- the function of the lowered program that constant maps of the given key and value types
  are lowered to calls of -/
  constOf : Ty → Ty → Option Id := fun _ _ => none
  /-- the function of the lowered program that an operation on floating-point numbers is lowered
  to calls of -/
  fpOf : FpFn → Option Id := fun _ => none
  /-- the datatypes of the input whose values the lowering keeps the equality of: those without
  an equality of their own, of fields of the kinds of `eqKind` -/
  eqSorts : Id → Bool := fun _ => false
  /-- the functions of the input whose bodies are held (`Inox.Joined.heldSet`): the predicates
  of the refinements that the checks read are held with them, so that they have the same values
  in the semantics and in the evaluator of the proofs (`Inox.Joined.RefsHeld`) -/
  held : List Id := []
  /-- the typing functions of the instances of datatypes of the input with refined type
  arguments that the lowering guards the quantifiers over them with: each type of the input, with
  its typing function and the datatype of Logos of its values (`Inox.Joined.typFnOk`) -/
  typFns : List (Ty × Id × Id) := []
  /-- the constants of the lowered program that name the closures of lambdas of the input, with
the parameters and the body of the lambda, the function that applies their code, the number of
its parameters, and the variables of the input of primitive values that the lambda captures,
each with the constant of the lowered program whose call without arguments gives its value -/
  lams : Id → Option (List Param × Expr × Id × Nat × List (Id × Id)) := fun _ => none
  /-- the variables of primitive values that the lambda of each constant of `lams` captures and
whose values its call takes as arguments: each with the variable of the query that gives its value
(a witness of a quantifier), in the order of the arguments of the call -/
  lamArgs : Id → List (Id × Id) := fun _ => []
  /-- the dispatchers of codes whose codes the constants of the query of integers that name
closures of lambdas are: the lowering compares these lambdas with the function values of the
kind `.code` of the dispatcher -/
  lcode : Id → Option Id := fun _ => none
  /-- the constants of the query that name the codes of the closures of lambdas of the input,
with the parameters and the body of the lambda and the dispatcher of the codes: the arguments
of their calls are the variables of `lamArgs` -/
  lamsC : Id → Option (List Param × Expr × Id) := fun _ => none
  /-- the kinds of the variables of `lamArgs` of each constant of `lamsC`, whose values its call
takes (`lamK`): integers and values of the datatypes whose equality the lowering keeps, passed as
their lowerings, and function values, passed as their codes, which the function of the constant
decodes with their dispatcher -/
  lamKind : Id → Id → LK := fun _ _ => .int
  /-- the names of the fields of each constructor of the lowered program that tuples may be
  lowered to (kind `tupd`) -/
  tctors : Id → Option (List Id) := fun _ => none

/-- The kinds of values whose equality the lowering keeps: integers, primitive values, Booleans
and the values of the datatypes of `E`. -/
def eqKind (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .str | .bv _ _ => true
  | .data s => E s
  | _ => false

/-- The kinds of the values that the lambdas of `lamsC` capture: those whose equality the lowering
keeps (`eqKind`), and function values, passed as their codes. -/
def lamK (E : Id → Bool) : LK → Bool
  | .code _ => true
  | k => eqKind E k

/-- `eqKind` of the kind, or of each component of the tuple of components that it is. -/
def eqKindT (E : Id → Bool) : LK → Bool
  | .tuple ks => ks.all (eqKind E)
  | k => eqKind E k

theorem eqKindT_of {E : Id → Bool} {k : LK} (h : eqKind E k = true) : eqKindT E k = true := by
  cases k <;> simp_all [eqKindT, eqKind]

theorem lamK_plain {E : Id → Bool} {k : LK} (h : lamK E k = true) : k.plain = true := by
  cases k <;> simp_all [lamK, eqKind, LK.plain]

/-- `S` where the types of the type parameters in scope are `Θ`. -/
def LSig.at (S : LSig) (Θ : List (Id × Ty)) : LSig := { S with tenv := Θ }

/-- `S` in the body of the function `f` of the type parameters `tparams`: where these have the
types of the instance of `f`, if the lowering lowers it at one, and no other. -/
def LSig.scope (S : LSig) (f : Id) (tparams : List Id) : LSig :=
  S.at (match S.finst f with
    | some θ => tparams.zip θ
    | none => [])

/-- `S` where the refinements of results of calls are lowered: with the functions of `rfuns`,
no refinements of results of calls assumed, and no type parameters in scope. -/
def LSig.base (S : LSig) : LSig :=
  { S with
    funs := S.rfuns, urefs := [], tenv := [], merges := fun _ _ => false, consts := fun _ => false,
    fps := fun _ => none, mergeOf := fun _ _ => none, constOf := fun _ _ => none,
    fpOf := fun _ => none }

/-- The types that are the same in all type environments: the integers and the Booleans. -/
def atomTy : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

/-- The type arguments `tps` are the types `θ`, the integers or the Booleans, where the type
parameters have the types `Θ`. -/
def TysAt (Θ : List (Id × Ty)) : List Ty → List Ty → Prop
  | [], [] => True
  | t :: ts, u :: us => (atomTy u = true ∧ (t = u ∨ ∃ a, t = .TypeParameter a ∧
    Θ.lookup a = some u)) ∧ TysAt Θ ts us
  | _, _ => False

/-- The type parameters have the types `Θ` in the type environment of `env`. -/
def TyOk (O : Oracle) (Θ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ a u, Θ.lookup a = some u → O.resolve (env_types env) (.TypeParameter a) = u

theorem tyOk_nil (O : Oracle) (env : Env) : TyOk O [] env := fun _ _ h => by simp at h

theorem tyOk_types {O : Oracle} {Θ : List (Id × Ty)} {env env' : Env} (h : TyOk O Θ env)
    (he : env_types env' = env_types env) : TyOk O Θ env' := fun a u hu => by
  rw [he]; exact h a u hu

theorem resolve_atom {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) {u : Ty}
    (h : atomTy u = true) : O.resolve tenv u = u := by
  cases u <;> simp [atomTy] at h <;> rw [hO.resolve]

/-- Type arguments of their types resolve to them. -/
theorem tysAt_resolve {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)} {env : Env}
    (hT : TyOk O Θ env) : ∀ {tps θ : List Ty}, TysAt Θ tps θ →
      O.resolve_all (env_types env) tps = θ
  | [], [], _ => by rw [hO.resolve_all]
  | t :: ts, u :: us, ⟨⟨hu, h⟩, hs⟩ => by
    rw [hO.resolve_all]
    show O.resolve _ t :: O.resolve_all _ ts = u :: us
    rw [tysAt_resolve hO hT hs]
    rcases h with rfl | ⟨a, rfl, ha⟩
    · rw [resolve_atom hO _ hu]
    · rw [hT a u ha]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- Type arguments of their types erase to them. -/
theorem tysAt_erase {Θ : List (Id × Ty)} : ∀ {tps θ : List Ty}, TysAt Θ tps θ → erase_all θ = θ
  | [], [], _ => by simp [erase_all]
  | _ :: _, u :: _, ⟨⟨hu, _⟩, hs⟩ => by
    cases u <;> simp [atomTy] at hu <;> simp [erase_all, erase, tysAt_erase hs]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The type parameters of a function, where its type arguments resolve to `θ`, have the types
of `θ` in the type environment of its body. -/
theorem tyOk_bind {O : Oracle} (hO : O.Sound) {tenv : List TypeBinding} {bs : List Binding} :
    ∀ {tparams : List Id} {tps θ : List Ty}, O.resolve_all tenv tps = θ →
      TyOk O (tparams.zip θ) (Env.Env (bind_types tparams tps tenv) bs)
  | [], _, _, _ => fun _ _ h => by simp at h
  | _ :: _, [], θ, h => by
    rw [hO.resolve_all] at h; subst h; intro _ _ h; simp at h
  | a :: as, t :: ts, θ, h => by
    rw [hO.resolve_all] at h; subst h
    intro b u hb
    have ih := tyOk_bind hO (bs := bs) (tparams := as) (tps := ts) (θ := O.resolve_all tenv ts) rfl
    simp only [List.zip_cons_cons, List.lookup_cons] at hb
    rw [hO.resolve]
    simp only [env_types, bind_types, lookup_type]
    by_cases hab : b = a
    · subst hab
      simp only [beq_self_eq_true, Option.some.injEq] at hb
      subst hb
      simp
    · have hb' : (b == a) = false := by simp [hab]
      rw [hb'] at hb
      have := ih b u hb
      rw [hO.resolve] at this
      simpa [env_types, hab] using this

/-- What the codes of function values stand for: the class of the function values of each
code. -/
abbrev Codes := Int → Option (Value → Prop)

mutual
/-- The value `v` of the input is the value `v'` of the lowered program up to the names of
the constructors, which are those of `K`. -/
inductive VR (K : Id → Option Id) (C : Codes) : Value → Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : VR K C v v
  | adt {c c' : Id} {tps tps' : List Ty} {vs vs' : List Value} (h : K c = some c')
      (hs : VRs K C vs vs') : VR K C (.ADTV c tps vs) (.ADTV c' tps' vs')
  | tuple {vs vs' : List Value} (hs : VRs K C vs vs') : VR K C (.TupleV vs) (.TupleV vs')
  | code {ps : List Param} {body : Expr} {env : Env} {j : Int} {B : Value → Prop}
      (h : C j = some B) (hb : B (.ClosureV ps body env)) :
      VR K C (.ClosureV ps body env) (.IntV j)
  /-- Propositions, which only their truth reads. -/
  | prop (p p' : Expr) (env env' : Env) : VR K C (.PropV p env) (.PropV p' env')
  /-- Sets of primitive values, which are lowered to themselves, with the same elements and of
  stored types of one erasure. -/
  | set {A A' : Ty} {xs xs' : List Value} (he : erase A = erase A')
      (hp : ∀ x ∈ xs, IsPrim x = true) (hm : ∀ x, x ∈ xs ↔ x ∈ xs') :
      VR K C (.SetV A xs) (.SetV A' xs')
  /-- Maps of primitive keys and values, which are lowered to themselves, with the same lookups and
  of stored types of one erasure. -/
  | map {A B A' B' : Ty} {es es' : List MapEntry} {d : Value} (hA : erase A = erase A')
      (hB : erase B = erase B')
      (hp : ∀ a b, MapEntry.MapEntry a b ∈ es → IsPrim a = true ∧ IsPrim b = true)
      (hp' : ∀ a b, MapEntry.MapEntry a b ∈ es' → IsPrim a = true ∧ IsPrim b = true)
      (hd : IsPrim d = true) (hm : ∀ a, mget es d a = mget es' d a) :
      VR K C (.MapV A B es d) (.MapV A' B' es' d)
inductive VRs (K : Id → Option Id) (C : Codes) : List Value → List Value → Prop where
  | nil : VRs K C [] []
  | cons {v v' : Value} {vs vs' : List Value} (h : VR K C v v') (hs : VRs K C vs vs') :
      VRs K C (v :: vs) (v' :: vs')
end

/-- The lists `xs` and `xs'` are related by `R`, member by member: each of `xs` is related to one
of `xs'`, and each of `xs'` to one of `xs`. -/
def Pm (R : Value → Value → Prop) (xs xs' : List Value) : Prop :=
  (∀ x ∈ xs, ∃ x' ∈ xs', R x x') ∧ ∀ x' ∈ xs', ∃ x ∈ xs, R x x'

theorem pm_mono {R R' : Value → Value → Prop} (hR : ∀ a b, R a b → R' a b) {xs xs' : List Value}
    (h : Pm R xs xs') : Pm R' xs xs' :=
  ⟨fun x hx => let ⟨x', hx', r⟩ := h.1 x hx; ⟨x', hx', hR _ _ r⟩,
    fun x' hx' => let ⟨x, hx, r⟩ := h.2 x' hx'; ⟨x, hx, hR _ _ r⟩⟩

theorem pm_cons {R : Value → Value → Prop} {v v' : Value} {xs xs' : List Value} (hv : R v v')
    (h : Pm R xs xs') : Pm R (v :: xs) (v' :: xs') := by
  refine ⟨fun x hx => ?_, fun x' hx' => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨v', .head _, hv⟩
    · obtain ⟨y, hy, r⟩ := h.1 x hx; exact ⟨y, .tail _ hy, r⟩
  · rcases List.mem_cons.mp hx' with rfl | hx'
    · exact ⟨v, .head _, hv⟩
    · obtain ⟨y, hy, r⟩ := h.2 x' hx'; exact ⟨y, .tail _ hy, r⟩

/-- Lists that are related position by position are related member by member. -/
theorem pw_pm {R : Value → Value → Prop} :
    ∀ {xs xs' : List Value}, Pw R xs xs' → Pm R xs xs'
  | [], [], _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | _ :: _, _ :: _, ⟨h1, h2⟩ => pm_cons h1 (pw_pm h2)
  | [], _ :: _, h | _ :: _, [], h => by simp [Pw] at h

theorem vr_prim {K : Id → Option Id} {v v' : Value} (h : VR K C v v') (hp : IsPrim v = true) :
    v' = v := by
  cases h with
  | prim _ => rfl
  | adt _ _ => simp [IsPrim] at hp
  | tuple _ => simp [IsPrim] at hp
  | prop _ _ _ _ => simp [IsPrim] at hp
  | code _ _ => simp [IsPrim] at hp
  | set _ _ _ => simp [IsPrim] at hp
  | map _ _ _ _ _ _ => simp [IsPrim] at hp

theorem vr_has {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {v v' : Value}
    (h : VR K C v v') : ∀ {k : LK}, Has T Cd k v → k = .int ∨ k = .prim → v' = v
  | _, .int _, _ => vr_prim h rfl
  | _, .prim hp, _ => vr_prim h hp
  | _, .any _, hk => by simp at hk
  | _, .tupleNil, hk => by simp at hk
  | _, .tupleCons _ _, hk => by simp at hk
  | _, .data _ _, hk => by simp at hk
  | _, .code _, hk => by simp at hk
  | _, .wrap _, hk => by simp at hk
  | _, .bool _, hk | _, .mset .., hk | _, .mmap .., hk | _, .bv _, hk
  | _, .char _, hk | _, .unit, hk | _, .sbv _, hk | _, .real _, hk | _, .fp _ _, hk | _, .rm _, hk =>
    by simp at hk

/-- The codes that the function values passed to each dispatcher may have (`ct`), checked also
inside data, through the kinds of the fields of each constructor (`fk`); `plain` checks nothing,
as by default. `wk` gives the types that the variables of the query that witness function values
are coded at. -/
structure DCodes where
  ct : Id → Int → Bool
  fk : Id → Option (List LK)
  plain : Bool
  wk : List (Id × Ty)

/-- No check of the codes. -/
def DCodes.all : DCodes := ⟨fun _ _ => true, fun _ => none, true, []⟩

/-- The codes `C` of the dispatcher `h` that `CT` accepts: the codes that the function values
passed where `h` applies them may have. -/
def codesAt (CT : DCodes) (h : Id) (C : Codes) : Codes :=
  fun j => if (CT.plain || CT.ct h j) = true then C j else none

mutual
/-- The codes of the function values of `v`, lowered to `v'`, at the positions of the kinds of a
dispatcher, are codes that `CT` accepts for it, through tuples and the fields of data. -/
inductive DF (CT : DCodes) : LK → Value → Value → Prop where
  | code {h : Id} {v v' : Value}
      (hj : ∀ ps b env j, v = .ClosureV ps b env → v' = .IntV j → CT.ct h j = true) :
      DF CT (.code h) v v'
  | tuple {ks : List LK} {v v' : Value}
      (h : ∀ vs vs', v = .TupleV vs → v' = .TupleV vs' → DFs CT ks vs vs') : DF CT (.tuple ks) v v'
  | data {s c c' : Id} {tps tps' : List Ty} {ks : List LK} {vs vs' : List Value}
      (hc : CT.fk c = some ks) (h : DFs CT ks vs vs') :
      DF CT (.data s) (.ADTV c tps vs) (.ADTV c' tps' vs')
  | dataNo {s : Id} {v v' : Value}
      (hv : ∀ c tps vs c' tps' vs', v = .ADTV c tps vs → v' = .ADTV c' tps' vs' → False) :
      DF CT (.data s) v v'
  | other {k : LK} {v v' : Value} (hc : ∀ h, k ≠ .code h) (ht : ∀ ks, k ≠ .tuple ks)
      (hd : ∀ s, k ≠ .data s) : DF CT k v v'
  /-- a value without closures, which has no codes -/
  | noClo {k : LK} {v v' : Value} (h : has_closure v = false) : DF CT k v v'
inductive DFs (CT : DCodes) : List LK → List Value → List Value → Prop where
  | nil : DFs CT [] [] []
  | cons {k : LK} {ks : List LK} {v v' : Value} {vs vs' : List Value} (h : DF CT k v v')
      (hs : DFs CT ks vs vs') : DFs CT (k :: ks) (v :: vs) (v' :: vs')
end

/-- A first-order value: no closure, and no bag nor proposition, whose comparison the lowering
doesn't keep. -/
inductive FoV : Value → Prop where
  | prim {v : Value} (h : IsPrim v = true) : FoV v
  | tuple {vs : List Value} (h : ∀ x ∈ vs, FoV x) : FoV (.TupleV vs)
  | adt {c : Id} {tps : List Ty} {vs : List Value} (h : ∀ x ∈ vs, FoV x) : FoV (.ADTV c tps vs)
  | set {A : Ty} {xs : List Value} (h : ∀ x ∈ xs, FoV x) : FoV (.SetV A xs)
  | map {A B : Ty} {es : List MapEntry} {d : Value} (hd : FoV d)
      (hk : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV a)
      (hw : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV b) : FoV (.MapV A B es d)

/-- The entries `xs` with the default `d` have the lookups of `xs'` with the default `d'`, where
keys are related by `Rk` and values by `Rw`: each key that finds another value than the default is
related to one that finds a related value, on both sides, and the entries of `xs'` are what others
are related to. -/
def LookRel (Rk Rw : Value → Value → Prop) (xs : List MapEntry) (d : Value) (xs' : List MapEntry)
    (d' : Value) : Prop :=
  Rw d d' ∧
  (∀ a ∈ entryKeys xs, canonD (mget xs d a) ≠ canonD d →
    ∃ a', Rk a a' ∧ Rw (mget xs d a) (mget xs' d' a')) ∧
  (∀ a' ∈ entryKeys xs', canonD (mget xs' d' a') ≠ canonD d' →
    ∃ a, FoV a ∧ Rk a a' ∧ Rw (mget xs d a) (mget xs' d' a')) ∧
  ∀ a' b', MapEntry.MapEntry a' b' ∈ xs' → (∃ a, FoV a ∧ Rk a a') ∧ ∃ b, Rw b b'

theorem lookRel_mono {Rk Rk' Rw Rw' : Value → Value → Prop} (hk : ∀ a b, Rk a b → Rk' a b)
    (hw : ∀ a b, Rw a b → Rw' a b) {xs xs' : List MapEntry} {d d' : Value}
    (h : LookRel Rk Rw xs d xs' d') : LookRel Rk' Rw' xs d xs' d' :=
  ⟨hw _ _ h.1, fun a ha hn => let ⟨a', h1, h2⟩ := h.2.1 a ha hn; ⟨a', hk _ _ h1, hw _ _ h2⟩,
    fun a' ha hn => let ⟨a, hf, h1, h2⟩ := h.2.2.1 a' ha hn; ⟨a, hf, hk _ _ h1, hw _ _ h2⟩,
    fun a' b' he => let ⟨⟨a, hf, h1⟩, b, h2⟩ := h.2.2.2 a' b' he;
      ⟨⟨a, hf, hk _ _ h1⟩, b, hw _ _ h2⟩⟩

mutual
/-- The value `v` of the input is the value `v'` of the lowered program, of the kind `k`: as `VR`
relates them, except that an integer of an uninterpreted sort is lowered to the construction of
its wrapper, of any type arguments, and that the components of a tuple are of their kinds. The
codes of function values of the kinds of a dispatcher `h` are those of `C` that `CT` accepts for
`h`, also in data (by default all codes). -/
def VK (K : Id → Option Id) (C : Codes) (k : LK) (v v' : Value)
    (CT : DCodes := DCodes.all) : Prop :=
  match k, v, v' with
  | .int, v, v' => VR K C v v'
  | .prim, v, v' => VR K C v v'
  | .any, v, v' => VR K C v v'
  | .data s, v, v' => bif CT.plain then VR K C v v' else VR K C v v' ∧ DF CT (.data s) v v'
  | .code h, v, v' => bif CT.plain then VR K C v v' else VR K C v v' ∧ DF CT (.code h) v v'
  | .wrap c, v, v' => ∃ i tps, v = .IntV i ∧ v' = .ADTV c tps [.IntV i]
  | .bool, v, v' => VR K C v v'
  | .tuple ks, .TupleV vs, .TupleV vs' => VKs K C ks vs vs' CT
  | .tuple _, _, _ => False
  | .tupd c ks, .TupleV vs, .ADTV c' _ vs' => c' = c ∧ VKs K C ks vs vs' CT
  | .tupd _ _, _, _ => False
  | .mset _ e, .SetV _ xs, .SetV _ xs' => Pm (fun x x' => VK K C e x x' CT) xs xs'
  | .mset _ _, _, _ => False
  | .mmap _ _ k w, .MapV _ _ xs d, .MapV _ _ xs' d' =>
    LookRel (fun x x' => VK K C k x x' CT) (fun x x' => VK K C w x x' CT) xs d xs' d'
  | .mmap _ _ _ _, _, _ => False
  | .bv _ _, v, v' => VR K C v v'
  | .real, v, v' => VR K C v v'
  | .char, v, v' => ∃ c, v = .CharV c ∧ v' = .BVV false 16 c
  | .unit, v, v' => v = .UnitV ∧ v' = .TupleV []
  | .sbv w, v, v' => ∃ x, v = .BVV true w x ∧ v' = .BVV false w x
  | .fn h n, v, v' => ∃ j ps, VR K (codesAt CT h C) v (.IntV j) ∧ v' = mkClo h ps j ∧
    (param_ids ps).Nodup ∧ (param_ids ps).length = n
  | .fp e s, v, v' => ∃ x, v = .FPV e s x ∧ v' = .BVV false (e + s) x
  | .rm, v, v' => ∃ m, v = .RoundingModeV m ∧ v' = .BVV false 3 (rmCode m)
  | .str, v, v' => VR K C v v'
/-- `VK` of each value, of the kind at its position. -/
def VKs (K : Id → Option Id) (C : Codes) (ks : List LK) (vs vs' : List Value)
    (CT : DCodes := DCodes.all) : Prop :=
  match ks, vs, vs' with
  | [], [], [] => True
  | k :: ks, v :: vs, v' :: vs' => VK K C k v v' CT ∧ VKs K C ks vs vs' CT
  | _, _, _ => False
end

/-- The value `v` of the input is of the kind `k` and is lowered to `v'`. -/
def VH (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop)
    (K : Id → Option Id) (C : Codes) (k : LK) (v v' : Value) (CT : DCodes := DCodes.all) : Prop :=
  Has T Cd k v ∧ VK K C k v v' CT

/-- The codes `C1` are among the codes `C2`. -/
def CodesLe (C1 C2 : Codes) : Prop := ∀ j B, C1 j = some B → C2 j = some B

theorem codesAt_le (CT : DCodes) (h : Id) (C : Codes) : CodesLe (codesAt CT h C) C := by
  intro j B hj
  unfold codesAt at hj
  split at hj
  · exact hj
  · cases hj

theorem codesAt_plain {CT : DCodes} (hp : CT.plain = true) (h : Id) (C : Codes) :
    codesAt CT h C = C := by
  funext j; simp [codesAt, hp]

theorem codesAt_ct {CT : DCodes} {h : Id} {j : Int} (hj : CT.ct h j = true) (C : Codes) :
    codesAt CT h C j = C j := by
  simp [codesAt, hj]

/-- A code that `codesAt` keeps for a dispatcher, with codes checked, is one that `CT` accepts. -/
theorem codesAt_ct_of {CT : DCodes} {h : Id} {C : Codes} {j : Int} {B : Value → Prop}
    (hp : CT.plain = false) (hj : codesAt CT h C j = some B) : CT.ct h j = true := by
  unfold codesAt at hj
  split at hj
  · next hc => simpa [hp] using hc
  · cases hj

/-- Kinds of values without function values, where the datatypes of `S` have fields of such
kinds. -/
inductive NoCloK (S : Id → Prop) : LK → Prop where
  | int : NoCloK S .int
  | bool : NoCloK S .bool
  | prim : NoCloK S .prim
  | real : NoCloK S .real
  | data {s : Id} (h : S s) : NoCloK S (.data s)
  | tuple {ks : List LK} (h : ∀ k ∈ ks, NoCloK S k) : NoCloK S (.tuple ks)

/-- A value of a kind of `NoCloK` has no function values in it. -/
theorem has_noClo {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {S : Id → Prop} (hT : ∀ c s tps ks, T c = some (s, tps, ks) → S s → ∀ k ∈ ks, NoCloK S k)
    {k : LK} {v : Value} (h : Has T Cd k v) (hg : NoCloK S k) : has_closure v = false := by
  induction h with
  | int => simp [has_closure]
  | @prim w hp => cases w <;> simp_all [IsPrim, has_closure]
  | tupleNil => simp [has_closure, any_has_closure]
  | tupleCons _ _ ih ihr =>
    cases hg with
    | tuple hks =>
      have h1 := ih (hks _ (by simp))
      have h2 := ihr (.tuple fun k hk => hks k (by simp [hk]))
      simp only [has_closure, any_has_closure] at h2 ⊢
      simp [h1, h2]
  | data hc _ ih =>
    cases hg with
    | data hs =>
      have := ih (.tuple (hT _ _ _ _ hc hs))
      simpa only [has_closure] using this
  | bool => simp [has_closure]
  | real => simp [has_closure]
  | _ => cases hg

mutual
theorem vr_mono {K : Id → Option Id} {C1 C2 : Codes} (hle : CodesLe C1 C2) :
    ∀ {v v' : Value}, VR K C1 v v' → VR K C2 v v'
  | _, _, .prim h => .prim h
  | _, _, .adt h hs => .adt h (vrs_mono hle hs)
  | _, _, .tuple hs => .tuple (vrs_mono hle hs)
  | _, _, .code h hb => .code (hle _ _ h) hb
  | _, _, .prop p p' env env' => .prop p p' env env'
  | _, _, .set he hp hm => .set he hp hm
  | _, _, .map hA hB hp hp' hd hm => .map hA hB hp hp' hd hm
theorem vrs_mono {K : Id → Option Id} {C1 C2 : Codes} (hle : CodesLe C1 C2) :
    ∀ {vs vs' : List Value}, VRs K C1 vs vs' → VRs K C2 vs vs'
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (vr_mono hle h) (vrs_mono hle hs)
end

theorem vk_plain {K : Id → Option Id} {k : LK} (hk : k.plain = true) {v v' : Value} :
    VK K C k v v' ↔ VR K C v v' := by
  cases k <;> simp [LK.plain] at hk <;> exact Iff.rfl

theorem vk_of_vr {K : Id → Option Id} {k : LK} (hk : k.plain = true) {v v' : Value}
    (h : VR K C v v') : VK K C k v v' := (vk_plain hk).mpr h

/-- A value of a kind of `LK.primLike` is primitive. -/
theorem has_primLike {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {k : LK} (hk : k.primLike = true) {v : Value} (h : Has T Cd k v) : IsPrim v = true := by
  cases h <;> simp_all [LK.primLike, IsPrim]

/-- A primitive value of a kind of `LK.primLike` is lowered to itself. -/
theorem vk_primLike_eq {K : Id → Option Id} {k : LK} (hk : k.primLike = true) {v v' : Value}
    (hp : IsPrim v = true) (h : VK K C k v v' CT) : v' = v := by
  cases k <;> simp [LK.primLike] at hk <;> exact vr_prim h hp

/-- Values of kinds of `LK.primLike` are lowered to themselves. -/
theorem vks_primLike_eq {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} : ∀ {ks : List LK} {vs vs' : List Value}, ks.all LK.primLike = true →
      Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' CT → vs' = vs
  | [], [], [], _, _, _ => rfl
  | [], [], _ :: _, _, _, h => by simp [VKs] at h
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, _, h => by simp [VKs] at h
  | k :: ks, v :: vs, v' :: vs', hk, h, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    cases h with
    | tupleCons h1 hr =>
      simp only [VKs] at hv
      rw [vk_primLike_eq hk.1 (has_primLike hk.1 h1) hv.1, vks_primLike_eq hk.2 hr hv.2]

/-- `vk_of_vr` at a plain kind of no dispatcher and no data, whatever the codes of the
dispatchers. -/
theorem vk_of_vr_nc {K : Id → Option Id} {k : LK} (hk : k.plain = true)
    (hnc : ∀ h, k ≠ .code h) (hnd : ∀ s, k ≠ .data s) {v v' : Value} (h : VR K C v v') :
    VK K C k v v' CT := by
  cases k <;> simp [LK.plain] at hk
  all_goals first
    | exact h
    | exact absurd rfl (hnc _)
    | exact absurd rfl (hnd _)

theorem vk_code {K : Id → Option Id} {g : Id} {v v' : Value} :
    VK K C (.code g) v v' CT ↔ VR K C v v' ∧ (CT.plain = true ∨ DF CT (.code g) v v') := by
  simp only [VK]
  cases CT.plain <;> simp

/-- A closure of the kind of a dispatcher has a code that `CT` accepts for it. -/
theorem vk_code_clo {K : Id → Option Id} {g : Id} {ps : List Param} {b : Expr} {env : Env}
    {v' : Value} (h : VK K C (.code g) (.ClosureV ps b env) v' CT) :
    ∃ j B, v' = .IntV j ∧ codesAt CT g C j = some B ∧ B (.ClosureV ps b env) := by
  obtain ⟨hr, hd⟩ := vk_code.mp h
  cases hr with
  | prim hp => simp [IsPrim] at hp
  | @code _ _ _ j B hj hb =>
    refine ⟨j, B, rfl, ?_, hb⟩
    rcases hd with hp | hd
    · simp [codesAt, hp, hj]
    · cases hd with
      | code hc => simp [codesAt, hc ps b env j rfl rfl, hj]
      | other hc => exact absurd rfl (hc _)
      | noClo hn => simp [has_closure] at hn

/-- A closure with a code that `CT` accepts for a dispatcher is of its kind. -/
theorem vk_code_of {K : Id → Option Id} {g : Id} {ps : List Param} {b : Expr} {env : Env}
    {j : Int} {B : Value → Prop} (hj : codesAt CT g C j = some B) (hb : B (.ClosureV ps b env)) :
    VK K C (.code g) (.ClosureV ps b env) (.IntV j) CT := by
  refine vk_code.mpr ⟨.code (codesAt_le _ _ _ _ _ hj) hb, ?_⟩
  cases hp : CT.plain
  · refine .inr (.code fun ps' b' env' j' hv hv' => ?_)
    cases hv; cases hv'
    unfold codesAt at hj
    split at hj
    · next hc => simpa [hp] using hc
    · cases hj
  · exact .inl rfl

theorem vk_data {K : Id → Option Id} {s : Id} {v v' : Value} :
    VK K C (.data s) v v' CT ↔ VR K C v v' ∧ (CT.plain = true ∨ DF CT (.data s) v v') := by
  simp only [VK]
  cases CT.plain <;> simp

/-- A value of a plain kind relates to its lowered value where it does by `VR` and its codes of
the kinds of the dispatchers are codes that `CT` accepts for them. -/
theorem vk_of_vr_df {K : Id → Option Id} {k : LK} (hk : k.plain = true) {v v' : Value}
    (h : VR K C v v') (hd : CT.plain = true ∨ DF CT k v v') : VK K C k v v' CT := by
  cases k <;> simp [LK.plain] at hk
  case data s => exact vk_data.mpr ⟨h, hd⟩
  case code g => exact vk_code.mpr ⟨h, hd⟩
  all_goals exact h

/-- A primitive value relates to itself at every plain kind, whatever the codes. -/
theorem vk_prim {K : Id → Option Id} {k : LK} (hk : k.plain = true) {v : Value}
    (hp : IsPrim v = true) : VK K C k v v CT := by
  refine vk_of_vr_df hk (.prim hp) ?_
  · cases hp' : CT.plain
    · right
      cases k
      case code g => exact .code fun _ _ _ _ h => by subst h; simp [IsPrim] at hp
      case data s => exact .dataNo fun _ _ _ _ _ _ h => by subst h; simp [IsPrim] at hp
      case tuple ks => simp [LK.plain] at hk
      all_goals exact .other (by simp) (by simp) (by simp)
    · exact .inl rfl

/-- A value of a plain kind relates to its lowered value as `VR` does, where the codes of each
dispatcher are among the codes. -/
theorem vr_of_vk {K : Id → Option Id} {k : LK} (hk : k.plain = true)
    {v v' : Value} (h : VK K C k v v' CT) : VR K C v v' := by
  cases k <;> simp [LK.plain] at hk
  case data s => exact (vk_data.mp h).1
  case code g => exact (vk_code.mp h).1
  all_goals exact h

/-- The codes of a value of a plain kind are codes that `CT` accepts. -/
theorem df_of_vk {K : Id → Option Id} {k : LK} (hk : k.plain = true) (hp : CT.plain = false)
    {v v' : Value} (h : VK K C k v v' CT) : DF CT k v v' := by
  cases k <;> simp [LK.plain] at hk
  case data s =>
    rcases (vk_data.mp h).2 with h | h
    · simp [hp] at h
    · exact h
  case code g =>
    rcases (vk_code.mp h).2 with h | h
    · simp [hp] at h
    · exact h
  all_goals exact .other (by simp) (by simp) (by simp)

theorem vks_vrs {K : Id → Option Id} : ∀ {ks : List LK} {vs vs' : List Value},
    ks.all LK.plain = true → VKs K C ks vs vs' CT → VRs K C vs vs'
  | [], [], [], _, _ => .nil
  | k :: ks, v :: vs, v' :: vs', hp, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hp
    simp only [VKs] at h
    exact .cons (vr_of_vk hp.1 h.1) (vks_vrs hp.2 h.2)
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => by simp [VKs] at h

theorem vk_tuple_inv {K : Id → Option Id} {ks : List LK} {vs : List Value} {t : Value}
    (h : VK K C (.tuple ks) (.TupleV vs) t CT) : ∃ vs', t = .TupleV vs' ∧ VKs K C ks vs vs' CT := by
  cases t <;> simp only [VK] at h
  exact ⟨_, rfl, h⟩

theorem vks_length {K : Id → Option Id} : ∀ {ks : List LK} {vs vs' : List Value},
    VKs K C ks vs vs' CT → vs.length = vs'.length ∧ ks.length = vs.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [VKs] at h
    have := vks_length h.2
    simp [this.1, this.2]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [VKs] at h

/-- A value of a kind that is in another relates to its lowered value at both. -/
theorem dfs_of_vks {K : Id → Option Id} (hp : CT.plain = false) :
    ∀ {ks : List LK} {vs vs' : List Value}, ks.all LK.plain = true → VKs K C ks vs vs' CT →
      DFs CT ks vs vs'
  | [], [], [], _, _ => .nil
  | k :: ks, v :: vs, v' :: vs', hk, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hk
    simp only [VKs] at h
    exact .cons (df_of_vk hk.1 hp h.1) (dfs_of_vks hp hk.2 h.2)
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => by simp [VKs] at h

/-- Data constructed from fields of their kinds relates to its lowering at the kind of its
datatype, where `CT` reads the kinds of the fields of the constructor. -/
theorem vk_adt_df {K : Id → Option Id} {c c' s : Id} {tps tps' : List Ty} {ks : List LK}
    {vs vs' : List Value} (hc : K c = some c') (hp : ks.all LK.plain = true)
    (hfk : CT.plain = false → CT.fk c = some ks) (h : VKs K C ks vs vs' CT) :
    VK K C (.data s) (.ADTV c tps vs) (.ADTV c' tps' vs') CT := by
  refine vk_data.mpr ⟨.adt hc (vks_vrs hp h), ?_⟩
  cases hpl : CT.plain
  · exact .inr (.data (hfk hpl) (dfs_of_vks hpl hp h))
  · exact .inl rfl

mutual
/-- `VK` at some codes of the dispatchers is `VK` without checking the codes. -/
theorem vk_all {K : Id → Option Id} {C : Codes} {CT : DCodes} :
    ∀ {k : LK} {v v' : Value}, VK K C k v v' CT → VK K C k v v'
  | .tuple ks, v, v', h => by
    cases v <;> cases v' <;> first | exact vks_all h | exact (h : False).elim
  | .tupd _ _, v, v', h => by
    cases v <;> cases v' <;> first | exact ⟨h.1, vks_all h.2⟩ | exact (h : False).elim
  | .data _, _, _, h => vk_data.mpr ⟨(vk_data.mp h).1, .inl rfl⟩
  | .code _, _, _, h => vk_code.mpr ⟨(vk_code.mp h).1, .inl rfl⟩
  | .fn g _, _, _, ⟨j, ps, hv, rest⟩ =>
    ⟨j, ps, by rw [codesAt_plain rfl]; exact vr_mono (codesAt_le CT g C) hv, rest⟩
  | .mset _ e, v, v', h => by
    cases v <;> cases v' <;> try exact (h : False).elim
    simp only [VK] at h ⊢
    exact pm_mono (fun _ _ => vk_all) h
  | .mmap _ _ k w, v, v', h => by
    cases v <;> cases v' <;> try exact (h : False).elim
    simp only [VK] at h ⊢
    exact lookRel_mono (fun _ _ => vk_all) (fun _ _ => vk_all) h
  | .int, _, _, h | .prim, _, _, h | .any, _, _, h | .wrap _, _, _, h | .bool, _, _, h
  | .bv _ _, _, _, h | .real, _, _, h | .char, _, _, h
  | .unit, _, _, h | .sbv _, _, _, h | .fp _ _, _, _, h | .rm, _, _, h | .str, _, _, h => h
/-- `vk_all` of each value. -/
theorem vks_all {K : Id → Option Id} {C : Codes} {CT : DCodes} :
    ∀ {ks : List LK} {vs vs' : List Value}, VKs K C ks vs vs' CT → VKs K C ks vs vs'
  | [], [], [], h => h
  | _ :: _, _ :: _, _ :: _, h => ⟨vk_all h.1, vks_all h.2⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h =>
    (h : False).elim
end

mutual
theorem vk_sub {K : Id → Option Id} {C : Codes} {CT : DCodes} : ∀ {k k' : LK}, Sub k k' = true →
    ∀ {v v' : Value}, VK K C k v v' CT → VK K C k' v v' CT
  | .tuple ks, k', hs, v, v', h => by
    cases k' <;> simp [Sub] at hs
    · cases v <;> cases v' <;> first
        | exact (h : False).elim
        | exact .tuple (vks_vrs (List.all_eq_true.mpr hs) h)
    · cases v <;> cases v' <;> first | exact (h : False).elim | exact vks_sub hs h
  | .tupd c ks, k', hs, v, v', h => by
    cases k' <;> simp [Sub] at hs
    obtain ⟨rfl, hs⟩ := hs
    cases v <;> cases v' <;> first | exact (h : False).elim | exact ⟨h.1, vks_sub hs h.2⟩
  | .mset A e, k', hs, v, v', h => by
    cases k' <;> simp [Sub] at hs
    cases v <;> cases v' <;> try exact (h : False).elim
    simp only [VK] at h ⊢
    exact pm_mono (fun _ _ => vk_sub hs.2) h
  | .mmap A B k w, k', hs, v, v', h => by
    cases k' <;> simp [Sub] at hs
    cases v <;> cases v' <;> try exact (h : False).elim
    simp only [VK] at h ⊢
    exact lookRel_mono (fun _ _ => vk_sub hs.1.2) (fun _ _ => vk_sub hs.2) h
  | .int, k', hs, v, _, h | .prim, k', hs, v, _, h | .any, k', hs, v, _, h
  | .wrap _, k', hs, v, _, h
  | .bool, k', hs, v, _, h | .bv _ _, k', hs, v, _, h | .real, k', hs, v, _, h
  | .char, k', hs, v, _, h
  | .unit, k', hs, v, _, h | .sbv _, k', hs, v, _, h | .fp _ _, k', hs, v, _, h
  | .rm, k', hs, v, _, h
  | .str, k', hs, v, _, h | .data _, k', hs, v, _, h | .code _, k', hs, v, _, h
  | .fn _ _, k', hs, v, _, h => by
    cases k' <;> simp [Sub] at hs
    all_goals first
      | exact h
      | exact (vk_code.mp h).1
      | exact (vk_data.mp h).1
      | (subst hs; exact h)
      | (obtain ⟨rfl, rfl⟩ := hs; exact h)
theorem vks_sub {K : Id → Option Id} {C : Codes} {CT : DCodes} : ∀ {ks ks' : List LK},
    Subs ks ks' = true → ∀ {vs vs' : List Value}, VKs K C ks vs vs' CT → VKs K C ks' vs vs' CT
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, hs, [], _, h | _ :: _, _ :: _, hs, _ :: _, [], h => (h : False).elim
  | _ :: _, _ :: _, hs, _ :: _, _ :: _, h => by
    simp only [Subs, Bool.and_eq_true] at hs
    exact ⟨vk_sub hs.1 h.1, vks_sub hs.2 h.2⟩
  | [], _ :: _, hs, _, _, _ | _ :: _, [], hs, _, _, _ => by simp [Subs] at hs
end

/-- `Γ` where the variable `x` is `o`. -/
def bindCtx (Γ : Id → Option (Expr × LK)) (x : Id) (o : Option (Expr × LK)) :
    Id → Option (Expr × LK) :=
  fun z => if z = x then o else Γ z

/-- The argument of the field `sel` among the arguments `args` of a construction whose fields
are `fields`. -/
def pick : List Param → List Expr → Id → Option Expr
  | .Param f _ :: fs, a :: as, sel => if f = sel then some a else pick fs as sel
  | _, _, _ => none

/-- A comparison, whose value is a Boolean wherever it has one. -/
def cmpShaped : Expr → Bool
  | .GreaterEquals _ _ | .GreaterThan _ _ | .LessEquals _ _ | .LessThan _ _ => true
  | _ => false

/-- The body `e` of the invariant of a construction of the constructor `c`, of the parameter `p`,
where the selection of each field of `p` is the argument `args` of the construction of the fields
`fields`, whether `p` is of a constructor is whether it is `c`, and a conditional on a literal is
its branch, `n` deep, for the bodies that don't depend on the fuel or the types: no calls,
constructions or lets, and no other variables. -/
def instInv (c p : Id) (fields : List Param) (args : List Expr) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    let r := instInv c p fields args n
    match e with
    | .IntegerLiteral i => some (.IntegerLiteral i)
    | .BooleanLiteral b => some (.BooleanLiteral b)
    | .FractionLiteral a b => some (.FractionLiteral a b)
    | .Error => some .Error
    | .Not a =>
      match r a with
      | some (.BooleanLiteral b) => some (.BooleanLiteral !b)
      | ra => ra.map .Not
    | .UMinus a => (r a).map .UMinus
    | .IsConstructor a d =>
      match a with
      | .Variable q => if q = p then some (.BooleanLiteral (decide (d = c))) else none
      | _ => (r a).map (.IsConstructor · d)
    | .ADTSelector a f =>
      match a with
      | .Variable q => if q = p then pick fields args f else none
      | _ => (r a).map (.ADTSelector · f)
    | .Plus a b => (r a).bind fun a' => (r b).map (.Plus a' ·)
    | .Minus a b => (r a).bind fun a' => (r b).map (.Minus a' ·)
    | .Times a b => (r a).bind fun a' => (r b).map (.Times a' ·)
    | .Division a b => (r a).bind fun a' => (r b).map (.Division a' ·)
    | .Remainder a b => (r a).bind fun a' => (r b).map (.Remainder a' ·)
    | .Modulo a b => (r a).bind fun a' => (r b).map (.Modulo a' ·)
    | .LessThan a b => (r a).bind fun a' => (r b).map (.LessThan a' ·)
    | .GreaterThan a b => (r a).bind fun a' => (r b).map (.GreaterThan a' ·)
    | .LessEquals a b => (r a).bind fun a' => (r b).map (.LessEquals a' ·)
    | .GreaterEquals a b => (r a).bind fun a' => (r b).map (.GreaterEquals a' ·)
    | .Equals a b => (r a).bind fun a' => (r b).map (.Equals a' ·)
    | .Implies a b => (r a).bind fun a' => (r b).map (.Implies a' ·)
    | .Assume a b => (r a).bind fun a' => (r b).map (.Assume a' ·)
    | .IfExpr d a b =>
      match r d with
      | some (.BooleanLiteral true) => r a
      | some (.BooleanLiteral false) => r b
      | _ => (r d).bind fun d' => (r a).bind fun a' => (r b).map (.IfExpr d' a' ·)
    | .And es => (es.mapM r).map .And
    | .Or es =>
      match es.mapM r with
      | some [.BooleanLiteral false, x] => if cmpShaped x then some x else some (.Or [.BooleanLiteral false, x])
      | o => o.map .Or
    | _ => none

/-- `Γ` where the variable `x` is `true`. -/
def trueCtx (Γ : Id → Option (Expr × LK)) (x : Id) : Id → Option (Expr × LK) :=
  fun z => if z = x then some (.BooleanLiteral true, .bool) else Γ z

/-- `Γ` in the body of a universal quantifier of the parameter `x`, of the kind `k`: `x` itself,
and the variables that `Γ` lowers to variables other than `x`. -/
def forallCtx (Γ : Id → Option (Expr × LK)) (x x' : Id) (k : LK) :
    Id → Option (Expr × LK) :=
  fun z => if z = x then some (.Variable x', k) else
    match Γ z with
    | some (.Variable y, k') => if y = x' then none else some (.Variable y, k')
    | some (.IntegerLiteral i, k') => some (.IntegerLiteral i, k')
    | _ => none

/-- `Γ` in the body of a universal quantifier of the parameters `xs`, of the kinds `ks`, lowered
to the parameters `xs'`: `forallCtx` of each, the first outermost. -/
def forallsCtx (Γ : Id → Option (Expr × LK)) : List Id → List Id → List LK →
    Id → Option (Expr × LK)
  | x :: xs, x' :: xs', k :: ks => forallCtx (forallsCtx Γ xs xs' ks) x x' k
  | _, _, _ => Γ

/-- The parameters `ps` of a quantifier of the input and those, `ps'`, of the quantifier of the
query, of the kinds `ks`: each of `ps'` is of the integers or the Booleans, and the one of `ps`
of the same type, or of a type parameter that is that type at the instance `Θ`. -/
def PrimPs (Θ : List (Id × Ty)) : List Param → List Param → List LK → Prop
  | [], [], [] => True
  | .Param _ T :: ps, .Param _ T' :: ps', k :: ks =>
    (T' = T ∨ ∃ a, T = .TypeParameter a ∧ Θ.lookup a = some T') ∧
    ((T' = .IntegerType ∧ k = .int) ∨ (T' = .BooleanType ∧ k = .prim)) ∧ PrimPs Θ ps ps' ks
  | _, _, _ => False

/-- A type at the instance `Θ` of the type parameters. -/
def tyAt (Θ : List (Id × Ty)) : Ty → Ty
  | .TypeParameter a => (Θ.lookup a).getD (.TypeParameter a)
  | T => T

@[simp] theorem tyAt_nil (T : Ty) : tyAt [] T = T := by
  cases T <;> rfl

/-- Type arguments at the instance `Θ` of the type parameters, which resolve to it where they
are closed there. -/
theorem resolve_all_tyAt {O : Oracle} (hO : O.Sound) {Θ : List (Id × Ty)} {env : Env}
    (hT : TyOk O Θ env) : ∀ {tps : List Ty}, closedTys (tps.map (tyAt Θ)) = true →
      O.resolve_all (env_types env) tps = tps.map (tyAt Θ)
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, h => by
    simp only [List.map_cons, closedTys, Bool.and_eq_true] at h
    rw [hO.resolve_all]
    show O.resolve _ t :: O.resolve_all _ ts = tyAt Θ t :: ts.map (tyAt Θ)
    rw [resolve_all_tyAt hO hT h.2]
    congr 1
    cases t
    all_goals first
      | exact resolve_closed hO _ h.1
      | (rename_i a
         have h1 := h.1
         simp only [tyAt] at h1 ⊢
         cases hl : Θ.lookup a with
         | none => simp [hl, closedTy] at h1
         | some u => simp only [Option.getD_some]; exact hT a u hl)

/-- The parameters `ps` at the instance `Θ` of the type parameters. -/
def instParams (Θ : List (Id × Ty)) (ps : List Param) : List Param :=
  ps.map fun | .Param x T => .Param x (tyAt Θ T)

@[simp] theorem instParams_nil (ps : List Param) : instParams [] ps = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p; simp only [instParams, List.map_cons, tyAt_nil] at ih ⊢; rw [ih]

theorem param_ids_instParams (Θ : List (Id × Ty)) (ps : List Param) :
    param_ids (instParams Θ ps) = param_ids ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p; simp_all [instParams, param_ids]

/-- A quantifier at the instance `Θ` of the type parameters of its parameters. -/
def instQ (Θ : List (Id × Ty)) : Expr → Expr
  | .Forall ps b => .Forall (instParams Θ ps) b
  | e => e

@[simp] theorem instQ_nil (e : Expr) : instQ [] e = e := by
  cases e <;> simp [instQ]

/-- Whether the type `T` of a parameter of the input is `T'`, of the integers or the Booleans,
itself or as a type parameter at the instance `Θ`. -/
def isTyIn (Θ : List (Id × Ty)) : Ty → Ty → Bool
  | .IntegerType, .IntegerType => true
  | .BooleanType, .BooleanType => true
  | .TypeParameter a, T' => match Θ.lookup a, T' with
    | some .IntegerType, .IntegerType => true
    | some .BooleanType, .BooleanType => true
    | _, _ => false
  | _, _ => false

theorem isTyIn_spec {Θ : List (Id × Ty)} {T T' : Ty} (h : isTyIn Θ T T' = true) :
    T' = T ∨ ∃ a, T = .TypeParameter a ∧ Θ.lookup a = some T' := by
  unfold isTyIn at h
  split at h
  · exact .inl rfl
  · exact .inl rfl
  · next T0 a =>
    split at h
    · next hl => exact .inr ⟨a, rfl, hl⟩
    · next hl => exact .inr ⟨a, rfl, hl⟩
    · cases h
  · cases h

/-- The kinds of the parameters `ps'` of a quantifier of the query over the integers and the
Booleans, where those of `ps` are of the same types at the instance `Θ`. -/
def primKs (Θ : List (Id × Ty)) : List Param → List Param → Option (List LK)
  | [], [] => some []
  | .Param _ T :: ps, .Param _ .IntegerType :: ps' =>
    if isTyIn Θ T .IntegerType then (primKs Θ ps ps').map (.int :: ·) else none
  | .Param _ T :: ps, .Param _ .BooleanType :: ps' =>
    if isTyIn Θ T .BooleanType then (primKs Θ ps ps').map (.prim :: ·) else none
  | _, _ => none

theorem primKs_spec {Θ : List (Id × Ty)} : ∀ {ps ps' : List Param} {ks : List LK},
    primKs Θ ps ps' = some ks → PrimPs Θ ps ps' ks
  | [], [], ks, h => by simp only [primKs, Option.some.injEq] at h; subst h; trivial
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [primKs] at h
  | .Param _ T :: ps, .Param _ T' :: ps', ks, h => by
    have ih := @primKs_spec Θ ps ps'
    cases T' <;> simp only [primKs, reduceCtorEq] at h
    · split at h
      · next hT =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ks0, h0, rfl⟩ := h
        exact ⟨isTyIn_spec hT, .inl ⟨rfl, rfl⟩, ih h0⟩
      · cases h
    · split at h
      · next hT =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ks0, h0, rfl⟩ := h
        exact ⟨isTyIn_spec hT, .inr ⟨rfl, rfl⟩, ih h0⟩
      · cases h

/-- The variables of the body of a function that is inlined at a call of the arguments `es`:
each of its parameters `ps` whose argument is a variable is what that variable is. -/
def inlineCtx (Γ : Id → Option (Expr × LK)) (ps : List Id) (es : List Expr) :
    Id → Option (Expr × LK) :=
  fun p => match (ps.zip es).lookup p with
    | some (.Variable x) => Γ x
    | some (.IntegerLiteral i) => some (.IntegerLiteral i, .int)
    | _ => none

/-- The variables of the body of a lambda that is applied to the arguments `es`: each of its
parameters `ps` is as in `inlineCtx`, and the other variables, which it captures, are those of
`Γ`. -/
def betaCtx (Γ : Id → Option (Expr × LK)) (ps : List Id) (es : List Expr) (l : Expr) :
    Id → Option (Expr × LK) :=
  fun z => if z ∈ ps then inlineCtx Γ ps es z else if occurs_free z l = true then Γ z else none

theorem lookup_append_of {z : Id} {w : Value} :
    ∀ {bs : List Binding} (vars : List Binding), lookup_var bs z = .Ok w →
      lookup_var (append_env bs vars) z = .Ok w
  | [], _, h => by simp [lookup_var] at h
  | .Binding y u :: bs, vars, h => by
    simp only [append_env, lookup_var] at h ⊢
    split
    · next hz => rw [dite_eq_left hz] at h; exact h
    · next hz => rw [dite_eq_right hz] at h; exact lookup_append_of vars h

theorem lookup_append_not {z : Id} :
    ∀ {ps : List Id} {vs : List Value} {bs : List Binding} (vars : List Binding),
      bind_all ps vs = .Ok bs → z ∉ ps → lookup_var (append_env bs vars) z = lookup_var vars z
  | [], vs, bs, vars, h, _ => by
    cases vs with
    | nil => simp only [bind_all, Result.Ok.injEq] at h; subst h; rfl
    | cons _ _ => simp [bind_all] at h
  | q :: ps, vs, bs, vars, h, hz => by
    cases vs with
    | nil => simp [bind_all] at h
    | cons v vs =>
      simp only [bind_all] at h
      split at h
      · next rest hrest =>
        cases h
        have hq : z ≠ q := fun e => hz (e ▸ List.mem_cons_self)
        simp only [append_env, lookup_var, dite_eq_right hq]
        exact lookup_append_not vars hrest (fun hm => hz (List.mem_cons_of_mem _ hm))
      · cases h
      · cases h

/-- The context of the refinement of the result of a call of an uninterpreted function: its
parameters `xs` are the lowered arguments `es'`, of the kinds `ks`, and its result `r` is the
lowered call `call`, of the kind `k`. -/
def refCtx (xs : List Id) (ks : List LK) (es' : List Expr) (r : Id) (k : LK) (call : Expr) :
    Id → Option (Expr × LK) :=
  fun z => if z = r then some (call, k) else (xs.zip (es'.zip ks)).lookup z

theorem list_eq_of_all {α : Type} {r : α → α → Bool} (hr : ∀ a b, r a b = true → a = b) :
    ∀ {es es' : List α}, es.length = es'.length → (∀ p ∈ es.zip es', r p.1 p.2 = true) →
      es = es'
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: as, b :: bs, hl, h => by
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    rw [hr a b h.1, list_eq_of_all hr (by simpa using hl) h.2]

/-- Whether two parameters are the same, where `eq` says whether their types are. -/
def paramEq1 (eq : Ty → Ty → Bool) : Param → Param → Bool
  | .Param x T, .Param y U => x == y && eq T U

theorem params_eq_of_all {eq : Ty → Ty → Bool} (ih : ∀ T T', eq T T' = true → T = T') :
    ∀ (ps ps' : List Param), ps.length = ps'.length →
      (∀ p ∈ ps.zip ps', paramEq1 eq p.1 p.2 = true) → ps = ps'
  | [], [], _, _ => rfl
  | .Param x A :: ps, .Param y A' :: ps', hl, h => by
    have h0 := h _ List.mem_cons_self
    simp only [paramEq1, Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨rfl, h1⟩ := h0
    rw [ih _ _ h1, params_eq_of_all ih ps ps' (by simpa using hl)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- The structural equality of predicates (`exprBeq`). The depth is no longer used. -/
def predEq (_ : Nat) (e e' : Expr) : Bool := exprBeq e e'

theorem predEq_eq (n : Nat) (e e' : Expr) (h : predEq n e e' = true) : e = e' :=
  exprBeq_eq e e' h

/-- The structural equality of types (`tyBeq`). The depth is no longer used. -/
def tyEq (_ : Nat) (T T' : Ty) : Bool := tyBeq T T'

theorem tyEq_eq (n : Nat) (T T' : Ty) (h : tyEq n T T' = true) : T = T' := tyBeq_eq T T' h

/-- Whether two lists of parameters are the same. -/
def paramsEq (_ : Nat) (ps ps' : List Param) : Bool :=
  ps.length == ps'.length && (ps.zip ps').all fun p => paramEq1 tyBeq p.1 p.2

/-- The structural equality of expressions (`exprBeq`). The depth is no longer used. -/
def exprEq (_ : Nat) (e e' : Expr) : Bool := exprBeq e e'

theorem exprEq_eq (n : Nat) (e e' : Expr) (h : exprEq n e e' = true) : e = e' :=
  exprBeq_eq e e' h

/-- `TysAt`, as a check. -/
def tysAtB (Θ : List (Id × Ty)) : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, u :: us => atomTy u && (tyEq 100 t u || (match t with
      | .TypeParameter a => (match Θ.lookup a with
        | some u' => tyEq 100 u' u
        | none => false)
      | _ => false)) && tysAtB Θ ts us
  | _, _ => false

theorem tysAt_of {Θ : List (Id × Ty)} : ∀ {tps θ : List Ty}, tysAtB Θ tps θ = true →
    TysAt Θ tps θ
  | [], [], _ => trivial
  | t :: ts, u :: us, h => by
    simp only [tysAtB, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨hu, h | h⟩, hs⟩ := h
    · exact ⟨⟨hu, .inl (tyEq_eq _ _ _ h)⟩, tysAt_of hs⟩
    · split at h
      · next a =>
        split at h
        · next u' hl => exact ⟨⟨hu, .inr ⟨a, rfl, by rw [hl, tyEq_eq _ _ _ h]⟩⟩, tysAt_of hs⟩
        · cases h
      · cases h
  | [], _ :: _, h | _ :: _, [], h => by simp [tysAtB] at h

/-- The type arguments `tps` of a call of `f` are of the types of its instance, if it has one. -/
def finstOk (S : LSig) (f : Id) (tps : List Ty) : Bool :=
  match S.finst f with
  | some θ => tysAtB S.tenv tps θ
  | none => true

theorem finstOk_spec {S : LSig} {f : Id} {tps : List Ty} (h : finstOk S f tps = true) :
    ∀ θ, S.finst f = some θ → TysAt S.tenv tps θ := by
  intro θ hθ
  simp only [finstOk, hθ] at h
  exact tysAt_of h

theorem paramsEq_eq {n : Nat} {ps ps' : List Param} (h : paramsEq n ps ps' = true) :
    ps = ps' := by
  simp only [paramsEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact params_eq_of_all tyBeq_eq ps ps' h.1 h.2

/-- The types `Ts` and `Ts'` are the same, position by position. -/
def tysEqB (Ts Ts' : List Ty) : Bool := tysBeq Ts Ts'

theorem tysEqB_eq {Ts Ts' : List Ty} (h : tysEqB Ts Ts' = true) : Ts = Ts' :=
  tysBeq_eq Ts Ts' h

/-- The operations whose operands are matched position by position, by a tag. -/
def kids : Expr → Option (Nat × List Expr)
  | .Plus a b => some (0, [a, b])
  | .Minus a b => some (1, [a, b])
  | .Times a b => some (2, [a, b])
  | .UMinus a => some (3, [a])
  | .Division a b => some (4, [a, b])
  | .Remainder a b => some (5, [a, b])
  | .Modulo a b => some (6, [a, b])
  | .LessThan a b => some (7, [a, b])
  | .GreaterThan a b => some (8, [a, b])
  | .LessEquals a b => some (9, [a, b])
  | .GreaterEquals a b => some (10, [a, b])
  | .Equals a b => some (11, [a, b])
  | .Not a => some (12, [a])
  | .Implies a b => some (13, [a, b])
  | .And es => some (14, es)
  | .Or es => some (15, es)
  | .IfExpr c a b => some (16, [c, a, b])
  | .Assume p a => some (17, [p, a])
  | .Tuple es => some (18, es)
  | .BVNot a => some (19, [a])
  | .BVAnd a b => some (20, [a, b])
  | .BVOr a b => some (21, [a, b])
  | .BVXor a b => some (22, [a, b])
  | .BVShiftLeft a b => some (23, [a, b])
  | .BVAShiftRight a b => some (24, [a, b])
  | .BVLShiftRight a b => some (25, [a, b])
  | .BVWideningCast a _ => some (26, [a])
  | .BVNarrowingCast a _ => some (27, [a])
  | .StringConcat a b => some (28, [a, b])
  | .StringLength a => some (29, [a])
  | .SubString a b c => some (30, [a, b, c])
  | .BVToInt a => some (31, [a])
  | .IntToBV _ _ a => some (32, [a])
  | _ => none

/-- What the lowering inlines for the variable `x` of `e`: the expression at its first position
in `e'`, which `e` is lowered to, if `x` is found, `n` deep. It is only a candidate, which the
check checks. -/
def findVar (x : Id) : Nat → Expr → Expr → Option Expr
  | 0, _, _ => none
  | n + 1, e, e' =>
    let all (es es' : List Expr) : Option Expr :=
      (es.zip es').foldl (fun acc (a, a') => acc <|> findVar x n a a') none
    match e, e' with
    | .Variable y, e' => if y = x then some e' else none
    | .Let y a b, e' =>
      if y = x then none
      else findVar x n b e' <|> (findVar y n b e').bind fun a' => findVar x n a a'
    | .FunctionInvocation _ _ es, .FunctionInvocation _ _ es' => all es es'
    | .ADT _ _ es, .ADT _ _ es' => all es es'
    | .IsConstructor a _, .IsConstructor a' _ => findVar x n a a'
    | .ADTSelector a _, .ADTSelector a' _ => findVar x n a a'
    | .Plus a b, .Plus a' (.Plus b' (.IntegerLiteral 0)) => all [a, b] [a', b']
    | .Times a b, .Times a' (.Times b' (.IntegerLiteral 1)) => all [a, b] [a', b']
    | .Plus a b, .Plus a' (.Plus b' (.FractionLiteral 0 _)) => all [a, b] [a', b']
    | .Times a b, .Times a' (.Times b' (.FractionLiteral _ _)) => all [a, b] [a', b']
    | e, e' =>
      match kids e, kids e' with
      | some (i, es), some (j, es') => if i == j then all es es' else none
      | _, _ => none

/-- Whether `e` is `true`. -/
def isTrueLit : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

theorem isTrueLit_eq {e : Expr} (h : isTrueLit e = true) : e = .BooleanLiteral true := by
  unfold isTrueLit at h
  split at h
  · rfl
  · cases h

/-- The elements that a set is built of, where it is a finite set with more elements added:
the elements of the finite set and the elements added. -/
def flat : Expr → Option (List Expr)
  | .FiniteSet es _ => some es
  | .SetAdd t a => (flat t).map (a :: ·)
  | _ => none

/-- The stored type of the finite set that a set built of elements (`flat`) starts from. -/
def flatTy : Expr → Option Ty
  | .FiniteSet _ T => some T
  | .SetAdd t _ => flatTy t
  | _ => none

theorem flatTy_of_flat : ∀ {t : Expr} {es : List Expr}, flat t = some es → ∃ T, flatTy t = some T
  | .FiniteSet _ T, _, _ => ⟨T, rfl⟩
  | .SetAdd t _, _, h => by
    simp only [flat, Option.map_eq_some_iff] at h
    obtain ⟨_, h, -⟩ := h
    simp only [flatTy]
    exact flatTy_of_flat h

/-- For each expression of `es`, the first of `es'` that `chk` relates it to. -/
def foldPick (chk : Expr → Expr → Bool) (es es' : List Expr) : Option (List Expr) :=
  es.mapM fun x => es'.find? (chk x)

/-- Whether `chk` relates each expression of `es` to one of `es'`, and these are all of
`es'`. -/
def foldOk (chk : Expr → Expr → Bool) (es es' : List Expr) : Bool :=
  match foldPick chk es es' with
  | some es1 => es'.all fun x' => es1.any (exprEq 1000 x' ·)
  | none => false

/-- `chk` relates the expressions of two lists, position by position. -/
def AllRel (chk : Expr → Expr → Bool) : List Expr → List Expr → Prop
  | [], [] => True
  | x :: xs, y :: ys => chk x y = true ∧ AllRel chk xs ys
  | _, _ => False

theorem foldPick_spec {chk : Expr → Expr → Bool} {es' : List Expr} :
    ∀ {es es1 : List Expr}, foldPick chk es es' = some es1 →
      AllRel chk es es1 ∧ ∀ x ∈ es1, x ∈ es'
  | [], es1, h => by
    simp only [foldPick, List.mapM_nil] at h
    cases h
    exact ⟨trivial, fun _ h => by cases h⟩
  | x :: es, es1, h => by
    simp only [foldPick, List.mapM_cons] at h
    cases hx : es'.find? (chk x) with
    | none => simp [hx] at h
    | some x' =>
      cases hr : es.mapM (fun x => es'.find? (chk x)) with
      | none => simp [hx, hr] at h
      | some r =>
        simp only [hx, hr] at h
        cases h
        obtain ⟨h1, h2⟩ := foldPick_spec (es := es) (es1 := r) hr
        refine ⟨⟨List.find?_some hx, h1⟩, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_of_find?_eq_some hx
        · exact h2 y hy

theorem foldOk_spec {chk : Expr → Expr → Bool} {es es' : List Expr}
    (h : foldOk chk es es' = true) :
    ∃ es1, AllRel chk es es1 ∧ (∀ x ∈ es', x ∈ es1) ∧
      ∀ x ∈ es1, x ∈ es' := by
  unfold foldOk at h
  split at h
  · next es1 he =>
    obtain ⟨h1, h2⟩ := foldPick_spec he
    refine ⟨es1, h1, fun x hx => ?_, h2⟩
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp (List.all_eq_true.mp h x hx)
    rw [exprEq_eq _ _ _ hxy]
    exact hy
  · cases h

mutual
/-- The kind that values of the closed type `T` are lowered at. -/
def kindOfTy (S : LSig) : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RealType => some .real
  | .BVType s w => some (.bv s w)
  | .StringType => some .str
  | .CharType => some .char
  | .UnitType => some .unit
  | .FPType e s => some (.fp e s)
  | .RoundingModeType => some .rm
  | .TypeParameter a => (S.wraps a).map fun (c, _) => .wrap c
  | .ADTType s _ => some (.data s)
  | .TupleType ts => (kindsOfTys S ts).map .tuple
  | .SetType A => (kindOfTy S A).map (.mset (closedErase A))
  | .MapType A B => (kindOfTy S A).bind fun k => (kindOfTy S B).map
      (.mmap (closedErase A) (closedErase B) k)
  | .RefinementType _ U _ => kindOfTy S U
  | _ => none
/-- `kindOfTy` of each type. -/
def kindsOfTys (S : LSig) : List Ty → Option (List LK)
  | [] => some []
  | t :: ts => (kindOfTy S t).bind fun k => (kindsOfTys S ts).map (k :: ·)
end

/-- The kind that values of the type `T` are lowered at, where the type parameters have their
types in `S`. -/
def LSig.kindAt (S : LSig) (T : Ty) : Option LK := kindOfTy S (instTy S.tenv T)

/-- The kind of the values of the expression `e` of the input, where it is apparent: the checks
read it for operands that the kind of the result doesn't determine, and check the operands at
it. -/
def kindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Option LK
  | .Variable x => (Γ x).map (·.2)
  | .IntegerLiteral _ => some .int
  | .BooleanLiteral _ => some .bool
  | .FractionLiteral _ _ => some .real
  | .StringLiteral _ => some .str
  | .CharLiteral _ => some .char
  | .UnitLiteral => some .unit
  | .FPLiteral e s _ => some (.fp e s)
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => some .rm
  | .FunctionInvocation f _ _ => (S.funs f).map (·.2.2)
  | .Application (.Variable f) _ => match Γ f with
    | some (_, .code g) | some (_, .fn g _) => (S.apps g).map (·.2)
    | _ => none
  | .ADT c _ _ => (S.kinds c).map fun p => .data p.1
  | .ADTSelector _ f => (S.fieldKinds f).map (·.2)
  | .Tuple _ => none
  | .TupleSelect a i => match kindOf S Γ a with
    | some (.tuple ks) | some (.tupd _ ks) => nthK ks i
    | _ => none
  | .IfExpr _ a b => (kindOf S Γ a).orElse fun _ => kindOf S Γ b
  | .Let _ _ b => kindOf S Γ b
  | .Assume _ b => kindOf S Γ b
  | .FiniteSet es T => (match S.kindAt T with
    | some e => some e
    | none => match es with
      | a :: _ => kindOf S Γ a
      | [] => none).map (.mset (closedErase (instTy S.tenv T)))
  | .SetAdd t a => (kindOf S Γ t).orElse fun _ => (kindOf S Γ a).map (.mset none)
  | .SetUnion t u | .SetIntersection t u | .SetDifference t u =>
    (kindOf S Γ t).orElse fun _ => kindOf S Γ u
  | .FiniteMap _ _ K V => S.kindAt (.MapType K V)
  | .MapApply m _ => match kindOf S Γ m with
    | some (.mmap _ _ _ w) => some w
    | _ => none
  | .MapUpdated m _ _ => kindOf S Γ m
  | .MapMerge _ a b => (kindOf S Γ a).orElse fun _ => kindOf S Γ b
  | _ => none

mutual
/-- The kind `k` without the stored types of its sets and maps, which it is in. -/
def LK.weak : LK → LK
  | .mset _ e => .mset none e.weak
  | .mmap _ _ k w => .mmap none none k.weak w.weak
  | .tuple ks => .tuple (LK.weaks ks)
  | .tupd c ks => .tupd c (LK.weaks ks)
  | k => k
/-- `LK.weak` of each kind. -/
def LK.weaks : List LK → List LK
  | [] => []
  | k :: ks => k.weak :: LK.weaks ks
end

mutual
/-- The kinds of the elements of sets and of the keys of maps: those whose equality the lowering
keeps and whose values the equality of the semantics always compares. -/
def elK (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .bv _ _ | .str | .char | .unit | .wrap _ | .sbv _ | .fp _ _ | .rm => true
  | .data s => E s
  | .mset _ e => elK E e
  | .mmap _ _ k w => elK E k && elK E w
  | .tuple ks => elKs E ks
  | _ => false
/-- `elK` of each kind. -/
def elKs (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => elK E k && elKs E ks
end

mutual
/-- The kinds whose equality the lowering keeps: primitive values, characters, unit, strings,
values of uninterpreted sorts, of datatypes whose equality is kept, sets and maps of element
kinds whose equality is kept, and tuples of such kinds. -/
def eqLK (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .bv _ _ | .prim | .str | .char | .unit | .wrap _
  | .sbv _ | .fp _ _ | .rm => true
  | .data s => E s
  | .mset _ e => elK E e
  | .mmap _ _ k w => elK E k && elK E w
  | .tuple ks => eqLKs E ks
  | _ => false
/-- `eqLK` of each kind. -/
def eqLKs (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => eqLK E k && eqLKs E ks
end

/-- The set `e` is built of elements that `chk` relates to those that `e'` is built of, and
each of those of `e'` is one of these: for elements of a kind whose equality is kept, at the kind
`k` of sets, whose stored type is that of `e`. -/
def foldArm (S : LSig) (chk : LK → Expr → Expr → Bool) (k : LK) (e e' : Expr) : Bool :=
  match k, flat e, flat e' with
  | .mset A el, some es, some es' => elK S.eqSorts el && foldOk (chk el) es es' &&
    (flatTy e).all (storedAtB S.tenv A)
  | _, _, _ => false

/-- The function of a call of a function of no parameters. -/
def nullaryOf : Expr → Option Id
  | .FunctionInvocation c _ [] => some c
  | _ => none

theorem nullaryOf_spec {e : Expr} {c : Id} (h : nullaryOf e = some c) :
    ∃ tpc, e = .FunctionInvocation c tpc [] := by
  unfold nullaryOf at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-- The kind that an operand of a proposition is lowered at: any for a proposition, which its
truth reads, and a primitive value for another expression, whose value is its truth. -/
def propK (e : Expr) : LK := if Inox.FMono.propForm e = true then .any else .prim

/-- `TotalK Γ a k`: the expression `a` of the input has a value of the kind `k`, with any fuel,
wherever the variables of `Γ` have values of their kinds (`total_ok`): it can't get stuck. Under
partial functions, the lowering only drops or inlines operands of this kind, since the input
evaluates them where the lowered expression may not. -/
inductive TotalK : (Id → Option (Expr × LK)) → Expr → LK → Prop where
  | var {Γ : Id → Option (Expr × LK)} {x : Id} {y : Expr} {k : LK} (h : Γ x = some (y, k)) :
      TotalK Γ (.Variable x) k
  | int {Γ : Id → Option (Expr × LK)} (n : Int) : TotalK Γ (.IntegerLiteral n) .int
  | bool {Γ : Id → Option (Expr × LK)} (b : Bool) : TotalK Γ (.BooleanLiteral b) .bool
  | weaken {Γ : Id → Option (Expr × LK)} {a : Expr} {k k' : LK} (h : TotalK Γ a k)
      (hs : Sub k k' = true) : TotalK Γ a k'
  | plus {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.Plus a b) .int
  | minus {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.Minus a b) .int
  | times {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.Times a b) .int
  | uminus {Γ : Id → Option (Expr × LK)} {a : Expr} (ha : TotalK Γ a .int) :
      TotalK Γ (.UMinus a) .int
  | lt {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.LessThan a b) .bool
  | gt {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.GreaterThan a b) .bool
  | le {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.LessEquals a b) .bool
  | ge {Γ : Id → Option (Expr × LK)} {a b : Expr} (ha : TotalK Γ a .int) (hb : TotalK Γ b .int) :
      TotalK Γ (.GreaterEquals a b) .bool
  | not {Γ : Id → Option (Expr × LK)} {a : Expr} (ha : TotalK Γ a .bool) : TotalK Γ (.Not a) .bool
  | ite {Γ : Id → Option (Expr × LK)} {c a b : Expr} {k : LK} (hc : TotalK Γ c .bool)
      (ha : TotalK Γ a k) (hb : TotalK Γ b k) : TotalK Γ (.IfExpr c a b) k
  | lambda {Γ : Id → Option (Expr × LK)} (ps : List Param) (b : Expr) :
      TotalK Γ (.Lambda ps b) .any
  | forallQ {Γ : Id → Option (Expr × LK)} (ps : List Param) (b : Expr) :
      TotalK Γ (.Forall ps b) .any

/-- Whether `a` has a value of the kind `k` with any fuel wherever the variables of `Γ` have
values of their kinds (`TotalK`), in at most `n` steps of the check. -/
def totalB : Nat → (Id → Option (Expr × LK)) → Expr → LK → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, e, k =>
    match e with
    | .Variable x => match Γ x with
      | some (_, k0) => Sub k0 k
      | none => false
    | .IntegerLiteral _ => Sub .int k
    | .BooleanLiteral _ => Sub .bool k
    | .Plus a b | .Minus a b | .Times a b =>
      Sub .int k && totalB n Γ a .int && totalB n Γ b .int
    | .UMinus a => Sub .int k && totalB n Γ a .int
    | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
      Sub .bool k && totalB n Γ a .int && totalB n Γ b .int
    | .Not a => Sub .bool k && totalB n Γ a .bool
    | .IfExpr c a b => totalB n Γ c .bool && totalB n Γ a k && totalB n Γ b k
    | .Lambda _ _ | .Forall _ _ => Sub .any k
    | _ => false

theorem totalB_sound : ∀ {n : Nat} {Γ : Id → Option (Expr × LK)} {e : Expr} {k : LK},
    totalB n Γ e k = true → TotalK Γ e k
  | 0, _, _, _, h => by simp [totalB] at h
  | n + 1, _, e, _, h => by
    cases e <;> simp only [totalB, Bool.and_eq_true] at h <;> try exact absurd h Bool.false_ne_true
    case Variable _ =>
      split at h
      · exact .weaken (.var ‹_›) h
      · cases h
    case IntegerLiteral => exact .weaken (.int _) h
    case BooleanLiteral => exact .weaken (.bool _) h
    case Plus => exact .weaken (.plus (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case Minus => exact .weaken (.minus (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case Times => exact .weaken (.times (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case UMinus => exact .weaken (.uminus (totalB_sound h.2)) h.1
    case LessThan => exact .weaken (.lt (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case GreaterThan => exact .weaken (.gt (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case LessEquals => exact .weaken (.le (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case GreaterEquals => exact .weaken (.ge (totalB_sound h.1.2) (totalB_sound h.2)) h.1.1
    case Not => exact .weaken (.not (totalB_sound h.2)) h.1
    case IfExpr => exact .ite (totalB_sound h.1.1) (totalB_sound h.1.2) (totalB_sound h.2)
    case Lambda => exact .weaken (.lambda _ _) h
    case Forall => exact .weaken (.forallQ _ _) h

end Inox.Lowered
