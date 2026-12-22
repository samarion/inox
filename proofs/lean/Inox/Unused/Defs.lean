/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.CheckEquiv

/-!
# What an expression reaches of a program

Two programs may define different things as long as an expression doesn't reach what they define
differently. `Reach` names the definitions that they share: functions, constructors, sorts and
interpretations. `RE C δ e` says that the expression `e` only reaches these, `RV C v` that the
value `v` does, through the closures and the propositions that it holds, and `Reach.Agree C P Q`
that `P` and `Q` define them alike, by definitions that only reach shared ones.

A quantifier also reaches the values that it ranges over. The values of a function type are all the
closures that a program can write, which may call any of its functions: where `P` defines the
factorial and `Q` defines no function, that some function `f` of the integers has `f(0) = 1` and
`f(n + 1) = (n + 1) * f(n)` for the positive `n` holds in `P`, although it mentions no function, and
isn't expected to hold in `Q`. So do propositions. `RD C δ t` therefore says that `t` is a type whose
values only reach shared definitions: it has no functions and no propositions, its sorts are shared,
and its refinements only reach shared definitions. `RE` asks it of the types of the parameters of
quantifiers, and where function values are compared extensionally (`Reach.ext`), of those of
lambdas, which such a comparison ranges over.

A type parameter stands for a type that depends on the call. `δ` holds of the type parameters that
stand for types of `RD`, or for none, and `TyOk` says so of the bindings of an environment. A
definition says which of its type parameters have to be bound to such types (`fnDom`, `ctorDom`,
`sortDom`, by position), so that a polymorphic function may still be called at a function type.
-/

namespace Inox.Unused
open Inox.Semantics

/-- The definitions that two programs share. -/
structure Reach where
  /-- The shared functions. -/
  fn : Id → Prop
  /-- The type parameters of a function that have to stand for types of `RD`. -/
  fnDom : Id → Nat → Prop
  /-- The shared constructors, with their sorts. -/
  ctor : Id → Prop
  /-- The type arguments of a constructor that have to be types of `RD`. -/
  ctorDom : Id → Nat → Prop
  /-- The sorts that quantifiers may range over, all of whose constructors are shared. -/
  sort : Id → Prop
  /-- The type arguments of such a sort that have to be types of `RD`. -/
  sortDom : Id → Nat → Prop
  /-- The shared interpretations. -/
  interp : Id → Prop
  /-- Extensional equalities may compare functions. -/
  ext : Prop
  /-- The programs have no equality of functions. -/
  noFunEq : Prop

mutual
/-- The expression only reaches shared definitions. -/
def RE (C : Reach) (δ : Id → Prop) : Expr → Prop
  | .Variable _ | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _
  | .FractionLiteral _ _ | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => True
  | .Application f es => RE C δ f ∧ REs C δ es
  | .Lambda ps b => RE C δ b ∧ (C.ext → RDps C δ ps)
  | .Forall ps b => RE C δ b ∧ RDps C δ ps
  | .UninterpretedCall f _ es => C.interp f ∧ REs C δ es
  | .FunctionInvocation f tps es => C.fn f ∧ RDat C δ (C.fnDom f) tps ∧ REs C δ es
  | .ADT c tps es => C.ctor c ∧ RDat C δ (C.ctorDom c) tps ∧ REs C δ es
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c | .PropIf a b c => RE C δ a ∧ RE C δ b ∧ RE C δ c
  | .FPFMA a b c d => RE C δ a ∧ RE C δ b ∧ RE C δ c ∧ RE C δ d
  | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a | .UMinus a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a | .TupleSelect a _ | .PropNot a => RE C δ a
  | .Assume a b | .Let _ a b | .Equals a b | .Implies a b | .StringConcat a b | .Plus a b
  | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b
  | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b
  | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b
  | .FPMin a b | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b | .FPLessThan a b
  | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b | .SetAdd a b
  | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b | .PropImplies a b | .PropEquals a b
  | .PropAssume a b => RE C δ a ∧ RE C δ b
  | .And es | .Or es | .Tuple es | .FiniteSet es _ | .PropAnd es | .PropOr es => REs C δ es
  | .FiniteBag es _ => REp C δ es
  | .FiniteMap es d _ _ => REp C δ es ∧ RE C δ d
  | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b =>
    RE C δ a ∧ RE C δ b ∧ (C.ext ∨ C.noFunEq)
def REs (C : Reach) (δ : Id → Prop) : List Expr → Prop
  | [] => True
  | e :: es => RE C δ e ∧ REs C δ es
def REp (C : Reach) (δ : Id → Prop) : List ExprPair → Prop
  | [] => True
  | .ExprPair a b :: es => RE C δ a ∧ RE C δ b ∧ REp C δ es
/-- The values of the type only reach shared definitions, as do its refinements. -/
def RD (C : Reach) (δ : Id → Prop) : Ty → Prop
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType => True
  | .TypeParameter x => δ x
  | .TupleType ts => RDs C δ ts
  | .SetType t | .BagType t => RD C δ t
  | .MapType t u => RD C δ t ∧ RD C δ u
  | .FunctionType _ _ | .PropType | .PiType _ _ => False
  | .ADTType s ts => C.sort s ∧ RDat C δ (C.sortDom s) ts
  | .RefinementType _ t p => RD C δ t ∧ RE C δ p
  | .SigmaType ps t => RDps C δ ps ∧ RD C δ t
def RDs (C : Reach) (δ : Id → Prop) : List Ty → Prop
  | [] => True
  | t :: ts => RD C δ t ∧ RDs C δ ts
def RDps (C : Reach) (δ : Id → Prop) : List Param → Prop
  | [] => True
  | .Param _ t :: ps => RD C δ t ∧ RDps C δ ps
/-- `RD` of the types at the positions of `dom`. -/
def RDat (C : Reach) (δ : Id → Prop) (dom : Nat → Prop) : List Ty → Prop
  | [] => True
  | t :: ts => (dom 0 → RD C δ t) ∧ RDat C δ (fun i => dom (i + 1)) ts
end

/-- The type parameter `x` is bound to a type of `RD`, or to none. -/
def TyOk (C : Reach) (tys : List TypeBinding) (x : Id) : Prop :=
  match _h : lookup_type tys x with
  | none => True
  | some (.TypeBinding _ u uenv) => RD C (fun y => TyOk C uenv y) u
termination_by sizeOf tys
decreasing_by have := lookup_type_sizeOf _h; omega

theorem tyOk_none {C : Reach} {tys : List TypeBinding} {x : Id} (h : lookup_type tys x = none) :
    TyOk C tys x := by
  rw [TyOk]; split
  · trivial
  · next h' => rw [h] at h'; cases h'

theorem tyOk_some {C : Reach} {tys : List TypeBinding} {x a : Id} {u : Ty}
    {uenv : List TypeBinding} (h : lookup_type tys x = some (.TypeBinding a u uenv)) :
    TyOk C tys x ↔ RD C (TyOk C uenv) u := by
  rw [TyOk]; split
  · next h' => rw [h] at h'; cases h'
  · next h' => rw [h] at h'; cases h'; rfl

theorem tyOk_nil {C : Reach} (x : Id) : TyOk C [] x := tyOk_none rfl

/-- The value only reaches shared definitions, through its closures and propositions, whose
environments matter at their free variables only. -/
def RV (C : Reach) : Value → Prop
  | .TupleV vs => ∀ v, (_h : v ∈ vs) → RV C v
  | .ClosureV ps b (.Env tys vars) => RE C (TyOk C tys) (.Lambda ps b) ∧
      ∀ x v, occurs_free x (.Lambda ps b) = true → (_h : lookup_var vars x = .Ok v) → RV C v
  | .SetV _ vs => ∀ v, (_h : v ∈ vs) → RV C v
  | .BagV _ es => ∀ v n, (_h : BagEntry.BagEntry v n ∈ es) → RV C v
  | .MapV _ _ es d => (∀ k v, (_h : MapEntry.MapEntry k v ∈ es) → RV C k ∧ RV C v) ∧ RV C d
  | .ADTV c tps vs => C.ctor c ∧ RDat C (fun _ => True) (C.ctorDom c) tps ∧
      ∀ v, (_h : v ∈ vs) → RV C v
  | .PropV e (.Env tys vars) => RE C (TyOk C tys) e ∧
      ∀ x v, occurs_free x e = true → (_h : lookup_var vars x = .Ok v) → RV C v
  | _ => True
termination_by v => sizeOf v
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem _h; simp at this ⊢; omega)
    | (have := Inox.Equivalent.lookup_size _h; simp at this ⊢; omega)
    | (simp; omega)

/-- The variables of `p` have values that only reach shared definitions. -/
def Vars (C : Reach) (p : Id → Bool) (vars : List Binding) : Prop :=
  ∀ x v, p x = true → lookup_var vars x = .Ok v → RV C v

/-- The type parameters `tparams` that are only at positions of `dom`, and all other names. -/
def bound (dom : Nat → Prop) (tparams : List Id) (x : Id) : Prop :=
  ∀ i, tparams[i]? = some x → dom i

def funs : Program → List FunDef | .Program fs _ _ _ _ _ => fs
def ctors : Program → List Constructor | .Program _ cs _ _ _ _ => cs
def sorts : Program → List ADTSort | .Program _ _ ss _ _ _ => ss
def interps : Program → List Interpretation | .Program _ _ _ is _ _ => is
def feq : Program → FunctionEquality | .Program _ _ _ _ eq _ => eq
def ftypes : Program → FunctionTypes | .Program _ _ _ _ _ ft => ft

/-- `P` and `Q` define what `C` says that they share alike, by definitions that only reach what
they share. -/
structure Reach.Agree (C : Reach) (P Q : Program) : Prop where
  fn : ∀ f, C.fn f → lookup_fun (funs P) f = lookup_fun (funs Q) f ∧
    ∀ g tparams ps pts r b, lookup_fun (funs P) f = .Ok (.FunDef g tparams ps pts r b) →
      RE C (bound (C.fnDom f) tparams) b
  interp : ∀ f, C.interp f → ∀ tps,
    lookup_interpretation (interps P) f tps = lookup_interpretation (interps Q) f tps ∧
    ∀ g ts ps b, lookup_interpretation (interps P) f tps = .Ok (.Interpretation g ts ps b) →
      RE C (fun _ => True) b
  ctor : ∀ c, C.ctor c → lookup_ctor (ctors P) c = lookup_ctor (ctors Q) c ∧
    ∀ d s fields, lookup_ctor (ctors P) c = .Ok (.Constructor d s fields) →
      lookup_sort (sorts P) s = lookup_sort (sorts Q) s ∧
      ∀ s' tparams inv eq, lookup_sort (sorts P) s = .Ok (.Sort s' tparams inv eq) →
        (∀ f, inv = some f → C.fn f ∧ ∀ i, C.fnDom f i → C.ctorDom c i) ∧
        (∀ f, eq = some f → C.fn f ∧ ∀ i, C.fnDom f i → C.ctorDom c i)
  sort : ∀ s, C.sort s → lookup_sort (sorts P) s = lookup_sort (sorts Q) s ∧
    ∀ c d fields, lookup_ctor (ctors P) c = .Ok (.Constructor d s fields) ∨
      lookup_ctor (ctors Q) c = .Ok (.Constructor d s fields) →
      C.ctor c ∧ (∀ i, C.ctorDom c i → C.sortDom s i) ∧
      ∀ s' tparams inv eq, lookup_sort (sorts P) s = .Ok (.Sort s' tparams inv eq) →
        RDps C (bound (C.sortDom s) tparams) fields
  sameEq : feq P = feq Q
  sameTypes : ftypes P = ftypes Q
  noFunEq : C.noFunEq → feq P = .NoFunctionEquality

theorem Reach.Agree.symm {C : Reach} {P Q : Program} (h : C.Agree P Q) : C.Agree Q P where
  fn f hf := ⟨(h.fn f hf).1.symm, fun g ts ps pts r b e =>
    (h.fn f hf).2 g ts ps pts r b ((h.fn f hf).1.trans e)⟩
  interp f hf tps := ⟨(h.interp f hf tps).1.symm, fun g ts ps b e =>
    (h.interp f hf tps).2 g ts ps b ((h.interp f hf tps).1.trans e)⟩
  ctor c hc := ⟨(h.ctor c hc).1.symm, fun d s fields e => by
    obtain ⟨h1, h2⟩ := (h.ctor c hc).2 d s fields ((h.ctor c hc).1.trans e)
    exact ⟨h1.symm, fun s' ts inv eq e' => h2 s' ts inv eq (h1.trans e')⟩⟩
  sort s hs := ⟨(h.sort s hs).1.symm, fun c d fields e => by
    obtain ⟨h1, h2, h3⟩ := (h.sort s hs).2 c d fields e.symm
    exact ⟨h1, h2, fun s' ts inv eq e' => h3 s' ts inv eq ((h.sort s hs).1.trans e')⟩⟩
  sameEq := h.sameEq.symm
  sameTypes := h.sameTypes.symm
  noFunEq hn := h.sameEq.symm.trans (h.noFunEq hn)

end Inox.Unused
