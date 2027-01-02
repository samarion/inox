/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LinkAccepts
import all Inox.Semantics

@[expose] public section

/-!
# The link names what the lowering of an expression uses

`lower_accepts` (`Lowered/Accepts.lean`) says that the lowering is total on the expressions of `WT`,
whose premises `sig…` say that the signature names what an expression uses at each of its
occurrences: the function of each call, the constructor of each construction, the kind of the type
of each subexpression. This module reduces these premises to facts about the declarations of the
program, one per function, constructor, field, sort, type of functions and lambda, so that what is
left to show of the link that the checker chooses is a fact of its tables and not of the
expressions.

- `kindOfTy_isSome`: the kind of a type is known where its atoms are named (`TyAtom`, `tyAtoms`): its
  type parameters have wrappers, its types of functions have a function that applies their codes,
  and it has no part that the lowering refuses today (bags, propositions), each an atom of its own.
- `ST`: the typing of the expressions of the program, whose premises are about its declarations
  (`Decls`) and not about the signature, for all types at once.
- `Named`: the signature names each declaration that `Decls` gives, at the kinds of its types.
  `Gaps`: the features of the lowering that are refused today, one hypothesis each.
- `wt_of_st`: an expression of `ST` is one of `WT` under a signature that names the declarations,
  where the gaps hold. By induction on `ST`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

/-! ## Types -/

/-- The parts of a type that the kind of its values depends on beyond its shape: a type parameter,
which the lowering wraps in a constructor of its own (`LSig.wraps`); a type of functions, whose
values are codes that a function of the signature applies (`LSig.cfn`); and a type that the
lowering has no kind for today (bags, propositions), one atom each, so that each can be lifted
on its own. -/
inductive TyAtom where
  | tparam (a : Id)
  | fn (F : Ty)
  | refused (T : Ty)

mutual
/-- The atoms of a type (`TyAtom`). A type of functions is an atom: its kind is the code of the
function that applies its values, whatever its parameters and result are. -/
def tyAtoms : Ty → List TyAtom
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .ADTType _ _ => []
  | .TypeParameter a => [.tparam a]
  | .TupleType ts => tysAtoms ts
  | .SetType A => tyAtoms A
  | .MapType A B => tyAtoms A ++ tyAtoms B
  | .RefinementType _ U _ => tyAtoms U
  | .FunctionType Ts U => [.fn (.FunctionType Ts U)]
  | .PiType ps U => [.fn (.PiType ps U)]
  | .SigmaType ps U => tyAtoms U ++ psAtoms ps
  | .BagType A => [.refused (.BagType A)]
  | .PropType => [.refused .PropType]
/-- `tyAtoms` of each type. -/
def tysAtoms : List Ty → List TyAtom
  | [] => []
  | t :: ts => tyAtoms t ++ tysAtoms ts
/-- `tyAtoms` of the type of each parameter. -/
def psAtoms : List Param → List TyAtom
  | [] => []
  | .Param _ T :: ps => tyAtoms T ++ psAtoms ps
end

/-- The signature names the atom: the wrapper of a type parameter, the function that applies the
codes of a type of functions. A refused atom is named by no signature. -/
def namesAtom (S : LSig) : TyAtom → Prop
  | .tparam a => (S.wraps a).isSome
  | .fn F => (S.cfn (erase F)).isSome
  | .refused _ => False

mutual
/-- **The kind of a type is known where its atoms are named**, for all types at once. -/
theorem kindOfTy_isSome (S : LSig) : ∀ (T : Ty), (∀ a ∈ tyAtoms T, namesAtom S a) →
    (Inox.Lowered.kindOfTy S T).isSome = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .ADTType _ _, _ => by
    simp [Inox.Lowered.kindOfTy]
  | .TypeParameter a, h => by
    have := h (.tparam a) (by simp [tyAtoms])
    simp only [namesAtom] at this
    simp only [Inox.Lowered.kindOfTy, Option.isSome_map, this]
  | .TupleType ts, h => by
    simp only [Inox.Lowered.kindOfTy, Option.isSome_map]
    exact kindsOfTys_isSome S ts (fun a ha => h a (by simpa [tyAtoms] using ha))
  | .SetType A, h => by
    simp only [Inox.Lowered.kindOfTy, Option.isSome_map]
    exact kindOfTy_isSome S A (fun a ha => h a (by simpa [tyAtoms] using ha))
  | .MapType A B, h => by
    have hA := kindOfTy_isSome S A (fun a ha => h a (by simp [tyAtoms, ha]))
    have hB := kindOfTy_isSome S B (fun a ha => h a (by simp [tyAtoms, ha]))
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hA
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hB
    simp [Inox.Lowered.kindOfTy, hk, hw]
  | .RefinementType _ U _, h => by
    simp only [Inox.Lowered.kindOfTy]
    exact kindOfTy_isSome S U (fun a ha => h a (by simpa [tyAtoms] using ha))
  | .FunctionType Ts U, h => by
    have := h (.fn (.FunctionType Ts U)) (by simp [tyAtoms])
    simp only [namesAtom] at this
    simp only [Inox.Lowered.kindOfTy, Option.isSome_map, this]
  | .PiType ps U, h => by
    have := h (.fn (.PiType ps U)) (by simp [tyAtoms])
    simp only [namesAtom] at this
    simp only [Inox.Lowered.kindOfTy, Option.isSome_map, this]
  | .SigmaType ps U, h => by
    have hU := kindOfTy_isSome S U (fun a ha => h a (by simp [tyAtoms, ha]))
    have hps := kindsOfPs_isSome S ps (fun a ha => h a (by simp [tyAtoms, ha]))
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hU
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp hps
    simp [Inox.Lowered.kindOfTy, hk, hks]
  | .BagType A, h => by
    have := h (.refused (.BagType A)) (by simp [tyAtoms])
    simp [namesAtom] at this
  | .PropType, h => by
    have := h (.refused .PropType) (by simp [tyAtoms])
    simp [namesAtom] at this
/-- `kindOfTy_isSome` of each type. -/
theorem kindsOfTys_isSome (S : LSig) : ∀ (ts : List Ty), (∀ a ∈ tysAtoms ts, namesAtom S a) →
    (Inox.Lowered.kindsOfTys S ts).isSome = true
  | [], _ => rfl
  | t :: ts, h => by
    have h1 := kindOfTy_isSome S t (fun a ha => h a (by simp [tysAtoms, ha]))
    have h2 := kindsOfTys_isSome S ts (fun a ha => h a (by simp [tysAtoms, ha]))
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp h2
    simp [Inox.Lowered.kindsOfTys, hk, hks]
/-- `kindOfTy_isSome` of the type of each parameter. -/
theorem kindsOfPs_isSome (S : LSig) : ∀ (ps : List Param), (∀ a ∈ psAtoms ps, namesAtom S a) →
    (Inox.Lowered.kindsOfPs S ps).isSome = true
  | [], _ => rfl
  | .Param _ T :: ps, h => by
    have h1 := kindOfTy_isSome S T (fun a ha => h a (by simp [psAtoms, ha]))
    have h2 := kindsOfPs_isSome S ps (fun a ha => h a (by simp [psAtoms, ha]))
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp h2
    simp [Inox.Lowered.kindsOfPs, hk, hks]
end

/-- **The kind of a type at the type parameters of the signature is known** where the atoms of the
type, with its type parameters at their types (`instTy`), are named. -/
theorem kindAt_isSome {S : LSig} {T : Ty} (h : ∀ a ∈ tyAtoms (instTy S.tenv T), namesAtom S a) :
    (S.kindAt T).isSome = true :=
  kindOfTy_isSome S _ h

/-! ## Expressions -/

/-- The declarations of a program, at type arguments: what the typing of its expressions (`ST`) reads of
it. -/
structure Decls where
  /-- the types of the parameters and of the result of a function, at type arguments -/
  fn : Id → List Ty → Option (List Ty × Ty)
  /-- the types of the parameters and of the result of an uninterpreted function, at type arguments -/
  unint : Id → List Ty → Option (List Ty × Ty)
  /-- the sort and the types of the fields of a constructor, at type arguments -/
  ctor : Id → List Ty → Option (Id × List Ty)
  /-- the type of a field of the values of a sort, at type arguments -/
  field : Id → List Ty → Id → Option Ty
  /-- the constructors of a sort -/
  hasCtor : Id → Id → Prop
  /-- the lambdas of the program, with their types -/
  lam : List Param → Expr → Ty → Prop
  /-- the operations on floating-point numbers that the program uses -/
  fp : FpFn → Prop

/-- The types of the parameters and of the result of the applications of a value of a type of
functions. -/
def appOf : Ty → Option (List Ty × Ty)
  | .FunctionType Ts T => some (Ts, T)
  | .PiType ps T => some (param_types ps, T)
  | .RefinementType _ F _ => appOf F
  | _ => none

/-- The typing of the expressions of a program of the declarations `D`, where the variables have the
types of `Δ`: the rules of `WT` with premises on the declarations in place of the signature. The types
`A` are those of the program: each type whose kind the lowering needs and that the expression doesn't
give, such as that of the value of a `let`, is of them. -/
inductive ST (D : Decls) (A : Ty → Prop) : (Id → Option Ty) → Expr → Ty → Prop
  | var {Δ x T} (h : Δ x = some T) : ST D A Δ (.Variable x) T
  | letE {Δ x a b T U} (hT : A T) (ha : ST D A Δ a T) (hb : ST D A (bindTy Δ x T) b U) :
      ST D A Δ (.Let x a b) U
  | int {Δ} (i : Int) : ST D A Δ (.IntegerLiteral i) .IntegerType
  | bool {Δ} (b : Bool) : ST D A Δ (.BooleanLiteral b) .BooleanType
  | real {Δ} (a b : Int) : ST D A Δ (.FractionLiteral a b) .RealType
  | unit {Δ} : ST D A Δ .UnitLiteral .UnitType
  | char {Δ c} (h0 : 0 ≤ c) (h : c < 65536) : ST D A Δ (.CharLiteral c) .CharType
  | str {Δ cs} (h : ∀ c ∈ cs, 0 ≤ c ∧ c < 196608) : ST D A Δ (.StringLiteral cs) .StringType
  | bv {Δ s w x} (h : bvBitsOk w x = true) : ST D A Δ (.BVLiteral s w x) (.BVType s w)
  | concat {Δ a b} (ha : ST D A Δ a .StringType) (hb : ST D A Δ b .StringType) :
      ST D A Δ (.StringConcat a b) .StringType
  | substr {Δ a b c} (ha : ST D A Δ a .StringType) (hb : ST D A Δ b .IntegerType)
      (hc : ST D A Δ c .IntegerType) : ST D A Δ (.SubString a b c) .StringType
  | strlen {Δ a} (ha : ST D A Δ a .StringType) : ST D A Δ (.StringLength a) .IntegerType
  | arith {Δ o a b T} (ho : ArithOp o) (hT : NumTy T) (ha : ST D A Δ a T) (hb : ST D A Δ b T) :
      ST D A Δ (o a b) T
  | rem {Δ o a b T} (ho : RemOp o) (hT : T = .IntegerType ∨ ∃ s w, T = .BVType s w)
      (ha : ST D A Δ a T) (hb : ST D A Δ b T) : ST D A Δ (o a b) T
  | neg {Δ a T} (hT : NumTy T) (ha : ST D A Δ a T) : ST D A Δ (.UMinus a) T
  | ord {Δ o a b T} (ho : OrdOp o) (hT : OrdTy T) (ha : ST D A Δ a T) (hb : ST D A Δ b T) :
      ST D A Δ (o a b) .BooleanType
  | bitwise {Δ o a b s w} (ho : BitwiseOp o) (ha : ST D A Δ a (.BVType s w))
      (hb : ST D A Δ b (.BVType s w)) : ST D A Δ (o a b) (.BVType s w)
  | bvnot {Δ a s w} (ha : ST D A Δ a (.BVType s w)) : ST D A Δ (.BVNot a) (.BVType s w)
  | widen {Δ a s w v} (ha : ST D A Δ a (.BVType s w)) (hw : 0 < w) (hv : w < v) :
      ST D A Δ (.BVWideningCast a v) (.BVType s v)
  | narrow {Δ a s w v} (ha : ST D A Δ a (.BVType s w)) (hv : 0 < v) (hw : v < w) :
      ST D A Δ (.BVNarrowingCast a v) (.BVType s v)
  | toSigned {Δ a w} (ha : ST D A Δ a (.BVType false w)) :
      ST D A Δ (.BVUnsignedToSigned a) (.BVType true w)
  | toUnsigned {Δ a w} (ha : ST D A Δ a (.BVType true w)) :
      ST D A Δ (.BVSignedToUnsigned a) (.BVType false w)
  | toInt {Δ a s w} (ha : ST D A Δ a (.BVType s w)) : ST D A Δ (.BVToInt a) .IntegerType
  | ofInt {Δ a s w} (ha : ST D A Δ a .IntegerType) (hw : 0 < w) :
      ST D A Δ (.IntToBV w s a) (.BVType s w)
  | not {Δ a} (ha : ST D A Δ a .BooleanType) : ST D A Δ (.Not a) .BooleanType
  | and {Δ es} (h : ∀ e ∈ es, ST D A Δ e .BooleanType) : ST D A Δ (.And es) .BooleanType
  | or {Δ es} (h : ∀ e ∈ es, ST D A Δ e .BooleanType) : ST D A Δ (.Or es) .BooleanType
  | implies {Δ a b} (ha : ST D A Δ a .BooleanType) (hb : ST D A Δ b .BooleanType) :
      ST D A Δ (.Implies a b) .BooleanType
  | ite {Δ c a b T} (hc : ST D A Δ c .BooleanType) (ha : ST D A Δ a T) (hb : ST D A Δ b T) :
      ST D A Δ (.IfExpr c a b) T
  | iteErrorL {Δ c b T} (hc : ST D A Δ c .BooleanType) (hb : ST D A Δ b T) :
      ST D A Δ (.IfExpr c .Error b) T
  | iteErrorR {Δ c a T} (hc : ST D A Δ c .BooleanType) (ha : ST D A Δ a T) :
      ST D A Δ (.IfExpr c a .Error) T
  | assume {Δ p a T} (hp : ST D A Δ p .BooleanType) (ha : ST D A Δ a T) : ST D A Δ (.Assume p a) T
  | tuple {Δ es Ts} (hl : es.length = Ts.length)
      (h : ∀ (i : Nat) (hi : i < es.length), ST D A Δ es[i] (Ts[i]'(hl ▸ hi))) :
      ST D A Δ (.Tuple es) (.TupleType Ts)
  | select {Δ a Ts i T} (hA : A (.TupleType Ts)) (ha : ST D A Δ a (.TupleType Ts))
      (hi : 0 < i) (hT : Ts[(i - 1).toNat]? = some T) : ST D A Δ (.TupleSelect a i) T
  | eq {Δ a b T} (hA : A T) (ha : ST D A Δ a T) (hb : ST D A Δ b T) : ST D A Δ (.Equals a b) .BooleanType
  | call {Δ f tps es} {Ts : List Ty} {T : Ty} (hD : D.fn f tps = some (Ts, T)) (hl : es.length = Ts.length)
      (h : ∀ (i : Nat) (hi : i < es.length), ST D A Δ es[i] (Ts[i]'(hl ▸ hi))) :
      ST D A Δ (.FunctionInvocation f tps es) T
  | app {Δ f es} {Ts : List Ty} {F T : Ty} (hA : A F) (hF : appOf F = some (Ts, T)) (hf : ST D A Δ f F)
      (hl : es.length = Ts.length) (h : ∀ (i : Nat) (hi : i < es.length), ST D A Δ es[i] (Ts[i]'(hl ▸ hi))) :
      ST D A Δ (.Application f es) T
  | unint {Δ f tps es} {Ts : List Ty} {T : Ty} (hD : D.unint f tps = some (Ts, T))
      (hl : es.length = Ts.length) (h : ∀ (i : Nat) (hi : i < es.length), ST D A Δ es[i] (Ts[i]'(hl ▸ hi))) :
      ST D A Δ (.UninterpretedCall f tps es) T
  /-- A lambda of the program, whose free variables have types. -/
  | lam {Δ ps b T} (hD : D.lam ps b T)
      (hfree : ∀ x, occurs_free x (.Lambda ps b) = true → (Δ x).isSome) : ST D A Δ (.Lambda ps b) T
  | adt {Δ c tps es s} {Ts : List Ty} (hD : D.ctor c tps = some (s, Ts)) (hl : es.length = Ts.length)
      (h : ∀ (i : Nat) (hi : i < es.length), ST D A Δ es[i] (Ts[i]'(hl ▸ hi))) :
      ST D A Δ (.ADT c tps es) (.ADTType s tps)
  | sel {Δ a f s tps U} (ha : ST D A Δ a (.ADTType s tps)) (hD : D.field s tps f = some U) :
      ST D A Δ (.ADTSelector a f) U
  | isCtor {Δ a c s tps} (ha : ST D A Δ a (.ADTType s tps)) (hD : D.hasCtor s c) :
      ST D A Δ (.IsConstructor a c) .BooleanType
  | fset {Δ es U} (hA : A (.SetType U)) (h : ∀ e ∈ es, ST D A Δ e U) : ST D A Δ (.FiniteSet es U) (.SetType U)
  | setAdd {Δ t a U} (hA : A (.SetType U)) (ht : ST D A Δ t (.SetType U)) (ha : ST D A Δ a U) :
      ST D A Δ (.SetAdd t a) (.SetType U)
  | elem {Δ t a U} (hA : A (.SetType U)) (ha : ST D A Δ a U) (ht : ST D A Δ t (.SetType U)) :
      ST D A Δ (.ElementOfSet a t) .BooleanType
  | subset {Δ a b U} (hA : A (.SetType U)) (ha : ST D A Δ a (.SetType U)) (hb : ST D A Δ b (.SetType U)) :
      ST D A Δ (.SubsetOf a b) .BooleanType
  | union {Δ a b U} (hA : A (.SetType U)) (ha : ST D A Δ a (.SetType U)) (hb : ST D A Δ b (.SetType U)) :
      ST D A Δ (.SetUnion a b) (.SetType U)
  | inter {Δ a b U} (hA : A (.SetType U)) (ha : ST D A Δ a (.SetType U)) (hb : ST D A Δ b (.SetType U)) :
      ST D A Δ (.SetIntersection a b) (.SetType U)
  | diff {Δ a b U} (hA : A (.SetType U)) (ha : ST D A Δ a (.SetType U)) (hb : ST D A Δ b (.SetType U)) :
      ST D A Δ (.SetDifference a b) (.SetType U)
  | map {Δ ps d K V} (hA : A (.MapType K V)) (hd : ST D A Δ d V)
      (hx : ∀ (i : Nat) (hi : i < ps.length), ST D A Δ (pairFst ps[i]) K)
      (hy : ∀ (i : Nat) (hi : i < ps.length), ST D A Δ (pairSnd ps[i]) V) :
      ST D A Δ (.FiniteMap ps d K V) (.MapType K V)
  | get {Δ m x K V} (hA : A (.MapType K V)) (hm : ST D A Δ m (.MapType K V)) (hx : ST D A Δ x K) :
      ST D A Δ (.MapApply m x) V
  | upd {Δ m x y K V} (hA : A (.MapType K V)) (hm : ST D A Δ m (.MapType K V)) (hx : ST D A Δ x K)
      (hy : ST D A Δ y V) : ST D A Δ (.MapUpdated m x y) (.MapType K V)
  | merge {Δ t a b K V} (hA : A (.MapType K V)) (ht : ST D A Δ t (.SetType K)) (ha : ST D A Δ a (.MapType K V))
      (hb : ST D A Δ b (.MapType K V)) : ST D A Δ (.MapMerge t a b) (.MapType K V)
  | rm {Δ e} (h : RmLit e) : ST D A Δ e .RoundingModeType
  | fp {Δ e s x} (h : bvBitsOk (e + s) (fp_canonical e s x) = true) :
      ST D A Δ (.FPLiteral e s x) (.FPType e s)
  | fpCmp {Δ o c a b e s} (ho : FpCmpOp o c) (hD : D.fp (.cmp c e s))
      (ha : ST D A Δ a (.FPType e s)) (hb : ST D A Δ b (.FPType e s)) : ST D A Δ (o a b) .BooleanType
  | fpCls {Δ o c a e s} (ho : FpClsOp o c) (hD : D.fp (.cls c e s)) (ha : ST D A Δ a (.FPType e s)) :
      ST D A Δ (o a) .BooleanType
  | fpUn {Δ o u a e s} (ho : FpUnOp o u) (he : 1 ≤ e) (hs : 2 ≤ s) (hD : D.fp (.un u e s))
      (ha : ST D A Δ a (.FPType e s)) : ST D A Δ (o a) (.FPType e s)
  | fpBin {Δ o u a b e s} (ho : FpBinOp o u) (he : 1 ≤ e) (hs : 2 ≤ s) (hD : D.fp (.bin u e s))
      (ha : ST D A Δ a (.FPType e s)) (hb : ST D A Δ b (.FPType e s)) : ST D A Δ (o a b) (.FPType e s)
  | fpRUn {Δ o u r a e s} (ho : FpRUnOp o u) (he : 1 ≤ e) (hs : 2 ≤ s) (hD : D.fp (.run u e s))
      (hr : ST D A Δ r .RoundingModeType) (ha : ST D A Δ a (.FPType e s)) : ST D A Δ (o r a) (.FPType e s)
  | fpRBin {Δ o u r a b e s} (ho : FpRBinOp o u) (he : 1 ≤ e) (hs : 2 ≤ s) (hD : D.fp (.rbin u e s))
      (hr : ST D A Δ r .RoundingModeType) (ha : ST D A Δ a (.FPType e s)) (hb : ST D A Δ b (.FPType e s)) :
      ST D A Δ (o r a b) (.FPType e s)
  | fpFma {Δ r a b c e s} (he : 1 ≤ e) (hs : 2 ≤ s) (hD : D.fp (.fma e s))
      (hr : ST D A Δ r .RoundingModeType) (ha : ST D A Δ a (.FPType e s)) (hb : ST D A Δ b (.FPType e s))
      (hc : ST D A Δ c (.FPType e s)) : ST D A Δ (.FPFMA r a b c) (.FPType e s)
  | fpCast {Δ r a e s T f} (hf : FpOf e s T f) (he : 1 ≤ e) (hs : 2 ≤ s) (hD : D.fp f)
      (hr : ST D A Δ r .RoundingModeType) (ha : ST D A Δ a T) : ST D A Δ (.FPCast e s r a) (.FPType e s)
  | fpBits {Δ a e s sg} (he : 1 ≤ e) (hs : 2 ≤ s) (hD : D.fp (.fromBits e s))
      (ha : ST D A Δ a (.BVType sg (e + s))) : ST D A Δ (.FPFromBinary e s a) (.FPType e s)
  | fpReal {Δ a e s} (hD : D.fp (.toReal e s)) (ha : ST D A Δ a (.FPType e s)) :
      ST D A Δ (.FPToReal a) .RealType
  | fpBv {Δ r a e s w sg} (he : 1 ≤ e) (hs : 2 ≤ s) (hw : 0 < w) (hD : D.fp (.toBv sg w e s))
      (hr : ST D A Δ r .RoundingModeType) (ha : ST D A Δ a (.FPType e s)) :
      ST D A Δ (.FPToBV w sg r a) (.BVType sg w)

/-- The kinds of the types `Ts` are `ks`. -/
def KindsAt (S : LSig) (Ts : List Ty) (ks : List LK) : Prop := List.Forall₂ (fun T k => S.kindAt T = some k) Ts ks

theorem KindsAt.length {S : LSig} {Ts : List Ty} {ks : List LK} (h : KindsAt S Ts ks) : Ts.length = ks.length :=
  List.Forall₂.length_eq h

theorem KindsAt.get {S : LSig} : ∀ {Ts : List Ty} {ks : List LK}, KindsAt S Ts ks →
    ∀ (i : Nat) (h : i < Ts.length) (h' : i < ks.length), S.kindAt Ts[i] = some ks[i]
  | _, _, .nil, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, _, .cons hx _, 0, _, _ => hx
  | _, _, .cons _ hr, i + 1, h, h' => KindsAt.get hr i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

/-- **The signature names the declarations**: each function, uninterpreted function, constructor, field,
constructor of a sort, type of functions that is applied, lambda and operation on floating-point numbers
that the program declares or uses, at the kinds of its types; and the atoms of the types of the program
(`tyAtoms`). These are facts of the tables of a link, one per declaration, and not of the expressions. -/
structure Named (S : LSig) (lc : List Param → Expr → Option Id) (D : Decls) (A : Ty → Prop) : Prop where
  atoms : ∀ T, A T → ∀ a ∈ tyAtoms (instTy S.tenv T), namesAtom S a
  fn : ∀ f tps Ts T, D.fn f tps = some (Ts, T) →
    ∃ g ks k, S.funAt f tps = some (g, ks, k) ∧ S.kindAt T = some k ∧ KindsAt S Ts ks
  unint : ∀ f tps Ts T, D.unint f tps = some (Ts, T) →
    ∃ c g ks k, ((tps = [] ∧ S.unints f = some (c, g)) ∨
      ((tps = [] → S.unints f = none) ∧ S.unintAt f tps = some (c, g))) ∧
      S.apps g = some (ks, k) ∧ S.kindAt T = some k ∧ KindsAt S Ts ks
  app : ∀ F Ts T, A F → appOf F = some (Ts, T) →
    ∃ g ks k, S.kindAt F = some (.code g) ∧ S.apps g = some (ks, k) ∧ S.kindAt T = some k ∧ KindsAt S Ts ks
  ctor : ∀ c tps s Ts, D.ctor c tps = some (s, Ts) →
    ∃ c' s' ks, S.ctorAt c tps = some c' ∧ S.kindsAt c tps = some (s', ks) ∧
      S.kindAt (.ADTType s tps) = some (.data s') ∧ KindsAt S Ts ks
  field : ∀ s tps f U, D.field s tps f = some U →
    ∃ i f' kf, S.kindAt (.ADTType s tps) = some (.data i) ∧ S.fields i f = some f' ∧
      S.fieldKinds i f = some kf ∧ S.kindAt U = some kf
  isCtor : ∀ s tps c, D.hasCtor s c → ∃ i c', S.kindAt (.ADTType s tps) = some (.data i) ∧ S.ctors c (S.dtargs i) = some c'
  lam : ∀ (Δ : Id → Option Ty) ps b T, D.lam ps b T → (∀ x, occurs_free x (.Lambda ps b) = true → (Δ x).isSome) →
    ∃ c k, lc ps b = some c ∧ S.lamOf c (.Lambda ps b) = some k ∧ S.kindAt T = some k ∧
      (∀ p ∈ S.lamArgs c, occurs_free p.1 (.Lambda ps b) = true) ∧
      ∀ p ∈ S.lamArgs c, ∃ U, Δ p.1 = some U ∧ S.kindAt U = some (S.lamKind c p.1)
  fp : ∀ o, D.fp o → ∃ g, fpLookup S o = some g
  /-- the finite maps of the types of the program are lowered to the constant maps that the link names -/
  map : ∀ K V, A (.MapType K V) → ∃ g, S.constOf K V = some g ∧
    (S.consts g && (S.constKey g).any (S.keyTyB (S.storedTy K))) = true

/-- **The features of the lowering that are refused today**, one hypothesis each, so that each can be
lifted on its own: the quotients, whose constructions and selections the arm of the quotients lowers;
the invariants that constructions check under partial functions, where the lowering of the invariant
is known (`InvLw`); the equalities, memberships, inclusions and insertions of values of kinds that the
lowering doesn't compare; the keys of maps that it doesn't compare; and the merges of maps. -/
structure Gaps (S : LSig) (lc : List Param → Expr → Option Id) (D : Decls) (A : Ty → Prop) : Prop where
  quot : ∀ c tps s Ts, D.ctor c tps = some (s, Ts) → S.absAt c tps = none
  quotSel : ∀ s tps f U, D.field s tps f = some U → S.quotf f = false
  inv : ∀ c tps s Ts s' ks, D.ctor c tps = some (s, Ts) → S.kindsAt c tps = some (s', ks) →
    S.isPartial = true → (S.invs c).isSome = true → InvLw S lc c ks
  eq : ∀ T, A T → ∃ k, S.kindAt T = some k ∧ S.eqOk k.weak = true
  setIns : ∀ U, A (.SetType U) → ∃ k, S.kindAt U = some k ∧ S.insOk k = true
  setCl : ∀ U, A (.SetType U) → ∃ k, S.kindAt U = some k ∧ S.clOk k = true
  setSub : ∀ U, A (.SetType U) → ∃ k, S.kindAt U = some k ∧ S.clOk k.weak = true
  mapKey : ∀ K V, A (.MapType K V) → ∃ k, S.kindAt K = some k ∧ elK S.eqSorts k = true
  merge : ∀ K V, A (.MapType K V) → ∃ g, ∃ kk w, S.kindAt K = some kk ∧ S.kindAt V = some w ∧
    kk.key = true ∧ w.key = true ∧ S.mergeOf kk w = some g ∧ S.merges g kk = true ∧
    tabAtB (S.storedTy K) kk = false

/-- The kind of each type of the program is known. -/
theorem Named.kind {S : LSig} {lc : List Param → Expr → Option Id} {D : Decls} {A : Ty → Prop}
    (N : Named S lc D A) {T : Ty} (hT : A T) : (S.kindAt T).isSome = true :=
  kindAt_isSome (N.atoms T hT)

/-- **The typing of the program is one of `WT`** under a signature that names its declarations
(`Named`), where the features that are refused today aren't used (`Gaps`): the premises `sig…` of
`lower_accepts` at every occurrence follow from facts about the declarations, for all types at once. -/
theorem wt_of_st {S : LSig} {lc : List Param → Expr → Option Id} {D : Decls} {A : Ty → Prop}
    (N : Named S lc D A) (G : Gaps S lc D A) {Δ : Id → Option Ty} {e : Expr} {T : Ty}
    (h : ST D A Δ e T) : WT S lc Δ e T := by
  induction h with
  | var h => exact .var h
  | letE hT _ _ iha ihb => exact .letE (N.kind hT) iha ihb
  | int i => exact .int i
  | bool b => exact .bool b
  | real a b => exact .real a b
  | unit => exact .unit
  | char h0 h => exact .char h0 h
  | str h => exact .str h
  | bv h => exact .bv h
  | concat _ _ iha ihb => exact .concat iha ihb
  | substr _ _ _ iha ihb ihc => exact .substr iha ihb ihc
  | strlen _ iha => exact .strlen iha
  | arith ho hT _ _ iha ihb => exact .arith ho hT iha ihb
  | rem ho hT _ _ iha ihb => exact .rem ho hT iha ihb
  | neg hT _ iha => exact .neg hT iha
  | ord ho hT _ _ iha ihb => exact .ord ho hT iha ihb
  | bitwise ho _ _ iha ihb => exact .bitwise ho iha ihb
  | bvnot _ iha => exact .bvnot iha
  | widen _ hw hv iha => exact .widen iha hw hv
  | narrow _ hv hw iha => exact .narrow iha hv hw
  | toSigned _ iha => exact .toSigned iha
  | toUnsigned _ iha => exact .toUnsigned iha
  | toInt _ iha => exact .toInt iha
  | ofInt _ hw iha => exact .ofInt iha hw
  | not _ iha => exact .not iha
  | and _ ih => exact .and ih
  | or _ ih => exact .or ih
  | implies _ _ iha ihb => exact .implies iha ihb
  | ite _ _ _ ihc iha ihb => exact .ite ihc iha ihb
  | iteErrorL _ _ ihc ihb => exact .iteErrorL ihc ihb
  | iteErrorR _ _ ihc iha => exact .iteErrorR ihc iha
  | assume _ _ ihp iha => exact .assume ihp iha
  | tuple hl _ ih => exact .tuple hl ih
  | select hA _ hi hT iha => exact .select (N.kind hA) iha hi hT
  | eq hA _ _ iha ihb => exact .eq (G.eq _ hA) iha ihb
  | call hD hl _ ih =>
    obtain ⟨g, ks, k, hf, hk, hK⟩ := N.fn _ _ _ _ hD
    exact .call hf hk hl (hl.trans hK.length) (KindsAt.get hK) ih
  | app hA hF _ hl _ ihf ih =>
    obtain ⟨g, ks, k, hc, hg, hk, hK⟩ := N.app _ _ _ hA hF
    exact .app ihf hc hg hk hl (hl.trans hK.length) (KindsAt.get hK) ih
  | unint hD hl _ ih =>
    obtain ⟨c, g, ks, k, hu, hg, hk, hK⟩ := N.unint _ _ _ _ hD
    exact .unint hu hg hk hl (hl.trans hK.length) (KindsAt.get hK) ih
  | lam hD hfree =>
    obtain ⟨c, k, hc, hl, hk, hf, hK⟩ := N.lam _ _ _ _ hD hfree
    exact .lam hc hl hk hf hK
  | @adt Δ c tps es s Ts hD hl _ ih =>
    obtain ⟨c', s', ks, hc, hs, hk, hK⟩ := N.ctor _ _ _ _ hD
    cases hi : (S.isPartial && (S.invs c).isSome) with
    | false => exact .adt (G.quot _ _ _ _ hD) hi hc hs hk hl (hl.trans hK.length) (KindsAt.get hK) ih
    | true =>
      obtain ⟨hp, hv⟩ := Bool.and_eq_true_iff.mp hi
      exact .adtInv (G.quot _ _ _ _ hD) hp (G.inv _ _ _ _ _ _ hD hs hp hv) hc hs hk hl
        (hl.trans hK.length) (KindsAt.get hK) ih
  | sel _ hD iha =>
    obtain ⟨i, f', kf, hs, hf, hk, hU⟩ := N.field _ _ _ _ hD
    exact .sel iha hs (G.quotSel _ _ _ _ hD) hf hk hU
  | isCtor _ hD iha =>
    obtain ⟨i, c', hs, hc⟩ := N.isCtor _ _ _ hD
    exact .isCtor iha hs hc
  | fset hA _ ih => exact WT.set (G.setIns _ hA) ih
  | setAdd hA _ _ ihs iha => exact .setAdd (G.setIns _ hA) ihs iha
  | elem hA _ _ iha ihs => exact .elem (G.setCl _ hA) iha ihs
  | subset hA _ _ iha ihb => exact .subset (G.setSub _ hA) iha ihb
  | union hA _ _ iha ihb => exact .union (G.setIns _ hA) iha ihb
  | inter hA _ _ iha ihb => exact .inter (G.setCl _ hA) iha ihb
  | diff hA _ _ iha ihb => exact .diff (G.setCl _ hA) iha ihb
  | @map Δ ps d K V hA _ _ _ ihd ihx ihy =>
    obtain ⟨g, hg, hc⟩ := N.map _ _ hA
    obtain ⟨k, hk, he⟩ := G.mapKey _ _ hA
    have hV : (S.kindAt V).isSome = true := by
      have := N.atoms _ hA
      refine kindAt_isSome fun a ha => this a ?_
      simp [instTy, tyAtoms, ha]
    exact .map hg hc hV ⟨k, hk, fun _ => he⟩ ihd ihx ihy
  | get hA _ _ ihm ihx => exact .get (G.mapKey _ _ hA) ihm ihx
  | upd hA _ _ _ ihm ihx ihy => exact .upd (G.mapKey _ _ hA) ihm ihx ihy
  | merge hA _ _ _ ihs iha ihb =>
    obtain ⟨g, hm⟩ := G.merge _ _ hA
    exact .merge hm ihs iha ihb
  | rm h => exact .rm h
  | fp h => exact .fp h
  | fpCmp ho hD _ _ iha ihb =>
    obtain ⟨g, hg⟩ := N.fp _ hD
    exact .fpCmp ho hg iha ihb
  | fpCls ho hD _ iha =>
    obtain ⟨g, hg⟩ := N.fp _ hD
    exact .fpCls ho hg iha
  | fpUn ho he hs hD _ iha =>
    obtain ⟨g, hg⟩ := N.fp _ hD
    exact .fpUn ho he hs hg iha
  | fpBin ho he hs hD _ _ iha ihb =>
    obtain ⟨g, hg⟩ := N.fp _ hD
    exact .fpBin ho he hs hg iha ihb
  | fpRUn ho he hs hD _ _ ihr iha =>
    obtain ⟨g, hg⟩ := N.fp _ hD
    exact .fpRUn ho he hs hg ihr iha
  | fpRBin ho he hs hD _ _ _ ihr iha ihb =>
    obtain ⟨g, hg⟩ := N.fp _ hD
    exact .fpRBin ho he hs hg ihr iha ihb
  | fpFma he hs hD _ _ _ _ ihr iha ihb ihc =>
    obtain ⟨g, hg⟩ := N.fp _ hD
    exact .fpFma he hs hg ihr iha ihb ihc
  | fpCast hf he hs hD _ _ ihr iha =>
    obtain ⟨g, hg⟩ := N.fp _ hD
    exact .fpCast hf he hs hg ihr iha
  | fpBits he hs hD _ iha =>
    obtain ⟨g, hg⟩ := N.fp _ hD
    exact .fpBits he hs hg iha
  | fpReal hD _ iha =>
    obtain ⟨g, hg⟩ := N.fp _ hD
    exact .fpReal hg iha
  | fpBv he hs hw hD _ _ ihr iha =>
    obtain ⟨g, hg⟩ := N.fp _ hD
    exact .fpBv he hs hw hg ihr iha

end Inox.Joined
