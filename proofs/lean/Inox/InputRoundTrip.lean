/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputPrint
import all Inox.InputPrint
import all Inox.Input
import all Logos.Sexp

@[expose] public section

namespace Inox.InputPrint

open Inox.Semantics Inox.Input Logos

theorem read_StringLength (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "str.len", sa]) = (do pure (.StringLength (← readExpr c m sa))) := rfl

theorem read_BVNot (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvnot", sa]) = (do pure (.BVNot (← readExpr c m sa))) := rfl

theorem read_FPUMinus (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.neg", sa]) = (do pure (.FPUMinus (← readExpr c m sa))) := rfl

theorem read_FPAbs (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.abs", sa]) = (do pure (.FPAbs (← readExpr c m sa))) := rfl

theorem read_FPToReal (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.to_real", sa]) = (do pure (.FPToReal (← readExpr c m sa))) := rfl

theorem read_FPIsZero (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isZero", sa]) = (do pure (.FPIsZero (← readExpr c m sa))) := rfl

theorem read_FPIsInfinite (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isInfinite", sa]) = (do pure (.FPIsInfinite (← readExpr c m sa))) := rfl

theorem read_FPIsNaN (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isNaN", sa]) = (do pure (.FPIsNaN (← readExpr c m sa))) := rfl

theorem read_FPIsNegative (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isNegative", sa]) = (do pure (.FPIsNegative (← readExpr c m sa))) := rfl

theorem read_FPIsPositive (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isPositive", sa]) = (do pure (.FPIsPositive (← readExpr c m sa))) := rfl

theorem read_FPIsNormal (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isNormal", sa]) = (do pure (.FPIsNormal (← readExpr c m sa))) := rfl

theorem read_FPIsSubnormal (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isSubnormal", sa]) = (do pure (.FPIsSubnormal (← readExpr c m sa))) := rfl

theorem read_BVUnsignedToSigned (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "!", sa, .atom ":signed"]) = (do pure (.BVUnsignedToSigned (← readExpr c m sa))) := by cases sa <;> rfl

theorem read_BVSignedToUnsigned (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "!", sa, .atom ":unsigned"]) = (do pure (.BVSignedToUnsigned (← readExpr c m sa))) := by cases sa <;> rfl

theorem read_StringConcat (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "str.++", sa, sb]) = (do pure (.StringConcat (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BVAnd (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvand", sa, sb]) = (do pure (.BVAnd (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BVOr (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvor", sa, sb]) = (do pure (.BVOr (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BVXor (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvxor", sa, sb]) = (do pure (.BVXor (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BVShiftLeft (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvshl", sa, sb]) = (do pure (.BVShiftLeft (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BVAShiftRight (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvashr", sa, sb]) = (do pure (.BVAShiftRight (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BVLShiftRight (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvlshr", sa, sb]) = (do pure (.BVLShiftRight (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPEquals (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.eq", sa, sb]) = (do pure (.FPEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPLessThan (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.lt", sa, sb]) = (do pure (.FPLessThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPGreaterThan (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.gt", sa, sb]) = (do pure (.FPGreaterThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPLessEquals (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.leq", sa, sb]) = (do pure (.FPLessEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPGreaterEquals (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.geq", sa, sb]) = (do pure (.FPGreaterEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPMax (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.max", sa, sb]) = (do pure (.FPMax (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPMin (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.min", sa, sb]) = (do pure (.FPMin (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPRound (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.roundToIntegral", sa, sb]) = (do pure (.FPRound (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_Sqrt (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.sqrt", sa, sb]) = (do pure (.Sqrt (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_MapApply (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "select", sa, sb]) = (do pure (.MapApply (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_SetAdd (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "insert", sa, sb]) = (do pure (.SetAdd (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_ElementOfSet (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "member", sa, sb]) = (do pure (.ElementOfSet (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_SubsetOf (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "subset", sa, sb]) = (do pure (.SubsetOf (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_SetUnion (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "union", sa, sb]) = (do pure (.SetUnion (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_SetIntersection (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "intersection", sa, sb]) = (do pure (.SetIntersection (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_SetDifference (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "setminus", sa, sb]) = (do pure (.SetDifference (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BagAdd (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bag.insert", sa, sb]) = (do pure (.BagAdd (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_MultiplicityInBag (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bag.multiplicity", sa, sb]) = (do pure (.MultiplicityInBag (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BagUnion (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bag.union", sa, sb]) = (do pure (.BagUnion (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BagIntersection (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bag.intersection", sa, sb]) = (do pure (.BagIntersection (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BagDifference (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bag.difference", sa, sb]) = (do pure (.BagDifference (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_SubString (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "str.substr", sa, sb, sd]) = (do pure (.SubString (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_FPAdd (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.add", sa, sb, sd]) = (do pure (.FPAdd (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_FPSub (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.sub", sa, sb, sd]) = (do pure (.FPSub (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_FPMul (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.mul", sa, sb, sd]) = (do pure (.FPMul (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_FPDiv (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.div", sa, sb, sd]) = (do pure (.FPDiv (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_MapUpdated (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "store", sa, sb, sd]) = (do pure (.MapUpdated (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_MapMerge (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "map.merge", sa, sb, sd]) = (do pure (.MapMerge (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_FPFMA (c : Ctx) (m : Nat) (sa sb sd sf : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.fma", sa, sb, sd, sf]) = (do pure (.FPFMA (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd) (← readExpr c m sf))) := rfl

theorem fuel_succ {n k : Nat} (h : k < n) : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩

mutual
theorem read_print (N : Names) (c : Ctx) : ∀ (e : Expr) (s : Sexp) (n : Nat), ExprOk N c e →
    printExpr N e = some s → sizeOf e < n → readExpr c n s = .ok (readBack N c e)
  | .StringLength a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.StringLength.sizeOf_spec] at hn
    rw [read_StringLength, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .BVNot a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVNot.sizeOf_spec] at hn
    rw [read_BVNot, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPUMinus a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPUMinus.sizeOf_spec] at hn
    rw [read_FPUMinus, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPAbs a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPAbs.sizeOf_spec] at hn
    rw [read_FPAbs, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPToReal a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPToReal.sizeOf_spec] at hn
    rw [read_FPToReal, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsZero a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsZero.sizeOf_spec] at hn
    rw [read_FPIsZero, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsInfinite a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsInfinite.sizeOf_spec] at hn
    rw [read_FPIsInfinite, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsNaN a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsNaN.sizeOf_spec] at hn
    rw [read_FPIsNaN, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsNegative a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsNegative.sizeOf_spec] at hn
    rw [read_FPIsNegative, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsPositive a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsPositive.sizeOf_spec] at hn
    rw [read_FPIsPositive, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsNormal a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsNormal.sizeOf_spec] at hn
    rw [read_FPIsNormal, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .FPIsSubnormal a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPIsSubnormal.sizeOf_spec] at hn
    rw [read_FPIsSubnormal, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .BVUnsignedToSigned a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVUnsignedToSigned.sizeOf_spec] at hn
    rw [read_BVUnsignedToSigned, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .BVSignedToUnsigned a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVSignedToUnsigned.sizeOf_spec] at hn
    rw [read_BVSignedToUnsigned, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .StringConcat a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.StringConcat.sizeOf_spec] at hn
    rw [read_StringConcat, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BVAnd a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVAnd.sizeOf_spec] at hn
    rw [read_BVAnd, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BVOr a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVOr.sizeOf_spec] at hn
    rw [read_BVOr, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BVXor a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVXor.sizeOf_spec] at hn
    rw [read_BVXor, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BVShiftLeft a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVShiftLeft.sizeOf_spec] at hn
    rw [read_BVShiftLeft, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BVAShiftRight a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVAShiftRight.sizeOf_spec] at hn
    rw [read_BVAShiftRight, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BVLShiftRight a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVLShiftRight.sizeOf_spec] at hn
    rw [read_BVLShiftRight, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPEquals.sizeOf_spec] at hn
    rw [read_FPEquals, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPLessThan a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPLessThan.sizeOf_spec] at hn
    rw [read_FPLessThan, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPGreaterThan a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPGreaterThan.sizeOf_spec] at hn
    rw [read_FPGreaterThan, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPLessEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPLessEquals.sizeOf_spec] at hn
    rw [read_FPLessEquals, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPGreaterEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPGreaterEquals.sizeOf_spec] at hn
    rw [read_FPGreaterEquals, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPMax a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPMax.sizeOf_spec] at hn
    rw [read_FPMax, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPMin a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPMin.sizeOf_spec] at hn
    rw [read_FPMin, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FPRound a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPRound.sizeOf_spec] at hn
    rw [read_FPRound, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .Sqrt a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Sqrt.sizeOf_spec] at hn
    rw [read_Sqrt, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .MapApply a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.MapApply.sizeOf_spec] at hn
    rw [read_MapApply, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .SetAdd a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.SetAdd.sizeOf_spec] at hn
    rw [read_SetAdd, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .ElementOfSet a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.ElementOfSet.sizeOf_spec] at hn
    rw [read_ElementOfSet, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .SubsetOf a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.SubsetOf.sizeOf_spec] at hn
    rw [read_SubsetOf, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .SetUnion a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.SetUnion.sizeOf_spec] at hn
    rw [read_SetUnion, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .SetIntersection a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.SetIntersection.sizeOf_spec] at hn
    rw [read_SetIntersection, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .SetDifference a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.SetDifference.sizeOf_spec] at hn
    rw [read_SetDifference, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BagAdd a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BagAdd.sizeOf_spec] at hn
    rw [read_BagAdd, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .MultiplicityInBag a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.MultiplicityInBag.sizeOf_spec] at hn
    rw [read_MultiplicityInBag, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BagUnion a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BagUnion.sizeOf_spec] at hn
    rw [read_BagUnion, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BagIntersection a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BagIntersection.sizeOf_spec] at hn
    rw [read_BagIntersection, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .BagDifference a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BagDifference.sizeOf_spec] at hn
    rw [read_BagDifference, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .SubString a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.SubString.sizeOf_spec] at hn
    rw [read_SubString, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .FPAdd a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPAdd.sizeOf_spec] at hn
    rw [read_FPAdd, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .FPSub a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPSub.sizeOf_spec] at hn
    rw [read_FPSub, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .FPMul a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPMul.sizeOf_spec] at hn
    rw [read_FPMul, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .FPDiv a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPDiv.sizeOf_spec] at hn
    rw [read_FPDiv, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .MapUpdated a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.MapUpdated.sizeOf_spec] at hn
    rw [read_MapUpdated, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .MapMerge a b d, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> simp [printExpr, hsa, hsb, hsd] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.MapMerge.sizeOf_spec] at hn
    rw [read_MapMerge, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2 hsd (by omega)]
    rfl
  | .FPFMA a b d f, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> rcases hsd : printExpr N d with _ | sd <;> rcases hsf : printExpr N f with _ | sf <;> simp [printExpr, hsa, hsb, hsd, hsf] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPFMA.sizeOf_spec] at hn
    rw [read_FPFMA, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2.1 hsb (by omega), read_print N c d sd m hok.2.2.1 hsd (by omega), read_print N c f sf m hok.2.2.2 hsf (by omega)]
    rfl
  | .ExtElementOfSet a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.ExtElementOfSet.sizeOf_spec] at hn
    rw [read_ElementOfSet, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .ExtSubsetOf a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.ExtSubsetOf.sizeOf_spec] at hn
    rw [read_SubsetOf, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | _, _, _, _, _, _ => sorry
end

end Inox.InputPrint
