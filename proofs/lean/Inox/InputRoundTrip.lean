/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputPrint
import all Inox.InputPrint
import all Inox.Input
import all Logos.Sexp
import Std.Data.String.ToNat
import all Init.Data.String.Slice
import all Init.Data.String.Search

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

theorem read_op_minus (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "-", sa, sb]) =
      (do pure (.Minus (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsub (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsub", sa, sb]) =
      (do pure (.Minus (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_neg (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "-", sa]) = (do pure (.UMinus (← readExpr c m sa))) := rfl

theorem read_op_bvneg (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvneg", sa]) = (do pure (.UMinus (← readExpr c m sa))) := rfl

theorem read_op_div (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "div", sa, sb]) =
      (do pure (.Division (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsdiv (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsdiv", sa, sb]) =
      (do pure (.Division (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvudiv (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvudiv", sa, sb]) =
      (do pure (.Division (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_mod (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "mod", sa, sb]) =
      (do pure (.Modulo (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsrem (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsrem", sa, sb]) =
      (do pure (.Remainder (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvurem (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvurem", sa, sb]) =
      (do pure (.Remainder (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsmod (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsmod", sa, sb]) =
      (do pure (.Modulo (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_lt (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "<", sa, sb]) =
      (do pure (.LessThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvslt (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvslt", sa, sb]) =
      (do pure (.LessThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvult (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvult", sa, sb]) =
      (do pure (.LessThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_gt (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom ">", sa, sb]) =
      (do pure (.GreaterThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsgt (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsgt", sa, sb]) =
      (do pure (.GreaterThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvugt (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvugt", sa, sb]) =
      (do pure (.GreaterThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_le (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "<=", sa, sb]) =
      (do pure (.LessEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsle (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsle", sa, sb]) =
      (do pure (.LessEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvule (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvule", sa, sb]) =
      (do pure (.LessEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_ge (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom ">=", sa, sb]) =
      (do pure (.GreaterEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsge (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsge", sa, sb]) =
      (do pure (.GreaterEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvuge (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvuge", sa, sb]) =
      (do pure (.GreaterEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_slash (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "/", sa, sb]) = readDivision (readExpr c m) sa sb := rfl

theorem readDivision_none {rd : Sexp → Except String Expr} {a b : Sexp} (h : fracOf a b = none) :
    readDivision rd a b = (do pure (.Division (← rd a) (← rd b))) := by
  simp only [readDivision, h]

theorem read_assume (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "assume", sa, sb]) =
      (do pure (Inox.Input.mkAssume (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_eq (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "=", sa, sb]) =
      (do pure (Inox.Input.mkEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_implies (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "=>", sa, sb]) =
      (do pure (Inox.Input.mkImplies (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_not (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "not", sa]) =
      (do pure (Inox.Input.mkNot (← readExpr c m sa))) := rfl

theorem read_and (c : Ctx) (m : Nat) (ss : List Sexp) :
    readExpr c (m + 1) (.expr (.atom "and" :: ss)) =
      (do pure (Inox.Input.mkAnd (← ss.mapM (readExpr c m)))) := by cases ss <;> rfl

theorem read_or (c : Ctx) (m : Nat) (ss : List Sexp) :
    readExpr c (m + 1) (.expr (.atom "or" :: ss)) =
      (do pure (Inox.Input.mkOr (← ss.mapM (readExpr c m)))) := by cases ss <;> rfl

theorem toNat!_of_toNat? {s : String} {k : Nat} (h : s.toNat? = some k) : s.toNat! = k := by
  simp only [String.toNat?, String.Slice.toNat?] at h
  simp only [String.toNat!, String.Slice.toNat!]
  split at h <;> simp_all

theorem toNat!_repr (k : Nat) : (Nat.repr k).toNat! = k := toNat!_of_toNat? (Nat.toNat?_repr k)

theorem repr_all_isDigit (k : Nat) : (Nat.repr k).all Char.isDigit = true := by
  rw [String.all_bool_eq, Nat.toList_repr, List.all_eq_true]
  intro c hc
  exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc

theorem repr_isEmpty (k : Nat) : (Nat.repr k).isEmpty = false := by
  simp [← String.toList_inj, Nat.toList_repr]

theorem numeral_repr (k : Nat) : numeral (Nat.repr k) = some (k : Int) := by
  simp only [numeral, repr_all_isDigit, repr_isEmpty, toNat!_repr]
  rfl

theorem repr_zero : Nat.repr 0 = "0" := by
  simp [← String.toList_inj, Nat.toList_repr, Nat.toDigits_zero]

theorem read_error (c : Ctx) (m : Nat) (x : Sexp) :
    readExpr c (m + 1) (.expr [.atom "error", x, .atom "\"error\""]) = .ok .Error := by
  cases x <;> rfl

theorem read_extract (c : Ctx) (m : Nat) (i : String) (e : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "extract", .atom i, .atom "0"], e]) =
      match numeral i with
      | some i => do pure (.BVNarrowingCast (← readExpr c m e) (i + 1))
      | none => .error "extract" := rfl

theorem read_int2bv (c : Ctx) (m : Nat) (w : String) (e : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "int2bv", .atom w], e]) =
      match numeral w with
      | some w => do pure (.IntToBV w true (← readExpr c m e))
      | none => .error "int2bv" := rfl

theorem read_unsigned (c : Ctx) (m : Nat) (e : Sexp) :
    readExpr c (m + 1) (.expr [.atom "!", e, .atom ":unsigned"]) =
      (do pure (.BVSignedToUnsigned (← readExpr c m e))) := by cases e <;> rfl

theorem read_to_fp1 (c : Ctx) (m : Nat) (e s : String) (a : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "to_fp", .atom e, .atom s], a]) =
      match numeral e, numeral s with
      | some e, some s => do pure (.FPFromBinary e s (← readExpr c m a))
      | _, _ => .error "to_fp" := rfl

theorem read_to_fp2 (c : Ctx) (m : Nat) (e s : String) (r a : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "to_fp", .atom e, .atom s], r, a]) =
      match numeral e, numeral s with
      | some e, some s => do pure (.FPCast e s (← readExpr c m r) (← readExpr c m a))
      | _, _ => .error "to_fp" := rfl

theorem read_to_fp_unsigned (c : Ctx) (m : Nat) (e s : String) (r a : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "to_fp_unsigned", .atom e, .atom s], r, a]) =
      match numeral e, numeral s with
      | some e, some s => do pure (.FPCast e s (← readExpr c m r) (← readExpr c m a))
      | _, _ => .error "to_fp_unsigned" := rfl

theorem read_tuple (c : Ctx) (m : Nat) (t : Sexp) (args : List Sexp) :
    readExpr c (m + 1) (.expr (.expr [.atom "as", .atom "tuple", t] :: args)) =
      (do pure (.Tuple (← args.mapM (readExpr c m)))) := by
  cases t <;> cases args <;> rfl

theorem read_tuple_select (c : Ctx) (m : Nat) (i : String) (t e : Sexp) :
    readExpr c (m + 1)
        (.expr [.expr [.atom "as", .expr [.atom "_", .atom "tuple.select", .atom i], t], e]) =
      (do pure (.TupleSelect (← readExpr c m e) (i.toNat! + 1))) := by
  cases t <;> rfl

theorem read_is_keyed (c : Ctx) (m : Nat) (k : String) (t e : Sexp) :
    readExpr c (m + 1)
        (.expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom k], t], e]) =
      (do pure (.IsConstructor (← readExpr c m e) (c.table.id k))) := by
  cases t <;> rfl

theorem read_is (c : Ctx) (m : Nat) (k : String) (e : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "is", .atom k], e]) =
      (do pure (.IsConstructor (← readExpr c m e) (c.table.id k))) := rfl

theorem read_app (c : Ctx) (m : Nat) (t f : Sexp) (args : List Sexp) :
    readExpr c (m + 1) (.expr (.expr [.atom "as", .atom "@", t] :: f :: args)) =
      (do pure (.Application (← readExpr c m f) (← args.mapM (readExpr c m)))) := by
  cases t <;> rfl

theorem read_let (c : Ctx) (m : Nat) (x : String) (v b : Sexp) :
    readExpr c (m + 1) (.expr [.atom "let", .expr [.expr [.atom x, v]], b]) =
      match fpToBVOf (.atom x) b with
      | some (w, sg, r) => do pure (.FPToBV w sg (← readExpr c m r) (← readExpr c m v))
      | none => (do pure (.Let x (← readExpr c m v) (← readExpr c m b))) := rfl

theorem read_atom (c : Ctx) (m : Nat) (a : String) :
    readExpr c (m + 1) (.atom a) =
      if !a.isEmpty && a.all Char.isDigit then .ok (.IntegerLiteral a.toNat!)
      else if a == "true" then .ok (.BooleanLiteral true)
      else if a == "false" then .ok (.BooleanLiteral false)
      else if a == "tuple.unit" then .ok .UnitLiteral
      else if let some cs := strChars a then .ok (.StringLiteral cs)
      else if a.startsWith "#b" then
        let bits := a.toList.drop 2
        .ok (.BVLiteral true bits.length
          (bits.foldl (fun n b => 2 * n + if b == '1' then 1 else 0) 0))
      else if let some rm := roundingMode a then .ok rm
      else if a.startsWith "#x" then
        let ds := a.toList.drop 2
        .ok (.BVLiteral true (4 * ds.length) (hexValue ds))
      else if c.table.kind a == "uninterpreted" then .ok (.UninterpretedCall (c.table.id a) [] [])
      else if c.table.kind a == "function" then .ok (.FunctionInvocation (c.table.id a) [] [])
      else if c.table.kind a == "constructor" then .ok (.ADT (c.table.id a) [] [])
      else if a.contains '!' then .ok (.Variable a)
      else .error a := rfl

theorem read_true (c : Ctx) (m : Nat) : readExpr c (m + 1) (.atom "true") = .ok (.BooleanLiteral true) := by
  rw [read_atom]; simp [String.all_bool_eq]

theorem all_digit_of_bang {a : String} (h : '!' ∈ a.toList) : a.all Char.isDigit = false := by
  rw [String.all_bool_eq]
  simp only [List.all_eq_false]
  exact ⟨'!', h, by decide⟩

theorem roundingMode_of_bang {a : String} (h : '!' ∈ a.toList) : roundingMode a = none := by
  unfold roundingMode
  split <;> simp_all

theorem strChars_of_quote {a : String} (h : a.startsWith "\"" = false) : strChars a = none := by
  simp [strChars, h]

theorem read_bang (c : Ctx) (m : Nat) (a : String) (h : '!' ∈ a.toList)
    (h1 : a.startsWith "\"" = false) (h2 : a.startsWith "#b" = false)
    (h3 : a.startsWith "#x" = false) :
    readExpr c (m + 1) (.atom a) =
      if c.table.kind a == "uninterpreted" then .ok (.UninterpretedCall (c.table.id a) [] [])
      else if c.table.kind a == "function" then .ok (.FunctionInvocation (c.table.id a) [] [])
      else if c.table.kind a == "constructor" then .ok (.ADT (c.table.id a) [] [])
      else .ok (.Variable a) := by
  have ht : a ≠ "true" := by rintro rfl; simp at h
  have hf : a ≠ "false" := by rintro rfl; simp at h
  have hu : a ≠ "tuple.unit" := by rintro rfl; simp at h
  have hc : a.contains '!' = true := by simp [String.contains_char_eq, h]
  rw [read_atom]
  simp [all_digit_of_bang h, ht, hf, hu, strChars_of_quote h1, h2, h3, roundingMode_of_bang h, hc]

theorem read_var (c : Ctx) (m : Nat) (x : String) (h : VarOk c x) :
    readExpr c (m + 1) (.atom x) = .ok (.Variable x) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  rw [read_bang c m x (by simpa [String.contains_char_eq] using h0) h1 h2 h3]
  simp [h4, h5, h6]

theorem int_sizeOf_pos (i : Int) : 1 ≤ sizeOf i := by
  cases i <;> simp only [Int.ofNat.sizeOf_spec, Int.negSucc.sizeOf_spec] <;> omega

theorem read_num (c : Ctx) (m : Nat) (k : Nat) :
    readExpr c (m + 1) (num k) = .ok (.IntegerLiteral k) := by
  rw [num, read_atom]
  simp only [repr_isEmpty, repr_all_isDigit, toNat!_repr, Bool.not_false, Bool.and_self, ite_true]

theorem read_intLit (c : Ctx) (m : Nat) (i : Int) :
    readExpr c (m + 2) (intLit i) =
      .ok (if 0 ≤ i then .IntegerLiteral i else .UMinus (.IntegerLiteral (-i))) := by
  unfold intLit
  by_cases h : 0 ≤ i
  · simp only [h, ite_true]
    rw [read_num]; congr 2; omega
  · simp only [h, ite_false]
    rw [read_op_neg, read_num]
    show Except.ok (Expr.UMinus _) = _
    congr 3; omega

theorem fracOf_num (a b : Nat) : fracOf (num a) (num b) = some ((a : Int), (b : Int)) := by
  simp only [num, fracOf, repr_isEmpty, repr_all_isDigit, toNat!_repr, Bool.not_false,
    Bool.and_self, ite_true]

theorem fracOf_neg (a b : Nat) :
    fracOf (.expr [.atom "-", num a]) (num b) = some (-(a : Int), (b : Int)) := by
  simp only [num, fracOf, repr_isEmpty, repr_all_isDigit, toNat!_repr, Bool.not_false,
    Bool.and_self, ite_true]

theorem fracOf_intLit (n d : Int) (hd : 0 < d) : fracOf (intLit n) (intLit d) = some (n, d) := by
  have hd' : 0 ≤ d := by omega
  unfold intLit
  by_cases h : 0 ≤ n
  · simp only [h, hd', ite_true]
    rw [fracOf_num, Int.toNat_of_nonneg h, Int.toNat_of_nonneg hd']
  · simp only [h, hd', ite_true, ite_false, fracOf_neg, Int.toNat_of_nonneg hd']
    congr 2; omega

/-- The bits of `x` at the width `w`, the highest first. -/
def bitsOf (x w : Nat) : List Char :=
  (List.range w).reverse.map fun i => if x.testBit i then '1' else '0'

theorem bitsOf_succ (x w : Nat) :
    bitsOf x (w + 1) = (if x.testBit w then '1' else '0') :: bitsOf x w := by
  simp [bitsOf, List.range_succ]

theorem bitsOf_length (x w : Nat) : (bitsOf x w).length = w := by simp [bitsOf]

theorem fold_bits (x : Nat) : ∀ (w : Nat) (acc : Int),
    (bitsOf x w).foldl (fun n b => 2 * n + if b == '1' then 1 else 0) acc =
      acc * 2 ^ w + ((x % 2 ^ w : Nat) : Int)
  | 0, acc => by simp [bitsOf, Nat.mod_one]
  | w + 1, acc => by
    rw [bitsOf_succ, List.foldl_cons, fold_bits x w, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases x.testBit w <;> simp <;> grind

theorem binOf_toList (w : Nat) (v : Int) :
    (binOf w v).toList = '#' :: 'b' :: bitsOf (v % (2 ^ w : Int)).toNat w := by
  simp [binOf, bitsOf]

theorem read_binOf (c : Ctx) (m : Nat) (w : Nat) (v : Int) (h0 : 0 ≤ v) (h1 : v < 2 ^ w) :
    readExpr c (m + 1) (.atom (binOf w v)) = .ok (.BVLiteral true w v) := by
  have hl := binOf_toList w v
  have hd : (binOf w v).all Char.isDigit = false := by
    rw [String.all_bool_eq, hl]; simp
  have ht : binOf w v ≠ "true" := by intro e; have := congrArg String.toList e; simp [hl] at this
  have hf : binOf w v ≠ "false" := by intro e; have := congrArg String.toList e; simp [hl] at this
  have hu : binOf w v ≠ "tuple.unit" := by
    intro e; have := congrArg String.toList e; simp [hl] at this
  have hq : (binOf w v).startsWith "\"" = false := by
    simp [hl]
  have hb : (binOf w v).startsWith "#b" = true := by
    simp [hl]
  have hv : (v % (2 ^ w : Int)).toNat = v.toNat := by rw [Int.emod_eq_of_lt h0 h1]
  have hp : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  have hx : (v.toNat % 2 ^ w : Nat) = v.toNat := Nat.mod_eq_of_lt (by omega)
  rw [read_atom]
  simp only [hd, Bool.and_false, Bool.false_eq_true, ite_false]
  simp only [strChars_of_quote hq, hb, hl, ite_true]
  simp only [List.drop_succ_cons, List.drop_zero, bitsOf_length, fold_bits, hv, hx]
  simp only [ht, hf, hu, beq_iff_eq, ite_false]
  congr 2; omega

/-- The value of a hexadecimal digit, as `hexValue` reads it. -/
def hexVal (d : Char) : Nat :=
  if '0' ≤ d && d ≤ '9' then d.toNat - '0'.toNat
  else if 'a' ≤ d && d ≤ 'f' then d.toNat - 'a'.toNat + 10
  else if 'A' ≤ d && d ≤ 'F' then d.toNat - 'A'.toNat + 10 else 0

theorem hexVal_hexDigit : ∀ d, d < 16 → hexVal (hexDigit d) = d := by decide

/-- The hexadecimal digits of `x` at the width `w`, the highest first. -/
def hexsOf (x w : Nat) : List Char := (List.range w).reverse.map fun i => hexDigit (x / 16 ^ i % 16)

theorem hexsOf_succ (x w : Nat) : hexsOf x (w + 1) = hexDigit (x / 16 ^ w % 16) :: hexsOf x w := by
  simp [hexsOf, List.range_succ]

theorem fold_hexs (x : Nat) : ∀ (w : Nat) (acc : Int),
    (hexsOf x w).foldl (fun n d => 16 * n + (hexVal d : Int)) acc = acc * 16 ^ w + ((x % 16 ^ w : Nat) : Int)
  | 0, acc => by simp [hexsOf, Nat.mod_one]
  | w + 1, acc => by
    rw [hexsOf_succ, List.foldl_cons, fold_hexs x w, Nat.mod_pow_succ,
      hexVal_hexDigit _ (Nat.mod_lt _ (by omega))]
    push_cast
    grind

theorem hex4_toList (k : Nat) : (hex4 k).toList = '#' :: 'x' :: hexsOf k 4 := by
  simp [hex4, hexsOf]

theorem hexValue_eq (ds : List Char) :
    hexValue ds = ds.foldl (fun n d => 16 * n + (hexVal d : Int)) 0 := rfl

theorem read_char (c : Ctx) (m : Nat) (k : Nat) (hk : k < 65536) :
    readExpr c (m + 1) (.expr [.atom "!", .atom (hex4 k), .atom ":char"]) =
      .ok (.CharLiteral k) := by
  have hl := hex4_toList k
  have h6 : (hex4 k).length = 6 := by rw [← String.length_toList, hl]; simp [hexsOf]
  have hx : (hex4 k).startsWith "#x" = true := by simp [hl]
  show readAnnotated c (readExpr c m) (.atom (hex4 k)) ":char" = _
  simp only [readAnnotated, hx, h6, Bool.and_self, ite_true, beq_self_eq_true, hl,
    List.drop_succ_cons, List.drop_zero, hexValue_eq, fold_hexs]
  congr 2
  have : k % 16 ^ 4 = k := Nat.mod_eq_of_lt (by omega)
  omega

theorem binLit_binOf (w : Nat) (v : Int) (h0 : 0 ≤ v) (h1 : v < 2 ^ w) :
    binLit (binOf w v) = some (w, v) := by
  have hl := binOf_toList w v
  have hb : (binOf w v).startsWith "#b" = true := by simp [hl]
  have hv : (v % (2 ^ w : Int)).toNat = v.toNat := by rw [Int.emod_eq_of_lt h0 h1]
  have hp : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  have hx : (v.toNat % 2 ^ w : Nat) = v.toNat := Nat.mod_eq_of_lt (by omega)
  simp only [binLit, hb, ite_true, hl, List.drop_succ_cons, List.drop_zero, bitsOf_length,
    fold_bits, hv, hx]
  congr 2; omega

theorem fp_bits (v : Int) (e m : Nat) (h0 : 0 ≤ v) :
    ((v / 2 ^ (e + m)) * 2 ^ e + v / 2 ^ m % 2 ^ e) * 2 ^ m + v % 2 ^ m = v := by
  have h1 : v / 2 ^ (e + m) = v / 2 ^ m / 2 ^ e := by
    rw [Int.ediv_ediv_of_nonneg (Int.pow_nonneg (by decide)), ← Int.pow_add, Nat.add_comm]
  rw [h1]
  have := Int.ediv_mul_add_emod (v / 2 ^ m) (2 ^ e)
  have := Int.ediv_mul_add_emod v (2 ^ m)
  grind

theorem read_fp (c : Ctx) (m : Nat) (a b d : String) :
    readExpr c (m + 1) (.expr [.atom "fp", .atom a, .atom b, .atom d]) =
      match binLit a, binLit b, binLit d with
      | some (1, b), some (e, x), some (m, y) =>
        pure (.FPLiteral e (m + 1) ((b * 2 ^ e + x) * 2 ^ m + y))
      | _, _, _ => .error "fp" := rfl

theorem strChar_plain (k : Int) (h : 0x20 ≤ k ∧ k ≤ 0x7E ∧ k ≠ 34 ∧ k ≠ 92) :
    strChar k = [Char.ofNat k.toNat] := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [strChar, h1, h2, h3, h4]

theorem toNat_ofNat_small : ∀ n, n < 128 → (Char.ofNat n).toNat = n := by decide

theorem strChars_strLit (cs : List Int) (h : ∀ k ∈ cs, 0x20 ≤ k ∧ k ≤ 0x7E ∧ k ≠ 34 ∧ k ≠ 92) :
    strChars (String.ofList ('"' :: cs.flatMap strChar ++ ['"'])) = some cs := by
  have hf : cs.flatMap strChar = cs.map fun k => Char.ofNat k.toNat := by
    induction cs with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.flatMap_cons, List.map_cons]
      rw [strChar_plain k (h k (by simp)), ih (fun k hk => h k (by simp [hk]))]
      rfl
  rw [hf]
  have hc : ∀ k ∈ cs, (Char.ofNat k.toNat).toNat = k := by
    intro k hk; obtain ⟨h1, h2, _, _⟩ := h k hk
    rw [toNat_ofNat_small _ (by omega)]; omega
  have hL : ∀ L : List Char, (List.drop 1 ('"' :: L ++ ['"'])).dropLast = L := by simp
  have hm : (cs.map fun k => Char.ofNat k.toNat).map (fun ch => (ch.toNat : Int)) = cs := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id cs]
    exact List.map_congr_left (fun k hk => hc k hk)
  have hall : (cs.map fun k => Char.ofNat k.toNat).all
      (fun ch => ch != '"' && ch != '\\' && decide (' ' ≤ ch) && decide (ch ≤ '~')) = true := by
    rw [List.all_eq_true]
    intro ch hch
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hch
    obtain ⟨h1, h2, h3, h4⟩ := h k hk
    have e := hc k hk
    have e2 : (Char.ofNat k.toNat).toNat = k.toNat := toNat_ofNat_small _ (by omega)
    simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro e'; rw [e'] at e2; simp at e2; omega
    · intro e'; rw [e'] at e2; simp at e2; omega
    · rw [Char.le_def, UInt32.le_iff_toNat_le]
      change (' ').toNat ≤ (Char.ofNat k.toNat).toNat
      rw [e2]; simp; omega
    · rw [Char.le_def, UInt32.le_iff_toNat_le]
      change (Char.ofNat k.toNat).toNat ≤ ('~').toNat
      rw [e2]; simp; omega
  have hend : (String.ofList ('"' :: (cs.map fun k => Char.ofNat k.toNat) ++ ['"'])).endsWith
      "\"" = true := by
    rw [String.endsWith_eq_endsWith_toSlice]
    exact String.Slice.endsWith_string_iff.mpr (by simp)
  have hq : "\"".length = 1 := rfl
  simp only [strChars, String.toList_ofList, hL, hall, hm, hend]
  simp [hq]; omega

/-- The reading of a parameter of a lambda or a quantifier, as `readExpr` reads it. -/
def paramF (c : Ctx) (n : Nat) : Sexp → Except String Param
  | .expr [.atom x, sort] =>
    match readSortTy c [] 100 sort, sort with
    | some t, _ => pure (Param.Param x t)
    | none, .expr (.atom "!" :: _) => .error s!"the refined parameter {x}"
    | none, _ =>
      if refinedIn 100 sort then .error s!"the refined parameter {x}"
      else do pure (Param.Param x (kindTy c.elem (← kindOfSort c n sort)))
  | _ => .error "a parameter"

theorem read_lambda (c : Ctx) (m : Nat) (ps : List Sexp) (b : Sexp) :
    readExpr c (m + 1) (.expr [.atom "lambda", .expr ps, b]) =
      (do let ps ← ps.mapM (paramF c m); pure (.Lambda ps (← readExpr c m b))) := rfl

theorem read_forall (c : Ctx) (m : Nat) (ps : List Sexp) (b : Sexp) :
    readExpr c (m + 1) (.expr [.atom "forall", .expr ps, b]) =
      (do let ps ← ps.mapM (paramF c m); pure (.Forall ps (← readExpr c m b))) := rfl

theorem paramF_ok (c : Ctx) (n : Nat) (x : String) (s : Sexp) (t : Ty)
    (h : readSortTy c [] 100 s = some t) : paramF c n (.expr [.atom x, s]) = .ok (.Param x t) := by
  simp only [paramF, h]; rfl

theorem read_params (N : Names) (c : Ctx) (n : Nat) : ∀ (ps : List Param) (ss : List Sexp),
    ParamsOk N c ps → printSorteds N ps = some ss → ss.mapM (paramF c n) = .ok ps
  | [], ss, _, hp => by simp [printSorteds] at hp; subst hp; rfl
  | .Param x t :: ps, ss, hok, hp => by
    rcases ht : printTy N t with _ | st <;> rcases hss : printSorteds N ps with _ | ss' <;>
      simp [printSorteds, printSorted, ht, hss] at hp
    subst hp
    simp only [ParamsOk] at hok
    obtain ⟨⟨s', hs', hr⟩, hok⟩ := hok
    rw [ht] at hs'; cases hs'
    rw [List.mapM_cons, paramF_ok c n x _ t hr, read_params N c n ps ss' hok hss]
    rfl

theorem read_of_sym {c : Ctx} {m : Nat} {s : Sexp} {r : Except String Expr}
    (h : readSym c (readExpr c m) s = some r) : readExpr c (m + 1) s = r := by
  show (match readSym c (readExpr c m) s with | some r => r | none => _) = r
  rw [h]

theorem isSym_ne {k : String} (h : isSym k = true) (t : String) (ht : '!' ∉ t.toList) : k ≠ t := by
  rintro rfl
  simp [isSym] at h
  exact ht h.1

theorem readSym_call (c : Ctx) (rd : Sexp → Except String Expr) (k : String) (args : List Sexp)
    (h : isSym k = true) : readSym c rd (.expr (.atom k :: args)) = some (readCall c rd k args) := by
  have := isSym_ne h "as" (by simp)
  simp [readSym, h, this]

theorem readSym_keyed (c : Ctx) (rd : Sexp → Except String Expr) (k : String) (ts args : List Sexp)
    (h : isSym k = true) :
    readSym c rd (.expr (.expr [.atom "as", .atom k, .expr ts] :: args)) =
      some (readKeyed c rd k ts args) := by
  simp [readSym, h]

theorem readSym_keyed0 (c : Ctx) (rd : Sexp → Except String Expr) (k : String) (t : Sexp)
    (ts : List Sexp) (h : isSym k = true) :
    readSym c rd (.expr [.atom "as", .atom k, .expr (t :: ts)]) = some (readKeyed0 c k t ts) := by
  simp [readSym, h]

theorem tys_read (N : Names) (c : Ctx) : ∀ (tps : List Ty) (ss : List Sexp),
    (∀ t ∈ tps, TyArgOk N c t) → printTys N tps = some ss → ss.map (tyOf c) = tps
  | [], ss, _, hp => by simp [printTys] at hp; subst hp; rfl
  | t :: tps, ss, hok, hp => by
    rcases ht : printTy N t with _ | st <;> rcases hss : printTys N tps with _ | ss' <;>
      simp [printTys, ht, hss] at hp
    subst hp
    obtain ⟨s', hs', hr⟩ := hok t (by simp)
    rw [ht] at hs'; cases hs'
    simp only [List.map_cons, hr, tys_read N c tps ss' (fun t ht => hok t (by simp [ht])) hss]

theorem printExprs_nil {N : Names} {es : List Expr} (h : printExprs N es = some []) : es = [] := by
  cases es with
  | nil => rfl
  | cons e es =>
    rcases h1 : printExpr N e with _ | s <;> rcases h2 : printExprs N es with _ | ss <;>
      simp [printExprs, h1, h2] at h

theorem bang_of_sym {k : String} (h : isSym k = true) : '!' ∈ k.toList := by
  simp [isSym] at h; exact h.1

theorem read_ite (c : Ctx) (m : Nat) (i a b : Sexp) :
    readExpr c (m + 1) (.expr [.atom "ite", i, a, b]) =
      readIte (readExpr c m) (.expr [.atom "ite", i, a, b]) i a b := rfl

theorem readIte_plain (rd : Sexp → Except String Expr) (e i a b : Sexp)
    (h1 : ∀ x, i = .expr [.atom "fp.isNaN", x] → fpToBVOf x e = none)
    (h2 : ∀ x z, i = .expr [.atom "bvslt", x, .atom z] → signedToIntOf x z a b = false) :
    readIte rd e i a b = (do pure (Inox.Input.mkIte (← rd i) (← rd a) (← rd b))) := by
  unfold readIte
  split
  · rw [h1 _ rfl]
  · rw [h2 _ _ rfl]; rfl
  · rfl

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
  | .Minus a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.Minus.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_minus, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsub, ia, ib]; simp only [readBack, *]; rfl)
  | .UMinus a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.UMinus.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    have ia := read_print N c a sa m hok hsa (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_neg, ia]; simp only [readBack, *]; rfl) | (rw [read_op_bvneg, ia]; simp only [readBack, *]; rfl)
  | .Division a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.Division.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2.1 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_slash, readDivision_none (hok.2.2 _ _ hsa hsb), ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_div, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsdiv, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvudiv, ia, ib]; simp only [readBack, *]; rfl)
  | .Remainder a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.Remainder.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_mod, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsrem, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvurem, ia, ib]; simp only [readBack, *]; rfl)
  | .Modulo a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.Modulo.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_mod, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsmod, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvurem, ia, ib]; simp only [readBack, *]; rfl)
  | .LessThan a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.LessThan.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_lt, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvslt, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvult, ia, ib]; simp only [readBack, *]; rfl)
  | .GreaterThan a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.GreaterThan.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_gt, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsgt, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvugt, ia, ib]; simp only [readBack, *]; rfl)
  | .LessEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.LessEquals.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_le, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsle, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvule, ia, ib]; simp only [readBack, *]; rfl)
  | .GreaterEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    simp only [Expr.GreaterEquals.sizeOf_spec] at hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsa, hsb] at hp
    have ia := read_print N c a sa m hok.1 hsa (by omega)
    have ib := read_print N c b sb m hok.2 hsb (by omega)
    rw [Option.bind_eq_some_iff] at hp
    obtain ⟨h, hh, hp⟩ := hp
    simp only [Option.some.injEq] at hp; subst hp
    simp only [arith] at hh
    split at hh <;> simp at hh <;> subst hh <;> first | (rw [read_op_ge, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvsge, ia, ib]; simp only [readBack, *]; rfl) | (rw [read_op_bvuge, ia, ib]; simp only [readBack, *]; rfl)
  | .Assume a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Assume.sizeOf_spec] at hn
    rw [read_assume, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .PropAssume a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.PropAssume.sizeOf_spec] at hn
    rw [read_assume, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .Equals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Equals.sizeOf_spec] at hn
    rw [read_eq, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .PropEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.PropEquals.sizeOf_spec] at hn
    rw [read_eq, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .ExtEquals a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.ExtEquals.sizeOf_spec] at hn
    rw [read_eq, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .Implies a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Implies.sizeOf_spec] at hn
    rw [read_implies, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .PropImplies a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.PropImplies.sizeOf_spec] at hn
    rw [read_implies, read_print N c a sa m hok.1 hsa (by omega), read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .Not a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Not.sizeOf_spec] at hn
    rw [read_not, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .PropNot a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.PropNot.sizeOf_spec] at hn
    rw [read_not, read_print N c a sa m hok hsa (by omega)]
    rfl
  | .And es, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printExprs N es with _ | ss <;> simp [printExpr, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.And.sizeOf_spec] at hn
    rw [read_and, read_prints N c es ss m hok hss (by omega)]
    rfl
  | .PropAnd es, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printExprs N es with _ | ss <;> simp [printExpr, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.PropAnd.sizeOf_spec] at hn
    rw [read_and, read_prints N c es ss m hok hss (by omega)]
    rfl
  | .Or es, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printExprs N es with _ | ss <;> simp [printExpr, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Or.sizeOf_spec] at hn
    rw [read_or, read_prints N c es ss m hok hss (by omega)]
    rfl
  | .PropOr es, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printExprs N es with _ | ss <;> simp [printExpr, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.PropOr.sizeOf_spec] at hn
    rw [read_or, read_prints N c es ss m hok hss (by omega)]
    rfl
  | .Error, s, n, _, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_error]; rfl
  | .BVNarrowingCast a w, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.BVNarrowingCast.sizeOf_spec] at hn
    rw [num, num, repr_zero, read_extract, numeral_repr]
    simp only
    rw [read_print N c a sa m hok.1 hsa (by omega)]
    show Except.ok (Expr.BVNarrowingCast _ _) = _
    simp only [readBack]
    congr 2; omega
  | .IntToBV w sg a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.IntToBV.sizeOf_spec] at hn
    have hw : ((w.toNat : Nat) : Int) = w := by omega
    cases sg
    · have h1 : sizeOf false = 1 := rfl
      obtain ⟨m', rfl⟩ := fuel_succ (show 0 < m by omega)
      simp only [Bool.false_eq_true, ite_false]
      rw [read_unsigned, num, read_int2bv, numeral_repr]
      simp only
      rw [read_print N c a sa m' hok.1 hsa (by omega), hw]
      rfl
    · simp only [ite_true]
      rw [num, read_int2bv, numeral_repr]
      simp only
      rw [read_print N c a sa m hok.1 hsa (by omega), hw]
      rfl
  | .FPFromBinary ne ns a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsa : printExpr N a with _ | sa <;> simp [printExpr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPFromBinary.sizeOf_spec] at hn
    rw [num, num, read_to_fp1, numeral_repr, numeral_repr]
    simp only
    rw [read_print N c a sa m hok.1 hsa (by omega), Int.toNat_of_nonneg hok.2.1,
      Int.toNat_of_nonneg hok.2.2]
    rfl
  | .FPCast ne ns r a, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsr : printExpr N r with _ | sr <;> rcases hsa : printExpr N a with _ | sa <;>
      simp [printExpr, hsr, hsa] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.FPCast.sizeOf_spec] at hn
    have ir := read_print N c r sr m hok.1 hsr (by omega)
    have ia := read_print N c a sa m hok.2.1 hsa (by omega)
    split
    · rw [num, num, read_to_fp_unsigned, numeral_repr, numeral_repr]
      simp only
      rw [ir, ia, Int.toNat_of_nonneg hok.2.2.1, Int.toNat_of_nonneg hok.2.2.2]
      rfl
    · rw [num, num, read_to_fp2, numeral_repr, numeral_repr]
      simp only
      rw [ir, ia, Int.toNat_of_nonneg hok.2.2.1, Int.toNat_of_nonneg hok.2.2.2]
      rfl
  | .Tuple es, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printExprs N es with _ | ss <;> simp [printExpr, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Tuple.sizeOf_spec] at hn
    rw [read_tuple, read_prints N c es ss m hok hss (by omega)]
    rfl
  | .TupleSelect t i, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hst : printExpr N t with _ | st <;> simp [printExpr, hst] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.TupleSelect.sizeOf_spec] at hn
    rw [num, read_tuple_select, toNat!_repr, read_print N c t st m hok.1 hst (by omega)]
    show Except.ok (Expr.TupleSelect _ _) = _
    simp only [readBack]
    congr 2; omega
  | .IsConstructor e k, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hse : printExpr N e with _ | se <;> simp [printExpr, hse] at hp
    simp only [ExprOk] at hok
    simp only [Expr.IsConstructor.sizeOf_spec] at hn
    have ie := read_print N c e se m hok.1 hse (by omega)
    split at hp <;> (simp at hp; subst hp)
    · rw [keyed, appOrAtom.eq_2 _ _ (by simp), read_is_keyed, ie, hok.2]; rfl
    · rw [read_is, ie, hok.2]; rfl
  | .Application f as, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsf : printExpr N f with _ | sf <;> rcases hss : printExprs N as with _ | ss <;>
      simp [printExpr, hsf, hss] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Application.sizeOf_spec] at hn
    rw [read_app, read_print N c f sf m hok.1 hsf (by omega),
      read_prints N c as ss m hok.2 hss (by omega)]
    rfl
  | .Let x v b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsv : printExpr N v with _ | sv <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hsv, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Let.sizeOf_spec] at hn
    rw [read_let, hok.2.2 sb hsb]
    simp only
    rw [read_print N c v sv m hok.1 hsv (by omega), read_print N c b sb m hok.2.1 hsb (by omega)]
    rfl
  | .Variable x, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_var c m x hok]; rfl
  | .BooleanLiteral b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    cases b <;> (rw [read_atom]; simp [String.all_bool_eq, readBack])
  | .UnitLiteral, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_atom]; simp [String.all_bool_eq, readBack]
  | .RoundNearestTiesToEven, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_atom]; simp [String.all_bool_eq, readBack, strChars, roundingMode]
  | .RoundNearestTiesToAway, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_atom]; simp [String.all_bool_eq, readBack, strChars, roundingMode]
  | .RoundTowardPositive, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_atom]; simp [String.all_bool_eq, readBack, strChars, roundingMode]
  | .RoundTowardNegative, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_atom]; simp [String.all_bool_eq, readBack, strChars, roundingMode]
  | .RoundTowardZero, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    rw [read_atom]; simp [String.all_bool_eq, readBack, strChars, roundingMode]
  | .IntegerLiteral i, s, n, hok, hp, hn => by
    simp [printExpr] at hp; subst hp
    have := int_sizeOf_pos i
    simp only [Expr.IntegerLiteral.sizeOf_spec] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [read_intLit]
    simp only [readBack]
  | .FractionLiteral p q, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    simp only [ExprOk] at hok
    rw [read_op_slash, readDivision, fracOf_intLit p q hok]
    rfl
  | .BVLiteral sg w v, s, n, hok, hp, hn => by
    simp [printExpr] at hp; subst hp
    simp only [ExprOk] at hok
    obtain ⟨hw, h0, h1⟩ := hok
    have hw' : ((w.toNat : Nat) : Int) = w := by omega
    simp only [Expr.BVLiteral.sizeOf_spec] at hn
    have := int_sizeOf_pos w
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    cases sg
    · simp only [bvLit, Bool.false_eq_true, ite_false, bitsLit]
      rw [read_unsigned, read_binOf c m w.toNat v h0 h1, hw']
      rfl
    · simp only [bvLit, ite_true, bitsLit]
      rw [read_binOf c (m + 1) w.toNat v h0 h1, hw']
      rfl
  | .CharLiteral k, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp [printExpr] at hp; subst hp
    simp only [ExprOk] at hok
    rw [read_char c m k.toNat (by omega)]
    show Except.ok (Expr.CharLiteral _) = _
    simp only [readBack]
    congr 2; omega
  | .FPLiteral e sg v, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [printExpr, Option.some.injEq] at hp; subst hp
    simp only [ExprOk] at hok
    obtain ⟨he, hs, h0, h1⟩ := hok
    have hp2 : ∀ k : Nat, (0 : Int) < 2 ^ k := fun k => Int.pow_pos (by decide)
    have hsplit : e.toNat + sg.toNat = (e.toNat + (sg - 1).toNat) + 1 := by omega
    rw [hsplit, Int.pow_succ] at h1
    simp only [bitsLit]
    rw [read_fp, binLit_binOf 1 _ (Int.ediv_nonneg h0 (Int.le_of_lt (hp2 _)))
        (by rw [Int.ediv_lt_iff_lt_mul (hp2 _)]; simpa [Int.mul_comm] using h1),
      binLit_binOf _ _ (Int.emod_nonneg _ (by have := hp2 e.toNat; omega))
        (Int.emod_lt_of_pos _ (hp2 _)),
      binLit_binOf _ _ (Int.emod_nonneg _ (by have := hp2 (sg - 1).toNat; omega))
        (Int.emod_lt_of_pos _ (hp2 _))]
    simp only
    rw [fp_bits v e.toNat (sg - 1).toNat h0]
    show Except.ok (Expr.FPLiteral _ _ _) = _
    simp only [readBack]
    congr 2 <;> omega
  | .StringLiteral cs, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [printExpr, Option.some.injEq] at hp; subst hp
    simp only [ExprOk] at hok
    have hl : (String.ofList ('"' :: cs.flatMap strChar ++ ['"'])).toList =
        '"' :: (cs.flatMap strChar ++ ['"']) := by simp
    have hd : (String.ofList ('"' :: cs.flatMap strChar ++ ['"'])).all Char.isDigit = false := by
      rw [String.all_bool_eq, hl]; simp
    have hne : ∀ t : String, '"' ∉ t.toList →
        String.ofList ('"' :: cs.flatMap strChar ++ ['"']) ≠ t := by
      intro t ht e; rw [← e, hl] at ht; simp at ht
    rw [strLit, read_atom]
    simp only [hd, Bool.and_false, Bool.false_eq_true, ite_false]
    rw [if_neg (by simpa using hne "true" (by simp)), if_neg (by simpa using hne "false" (by simp)),
      if_neg (by simpa using hne "tuple.unit" (by simp)), strChars_strLit cs hok]
    rfl
  | .Lambda ps b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printSorteds N ps with _ | ss <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hss, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Lambda.sizeOf_spec] at hn
    rw [read_lambda, read_params N c m ps ss hok.1 hss, read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .Forall ps b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hss : printSorteds N ps with _ | ss <;> rcases hsb : printExpr N b with _ | sb <;>
      simp [printExpr, hss, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    simp only [Expr.Forall.sizeOf_spec] at hn
    rw [read_forall, read_params N c m ps ss hok.1 hss, read_print N c b sb m hok.2 hsb (by omega)]
    rfl
  | .FunctionInvocation f tps args, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    obtain ⟨⟨hsym, hq, hb, hx, hkind, hid⟩, hargs, htps⟩ := hok
    simp only [Expr.FunctionInvocation.sizeOf_spec] at hn
    rcases hss : printExprs N args with _ | ss <;> simp [printExpr, hss] at hp
    have ia := read_prints N c args ss m hargs hss (by omega)
    have hu : c.table.kind (N.fn f) ≠ "uninterpreted" := by rw [hkind]; decide
    cases tps with
    | nil =>
      simp only [Option.some.injEq] at hp; subst hp
      cases ss with
      | nil =>
        have := printExprs_nil hss; subst this
        rw [appOrAtom, read_bang c m _ (bang_of_sym hsym) hq hb hx]
        simp [hu, hkind, hid, readBack, readBacks]
      | cons s0 ss =>
        rw [appOrAtom.eq_2 _ _ (by simp), read_of_sym (readSym_call c _ _ _ hsym), readCall]
        simp only [hkind, beq_self_eq_true, ite_true, ia, hid]
        rfl
    | cons t ts =>
      rcases htt : printTys N (t :: ts) with _ | sts <;> simp [htt] at hp
      subst hp
      have hty := tys_read N c (t :: ts) sts htps htt
      cases ss with
      | nil =>
        have := printExprs_nil hss; subst this
        cases sts with
        | nil => simp at hty
        | cons st sts =>
          rw [keyed, appOrAtom, read_of_sym (readSym_keyed0 c _ _ _ _ hsym), readKeyed0]
          simp only [hkind, hu, beq_self_eq_true, ite_true, hid, hty]
          rfl
      | cons s0 ss =>
        rw [keyed, appOrAtom.eq_2 _ _ (by simp), read_of_sym (readSym_keyed c _ _ _ _ hsym), readKeyed]
        simp only [ia, hkind, hid, hty]
        rfl
  | .UninterpretedCall u tps args, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    obtain ⟨⟨hsym, hq, hb, hx, hkind, hid⟩, hargs, hpoly, htps⟩ := hok
    simp only [Expr.UninterpretedCall.sizeOf_spec] at hn
    rcases hss : printExprs N args with _ | ss <;> simp [printExpr, hss] at hp
    have ia := read_prints N c args ss m hargs hss (by omega)
    have hf : c.table.kind (N.unint u tps) ≠ "function" := by rw [hkind]; decide
    have hc : c.table.kind (N.unint u tps) ≠ "constructor" := by rw [hkind]; decide
    cases tps with
    | nil =>
      simp only [hpoly rfl, Bool.false_eq_true, ite_false, Option.some.injEq] at hp; subst hp
      cases ss with
      | nil =>
        have := printExprs_nil hss; subst this
        rw [appOrAtom, read_bang c m _ (bang_of_sym hsym) hq hb hx]
        simp [hkind, hid, readBack, readBacks]
      | cons s0 ss =>
        rw [appOrAtom.eq_2 _ _ (by simp), read_of_sym (readSym_call c _ _ _ hsym), readCall]
        simp only [hkind, hf, beq_self_eq_true, ite_true, ite_false, ia, hid, beq_iff_eq]
        rfl
    | cons t ts =>
      rcases htt : printTys N (t :: ts) with _ | sts <;> simp [htt] at hp
      subst hp
      have hty := tys_read N c (t :: ts) sts htps htt
      cases ss with
      | nil =>
        have := printExprs_nil hss; subst this
        cases sts with
        | nil => simp at hty
        | cons st sts =>
          rw [keyed, appOrAtom, read_of_sym (readSym_keyed0 c _ _ _ _ hsym), readKeyed0]
          simp only [hkind, hf, hc, beq_self_eq_true, beq_iff_eq, ite_true, ite_false, hid, hty]
          rfl
      | cons s0 ss =>
        rw [keyed, appOrAtom.eq_2 _ _ (by simp), read_of_sym (readSym_keyed c _ _ _ _ hsym),
          readKeyed]
        simp only [ia, hkind, hid, hty]
        rfl
  | .ADT k tps es, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    obtain ⟨⟨hsym, hq, hb, hx, hkind, hid⟩, hargs, htps⟩ := hok
    simp only [Expr.ADT.sizeOf_spec] at hn
    rcases hss : printExprs N es with _ | ss <;> simp [printExpr, hss] at hp
    have ia := read_prints N c es ss m hargs hss (by omega)
    have hf : c.table.kind (N.ctor k) ≠ "function" := by rw [hkind]; decide
    have hu : c.table.kind (N.ctor k) ≠ "uninterpreted" := by rw [hkind]; decide
    cases tps with
    | nil =>
      simp only [Option.some.injEq] at hp; subst hp
      cases ss with
      | nil =>
        have := printExprs_nil hss; subst this
        rw [appOrAtom, read_bang c m _ (bang_of_sym hsym) hq hb hx]
        simp [hkind, hid, hf, hu, readBack, readBacks]
      | cons s0 ss =>
        rw [appOrAtom.eq_2 _ _ (by simp), read_of_sym (readSym_call c _ _ _ hsym), readCall]
        simp only [hkind, hf, hu, beq_self_eq_true, ite_true, ite_false, ia, hid, beq_iff_eq]
        rfl
    | cons t ts =>
      rcases htt : printTys N (t :: ts) with _ | sts <;> simp [htt] at hp
      subst hp
      have hty := tys_read N c (t :: ts) sts htps htt
      cases ss with
      | nil =>
        have := printExprs_nil hss; subst this
        rw [keyed, appOrAtom, read_of_sym (readSym_keyed0 c _ _ _ _ hsym), readKeyed0]
        simp only [hkind, beq_self_eq_true, ite_true, hid, hty]
        rfl
      | cons s0 ss =>
        rw [keyed, appOrAtom.eq_2 _ _ (by simp), read_of_sym (readSym_keyed c _ _ _ _ hsym),
          readKeyed]
        simp only [ia, hkind, hid, List.drop_succ_cons, List.drop_zero, hty]
        rfl
  | .ADTSelector e sel, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    simp only [ExprOk] at hok
    obtain ⟨hok, ⟨hsym, hq, hb, hx, hkind, hid⟩, hfield, hsort⟩ := hok
    simp only [Expr.ADTSelector.sizeOf_spec] at hn
    rcases hse : printExpr N e with _ | se <;> simp [printExpr, hse] at hp
    have ie := read_print N c e se m hok hse (by omega)
    have hf : c.table.kind (N.sel sel) ≠ "function" := by rw [hkind]; decide
    have hu : c.table.kind (N.sel sel) ≠ "uninterpreted" := by rw [hkind]; decide
    have hc : c.table.kind (N.sel sel) ≠ "constructor" := by rw [hkind]; decide
    split at hp <;> (simp only [Option.some.injEq] at hp; subst hp)
    · rename_i st ts' t ts heq
      obtain ⟨xs, hxs⟩ := hsort _ _ heq (by simp)
      rw [keyed, appOrAtom.eq_2 _ _ (by simp), hxs, read_of_sym (readSym_keyed c _ _ _ _ hsym),
        readKeyed]
      simp only [List.mapM_cons, List.mapM_nil, ie, hkind, hfield]
      rfl
    · rw [read_of_sym (readSym_call c _ _ _ hsym), readCall]
      simp only [hkind, hf, hu, hc, beq_self_eq_true, ite_true, ite_false, beq_iff_eq,
        List.mapM_cons, List.mapM_nil, ie, hfield]
      rfl
  | .IfExpr i a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsi : printExpr N i with _ | si <;> rcases hsa : printExpr N a with _ | sa <;>
      rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsi, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    obtain ⟨hi, ha, hb, hc⟩ := hok
    obtain ⟨hc1, hc2⟩ := hc si sa sb hsi hsa hsb
    simp only [Expr.IfExpr.sizeOf_spec] at hn
    rw [read_ite, readIte_plain _ _ _ _ _ (fun x hx => hc1 x hx) (fun x z hx => hc2 x z hx),
      read_print N c i si m hi hsi (by omega), read_print N c a sa m ha hsa (by omega),
      read_print N c b sb m hb hsb (by omega)]
    rfl
  | .PropIf i a b, s, n, hok, hp, hn => by
    obtain ⟨m, rfl⟩ := fuel_succ hn
    rcases hsi : printExpr N i with _ | si <;> rcases hsa : printExpr N a with _ | sa <;>
      rcases hsb : printExpr N b with _ | sb <;> simp [printExpr, hsi, hsa, hsb] at hp
    subst hp
    simp only [ExprOk] at hok
    obtain ⟨hi, ha, hb, hc⟩ := hok
    obtain ⟨hc1, hc2⟩ := hc si sa sb hsi hsa hsb
    simp only [Expr.PropIf.sizeOf_spec] at hn
    rw [read_ite, readIte_plain _ _ _ _ _ (fun x hx => hc1 x hx) (fun x z hx => hc2 x z hx),
      read_print N c i si m hi hsi (by omega), read_print N c a sa m ha hsa (by omega),
      read_print N c b sb m hb hsb (by omega)]
    rfl
  | _, _, _, _, _, _ => sorry

theorem read_prints (N : Names) (c : Ctx) : ∀ (es : List Expr) (ss : List Sexp) (n : Nat),
    ExprsOk N c es → printExprs N es = some ss → sizeOf es < n + 1 →
    ss.mapM (readExpr c n) = .ok (readBacks N c es)
  | [], ss, n, _, hp, _ => by
    simp [printExprs] at hp; subst hp; rfl
  | e :: es, ss, n, hok, hp, hn => by
    rcases hs : printExpr N e with _ | s <;> rcases hss : printExprs N es with _ | ss' <;>
      simp [printExprs, hs, hss] at hp
    subst hp
    simp only [ExprsOk] at hok
    simp only [List.cons.sizeOf_spec] at hn
    rw [List.mapM_cons, read_print N c e s n hok.1 hs (by omega),
      read_prints N c es ss' n hok.2 hss (by omega)]
    rfl
end

end Inox.InputPrint
