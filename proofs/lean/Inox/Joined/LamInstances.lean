/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Admissible
import Inox.Joined.PerCheck
import Inox.Joined.Read
import Inox.Joined.ScopedTyping
import Inox.Joined.TypeOfBridge

/-!
# The instances of the functions that a lambda calls

The type check of the body of a lambda reads the types of the functions that it calls at their
type arguments. `lamGt` computes these instances, and those that their bodies call, and they are
as Inox checks them (`lamGt_ok`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- `instances-ok`, with the type check of `tcE` and the comparisons of types of `ebeq`. -/
def gtOkB : Program → List Instance → List Instance → Bool
  | .Program fs cs ss _ _ _, gt, insts => insts.all fun
    | .Instance g tps ts u => match lookup_fun fs g with
      | .Ok (.FunDef _ tparams ids pts r body) =>
        ids_fit_exactly ids ts &&
        ebeqs (erase_all ts) (erase_all (subst_types (zip_params tparams tps) pts)) &&
        ebeq (erase u) (erase (subst_type (zip_params tparams tps) r)) &&
        match tcE cs ss (instL gt) (ctxL (zip_params tparams tps)) (ctxL (zip_params ids ts))
            body with
        | some T => ebeq T (erase u)
        | none => false
      | _ => false

theorem instances_ok_of_gtOkB {P : Program} {gt : List Instance} :
    ∀ {insts : List Instance}, gtOkB P gt insts = true → instances_ok P gt insts = true
  | [], _ => by simp [instances_ok]
  | .Instance g tps ts u :: rest, h => by
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
    simp only [gtOkB, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := instances_ok_of_gtOkB (P := .Program fs cs ss is eqs x) (gt := gt)
      (insts := rest) (by simpa [gtOkB] using h2)
    simp only [instances_ok, ih, Bool.and_true]
    split at h1
    · rename_i nm tparams ids pts r body hl
      simp only [hl]
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨hf, he⟩, hr⟩, ht⟩ := h1
      rw [type_of_eq _ _ _ _ _ _ gt _ body (Nat.lt_succ_self _)]
      split at ht
      · rename_i T hT
        rw [hT, ebeq_sound ht, ebeqs_sound he, ebeq_sound hr]
        simp [hf, is_type]
      · cases ht
    · cases h1

mutual
/-- The calls of functions, at their type arguments with those of `σ` substituted, in the forms
of `e` that `tcE` reads, invariants of the sorts of constructed data values included. -/
def tcCallsE (cs : List Constructor) (ss : List ADTSort) (σ : List (Id × Ty)) (e : Expr) : List (Id × List Ty) :=
  match e with
  | .Let _ v b | .Assume v b => tcCallsE cs ss σ v ++ tcCallsE cs ss σ b
  | .PropAssume _ b => tcCallsE cs ss σ b
  | .And es | .Or es => tcCallsL cs ss σ es
  | .IfExpr c t f => tcCallsE cs ss σ c ++ tcCallsE cs ss σ t ++ tcCallsE cs ss σ f
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b | .Equals a b
  | .Implies a b | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b => tcCallsE cs ss σ a ++ tcCallsE cs ss σ b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => tcCallsE cs ss σ a ++ tcCallsE cs ss σ b ++ tcCallsE cs ss σ c
  | .FPFMA a b c d => tcCallsE cs ss σ a ++ tcCallsE cs ss σ b ++ tcCallsE cs ss σ c ++ tcCallsE cs ss σ d
  | .UMinus a | .Not a | .TupleSelect a _ | .IsConstructor a _ | .StringLength a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a | .ADTSelector a _ => tcCallsE cs ss σ a
  | .Tuple es | .FiniteSet es _ => tcCallsL cs ss σ es
  | .FiniteBag ps _ => tcCallsP cs ss σ ps
  | .FiniteMap ps d _ _ => tcCallsP cs ss σ ps ++ tcCallsE cs ss σ d
  | .ADT c tps args =>
    let inv := match ctorSortP cs c with
      | some s => match lookup_sort ss s with
        | .Ok (.Sort _ _ (some g) _) => [(g, erase_all (tps.map (esubst fun x => σ.lookup x)))]
        | _ => []
      | none => []
    inv ++ tcCallsL cs ss σ args
  | .Lambda _ b => tcCallsE cs ss σ b
  | .Application f args => tcCallsE cs ss σ f ++ tcCallsL cs ss σ args
  | .FunctionInvocation g tps args =>
    (g, erase_all (tps.map (esubst fun x => σ.lookup x))) :: tcCallsL cs ss σ args
  | _ => []
/-- `tcCallsE` of each expression. -/
def tcCallsL (cs : List Constructor) (ss : List ADTSort) (σ : List (Id × Ty)) (es : List Expr) : List (Id × List Ty) :=
  match es with
  | [] => []
  | e :: rest => tcCallsE cs ss σ e ++ tcCallsL cs ss σ rest
/-- `tcCallsE` of each expression of each pair. -/
def tcCallsP (cs : List Constructor) (ss : List ADTSort) (σ : List (Id × Ty)) (es : List ExprPair) : List (Id × List Ty) :=
  match es with
  | [] => []
  | .ExprPair a b :: rest => tcCallsE cs ss σ a ++ tcCallsE cs ss σ b ++ tcCallsP cs ss σ rest
end

/-- The instance of the function `g` at the type arguments `tps`, from its declared types, as
`instances-ok` takes them (`esubst`). -/
def tcInstOf (fs : List FunDef) (g : Id) (tps : List Ty) : Option ((Id × List Ty × List Ty × Ty) × Expr × List (Id × Ty)) :=
  match lookup_fun fs g with
  | .Ok (.FunDef _ tparams _ pts r body) =>
    let σ := tparams.zip tps
    let s := esubst fun x => σ.lookup x
    some ((g, tps, pts.map s, s r), body, σ)
  | _ => none

/-- `k` rounds of adding the instances of the calls of the bodies of the instances. -/
def tcInstIter (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) : Nat → List (Id × List Ty × List Ty × Ty) → List (Id × List Ty) →
    List (Id × List Ty × List Ty × Ty)
  | 0, GT, _ => GT
  | k + 1, GT, todo =>
    let new := todo.filter fun (g, tps) => !GT.any fun q => q.1 == g && Inox.Lowered.tysEqB q.2.1 tps
    let insts := new.filterMap fun (g, tps) => tcInstOf fs g tps
    if insts.isEmpty then GT
    else tcInstIter fs cs ss k (GT ++ insts.map (·.1))
      (insts.flatMap fun (_, body, σ) => tcCallsE cs ss σ body)

/-- The instances of `GT` are of functions of the program at their declared types, and have bodies
that type check at their result types. -/
def tcGtCheck (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty)) : Bool :=
  GT.all fun q => match lookup_fun fs q.1 with
    | .Ok (.FunDef _ tparams ids pts r body) =>
      let s := esubst fun x => (tparams.zip q.2.1).lookup x
      ids.length == q.2.2.1.length && etysEq q.2.2.1 (pts.map s) && etyEq q.2.2.2 (s r) &&
        match tcE cs ss GT (tparams.zip q.2.1)
          (ids.zip q.2.2.1) body with
        | some U => ebeq U (erase q.2.2.2)
        | none => false
    | _ => false

theorem tcGtCheck_ok {R : InputRead} {GT : List (Id × List Ty × List Ty × Ty)}
    (h : tcGtCheck R.funs R.ctors R.sorts GT = true) : GTOk R.program GT := by
  intro q hq
  have := List.all_eq_true.mp h q hq
  split at this
  rotate_left
  · cases this
  rename_i nm tparams ids pts r body hl
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨hlen, hts⟩, hu⟩, hty⟩ := this
  refine ⟨nm, tparams, ids, pts, r, body, hl, hlen, ⟨ebeqs_sound hts, ebeq_sound hu⟩, ?_⟩
  split at hty
  · rename_i U hU
    rw [ebeq_sound hty] at hU
    exact hU
  · cases hty

/-- The instances that the body `b` of a lambda calls, if their bodies type check. -/
def gtOf (fs : List FunDef) (cs : List Constructor)
    (ss : List ADTSort) (b : Expr) : List (Id × List Ty × List Ty × Ty) :=
  let GT := tcInstIter fs cs ss (fs.length * 4 + 8) [] (tcCallsE cs ss [] b)
  if tcGtCheck fs cs ss GT then GT else []

theorem gtOf_ok (R : InputRead) (b : Expr) :
    GTOk R.program (gtOf R.funs R.ctors R.sorts b) := by
  unfold gtOf
  dsimp only
  split
  · rename_i h; exact tcGtCheck_ok h
  · exact gtOk_nil

/-- The instances of the functions that the body `b` of a lambda calls, if `gtOkB` accepts them. -/
def lamGt (R : InputRead) (b : Expr) : List Instance :=
  let gt := (gtOf R.funs R.ctors R.sorts b).map fun (g, tps, ts, u) => Instance.Instance g tps ts u
  if gtOkB R.program gt gt then gt else []

theorem lamGt_ok (R : InputRead) (b : Expr) : instances_ok R.program (lamGt R b) (lamGt R b) = true := by
  unfold lamGt
  dsimp only
  split
  · exact instances_ok_of_gtOkB (by assumption)
  · simp [instances_ok]

/-- The expression `e`, a lambda or lets around one, names no type parameter and only variables of
`Γ`, and it type checks at `T` without refinements, with the instances of the functions that it
calls (`lamGt`), where the variables of `Γ` have their types, erased: its values in environments
of values of the same codes are then function values of `T` of the same code (`let_val`). Where the
classes go by results, it has the same results in environments of values of one class (`sameB`). -/
def lamWfB [ByResults] (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) : Bool :=
  lamClosedIn (Γ.map Prod.fst) [] e &&
    (!ByResults.on ||
      sameB (defsProg R.funs R.ctors R.sorts) (instL (lamGt R e)) (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e) &&
    match tcE R.ctors R.sorts (instL (lamGt R e)) []
        (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e with
    | some U => ebeq U (erase T)
    | none => false

end Inox.Joined
