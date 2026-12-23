import Inox.TypedEncoder

/-!
# The encoder keeps bodies pure

What the encoder makes of an expression that `pure-expr` accepts is accepted by `pure-expr`: the
encoder introduces only datatypes, bindings, conditionals and calls (`pure_enc`). Also the erasure of
types substituted by no type parameters (`erase_subst_nil`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

section Pure
variable {N : Names} {K : EncCfg} {A : Ty}

theorem pure_encSingle {m e' m' : Expr} (he : pure_expr e' = true) (hm : pure_expr m' = true) :
    pure_expr (encSingle N K A m e' m') = true := by
  unfold encSingle
  split
  · split <;> simp [pure_expr, pure_exprs, singleTree, he]
  · simp [pure_expr, pure_exprs, singleTree, he, hm]

theorem pure_snocStep {acc e' m' : Expr} (ha : pure_expr acc = true) (he : pure_expr e' = true)
    (hm : pure_expr m' = true) : pure_expr (snocStep N K A acc e' m') = true := by
  simp [snocStep, setTree, pure_expr, pure_exprs, ha, he, hm]

theorem pure_snocs : ∀ (l : List ExprPair) {acc : Expr}, pure_expr acc = true → pure_entries l = true →
    pure_expr (snocs N K A acc l) = true
  | [], _, ha, _ => ha
  | .ExprPair e' m' :: l, _, ha, hl => by
    simp only [pure_entries, Bool.and_eq_true] at hl
    exact pure_snocs l (pure_snocStep ha hl.1.1 hl.1.2) hl.2

end Pure

section Enc
variable (N : Names) (K : EncCfg) (P : Program) (gt : List Instance) (sub : List Param)

macro "pu_tac" : tactic => `(tactic| (
  intro h
  simp only [enc, encL, encPairs, pure_expr, pure_exprs, pure_entries, treeOf, *,
    Bool.and_eq_true, Bool.false_eq_true, imp_false, true_and, and_true] at h ⊢
  (first | done | assumption | (simp_all; done) | grind)))

variable {N K P gt sub} in
mutual
/-- What the encoder makes of a pure expression is pure. -/
theorem pure_enc : ∀ (e : Expr) (ctx : List Param),
    pure_expr e = true → pure_expr (enc N K P gt sub ctx e) = true
  | .Let y v b, ctx => by
    have h0 := pure_enc v ctx
    have h1 := pure_enc b (match type_of P gt sub ctx v with
      | some t => .Param y t :: ctx
      | none => ctx)
    pu_tac
  | .Lambda ps b, ctx => by
    have h1 := pure_enc b (append_params (zip_params (param_ids ps)
      (erase_all (subst_types sub (param_types ps)))) ctx)
    pu_tac
  | .FiniteBag [] base, ctx => by intro _; simp [enc, pure_expr, pure_exprs]
  | .FiniteBag [.ExprPair e m] base, ctx => by
    have he := pure_enc e ctx
    have hm := pure_enc m ctx
    intro h
    simp only [pure_expr, pure_entries, Bool.and_eq_true] at h
    exact pure_encSingle (he h.1.1) (hm h.1.2)
  | .FiniteBag (.ExprPair e m :: q :: qs) base, ctx => by
    have he := pure_enc e ctx
    have hm := pure_enc m ctx
    have hq := pure_encPairs (q :: qs) ctx
    intro h
    simp only [pure_expr, pure_entries, Bool.and_eq_true] at h
    exact pure_snocs _ (pure_encSingle (he h.1.1) (hm h.1.2)) (hq h.2)
  | .BagAdd a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .MultiplicityInBag a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .BagUnion a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .BagIntersection a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .BagDifference a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .MapMerge a0 a1 a2, ctx => by
    have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; have h2 := pure_enc a2 ctx
    cases hm : K.merge <;> pu_tac
  | .Assume a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .Variable _, ctx => by pu_tac
  | .Application a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_encL a1 ctx; pu_tac
  | .Forall a0 a1, ctx => by have h1 := pure_enc a1 ctx; pu_tac
  | .UninterpretedCall _ a1 a2, ctx => by have h2 := pure_encL a2 ctx; pu_tac
  | .Error, ctx => by pu_tac
  | .FunctionInvocation _ a1 a2, ctx => by have h2 := pure_encL a2 ctx; pu_tac
  | .IfExpr a0 a1 a2, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; have h2 := pure_enc a2 ctx; pu_tac
  | .CharLiteral _, ctx => by pu_tac
  | .BVLiteral _ _ _, ctx => by pu_tac
  | .IntegerLiteral _, ctx => by pu_tac
  | .FractionLiteral _ _, ctx => by pu_tac
  | .FPLiteral _ _ _, ctx => by pu_tac
  | .BooleanLiteral _, ctx => by pu_tac
  | .StringLiteral _, ctx => by pu_tac
  | .UnitLiteral, ctx => by pu_tac
  | .RoundNearestTiesToEven, ctx => by pu_tac
  | .RoundNearestTiesToAway, ctx => by pu_tac
  | .RoundTowardPositive, ctx => by pu_tac
  | .RoundTowardNegative, ctx => by pu_tac
  | .RoundTowardZero, ctx => by pu_tac
  | .ADT _ a1 a2, ctx => by have h2 := pure_encL a2 ctx; pu_tac
  | .IsConstructor a0 _, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .ADTSelector a0 _, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .Equals a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .And a0, ctx => by have h0 := pure_encL a0 ctx; pu_tac
  | .Or a0, ctx => by have h0 := pure_encL a0 ctx; pu_tac
  | .Implies a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .Not a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .StringConcat a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .SubString a0 a1 a2, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; have h2 := pure_enc a2 ctx; pu_tac
  | .StringLength a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .Plus a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .Minus a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .UMinus a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .Times a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .Division a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .Remainder a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .Modulo a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .LessThan a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .GreaterThan a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .LessEquals a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .GreaterEquals a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .BVNot a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .BVAnd a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .BVOr a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .BVXor a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .BVShiftLeft a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .BVAShiftRight a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .BVLShiftRight a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .BVNarrowingCast a0 _, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .BVWideningCast a0 _, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .BVUnsignedToSigned a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .BVSignedToUnsigned a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .BVToInt a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .IntToBV _ _ a2, ctx => by have h2 := pure_enc a2 ctx; pu_tac
  | .FPEquals a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .FPAdd a0 a1 a2, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; have h2 := pure_enc a2 ctx; pu_tac
  | .FPSub a0 a1 a2, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; have h2 := pure_enc a2 ctx; pu_tac
  | .FPUMinus a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .FPFMA a0 a1 a2 a3, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; have h2 := pure_enc a2 ctx; have h3 := pure_enc a3 ctx; pu_tac
  | .FPMul a0 a1 a2, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; have h2 := pure_enc a2 ctx; pu_tac
  | .FPDiv a0 a1 a2, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; have h2 := pure_enc a2 ctx; pu_tac
  | .FPAbs a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .FPMax a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .FPMin a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .FPRound a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .Sqrt a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .FPCast _ _ a2 a3, ctx => by have h2 := pure_enc a2 ctx; have h3 := pure_enc a3 ctx; pu_tac
  | .FPFromBinary _ _ a2, ctx => by have h2 := pure_enc a2 ctx; pu_tac
  | .FPToBV _ _ a2 a3, ctx => by have h2 := pure_enc a2 ctx; have h3 := pure_enc a3 ctx; pu_tac
  | .FPToReal a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .FPLessThan a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .FPGreaterThan a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .FPLessEquals a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .FPGreaterEquals a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .FPIsZero a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .FPIsInfinite a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .FPIsNaN a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .FPIsNegative a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .FPIsPositive a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .FPIsNormal a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .FPIsSubnormal a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .Tuple a0, ctx => by have h0 := pure_encL a0 ctx; pu_tac
  | .TupleSelect a0 _, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .FiniteSet a0 a1, ctx => by have h0 := pure_encL a0 ctx; pu_tac
  | .SetAdd a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .ElementOfSet a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .SubsetOf a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .SetIntersection a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .SetUnion a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .SetDifference a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .FiniteMap a0 a1 a2 a3, ctx => by have h0 := pure_encPairs a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .MapApply a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .MapUpdated a0 a1 a2, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; have h2 := pure_enc a2 ctx; pu_tac
  | .PropAnd a0, ctx => by have h0 := pure_encL a0 ctx; pu_tac
  | .PropOr a0, ctx => by have h0 := pure_encL a0 ctx; pu_tac
  | .PropImplies a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .PropNot a0, ctx => by have h0 := pure_enc a0 ctx; pu_tac
  | .PropEquals a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .PropIf a0 a1 a2, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; have h2 := pure_enc a2 ctx; pu_tac
  | .PropAssume a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .ExtEquals a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .ExtElementOfSet a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
  | .ExtSubsetOf a0 a1, ctx => by have h0 := pure_enc a0 ctx; have h1 := pure_enc a1 ctx; pu_tac
theorem pure_encL : ∀ (es : List Expr) (ctx : List Param),
    pure_exprs es = true → pure_exprs (encL N K P gt sub ctx es) = true
  | [], _ => by simp [encL, pure_exprs]
  | e :: es, ctx => by have h0 := pure_enc e ctx; have h1 := pure_encL es ctx; pu_tac
theorem pure_encPairs : ∀ (es : List ExprPair) (ctx : List Param),
    pure_entries es = true → pure_entries (encPairs N K P gt sub ctx es) = true
  | [], _ => by simp [encPairs, pure_entries]
  | .ExprPair a b :: es, ctx => by
    have h0 := pure_enc a ctx; have h1 := pure_enc b ctx; have h2 := pure_encPairs es ctx; pu_tac
end

end Enc

/-! ## Substitutions without type parameters -/

mutual
theorem erase_subst_nil : ∀ t : Ty, erase (subst_type [] t) = erase t
  | .TypeParameter x => by simp [subst_type, ctx_type]
  | .BagType t => by simp only [subst_type, erase, erase_subst_nil t]
  | .TupleType ts => by simp only [subst_type, erase, erase_substs_nil ts]
  | .SetType t => by simp only [subst_type, erase, erase_subst_nil t]
  | .MapType k v => by simp only [subst_type, erase, erase_subst_nil k, erase_subst_nil v]
  | .FunctionType ts t => by simp only [subst_type, erase, erase_substs_nil ts, erase_subst_nil t]
  | .ADTType _ ts => by simp only [subst_type, erase, erase_substs_nil ts]
  | .RefinementType _ t _ => by simp only [subst_type, erase, erase_subst_nil t]
  | .PiType ps t => by simp only [subst_type, erase, erase_substp_nil ps, erase_subst_nil t]
  | .SigmaType ps t => by
    simp only [subst_type, erase, erase_all_append, erase_substp_nil ps, erase_all, erase_subst_nil t]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => by simp [subst_type]
theorem erase_substs_nil : ∀ ts : List Ty, erase_all (subst_types [] ts) = erase_all ts
  | [] => rfl
  | t :: ts => by simp only [subst_types, erase_all, erase_subst_nil t, erase_substs_nil ts]
theorem erase_substp_nil : ∀ ps : List Param, erase_all (subst_params [] ps) = erase_params ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [subst_params, erase_all, erase_params, erase_subst_nil t, erase_substp_nil ps]
end

end Inox.Encoded
