/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.GtOf
import Inox.Joined.ProgramLams
import Inox.Joined.Read

/-!
# The bodies of the functions of an input type check generically

`genericB R` checks that the bodies of the functions of the input `R` that have lambdas type check with
their type parameters for themselves (`GenericBodies`), under instances of the functions that they call
of the types that the input declares (`sigTable`). It doesn't read the interpretations of the
uninterpreted functions, which are those of any input that `R` differs from in them alone where these
are of the types that `R` declares (`InputRead.SigsFit`).
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The calls of uninterpreted functions, at their type arguments, in the forms of `e` that `tcE`
reads. -/
def unintCallsE (e : Expr) : List (Id × List Ty) :=
  match e with
  | .Let _ v b | .Assume v b => unintCallsE v ++ unintCallsE b
  | .PropAssume _ b => unintCallsE b
  | .And es | .Or es => unintCallsL es
  | .IfExpr c t f => unintCallsE c ++ unintCallsE t ++ unintCallsE f
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b | .Equals a b
  | .Implies a b | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b => unintCallsE a ++ unintCallsE b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => unintCallsE a ++ unintCallsE b ++ unintCallsE c
  | .FPFMA a b c d => unintCallsE a ++ unintCallsE b ++ unintCallsE c ++ unintCallsE d
  | .UMinus a | .Not a | .TupleSelect a _ | .IsConstructor a _ | .StringLength a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a | .ADTSelector a _ => unintCallsE a
  | .Tuple es | .FiniteSet es _ => unintCallsL es
  | .FiniteBag ps _ => unintCallsP ps
  | .FiniteMap ps d _ _ => unintCallsP ps ++ unintCallsE d
  | .ADT _ _ args | .FunctionInvocation _ _ args => unintCallsL args
  | .Lambda _ b => unintCallsE b
  | .Application f args => unintCallsE f ++ unintCallsL args
  | .UninterpretedCall f tps args =>
    (f, erase_all (tps.map (esubst fun x => List.lookup x []))) :: unintCallsL args
  | _ => []
/-- `unintCallsE` of each expression. -/
def unintCallsL (es : List Expr) : List (Id × List Ty) :=
  match es with
  | [] => []
  | e :: rest => unintCallsE e ++ unintCallsL rest
/-- `unintCallsE` of each expression of each pair. -/
def unintCallsP (es : List ExprPair) : List (Id × List Ty) :=
  match es with
  | [] => []
  | .ExprPair a b :: rest => unintCallsE a ++ unintCallsE b ++ unintCallsP rest
end

/-- The types that the input declares for an uninterpreted function. -/
def InputRead.declSig (R : InputRead) : USig := fun f =>
  match R.unintTys.find? (·.1 == f) with
  | some (_, tparams, .FunctionType Ts U) => (tparams, Ts, U)
  | some (_, tparams, .PiType ps U) => (tparams, param_types ps, U)
  | _ => ([], [], .UnitType)

/-- Every uninterpreted function has one declaration, that of the input where it has one, and its
interpretations are of the types that it declares, at their type arguments. -/
def InputRead.SigsFit (R : InputRead) : Prop :=
  ∃ S, SigsOk R.program S ∧ ∀ f, R.unintTys.any (·.1 == f) = true → S f = R.declSig f

/-- The instance of `g` at the type arguments `tps`, of the types that the input declares. -/
def sigFn (R : InputRead) (g : Id) (tps : List Ty) : Option (Callee × List Ty × List Ty × Ty) :=
  match lookup_fun R.funs g with
  | .Ok (.FunDef _ tparams _ pts r _) =>
    if tparams.length = tps.length then
      some (.DefinedFun g, tps, pts.map (esubst fun x => (tparams.zip tps).lookup x),
        esubst (fun x => (tparams.zip tps).lookup x) r)
    else none
  | _ => none

/-- The instance of the uninterpreted function `f` at `tps`, of the types that the input declares. -/
def sigUnint (R : InputRead) (f : Id) (tps : List Ty) : Option (Callee × List Ty × List Ty × Ty) :=
  if R.unintTys.any (·.1 == f) && decide ((R.declSig f).1.length = tps.length) then
    some (.UninterpretedFun f, tps,
      (R.declSig f).2.1.map (esubst fun x => ((R.declSig f).1.zip tps).lookup x),
      esubst (fun x => ((R.declSig f).1.zip tps).lookup x) (R.declSig f).2.2)
  else none

/-- The instances of the functions that `e` calls, of the types that the input declares. -/
def sigTable (R : InputRead) (e : Expr) : List (Callee × List Ty × List Ty × Ty) :=
  ((tcCallsE R.ctors R.sorts [] e).filterMap fun c => sigFn R c.1 c.2) ++
    (unintCallsE e).filterMap fun c => sigUnint R c.1 c.2

/-- Whether the evaluation of `e` may come to a lambda, or `e` is too deep for the number. -/
def hasLam : Nat → Expr → Bool
  | 0, _ => true
  | _ + 1, .Lambda _ _ => true
  | n + 1, .Let _ a c => hasLam n a || hasLam n c
  | n + 1, e => (valKids e).any (hasLam n)

/-- The bodies of the functions of the input that have lambdas type check generically, and the results
of its functions and the fields of its constructors mention only their own type parameters. -/
def genericB (R : InputRead) : Bool :=
  closedTC R.program && R.funs.all fun | .FunDef _ _ ids pts _ body => !hasLam 1000 body ||
    (tcE R.ctors R.sorts (sigTable R body) [] (ids.zip (erase_all pts)) body).isSome

theorem hasLam_of_lamIn {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param} {b : Expr}
    (h : LamIn P GT σ Γ e Δ ps b) : ∀ n, hasLam n e = true := by
  induction h with
  | lam => rintro (_ | n) <;> rfl
  | @kid _ _ e a _ _ ha _ ih =>
    rintro (_ | n)
    · rfl
    · cases e <;> first
        | exact List.any_eq_true.2 ⟨a, ha, ih n⟩
        | simp [valKids] at ha
  | letV _ _ ih =>
    rintro (_ | n)
    · rfl
    · simp only [hasLam, ih n, Bool.or_true]
  | letA _ ih =>
    rintro (_ | n)
    · rfl
    · simp only [hasLam, ih n, Bool.true_or]

theorem sigTable_ok {R : InputRead} {S : USig}
    (hS : ∀ f, R.unintTys.any (·.1 == f) = true → S f = R.declSig f) (e : Expr) :
    GTSig R.program S (sigTable R e) := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq <;> obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 hq
  · unfold sigFn at hc
    split at hc
    · next nm tparams ids pts r body hl =>
      split at hc
      · next hlen =>
        cases hc
        exact ⟨nm, tparams, ids, pts, r, body, hl, hlen, rfl, rfl⟩
      · cases hc
    · cases hc
  · unfold sigUnint at hc
    split at hc
    · next hlen =>
      cases hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
      show (S c.1).1.length = _ ∧ _ = erase_all ((S c.1).2.1.map (esubst fun x =>
        ((S c.1).1.zip c.2).lookup x)) ∧ _ = erase (esubst _ (S c.1).2.2)
      rw [hS _ hlen.1]
      exact ⟨hlen.2, rfl, rfl⟩
    · cases hc

/-- The bodies of the functions of an input that `genericB` accepts type check generically. -/
theorem genericB_ok {R : InputRead} (h : genericB R = true) (hS : R.SigsFit) :
    GenericBodies R.program ∧ closedTC R.program = true := by
  obtain ⟨S, h1, h2⟩ := hS
  rw [genericB, Bool.and_eq_true] at h
  refine ⟨?_, h.1⟩
  replace h := h.2
  refine ⟨S, h1, fun g nm tparams ids pts r body hl hx => ?_⟩
  obtain ⟨GT, σ, Γ, Δ, ps, b, hlam⟩ := hx
  have := List.all_eq_true.1 h _ (Inox.Bridge.lookup_fun_mem hl)
  simp only [hasLam_of_lamIn hlam, Bool.not_true, Bool.false_or] at this
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 this
  exact ⟨_, T, sigTable_ok h2 body, hT⟩

theorem genericB_interps (R : InputRead) (is : List Interpretation) :
    genericB { R with interps := is } = genericB R := rfl

/-- `InputRead.SigsFit` with the interpretations `is`, where the input declares them all. -/
def sigsFitB (R : InputRead) (is : List Interpretation) : Bool :=
  (R.unintTys.all fun u => tpClosed (R.declSig u.1).1 (erase (R.declSig u.1).2.2)) &&
    is.all fun
      | .Interpretation f us _ pts r _ =>
        decide ((R.declSig f).1.length = us.length) &&
          ebeqs (erase_all pts) (erase_all ((R.declSig f).2.1.map
            (esubst fun x => ((R.declSig f).1.zip us).lookup x))) &&
          ebeq (erase r) (erase (esubst (fun x => ((R.declSig f).1.zip us).lookup x)
            (R.declSig f).2.2))

theorem sigsFitB_ok {R : InputRead} {is : List Interpretation} (h : sigsFitB R is = true) :
    InputRead.SigsFit { R with interps := is } := by
  simp only [sigsFitB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨R.declSig, ⟨fun f => ?_, fun f us qs pts r body hm => ?_⟩, fun _ _ => rfl⟩
  · by_cases hf : R.unintTys.any (·.1 == f) = true
    · obtain ⟨u, hu, he⟩ := List.any_eq_true.1 hf
      have := h.1 u hu
      rwa [eq_of_beq he] at this
    · have : R.unintTys.find? (·.1 == f) = none := by
        rw [List.find?_eq_none]
        exact fun u hu he => hf (List.any_eq_true.2 ⟨u, hu, he⟩)
      simp [InputRead.declSig, this, erase, tpClosed]
  · have := h.2 _ hm
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1.1, ebeqs_sound this.1.2, ebeq_sound this.2⟩

end Inox.Joined
