/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Truth
import Inox.ExprEq

/-!
# Checking that two programs share what an expression reaches

`shared P Q` finds the definitions that two programs share: it starts from those that are the same
in both, and drops the ones that reach others until none does. `Shared.check` checks what it finds,
so that nothing has to be proved of the search: `check_agree` proves that the programs agree on
definitions that it accepts, and `feval_check` and `ftruth_check` that an expression that `reaches`
accepts evaluates alike in both.
-/

namespace Inox.Unused
open Inox.Semantics

section
variable {C : Reach} {δ : Id → Prop} [DecidablePred C.fn] [∀ f, DecidablePred (C.fnDom f)]
  [DecidablePred C.ctor] [∀ c, DecidablePred (C.ctorDom c)] [DecidablePred C.sort]
  [∀ s, DecidablePred (C.sortDom s)] [DecidablePred C.interp] [Decidable C.ext]
  [Decidable C.noFunEq] [DecidablePred δ]

mutual
/-- `RE` is decidable. -/
def decRE : ∀ x : Expr, Decidable (RE C δ x)
  | .Variable _ | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _
  | .FractionLiteral _ _ | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero =>
    decidable_of_iff (True) (by simp only [RE])
  | .Application f es =>
    let _ := decRE f
    let _ := decREs es
    decidable_of_iff (RE C δ f ∧ REs C δ es) (by simp only [RE])
  | .Lambda ps b =>
    let _ := decRE b
    let _ := decRDps ps
    decidable_of_iff (RE C δ b ∧ (C.ext → RDps C δ ps)) (by simp only [RE])
  | .Forall ps b =>
    let _ := decRE b
    let _ := decRDps ps
    decidable_of_iff (RE C δ b ∧ RDps C δ ps) (by simp only [RE])
  | .UninterpretedCall f _ es =>
    let _ := decREs es
    decidable_of_iff (C.interp f ∧ REs C δ es) (by simp only [RE])
  | .FunctionInvocation f tps es =>
    let _ := decRDat (C.fnDom f) inferInstance tps
    let _ := decREs es
    decidable_of_iff (C.fn f ∧ RDat C δ (C.fnDom f) tps ∧ REs C δ es) (by simp only [RE])
  | .ADT c tps es =>
    let _ := decRDat (C.ctorDom c) inferInstance tps
    let _ := decREs es
    decidable_of_iff (C.ctor c ∧ RDat C δ (C.ctorDom c) tps ∧ REs C δ es) (by simp only [RE])
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c | .PropIf a b c =>
    let _ := decRE a
    let _ := decRE b
    let _ := decRE c
    decidable_of_iff (RE C δ a ∧ RE C δ b ∧ RE C δ c) (by simp only [RE])
  | .FPFMA a b c d =>
    let _ := decRE a
    let _ := decRE b
    let _ := decRE c
    let _ := decRE d
    decidable_of_iff (RE C δ a ∧ RE C δ b ∧ RE C δ c ∧ RE C δ d) (by simp only [RE])
  | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a | .UMinus a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a | .TupleSelect a _ | .PropNot a =>
    let _ := decRE a
    decidable_of_iff (RE C δ a) (by simp only [RE])
  | .Assume a b | .Let _ a b | .Equals a b | .Implies a b | .StringConcat a b | .Plus a b
  | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b
  | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b
  | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b
  | .FPMin a b | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b | .FPLessThan a b
  | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b | .SetAdd a b
  | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b
  | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b
  | .BagUnion a b | .BagDifference a b | .MapApply a b | .PropImplies a b | .PropEquals a b
  | .PropAssume a b =>
    let _ := decRE a
    let _ := decRE b
    decidable_of_iff (RE C δ a ∧ RE C δ b) (by simp only [RE])
  | .And es | .Or es | .Tuple es | .FiniteSet es _ | .PropAnd es | .PropOr es =>
    let _ := decREs es
    decidable_of_iff (REs C δ es) (by simp only [RE])
  | .FiniteBag es _ =>
    let _ := decREp es
    decidable_of_iff (REp C δ es) (by simp only [RE])
  | .FiniteMap es d _ _ =>
    let _ := decREp es
    let _ := decRE d
    decidable_of_iff (REp C δ es ∧ RE C δ d) (by simp only [RE])
  | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b =>
    let _ := decRE a
    let _ := decRE b
    decidable_of_iff (RE C δ a ∧ RE C δ b ∧ (C.ext ∨ C.noFunEq)) (by simp only [RE])
/-- `REs` is decidable. -/
def decREs : ∀ x : List Expr, Decidable (REs C δ x)
  | [] =>
    decidable_of_iff (True) (by simp only [REs])
  | e :: es =>
    let _ := decRE e
    let _ := decREs es
    decidable_of_iff (RE C δ e ∧ REs C δ es) (by simp only [REs])
/-- `REp` is decidable. -/
def decREp : ∀ x : List ExprPair, Decidable (REp C δ x)
  | [] =>
    decidable_of_iff (True) (by simp only [REp])
  | .ExprPair a b :: es =>
    let _ := decRE a
    let _ := decRE b
    let _ := decREp es
    decidable_of_iff (RE C δ a ∧ RE C δ b ∧ REp C δ es) (by simp only [REp])
/-- `RD` is decidable. -/
def decRD : ∀ x : Ty, Decidable (RD C δ x)
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType =>
    decidable_of_iff (True) (by simp only [RD])
  | .TypeParameter x =>
    decidable_of_iff (δ x) (by simp only [RD])
  | .TupleType ts =>
    let _ := decRDs ts
    decidable_of_iff (RDs C δ ts) (by simp only [RD])
  | .SetType t | .BagType t =>
    let _ := decRD t
    decidable_of_iff (RD C δ t) (by simp only [RD])
  | .MapType t u =>
    let _ := decRD t
    let _ := decRD u
    decidable_of_iff (RD C δ t ∧ RD C δ u) (by simp only [RD])
  | .FunctionType _ _ | .PropType | .PiType _ _ =>
    decidable_of_iff (False) (by simp only [RD])
  | .ADTType s ts =>
    let _ := decRDat (C.sortDom s) inferInstance ts
    decidable_of_iff (C.sort s ∧ RDat C δ (C.sortDom s) ts) (by simp only [RD])
  | .RefinementType _ t p =>
    let _ := decRD t
    let _ := decRE p
    decidable_of_iff (RD C δ t ∧ RE C δ p) (by simp only [RD])
  | .SigmaType ps t =>
    let _ := decRDps ps
    let _ := decRD t
    decidable_of_iff (RDps C δ ps ∧ RD C δ t) (by simp only [RD])
/-- `RDs` is decidable. -/
def decRDs : ∀ x : List Ty, Decidable (RDs C δ x)
  | [] =>
    decidable_of_iff (True) (by simp only [RDs])
  | t :: ts =>
    let _ := decRD t
    let _ := decRDs ts
    decidable_of_iff (RD C δ t ∧ RDs C δ ts) (by simp only [RDs])
/-- `RDps` is decidable. -/
def decRDps : ∀ x : List Param, Decidable (RDps C δ x)
  | [] =>
    decidable_of_iff (True) (by simp only [RDps])
  | .Param _ t :: ps =>
    let _ := decRD t
    let _ := decRDps ps
    decidable_of_iff (RD C δ t ∧ RDps C δ ps) (by simp only [RDps])
/-- `RDat` is decidable. -/
def decRDat : (dom : Nat → Prop) → DecidablePred dom → ∀ ts : List Ty, Decidable (RDat C δ dom ts)
  | dom, hd, [] =>
    decidable_of_iff (True) (by simp only [RDat])
  | dom, hd, t :: ts =>
    let _ := hd 0
    let _ := decRD t
    let _ := decRDat (fun i => dom (i + 1)) (fun i => hd (i + 1)) ts
    decidable_of_iff ((dom 0 → RD C δ t) ∧ RDat C δ (fun i => dom (i + 1)) ts) (by simp only [RDat])
end

instance (e : Expr) : Decidable (RE C δ e) := decRE e
instance (ps : List Param) : Decidable (RDps C δ ps) := decRDps ps
end

/-! ## Equal definitions -/

def paramsBeq : List Param → List Param → Bool
  | [], [] => true
  | .Param x t :: ps, .Param y u :: qs => x == y && tyBeq t u && paramsBeq ps qs
  | _, _ => false

theorem paramsBeq_eq : ∀ {ps qs : List Param}, paramsBeq ps qs = true → ps = qs
  | [], [], _ => rfl
  | .Param x t :: ps, .Param y u :: qs, h => by
    simp only [paramsBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, tyBeq_eq _ _ h.1.2, paramsBeq_eq h.2]
  | [], .Param _ _ :: _, h | .Param _ _ :: _, [], h => by simp [paramsBeq] at h

def funBeq : FunDef → FunDef → Bool
  | .FunDef f ts ps us r b, .FunDef f' ts' ps' us' r' b' =>
    f == f' && ts == ts' && ps == ps' && tysBeq us us' && tyBeq r r' && exprBeq b b'

theorem funBeq_eq {a b : FunDef} (h : funBeq a b = true) : a = b := by
  obtain ⟨⟩ := a; obtain ⟨⟩ := b
  simp only [funBeq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  rw [h1, h2, h3, tysBeq_eq _ _ h4, tyBeq_eq _ _ h5, exprBeq_eq _ _ h6]

def ctorBeq : Constructor → Constructor → Bool
  | .Constructor c s ps, .Constructor c' s' ps' => c == c' && s == s' && paramsBeq ps ps'

theorem ctorBeq_eq {a b : Constructor} (h : ctorBeq a b = true) : a = b := by
  obtain ⟨⟩ := a; obtain ⟨⟩ := b
  simp only [ctorBeq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1, h.1.2, paramsBeq_eq h.2]

def sortBeq : ADTSort → ADTSort → Bool
  | .Sort s ts i e, .Sort s' ts' i' e' => s == s' && ts == ts' && i == i' && e == e'

theorem sortBeq_eq {a b : ADTSort} (h : sortBeq a b = true) : a = b := by
  obtain ⟨⟩ := a; obtain ⟨⟩ := b
  simp only [sortBeq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1.1, h.1.1.2, h.1.2, h.2]

def interpsBeq : List Interpretation → List Interpretation → Bool
  | [], [] => true
  | .Interpretation f ts ps b :: is, .Interpretation f' ts' ps' b' :: is' =>
    f == f' && tysBeq ts ts' && ps == ps' && exprBeq b b' && interpsBeq is is'
  | _, _ => false

theorem interpsBeq_eq : ∀ {is js : List Interpretation}, interpsBeq is js = true → is = js
  | [], [], _ => rfl
  | .Interpretation _ _ _ _ :: is, .Interpretation _ _ _ _ :: js, h => by
    simp only [interpsBeq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    rw [h1, tysBeq_eq _ _ h2, h3, exprBeq_eq _ _ h4, interpsBeq_eq h5]
  | [], .Interpretation _ _ _ _ :: _, h | .Interpretation _ _ _ _ :: _, [], h => by
    simp [interpsBeq] at h

/-! ## Shared definitions -/

/-- The definitions that two programs share, by name, with the positions of the type parameters
that have to stand for types of `RD`. -/
structure Shared where
  fnNames : List (Id × List Nat)
  ctorNames : List (Id × List Nat)
  sortNames : List (Id × List Nat)
  interpNames : List Id
  ext : Bool
  noFunEq : Bool

def dom (l : List (Id × List Nat)) (x : Id) : List Nat := (l.lookup x).getD []

/-- What the names say as a `Reach`. -/
def Shared.reach (S : Shared) : Reach where
  fn f := (S.fnNames.lookup f).isSome = true
  fnDom f i := i ∈ dom S.fnNames f
  ctor c := (S.ctorNames.lookup c).isSome = true
  ctorDom c i := i ∈ dom S.ctorNames c
  sort s := (S.sortNames.lookup s).isSome = true
  sortDom s i := i ∈ dom S.sortNames s
  interp f := f ∈ S.interpNames
  ext := S.ext = true
  noFunEq := S.noFunEq = true

section
variable (S : Shared)
instance : DecidablePred S.reach.fn := fun _ => inferInstanceAs (Decidable (_ = true))
instance (f : Id) : DecidablePred (S.reach.fnDom f) := fun _ => inferInstanceAs (Decidable (_ ∈ _))
instance : DecidablePred S.reach.ctor := fun _ => inferInstanceAs (Decidable (_ = true))
instance (f : Id) : DecidablePred (S.reach.ctorDom f) := fun _ => inferInstanceAs (Decidable (_ ∈ _))
instance : DecidablePred S.reach.sort := fun _ => inferInstanceAs (Decidable (_ = true))
instance (f : Id) : DecidablePred (S.reach.sortDom f) := fun _ => inferInstanceAs (Decidable (_ ∈ _))
instance : DecidablePred S.reach.interp := fun _ => inferInstanceAs (Decidable (_ ∈ _))
instance : Decidable S.reach.ext := inferInstanceAs (Decidable (_ = true))
instance : Decidable S.reach.noFunEq := inferInstanceAs (Decidable (_ = true))
end

/-- `domOk`, by the positions of the type parameters. -/
def domB (d : List Nat) (tparams : List Id) (x : Id) : Bool :=
  (List.range tparams.length).all fun i => tparams[i]? != some x || d.contains i

theorem domB_ok {d : List Nat} {tparams : List Id} (x : Id) (h : domB d tparams x = true) :
    domOk (fun i => i ∈ d) tparams x := fun i hi => by
  have hl : i < tparams.length := (List.getElem?_eq_some_iff.1 hi).1
  have := List.all_eq_true.1 h i (List.mem_range.2 hl)
  simpa [hi] using this

/-- The function is defined alike, by a body that only reaches shared definitions. -/
def Shared.checkFn (S : Shared) (P Q : Program) (f : Id) : Bool :=
  match lookup_fun (funs P) f, lookup_fun (funs Q) f with
  | .Ok (.FunDef g ts ps us r b), .Ok fd => funBeq (.FunDef g ts ps us r b) fd &&
      decide (RE S.reach (fun x => domB (dom S.fnNames f) ts x = true) b)
  | _, _ => false

/-- The interpretations of the name are the same, by bodies that only reach shared definitions. -/
def Shared.checkInterp (S : Shared) (P Q : Program) (f : Id) : Bool :=
  let named := fun | Interpretation.Interpretation g _ _ _ => f == g
  interpsBeq ((interps P).filter named) ((interps Q).filter named) &&
    (interps P).all fun | .Interpretation g _ _ b => f != g || decide (RE S.reach (fun _ => True) b)

/-- The function of a sort, such as its invariant, is shared, and asks less of its type arguments
than the constructor does. -/
def Shared.checkCall (S : Shared) (c : Id) : Option Id → Bool
  | none => true
  | some f => (S.fnNames.lookup f).isSome && (dom S.fnNames f).all (dom S.ctorNames c).contains

/-- The constructor and its sort are defined alike, and the functions of the sort are shared. -/
def Shared.checkCtor (S : Shared) (P Q : Program) (c : Id) : Bool :=
  match lookup_ctor (ctors P) c, lookup_ctor (ctors Q) c with
  | .Ok (.Constructor d s fields), .Ok k => ctorBeq (.Constructor d s fields) k &&
    match lookup_sort (sorts P) s, lookup_sort (sorts Q) s with
    | .Ok (.Sort s' ts inv eq), .Ok srt =>
      sortBeq (.Sort s' ts inv eq) srt && S.checkCall c inv && S.checkCall c eq
    | _, _ => false
  | _, _ => false

/-- The sort is defined alike, its constructors are shared, and their fields have types of `RD`. -/
def Shared.checkSort (S : Shared) (P Q : Program) (s : Id) : Bool :=
  match lookup_sort (sorts P) s, lookup_sort (sorts Q) s with
  | .Ok (.Sort s' ts inv eq), .Ok srt => sortBeq (.Sort s' ts inv eq) srt &&
    (ctors P ++ ctors Q).all fun | .Constructor c s2 fields => s != s2 ||
      ((S.ctorNames.lookup c).isSome && (dom S.ctorNames c).all (dom S.sortNames s).contains &&
        decide (RDps S.reach (fun x => domB (dom S.sortNames s) ts x = true) fields))
  | _, _ => false

def feqBeq : FunctionEquality → FunctionEquality → Bool
  | .NoFunctionEquality, .NoFunctionEquality | .ExtensionalEquality, .ExtensionalEquality => true
  | _, _ => false

def ftypesBeq : FunctionTypes → FunctionTypes → Bool
  | .TotalFunctions, .TotalFunctions | .PartialFunctions, .PartialFunctions => true
  | _, _ => false

/-- The programs define what `S` names alike, by definitions that only reach what it names. -/
def Shared.check (S : Shared) (P Q : Program) : Bool :=
  S.fnNames.all (fun p => S.checkFn P Q p.1) && S.interpNames.all (S.checkInterp P Q) &&
    S.ctorNames.all (fun p => S.checkCtor P Q p.1) && S.sortNames.all (fun p => S.checkSort P Q p.1) &&
    feqBeq (feq P) (feq Q) && ftypesBeq (ftypes P) (ftypes Q) &&
    (!S.noFunEq || feqBeq (feq P) .NoFunctionEquality)

theorem lookup_mem {l : List (Id × List Nat)} {x : Id} (h : (l.lookup x).isSome = true) :
    ∃ d, (x, d) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨y, d⟩ := p
    by_cases hxy : x = y
    · exact ⟨d, hxy ▸ List.mem_cons_self⟩
    · have : (x == y) = false := by simpa using hxy
      simp only [List.lookup, this] at h
      obtain ⟨d, h⟩ := ih h
      exact ⟨d, List.mem_cons_of_mem _ h⟩

theorem lookup_ctor_mem {c d s : Id} {fields : List Param} : ∀ {cs : List Constructor},
    lookup_ctor cs c = .Ok (.Constructor d s fields) → .Constructor c s fields ∈ cs
  | [], h => by simp [lookup_ctor] at h
  | .Constructor c' s' fields' :: cs, h => by
    simp only [lookup_ctor] at h
    split at h
    · next hc => cases h; rw [hc]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ctor_mem h)

theorem lookup_interp_filter {f : Id} {tps : List Ty} : ∀ {is : List Interpretation},
    lookup_interpretation is f tps = lookup_interpretation
      (is.filter fun | .Interpretation g _ _ _ => f == g) f tps
  | [] => rfl
  | .Interpretation g us ps b :: is => by
    by_cases hfg : f = g
    · subst hfg
      simp only [List.filter, beq_self_eq_true, lookup_interpretation,
        lookup_interp_filter (f := f) (tps := tps) (is := is)]
    · have : (f == g) = false := by simpa using hfg
      simp only [List.filter, this, lookup_interpretation, hfg, false_and, dite_false,
        lookup_interp_filter (f := f) (tps := tps) (is := is)]

theorem lookup_interp_mem {f g : Id} {tps ts : List Ty} {ps : List Id} {b : Expr} :
    ∀ {is : List Interpretation}, lookup_interpretation is f tps = .Ok (.Interpretation g ts ps b) →
      .Interpretation f ts ps b ∈ is
  | [], h => by simp [lookup_interpretation] at h
  | .Interpretation g' us ps' b' :: is, h => by
    simp only [lookup_interpretation] at h
    split at h
    · next hc => cases h; rw [hc.1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_interp_mem h)

theorem feqBeq_eq {a b : FunctionEquality} (h : feqBeq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h
theorem ftypesBeq_eq {a b : FunctionTypes} (h : ftypesBeq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem checkCall_ok {S : Shared} {c : Id} {o : Option Id} (h : S.checkCall c o = true) :
    ∀ f, o = some f → S.reach.fn f ∧ ∀ i, S.reach.fnDom f i → S.reach.ctorDom c i := by
  rintro f rfl
  simp only [Shared.checkCall, Bool.and_eq_true] at h
  exact ⟨h.1, fun i hi => List.contains_iff_mem.1 (List.all_eq_true.1 h.2 i hi)⟩

/-- **The programs agree on the definitions that the check accepts.** -/
theorem check_agree {S : Shared} {P Q : Program} (h : S.check P Q = true) : S.reach.Agree P Q := by
  simp only [Shared.check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨fun f hf => ?_, fun f hf tps => ?_, fun c hc => ?_, fun s hs => ?_, feqBeq_eq h5,
    ftypesBeq_eq h6, fun hn => ?_⟩
  · obtain ⟨d, hm⟩ := lookup_mem hf
    have h := List.all_eq_true.1 h1 _ hm
    simp only [Shared.checkFn] at h
    split at h
    · next hP hQ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [hP, hQ, ← funBeq_eq h.1]
      refine ⟨rfl, fun _ _ _ _ _ _ e => ?_⟩
      cases e
      exact RE_mono (fun x => domB_ok x) _ h.2
    · cases h
  · have h := List.all_eq_true.1 h2 _ hf
    simp only [Shared.checkInterp, Bool.and_eq_true] at h
    refine ⟨?_, fun g ts ps b e => ?_⟩
    · rw [lookup_interp_filter, lookup_interp_filter (is := interps Q)]
      exact congrArg (lookup_interpretation · f tps) (interpsBeq_eq h.1)
    · simpa using List.all_eq_true.1 h.2 _ (lookup_interp_mem e)
  · obtain ⟨d, hm⟩ := lookup_mem hc
    have h := List.all_eq_true.1 h3 _ hm
    simp only [Shared.checkCtor] at h
    split at h
    · next hP hQ =>
      rw [Bool.and_eq_true] at h
      rw [hP, hQ, ← ctorBeq_eq h.1]
      refine ⟨rfl, fun _ _ _ e => ?_⟩
      cases e
      replace h := h.2
      split at h
      · next hP hQ =>
        simp only [Bool.and_eq_true] at h
        rw [hP, hQ, ← sortBeq_eq h.1.1]
        refine ⟨rfl, fun _ _ _ _ e => ?_⟩
        cases e
        exact ⟨checkCall_ok h.1.2, checkCall_ok h.2⟩
      · cases h
    · cases h
  · obtain ⟨d, hm⟩ := lookup_mem hs
    have h := List.all_eq_true.1 h4 _ hm
    simp only [Shared.checkSort] at h
    split at h
    · next hP hQ =>
      rw [Bool.and_eq_true] at h
      rw [hP, hQ, ← sortBeq_eq h.1]
      refine ⟨rfl, fun c d fields hc => ?_⟩
      have hm : Constructor.Constructor c s fields ∈ ctors P ++ ctors Q :=
        List.mem_append.2 (hc.imp lookup_ctor_mem lookup_ctor_mem)
      have h := List.all_eq_true.1 h.2 _ hm
      simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨h.1.1, fun i hi => List.contains_iff_mem.1 (List.all_eq_true.1 h.1.2 i hi), fun _ _ _ _ e => ?_⟩
      cases e
      exact RDps_mono (fun x => domB_ok x) _ h.2
    · cases h
  · have hn : S.noFunEq = true := hn
    rw [hn] at h7
    exact feqBeq_eq (by simpa using h7)

/-! ## Finding the shared definitions -/

def tparamsOf : Result FunDef → Nat
  | .Ok (.FunDef _ ts _ _ _ _) => ts.length
  | _ => 0

def sortSize (P : Program) (s : Id) : Nat :=
  match lookup_sort (sorts P) s with
  | .Ok (.Sort _ ts _ _) => ts.length
  | _ => 0

def ctorSize (P : Program) (c : Id) : Nat :=
  match lookup_ctor (ctors P) c with
  | .Ok (.Constructor _ s _) => sortSize P s
  | _ => 0

/-- Keeps the names that pass a check. One that fails it and asks nothing of its type parameters
asks it of all of them, before it is dropped. -/
def refine (ok : Id → Bool) (size : Id → Nat) (l : List (Id × List Nat)) : List (Id × List Nat) :=
  l.filterMap fun (x, d) =>
    if ok x then some (x, d)
    else if d.isEmpty && size x != 0 then some (x, List.range (size x)) else none

/-- One step of the search. -/
def Shared.step (S : Shared) (P Q : Program) : Shared :=
  { S with
    fnNames := refine (S.checkFn P Q) (fun f => tparamsOf (lookup_fun (funs P) f)) S.fnNames
    ctorNames := refine (S.checkCtor P Q) (ctorSize P) S.ctorNames
    sortNames := S.sortNames.filter fun p => S.checkSort P Q p.1
    interpNames := S.interpNames.filter (S.checkInterp P Q) }

/-- The definitions that a list of names starts from, each once. -/
def once (l : List Id) : List Id := l.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

/-- The definitions that two programs share, where functions may be compared extensionally if
`ext` says so. -/
def shared (P Q : Program) (ext : Bool) : Shared :=
  let fns := once ((funs P).map fun | .FunDef f _ _ _ _ _ => f)
  let cs := once ((ctors P).map fun | .Constructor c _ _ => c)
  let ss := once ((sorts P).map fun | .Sort s _ _ _ => s)
  let is := once ((interps P).map fun | .Interpretation f _ _ _ => f)
  let S : Shared :=
    { fnNames := fns.map (·, []), ctorNames := cs.map (·, []),
      sortNames := ss.map fun s => (s, List.range (sortSize P s)), interpNames := is, ext,
      noFunEq := feqBeq (feq P) .NoFunctionEquality }
  go (2 * (fns.length + cs.length) + ss.length + is.length) S
where
  /-- Steps until the check accepts. -/
  go : Nat → Shared → Shared
    | 0, S => S
    | n + 1, S => if S.check P Q then S else go n (S.step P Q)

/-! ## What the check says -/

/-- The expression only reaches the definitions of `S`. The type parameters of `ok` stand for types
of `RD`. This is apart from `Shared.check`, which is of the programs only. -/
def Shared.reaches (S : Shared) (ok : List Id) (e : Expr) : Bool :=
  decide (RE S.reach (fun x => x ∈ ok) e)

variable {S : Shared} {P Q P' : Program} {O : Oracle} {G : Graph} {ok : List Id} {e : Expr} {env : Env}

theorem reaches_env (h : S.reaches ok e = true) (ht : ∀ x ∈ ok, TyOk S.reach (env_types env) x)
    (hv : Vars S.reach (fun x => occurs_free x e) (env_vars env)) : EnvR S.reach e env :=
  ⟨RE_mono ht e (of_decide_eq_true h), hv⟩

/-- **An expression that the check accepts evaluates alike in both programs**, in an environment
whose values only reach shared definitions. -/
theorem feval_check (hO : O.Sound) (hT : O.TypingWF P') (hG : GraphR S.reach G)
    (hS : S.check P Q = true) (h : S.reaches ok e = true)
    (ht : ∀ x ∈ ok, TyOk S.reach (env_types env) x)
    (hv : Vars S.reach (fun x => occurs_free x e) (env_vars env)) (n : Int) :
    Same (RV S.reach) (feval G O P n env e) (feval G O Q n env e) :=
  feval_unused hO hT (check_agree hS) hG (reaches_env h ht hv) n

/-- **A proposition that the check accepts has the same truth in both programs.** -/
theorem ftruth_check (hO : O.Sound) (hT : O.TypingWF P') (hG : GraphR S.reach G)
    (hS : S.check P Q = true) (h : S.reaches ok e = true)
    (ht : ∀ x ∈ ok, TyOk S.reach (env_types env) x)
    (hv : Vars S.reach (fun x => occurs_free x e) (env_vars env)) (n : Int) :
    ftruth G O P n env e = ftruth G O Q n env e :=
  ftruth_unused hO hT (check_agree hS) hG (reaches_env h ht hv) n

end Inox.Unused
