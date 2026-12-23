/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ArgSteps
import Inox.Joined.TypedEval
import Inox.Lowered.TypingOf

/-!
# A checker for steps at any position of a term

`stepIn` takes a step at a position of a term that may be inside of the arguments of calls, of
constructors, of any other operation and of the values of lets, in the body of a function value or
out of one. It type checks the operands on its way (`tcE`), so that the closures of the operations
are type-checked closures, which are congruent (`Known.congr`, what `congruent_of_tcv` proves of the
types that Inox gives exactly to the values of type-checked closures, `Known.typed`).
`stepIn_same` says that the term has the same values after the step (`SameAt`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The parts of the entries of a bag or a map. -/
def partsOf : List ExprPair → List Expr
  | [] => []
  | .ExprPair a b :: es => a :: b :: partsOf es

theorem pairs_parts : ∀ es : List ExprPair, pairsOf (partsOf es) = es
  | [] => by simp [partsOf, pairsOf]
  | .ExprPair a b :: es => by rw [partsOf, pairsOf, pairs_parts es]

theorem parts_length : ∀ es : List ExprPair, (partsOf es).length = 2 * es.length
  | [] => rfl
  | .ExprPair a b :: es => by simp only [partsOf, List.length_cons, parts_length es]; omega

/-- The operation of a term that evaluates its operands first, and these operands. -/
def view : Expr → Option ((List Expr → Expr) × List Expr)
  | .UMinus a => some (ofOp1 .UMinus, [a])
  | .BVNot a => some (ofOp1 .BVNot, [a])
  | .BVUnsignedToSigned a => some (ofOp1 .BVUnsignedToSigned, [a])
  | .BVSignedToUnsigned a => some (ofOp1 .BVSignedToUnsigned, [a])
  | .BVToInt a => some (ofOp1 .BVToInt, [a])
  | .FPUMinus a => some (ofOp1 .FPUMinus, [a])
  | .FPAbs a => some (ofOp1 .FPAbs, [a])
  | .FPToReal a => some (ofOp1 .FPToReal, [a])
  | .FPIsZero a => some (ofOp1 .FPIsZero, [a])
  | .FPIsInfinite a => some (ofOp1 .FPIsInfinite, [a])
  | .FPIsNaN a => some (ofOp1 .FPIsNaN, [a])
  | .FPIsNegative a => some (ofOp1 .FPIsNegative, [a])
  | .FPIsPositive a => some (ofOp1 .FPIsPositive, [a])
  | .FPIsNormal a => some (ofOp1 .FPIsNormal, [a])
  | .FPIsSubnormal a => some (ofOp1 .FPIsSubnormal, [a])
  | .StringLength a => some (ofOp1 .StringLength, [a])
  | .Not a => some (ofOp1 .Not, [a])
  | .IsConstructor a c => some (ofOp1 (.IsConstructor · c), [a])
  | .ADTSelector a f => some (ofOp1 (.ADTSelector · f), [a])
  | .TupleSelect a i => some (ofOp1 (.TupleSelect · i), [a])
  | .BVNarrowingCast a w => some (ofOp1 (.BVNarrowingCast · w), [a])
  | .BVWideningCast a w => some (ofOp1 (.BVWideningCast · w), [a])
  | .IntToBV w s a => some (ofOp1 (.IntToBV w s), [a])
  | .FPFromBinary e s a => some (ofOp1 (.FPFromBinary e s), [a])
  | .Equals a b => some (ofOp2 .Equals, [a, b])
  | .StringConcat a b => some (ofOp2 .StringConcat, [a, b])
  | .Plus a b => some (ofOp2 .Plus, [a, b])
  | .Minus a b => some (ofOp2 .Minus, [a, b])
  | .Times a b => some (ofOp2 .Times, [a, b])
  | .Division a b => some (ofOp2 .Division, [a, b])
  | .Remainder a b => some (ofOp2 .Remainder, [a, b])
  | .Modulo a b => some (ofOp2 .Modulo, [a, b])
  | .LessThan a b => some (ofOp2 .LessThan, [a, b])
  | .GreaterThan a b => some (ofOp2 .GreaterThan, [a, b])
  | .LessEquals a b => some (ofOp2 .LessEquals, [a, b])
  | .GreaterEquals a b => some (ofOp2 .GreaterEquals, [a, b])
  | .BVAnd a b => some (ofOp2 .BVAnd, [a, b])
  | .BVOr a b => some (ofOp2 .BVOr, [a, b])
  | .BVXor a b => some (ofOp2 .BVXor, [a, b])
  | .BVShiftLeft a b => some (ofOp2 .BVShiftLeft, [a, b])
  | .BVAShiftRight a b => some (ofOp2 .BVAShiftRight, [a, b])
  | .BVLShiftRight a b => some (ofOp2 .BVLShiftRight, [a, b])
  | .FPEquals a b => some (ofOp2 .FPEquals, [a, b])
  | .FPMax a b => some (ofOp2 .FPMax, [a, b])
  | .FPMin a b => some (ofOp2 .FPMin, [a, b])
  | .FPRound a b => some (ofOp2 .FPRound, [a, b])
  | .Sqrt a b => some (ofOp2 .Sqrt, [a, b])
  | .FPLessThan a b => some (ofOp2 .FPLessThan, [a, b])
  | .FPGreaterThan a b => some (ofOp2 .FPGreaterThan, [a, b])
  | .FPLessEquals a b => some (ofOp2 .FPLessEquals, [a, b])
  | .FPGreaterEquals a b => some (ofOp2 .FPGreaterEquals, [a, b])
  | .SetAdd a b => some (ofOp2 .SetAdd, [a, b])
  | .ElementOfSet a b => some (ofOp2 .ElementOfSet, [a, b])
  | .SubsetOf a b => some (ofOp2 .SubsetOf, [a, b])
  | .SetIntersection a b => some (ofOp2 .SetIntersection, [a, b])
  | .SetUnion a b => some (ofOp2 .SetUnion, [a, b])
  | .SetDifference a b => some (ofOp2 .SetDifference, [a, b])
  | .BagAdd a b => some (ofOp2 .BagAdd, [a, b])
  | .MultiplicityInBag a b => some (ofOp2 .MultiplicityInBag, [a, b])
  | .BagIntersection a b => some (ofOp2 .BagIntersection, [a, b])
  | .BagUnion a b => some (ofOp2 .BagUnion, [a, b])
  | .BagDifference a b => some (ofOp2 .BagDifference, [a, b])
  | .MapApply a b => some (ofOp2 .MapApply, [a, b])
  | .FPCast e s a b => some (ofOp2 (.FPCast e s), [a, b])
  | .FPToBV w s a b => some (ofOp2 (.FPToBV w s), [a, b])
  | .SubString a b c => some (ofOp3 .SubString, [a, b, c])
  | .FPAdd a b c => some (ofOp3 .FPAdd, [a, b, c])
  | .FPSub a b c => some (ofOp3 .FPSub, [a, b, c])
  | .FPMul a b c => some (ofOp3 .FPMul, [a, b, c])
  | .FPDiv a b c => some (ofOp3 .FPDiv, [a, b, c])
  | .MapUpdated a b c => some (ofOp3 .MapUpdated, [a, b, c])
  | .MapMerge a b c => some (ofOp3 .MapMerge, [a, b, c])
  | .Application f es => some (ofApp, f :: es)
  | .FunctionInvocation f tps es => some (.FunctionInvocation f tps, es)
  | .UninterpretedCall f tps es => some (.UninterpretedCall f tps, es)
  | .ADT c tps es => some (.ADT c tps, es)
  | .Tuple es => some (.Tuple, es)
  | .FiniteSet es T => some ((.FiniteSet · T), es)
  | .FiniteBag es T => some (fun l => .FiniteBag (pairsOf l) T, partsOf es)
  | .FiniteMap es d K V => some (ofMap K V, d :: partsOf es)
  | _ => none

/-- What Inox says of the types of `gk`: they are those of the values of type-checked closures, and
type-checked closures between them are congruent. -/
structure Known (O : Oracle) (P : Program) (gk : Ty → Bool) : Prop where
  typed : ∀ {T : Ty}, gk T = true → ∀ v, O.has_type P (.Env [] []) v T = true ↔ TCV O P T v
  congr : ∀ {Ts : List Ty} {U : Ty} {f : Value}, (∀ T ∈ Ts, gk T = true) → gk U = true →
    TCV O P (.FunctionType Ts U) f → O.congruent P f = true

/-- The variables of `Γ` are those that the environment binds. -/
def Bnd (Γ : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x, (ibVarTy Γ x).isSome = true ↔ ∃ a, lookup_var vs x = .Ok a

/-- The terms have the same values in the environments of the values of `Γ`. -/
def SameAt (O : Oracle) (P : Program) (σ Γ : List (Id × Ty)) (e e' : Expr) : Prop :=
  ∀ tys vs, TyAgree σ tys → Bnd Γ vs → CtxV O P Γ vs →
    SameVal O P (fun m => eval O P true m (.Env tys vs) e) (fun m => eval O P true m (.Env tys vs) e')

/-- Names for the operands of an operation. -/
def opIds (n : Nat) : List Id := (List.range n).map toString

section
variable (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty))
  (σ : List (Id × Ty)) (gk : Ty → Bool)

/-- Whether the term is of a type of `gk`: it then has the same values as itself. -/
def selfOk (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  isError e || match tcE cs ss GT σ Γ e with
    | some T => gk (erase T)
    | none => false

/-- Whether the operands `es` and `es'` are of the same types, of `gk`, at which the operation
type checks and gives a type of `gk`. -/
def opOk (Γ : List (Id × Ty)) (op : List Expr → Expr) (es es' : List Expr) : Bool :=
  match tcL cs ss GT σ Γ es, tcL cs ss GT σ Γ es' with
  | some Ts, some Ts' =>
    etysEq Ts Ts' && (erase_all Ts).all gk && etysEq (Ts.map (esubst fun x => σ.lookup x)) Ts &&
      decide ((opIds es.length).Nodup) &&
      match tcE cs ss GT σ ((opIds es.length).zip (erase_all Ts)) (op ((opIds es.length).map .Variable)) with
      | some U => gk (erase U)
      | none => false
  | _, _ => false

/-- The types of the parameters of a lambda, as `tcE` has them in its body. -/
def lamTys (ps : List Param) : List Ty := erase_all ((param_types ps).map (esubst fun x => σ.lookup x))

/-- `e` after the step `r` at the position `p`, if the operands on the way type check. -/
def stepIn (r : List (Id × Ty) → Expr → Option Expr) :
    List (Id × Ty) → List Nat → Expr → Option Expr
  | Γ, [], e => r Γ e
  | Γ, i :: p, e => match e with
    | .Let x v b =>
      match tcE cs ss GT σ Γ v with
      | none => none
      | some T =>
        if i = 2 then (stepIn r ((x, T) :: Γ) p b).map (.Let x v ·)
        else match p with
          | 0 :: 1 :: p =>
            (stepIn r Γ p v).bind fun v' =>
              if (match tcE cs ss GT σ Γ v' with
                  | some T' => etyEq T T'
                  | none => false) &&
                gk (erase T) && etyEq (esubst (fun x => σ.lookup x) T) T &&
                (match tcE cs ss GT σ ((x, erase T) :: Γ) b with
                  | some U => gk (erase U)
                  | none => false) then some (.Let x v' b) else none
          | _ => none
    | .Lambda ps b =>
      if i = 2 && (lamTys σ ps).all gk then
        (stepIn r ((param_ids ps).zip (lamTys σ ps) ++ Γ) p b).map (.Lambda ps ·)
      else none
    | .IfExpr c a b =>
      if i = 1 && selfOk cs ss GT σ gk Γ a && selfOk cs ss GT σ gk Γ b then
        (stepIn r Γ p c).map (.IfExpr · a b)
      else if i = 2 && selfOk cs ss GT σ gk Γ c && selfOk cs ss GT σ gk Γ b then
        (stepIn r Γ p a).map (.IfExpr c · b)
      else if i = 3 && selfOk cs ss GT σ gk Γ c && selfOk cs ss GT σ gk Γ a then
        (stepIn r Γ p b).map (.IfExpr c a ·)
      else none
    | .Assume c a =>
      if i = 1 && selfOk cs ss GT σ gk Γ a then (stepIn r Γ p c).map (.Assume · a)
      else if i = 2 && selfOk cs ss GT σ gk Γ c then (stepIn r Γ p a).map (.Assume c ·)
      else none
    | .Implies c a =>
      if i = 1 && selfOk cs ss GT σ gk Γ a then (stepIn r Γ p c).map (.Implies · a)
      else if i = 2 && selfOk cs ss GT σ gk Γ c then (stepIn r Γ p a).map (.Implies c ·)
      else none
    | .PropAssume c a => if i = 2 then (stepIn r Γ p a).map (.PropAssume c ·) else none
    | .And es =>
      if es.all (selfOk cs ss GT σ gk Γ) then
        (es[i - 1]?.bind (stepIn r Γ p)).map fun a => .And (es.set (i - 1) a)
      else none
    | .Or es =>
      if es.all (selfOk cs ss GT σ gk Γ) then
        (es[i - 1]?.bind (stepIn r Γ p)).map fun a => .Or (es.set (i - 1) a)
      else none
    | e => match view e with
      | none => none
      | some (op, es) => (es[i - 1]?.bind (stepIn r Γ p)).bind fun a =>
          if es.all (selfOk cs ss GT σ gk Γ) && opOk cs ss GT σ gk Γ op es (es.set (i - 1) a) then
            some (op (es.set (i - 1) a)) else none

end

/-! ## Environments -/

theorem bnd_bound {Γ : List (Id × Ty)} {vs : List Binding} (h : Bnd Γ vs) (e : Expr) :
    CtxBound Γ vs e := fun x _ => h x

theorem bnd_cons {Γ : List (Id × Ty)} {vs : List Binding} (h : Bnd Γ vs) (y : Id) (T : Ty)
    (v : Value) : Bnd ((y, T) :: Γ) (.Binding y v :: vs) := fun x =>
  CtxBound.cons (b := .Variable x) (fun z _ _ => h z) T v x (by simp [occurs_free])

theorem bnd_bind {Γ : List (Id × Ty)} {vs : List Binding} (h : Bnd Γ vs) {ids : List Id}
    {Ts : List Ty} {xs : List Value} {bs : List Binding} (hl : ids.length = Ts.length)
    (hb : bind_all ids xs = .Ok bs) : Bnd (ids.zip Ts ++ Γ) (bs ++ vs) := fun x => by
  rw [← append_env_eq]
  exact CtxBound.bind (b := .Variable x) hl hb (fun z _ _ => h z) x (by simp [occurs_free])

section
variable {O : Oracle} {P : Program}

theorem have_tcvl (hO : O.Sound) (hTW : O.TypingWF P) {gk : Ty → Bool} (hK : Known O P gk) :
    ∀ {Ts : List Ty} {vs : List Value}, (∀ T ∈ Ts, gk T = true) →
    (O.have_types P (.Env [] []) vs Ts = true ↔ TCVL O P Ts vs) := by
  intro Ts vs hT
  rw [Inox.Lowered.have_types_iff hO hTW]
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons h _ ih =>
      exact .cons ((hK.typed (hT _ (.head _)) _).1 h) (ih fun T hT' => hT T (.tail _ hT'))
  · intro h
    induction Ts generalizing vs with
    | nil => cases h; exact .nil
    | cons T Ts ih =>
      cases h with
      | cons h t =>
        exact .cons ((hK.typed (hT _ (.head _)) _).2 h) (ih (fun T hT' => hT T (.tail _ hT')) t)

theorem param_types_len : ∀ ps : List Param, (param_types ps).length = ps.length
  | [] => by simp [param_types]
  | .Param _ _ :: ps => by simp [param_types, param_types_len ps]

/-- The parameters of the names `ids` and the types `Ts`. -/
def mkPs (ids : List Id) (Ts : List Ty) : List Param := List.zipWith .Param ids Ts

theorem mkPs_eq : ∀ {ids : List Id} {Ts : List Ty}, ids.length = Ts.length →
    param_ids (mkPs ids Ts) = ids ∧ param_types (mkPs ids Ts) = Ts
  | [], [], _ => by simp [mkPs, param_ids, param_types]
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: ids, T :: Ts, h => by
    obtain ⟨h1, h2⟩ := mkPs_eq (ids := ids) (Ts := Ts) (by simpa using h)
    simp only [mkPs] at h1 h2
    simp [mkPs, param_ids, param_types, h1, h2]

theorem tcL_len {cs : List Constructor} {ss : List ADTSort} {GT : List (Id × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} : ∀ {es : List Expr} {Ts : List Ty},
    tcL cs ss GT σ Γ es = some Ts → Ts.length = es.length
  | [], Ts, h => by rw [tcL] at h; cases h; rfl
  | e :: es, Ts, h => by
    rw [tcL] at h
    split at h
    · next h2 => cases h; simp [tcL_len h2]
    · cases h

theorem forall₂_set {R : Expr → Expr → Prop} : ∀ {es : List Expr} {i : Nat} {t a : Expr},
    (∀ e ∈ es, R e e) → es[i]? = some t → R t a → List.Forall₂ R es (es.set i a)
  | [], _, _, _, _, h, _ => by simp at h
  | e :: es, 0, t, a, hs, h, ha => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact .cons ha (List.forall₂_same.2 fun e he => hs e (.tail _ he))
  | e :: es, i + 1, t, a, hs, h, ha =>
    .cons (hs e (.head _)) (forall₂_set (fun e he => hs e (.tail _ he)) (by simpa using h) ha)

theorem view_strict {e : Expr} {op : List Expr → Expr} {es : List Expr} (h : view e = some (op, es)) :
    op es = e ∧ Strict O P es.length op := by
  cases e
  case FiniteBag es T =>
    simp only [view, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp only [pairs_parts], by rw [parts_length]; exact strict_bag _ T⟩
  case FiniteMap es d K V =>
    simp only [view, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by rw [ofMap, pairs_parts], by rw [List.length_cons, parts_length]; exact strict_map _ K V⟩
  all_goals simp only [view, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals first
    | exact ⟨rfl, strict1 (by constructor)⟩
    | exact ⟨rfl, strict2 (by constructor)⟩
    | exact ⟨rfl, strict3 (by constructor)⟩
    | exact ⟨rfl, strictN (by constructor) _⟩
    | exact ⟨rfl, strict_app _⟩

/-- The types that a closure asks of its arguments are those that `tcE` has for its body. -/
theorem argTys_eq (hO : O.Sound) {σ : List (Id × Ty)} {tys : List TypeBinding} (hσ : TyAgree σ tys)
    (ps : List Param) : argTys O tys ps = lamTys σ ps := by
  rw [argTys, lamTys, Intended.soundRest_resolve_all_eq hO.toSoundRest, tyAgree_map hσ]

section
variable (hO : O.Sound) (hTW : O.TypingWF P) {gk : Ty → Bool} (hK : Known O P gk)
  {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ : List (Id × Ty)}
include hO hTW hK hGT

omit hO in
/-- A type-checked closure between types of `gk` takes arguments that are the same to results that
are. -/
theorem takes_of_tc {tys : List TypeBinding} (hσ : TyAgree σ tys) {Γ : List (Id × Ty)}
    {vs : List Binding} (hb : Bnd Γ vs) (hv : CtxV O P Γ vs) {ps : List Param} {b : Expr} {U : Ty}
    (hps : ∀ T ∈ lamTys σ ps, gk T = true) (hU : gk (erase U) = true)
    (ht : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U) :
    TakesSame O P ps b (.Env tys vs) :=
  takesSame_of_congruent hTW (hK.congr hps hU
    (.clo GT hGT σ Γ ht (bnd_bound hb _) hv hσ))

/-- A type-checked term of a type of `gk` has the same values as itself. -/
theorem sameAt_self {Γ : List (Id × Ty)} {e : Expr}
    (h : selfOk (pCs P) (pSs P) GT σ gk Γ e = true) : SameAt O P σ Γ e e := by
  intro tys vs hσ hb hv
  simp only [selfOk, Bool.or_eq_true] at h
  rcases h with h | h
  · cases e <;> simp only [isError, Bool.false_eq_true] at h
    exact .inl fun m x => by simp [eval]
  · split at h
    · next T ht =>
      have hC := takes_of_tc hTW hK hGT hσ hb hv (ps := []) (b := e) (U := T)
        (by simp [lamTys, param_types]) h (by simpa [param_ids] using ht)
      have hn : O.have_types P (.Env [] []) [] (erase_all (O.resolve_all tys (param_types []))) = true := by
        rw [show erase_all (O.resolve_all tys (param_types [])) = lamTys σ [] from argTys_eq hO hσ []]
        exact (have_tcvl hO hTW hK (by simp [lamTys, param_types])).2 (by
          simp only [lamTys, param_types, List.map_nil, erase_all]; exact .nil)
      have hi := fun x => apply_iff (P := P) hO (ps := []) (b := e) (tys := tys) (vars := vs)
        (bs := []) (vs := []) (by simp [param_ids, bind_all]) x
      exact SameVal.congr (up_eval hO _ _) (up_eval hO _ _) hi hi (hC [] [] hn hn fun _ _ => .nil)
    · cases h

omit hTW hK in
/-- Type-checked operands have values of type-checked closures. -/
theorem tcvl_of_eval {tys : List TypeBinding} (hσ : TyAgree σ tys) {Γ : List (Id × Ty)}
    {vs : List Binding} (hb : Bnd Γ vs) (hv : CtxV O P Γ vs) {m : Int} : ∀ {es : List Expr}
    {Ts : List Ty} {xs : List Value}, tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
    eval_list O P true m (.Env tys vs) es = .Ok xs → TCVL O P (erase_all Ts) xs
  | [], Ts, xs, ht, h => by
    rw [tcL] at ht; cases ht; rw [list_nil.1 h, erase_all]; exact .nil
  | e :: es, Ts, xs, ht, h => by
    rw [tcL] at ht
    split at ht
    · next T Ts' h1 h2 =>
      cases ht
      obtain ⟨x, xs, hx, hxs, rfl⟩ := list_cons.1 h
      rw [erase_all_cons]
      exact .cons (tcv_eval hO.toSoundRest (callMono_of_sound hO) m GT hGT σ Γ e T tys vs h1 hv
        (bnd_bound hb _) hσ x hx) (tcvl_of_eval hσ hb hv h2 hxs)
    · cases ht

/-- A step in the value of a let. -/
theorem sameAt_let {Γ : List (Id × Ty)} {x : Id} {v v' b : Expr} {T T' U : Ty}
    (hv : tcE (pCs P) (pSs P) GT σ Γ v = some T) (hv' : tcE (pCs P) (pSs P) GT σ Γ v' = some T')
    (hTT : erase T = erase T') (hT : gk (erase T) = true)
    (hs : erase (esubst (fun x => σ.lookup x) T) = erase T)
    (hb : tcE (pCs P) (pSs P) GT σ ((x, erase T) :: Γ) b = some U) (hU : gk (erase U) = true)
    (h : SameAt O P σ Γ v v') : SameAt O P σ Γ (.Let x v b) (.Let x v' b) := by
  intro tys vs hσ hB hV
  have hl : lamTys σ [.Param x T] = [erase T] := by
    simp only [lamTys, param_types, List.map_cons, List.map_nil, erase_all, hs]
  have hC := takes_of_tc hTW hK hGT hσ hB hV (ps := [.Param x T]) (b := b) (U := U)
    (by rw [hl]; simpa using hT) hU (by rw [hl]; simpa [param_ids] using hb)
  have typed : ∀ {e : Expr} {T' : Ty}, tcE (pCs P) (pSs P) GT σ Γ e = some T' → erase T = erase T' →
      ∀ m w, eval O P true m (.Env tys vs) e = .Ok w →
      O.have_types P (.Env [] []) [w] (argTys O tys [.Param x T]) = true := by
    intro e T' he hE m w hw
    rw [argTys_eq hO hσ, hl]
    refine (have_tcvl hO hTW hK (by simpa using hT)).2 (.cons ?_ .nil)
    rw [hE]
    exact tcv_eval hO.toSoundRest (callMono_of_sound hO) m GT hGT σ Γ e T' tys vs he hV
      (bnd_bound hB _) hσ w hw
  exact sameVal_let hO hC (h tys vs hσ hB hV) (typed hv rfl) (typed hv' hTT)

omit hTW hK in
/-- A step in the body of a let. -/
theorem sameAt_let_body {Γ : List (Id × Ty)} {x : Id} {v b b' : Expr} {T : Ty}
    (hv : tcE (pCs P) (pSs P) GT σ Γ v = some T) (h : SameAt O P σ ((x, T) :: Γ) b b') :
    SameAt O P σ Γ (.Let x v b) (.Let x v b') := by
  intro tys vs hσ hB hV
  exact sameVal_let_body hO (fun _ => rfl) fun m w hw => h tys _ hσ (bnd_cons hB x T w)
    (ctxV_cons hV x (tcv_eval hO.toSoundRest (callMono_of_sound hO) m GT hGT σ Γ v T tys vs hv hV
      (bnd_bound hB _) hσ w hw))

omit hGT in
/-- A step in the body of a lambda. -/
theorem sameAt_lambda {Γ : List (Id × Ty)} {ps : List Param} {b b' : Expr}
    (hps : ∀ T ∈ lamTys σ ps, gk T = true)
    (h : SameAt O P σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b b') :
    SameAt O P σ Γ (.Lambda ps b) (.Lambda ps b') := by
  intro tys vs hσ hB hV
  refine sameVal_lambda hO rfl fun ws bs bs' hw hb hb' => ?_
  rw [hb] at hb'; cases hb'
  rw [argTys_eq hO hσ, have_tcvl hO hTW hK hps] at hw
  refine h tys _ hσ (bnd_bind hB ?_ hb) ?_
  · rw [param_ids_length, lamTys, erase_all_len, List.length_map, param_types_len]
  · rw [← append_env_eq]
    exact ctxV_bind hV (by rw [lamTys, erase_all_erase_all]; exact hw) hb

/-- A step in the operands of an operation. -/
theorem sameAt_op {Γ : List (Id × Ty)} {op : List Expr → Expr} {es es' : List Expr}
    (hop : Strict O P es.length op) (hk : opOk (pCs P) (pSs P) GT σ gk Γ op es es' = true)
    (h : List.Forall₂ (SameAt O P σ Γ) es es') : SameAt O P σ Γ (op es) (op es') := by
  intro tys vs hσ hB hV
  rw [opOk] at hk
  split at hk
  · next Ts Ts' ht ht' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
    obtain ⟨⟨⟨⟨hE, hG⟩, hS⟩, hn⟩, hU⟩ := hk
    split at hU
    · next U hb =>
      have hlen : (opIds es.length).length = Ts.length := by
        rw [tcL_len ht]; simp [opIds]
      obtain ⟨h1, h2⟩ := mkPs_eq hlen
      have hl : lamTys σ (mkPs (opIds es.length) Ts) = erase_all Ts := by
        rw [lamTys, h2, etysEq_eq hS]
      have hC := takes_of_tc hTW hK hGT hσ (Γ := []) (vs := [])
        (fun x => by simp [ibVarTy, lookup_var]) ctxV_nil
        (ps := mkPs (opIds es.length) Ts) (U := U)
        (b := op ((param_ids (mkPs (opIds es.length) Ts)).map .Variable))
        (by rw [hl]; exact hG) hU (by rw [hl, h1, List.append_nil]; exact hb)
      refine sameVal_strict hO hop (by rw [h1]; exact hn)
        (by rw [← param_ids_length, h1]; simp [opIds]) hC rfl
        (h.imp fun _ _ h => h tys vs hσ hB hV) (fun m xs hx => ?_) (fun m xs hx => ?_)
      · rw [argTys_eq hO hσ, hl]
        exact (have_tcvl hO hTW hK hG).2 (tcvl_of_eval hO hGT hσ hB hV ht hx)
      · rw [argTys_eq hO hσ, hl, etysEq_eq hE]
        exact (have_tcvl hO hTW hK (by rw [← etysEq_eq hE]; exact hG)).2
          (tcvl_of_eval hO hGT hσ hB hV ht' hx)
    · cases hU
  · cases hk

/-- The step at the position gives a term of the same values. -/
theorem stepIn_same {r : List (Id × Ty) → Expr → Option Expr}
    (hr : ∀ Γ e e', r Γ e = some e' → SameAt O P σ Γ e e') : ∀ (p : List Nat) (Γ : List (Id × Ty))
    (e e' : Expr), stepIn (pCs P) (pSs P) GT σ gk r Γ p e = some e' → SameAt O P σ Γ e e'
  | [], Γ, e, e', h => hr Γ e e' (by simpa only [stepIn] using h)
  | i :: p, Γ, e, e', h => by
    have self := fun {Γ : List (Id × Ty)} {e : Expr} => sameAt_self hO hTW hK hGT (σ := σ) (Γ := Γ) (e := e)
    have ih := stepIn_same hr p
    have list : ∀ {es : List Expr} {a : Expr}, es.all (selfOk (pCs P) (pSs P) GT σ gk Γ) = true →
        es[i - 1]?.bind (stepIn (pCs P) (pSs P) GT σ gk r Γ p) = some a →
        List.Forall₂ (SameAt O P σ Γ) es (es.set (i - 1) a) := by
      intro es a hs ha
      obtain ⟨t, ht, ha⟩ := Option.bind_eq_some_iff.1 ha
      exact forall₂_set (fun e he => self (List.all_eq_true.1 hs e he)) ht (ih Γ t a ha)
    rw [stepIn.eq_def] at h
    simp only at h
    split at h
    · next x v b =>
      split at h
      · cases h
      · next T hT =>
        split at h
        · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
          exact sameAt_let_body hO hGT hT (ih _ _ _ hb)
        · split at h
          · next q =>
            obtain ⟨v', hv, h⟩ := Option.bind_eq_some_iff.1 h
            simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at h
            obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩ := h
            split at h1
            · next T' hT' =>
              split at h4
              · next U hU =>
                exact sameAt_let hO hTW hK hGT hT hT' (etyEq_eq h1) h2 (etyEq_eq h3) hU h4
                  (stepIn_same hr q _ _ _ hv)
              · cases h4
            · cases h1
          · cases h
    · next ps b =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, List.all_eq_true] at hc
        obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
        exact sameAt_lambda hO hTW hK hc.2 (ih _ _ _ hb)
      · cases h
    · next c a b =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fun tys vs h1 h2 h3 => sameVal_if hO (ih _ _ _ hs tys vs h1 h2 h3)
          (fun _ => self hc.1.2 tys vs h1 h2 h3) fun _ => self hc.2 tys vs h1 h2 h3
      · split at h
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
          exact fun tys vs h1 h2 h3 => sameVal_if hO (self hc.1.2 tys vs h1 h2 h3)
            (fun _ => ih _ _ _ hs tys vs h1 h2 h3) fun _ => self hc.2 tys vs h1 h2 h3
        · split at h
          · next hc =>
            simp only [Bool.and_eq_true] at hc
            obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
            exact fun tys vs h1 h2 h3 => sameVal_if hO (self hc.1.2 tys vs h1 h2 h3)
              (fun _ => self hc.2 tys vs h1 h2 h3) fun _ => ih _ _ _ hs tys vs h1 h2 h3
          · cases h
    · next c a =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fun tys vs h1 h2 h3 => sameVal_assume hO (ih _ _ _ hs tys vs h1 h2 h3)
          fun _ => self hc.2 tys vs h1 h2 h3
      · split at h
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
          exact fun tys vs h1 h2 h3 => sameVal_assume hO (self hc.2 tys vs h1 h2 h3)
            fun _ => ih _ _ _ hs tys vs h1 h2 h3
        · cases h
    · next c a =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fun tys vs h1 h2 h3 => sameVal_implies hO (ih _ _ _ hs tys vs h1 h2 h3)
          fun _ => self hc.2 tys vs h1 h2 h3
      · split at h
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
          exact fun tys vs h1 h2 h3 => sameVal_implies hO (self hc.2 tys vs h1 h2 h3)
            fun _ => ih _ _ _ hs tys vs h1 h2 h3
        · cases h
    · split at h
      · obtain ⟨c', hs, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fun tys vs h1 h2 h3 => sameVal_propAssume hO (ih _ _ _ hs tys vs h1 h2 h3)
      · cases h
    · split at h
      · next hc =>
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fun tys vs h1 h2 h3 => sameVal_and hO
          ((list hc ha).imp fun _ _ h => h tys vs h1 h2 h3)
      · cases h
    · split at h
      · next hc =>
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
        exact fun tys vs h1 h2 h3 => sameVal_or hO
          ((list hc ha).imp fun _ _ h => h tys vs h1 h2 h3)
      · cases h
    · split at h
      · cases h
      · next op es hw =>
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · next hc =>
          cases h
          simp only [Bool.and_eq_true] at hc
          obtain ⟨rfl, hop⟩ := view_strict (O := O) (P := P) hw
          exact sameAt_op hO hTW hK hGT hop hc.2 (list hc.1 ha)
        · cases h
termination_by p => p.length

end
end
end Inox.Joined
