/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Sexp
import Inox.Encoded
import Inox.ExprEq

/-!
# The input of a certificate in the semantics

The `input` section of a certificate holds the definitions of the program that the solver was
given and each constraint with the term that the encoders make of it, and the body of each
function after the encoders. This module reads them as expressions of the semantics
(`readExpr`), for the expressions that the theorem on the encoder of bags covers
(`Inox.Encoded.Encodes`), decides whether an encoded expression is what the encoder makes of
its expression (`encodesCheck`), and states what that gives for a certificate
(`covers_encoded`): where its constraints all evaluate to `true` in a program that has the
functions of the input, so do their encoded terms in a program that has their bodies after the
encoders and that defines the datatype of the encoder as the encoder does, on values of the
free variables that relate.

`covers` says of a certificate which of its constraints the theorem covers, and what the first
of the others has that isn't read.
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Typing Logos

/-- The equality of types of `PureTy` (`tyBeq`). -/
def tyEq (a b : Ty) : Bool := tyBeq a b
/-- The equality of lists of types (`tysBeq`). -/
def tysEq (as bs : List Ty) : Bool := tysBeq as bs

theorem tyEq_eq {a b : Ty} (h : tyEq a b = true) : a = b := tyBeq_eq a b h
theorem tysEq_eq {a b : List Ty} (h : tysEq a b = true) : a = b := tysBeq_eq a b h

theorem lookup_cons (x y : Id) (kx : Kind) (Γ : List (Id × Kind)) :
    ((x, kx) :: Γ).lookup y = if y = x then some kx else Γ.lookup y := by
  by_cases h : y = x
  · simp [List.lookup, h]
  · have hb : (y == x) = false := by simpa using h
    simp [List.lookup, h, hb]

theorem mem_of_lookup {β : Type} : ∀ {l : List (Id × β)} {c : Id} {v : β},
    l.lookup c = some v → (c, v) ∈ l
  | [], _, _, h => by simp at h
  | (d, w) :: l, c, v, h => by
    by_cases hcd : c = d
    · subst hcd
      simp [List.lookup] at h
      simp [h]
    · have hb : (c == d) = false := by simpa using hcd
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- A signature as the checks compute with it. -/
structure CSig where
  ctors : List (Id × Id × List (Id × Kind))
  /-- The functions, with the elements of bags that their type parameters stand for and the kinds
  of their parameters and of their result. -/
  funs : List (Id × List Nat × List Kind × Kind)
  unint : List (Id × List Nat × List Kind × Kind)
  flat : List (Id × List Nat)
  sorts : List (Id × List Id × List (Id × List Param))
  /-- Of the elements of bags of each type, the kind of the values, whether they have no bags in
  them, and whether quantifiers may range over them. -/
  elems : List (Kind × Bool × Bool)
  /-- The kind of the type parameters of the sorts of `sorts`. -/
  paramKind : Kind
  extEq : Bool
  /-- The functions with type parameters called at types that aren't those of elements: the
  function, the type arguments and the kinds of its parameters and result. -/
  funsAt : List (Id × List Ty × List Kind × Kind) := []
  /-- The constructors of the sorts with type parameters, whose fields refer to them by their
  position. -/
  pctors : List (Id × Id × List (Id × Kind)) := []
  merge : Option (Id × Id) := none
  /-- The functions that the predicates of refined types of quantified parameters may call,
  with their parameters and their bodies, the same on both sides of the encoders. -/
  calls : List (Id × List Id × Expr) := []
  /-- The invariants of the sorts: the sort and the function of `calls`. -/
  invs : List (Id × Id) := []

/-- The equality of the predicates of `PureExpr` (`exprBeq`). -/
def exprEq (a b : Expr) : Bool := exprBeq a b

theorem exprEq_eq {a b : Expr} (h : exprEq a b = true) : a = b := exprBeq_eq a b h

/-- The entry of `f` at the elements `is`. -/
def entryAt {β : Type} (l : List (Id × List Nat × β)) (f : Id) (is : List Nat) : Option β :=
  (l.find? fun e => e.1 == f && e.2.1 == is).map (·.2.2)

theorem entryAt_mem {β : Type} {l : List (Id × List Nat × β)} {f : Id} {is : List Nat} {x : β}
    (h : entryAt l f is = some x) : (f, is, x) ∈ l := by
  unfold entryAt at h
  obtain ⟨⟨f', is', x'⟩, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact List.mem_of_find?_eq_some he

/-- The entry of `f` at the type arguments `tps`. -/
def entryOf {β : Type} (l : List (Id × List Ty × β)) (f : Id) (tps : List Ty) : Option β :=
  (l.find? fun e => e.1 == f && tysEq e.2.1 tps).map (·.2.2)

theorem entryOf_mem {β : Type} {l : List (Id × List Ty × β)} {f : Id} {tps : List Ty} {x : β}
    (h : entryOf l f tps = some x) : (f, tps, x) ∈ l := by
  unfold entryOf at h
  obtain ⟨⟨f', tps', x'⟩, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, h2⟩ := hp
  cases tysEq_eq h2
  exact List.mem_of_find?_eq_some he

def CSig.sig (S : CSig) : Sig where
  ctors c := S.ctors.lookup c
  funs f is := entryAt S.funs f is
  unint f is := entryAt S.unint f is
  flat f is := S.flat.contains (f, is)
  sorts s := S.sorts.lookup s
  elemKind i := match S.elems[i]? with | some e => e.1 | none => .elem i
  paramKind := S.paramKind
  flatElem i := match S.elems[i]? with | some e => e.2.1 | none => false
  quant i := match S.elems[i]? with | some e => e.2.2 | none => false
  extEq := S.extEq
  funsAt f tps := entryOf S.funsAt f tps
  pctors c := S.pctors.lookup c
  merge := S.merge
  calls f := S.calls.lookup f
  invs s := S.invs.lookup s

/-- The types of the elements of bags in a context: each with the elements that it is the type of.
Several types may be of the same elements, such as a type parameter of a function and the type that
it stands for. -/
abbrev Types := List (Nat × Ty)

/-- `T` is a type of the elements `i`. -/
def TeOf (Te : Types) (i : Nat) (T : Ty) : Prop := (i, T) ∈ Te

/-- The types `tps` are of the elements `is`. -/
def typesAt (Te : Types) : List Nat → List Ty → Bool
  | [], [] => true
  | i :: is, t :: ts => Te.any (fun p => p.1 == i && tyEq p.2 t) && typesAt Te is ts
  | _, _ => false

theorem typesAt_sound {Te : Types} : ∀ {is : List Nat} {ts : List Ty},
    typesAt Te is ts = true → ElemTys (TeOf Te) is ts
  | [], [], _ => .nil
  | i :: is, t :: ts, h => by
    simp only [typesAt, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨j, u⟩, hm, rfl, hu⟩, hr⟩ := h
    cases tyEq_eq hu
    exact .cons hm (typesAt_sound hr)
  | [], _ :: _, h | _ :: _, [], h => by simp [typesAt] at h

/-- The kinds of the parameters and of the result of `f` in `l` at the type arguments `tps`, where
these are types of elements; without operations of bags, where `u`. -/
def CSig.entry (S : CSig) (l : List (Id × List Nat × List Kind × Kind)) (Te : Types) (f : Id)
    (tps : List Ty) (u : Bool) : Option (List Kind × Kind) :=
  l.findSome? fun e =>
    if e.1 == f && typesAt Te e.2.1 tps && (!u || S.flat.contains (f, e.2.1)) then
      entryAt l f e.2.1
    else none

theorem CSig.entry_sound {S : CSig} {l : List (Id × List Nat × List Kind × Kind)} {Te : Types}
    {f : Id} {tps : List Ty} {u : Bool} {x : List Kind × Kind} (h : S.entry l Te f tps u = some x) :
    ∃ is, entryAt l f is = some x ∧ ElemTys (TeOf Te) is tps ∧
      (u = true → S.sig.flat f is = true) := by
  obtain ⟨e, _, he⟩ := List.exists_of_findSome?_eq_some h
  split at he
  · next hc =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
    exact ⟨_, he, typesAt_sound hc.1.2, fun hu => hc.2.resolve_left (by simp [hu])⟩
  · cases he

/-- Whether an expression is a predicate on `x` of `PureExpr`. -/
def pureExprCheck (x : Id) : Expr → Bool
  | .Variable y => y == x
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | .Plus a b | .Minus a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b => pureExprCheck x a && pureExprCheck x b
  | .Not a => pureExprCheck x a
  | .Times a b | .Implies a b | .Assume a b => pureExprCheck x a && pureExprCheck x b
  | .Equals a b => pureExprCheck x a && pureExprCheck x b &&
      (Inox.Typing.scalarOut a || Inox.Typing.scalarOut b)
  | _ => false

theorem pureExprCheck_sound {x : Id} : ∀ {e : Expr}, pureExprCheck x e = true → PureExpr x e
  | .Variable y, h => by simp only [pureExprCheck, beq_iff_eq] at h; subst h; exact .var
  | .IntegerLiteral _, _ => .int _
  | .BooleanLiteral _, _ => .bool _
  | .Plus a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .plus (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Minus a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .minus (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .LessThan a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .lt (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .GreaterThan a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .gt (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .LessEquals a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .le (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .GreaterEquals a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .ge (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Not a, h => by
    simp only [pureExprCheck] at h
    exact .not (pureExprCheck_sound h)
  | .Times a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .times (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Implies a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .implies (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Assume a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .assume (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Equals a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    exact .eq (pureExprCheck_sound h.1.1) (pureExprCheck_sound h.1.2) h.2

/-- Whether a type is of `FlatTy`. -/
def flatCheck : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .RefinementType _ t _ => flatCheck t
  | _ => false

theorem flatCheck_sound : ∀ {t : Ty}, flatCheck t = true → FlatTy t
  | .IntegerType, _ => .int
  | .BooleanType, _ => .bool
  | .UnitType, _ => .prim .unit
  | .CharType, _ => .prim .char
  | .RealType, _ => .prim .real
  | .StringType, _ => .prim .string
  | .BVType _ _, _ => .prim (.bv _ _)
  | .FPType _ _, _ => .prim (.fp _ _)
  | .RoundingModeType, _ => .prim .rm
  | .RefinementType _ t _, h => .refine (flatCheck_sound (by simpa [flatCheck] using h))

/-- Whether the predicate of a component of a dependent tuple, if it has one, calls only the
functions of `S.calls` and refers only to its own variable and to those of `X`. -/
def sigPredCheck (S : CSig) (X : List Id) : Ty → Bool
  | .RefinementType y _ p => Inox.CallPred.callCheck S.sig.calls (y :: predVars p) p p &&
      (predVars p).all (fun z => z == y || X.contains z)
  | _ => true

/-- Whether the predicates of the components of a dependent tuple satisfy `sigPredCheck`, each
in scope of the earlier components. -/
def sigCheck (S : CSig) : List Id → List Param → Ty → Bool
  | X, [], u => sigPredCheck S X u
  | X, .Param x t :: ps, u => sigPredCheck S X t && sigCheck S (x :: X) ps u

theorem sigPredCheck_sound {S : CSig} {X : List Id} :
    ∀ {t : Ty}, sigPredCheck S X t = true → SigPred (Inox.CallPred.Pred S.sig.calls) X t
  | .RefinementType y t p, h => by
    simp only [sigPredCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.contains_iff_mem] at h
    exact ⟨(Inox.CallPred.callCheck_sound h.1).2, h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType _ _, _
  | .FunctionType _ _, _ | .ADTType _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ => trivial

theorem sigCheck_sound {S : CSig} {u : Ty} :
    ∀ {X : List Id} {ps : List Param}, sigCheck S X ps u = true →
      SigOk (Inox.CallPred.Pred S.sig.calls) X ps u
  | X, [], h => by simp only [sigCheck] at h; exact sigPredCheck_sound h
  | X, .Param x t :: ps, h => by
    simp only [sigCheck, Bool.and_eq_true] at h
    exact ⟨sigPredCheck_sound h.1, sigCheck_sound h.2⟩

theorem sizeOf_baseTy_le (t : Ty) : sizeOf (baseTy t) ≤ sizeOf t := by
  cases t <;> simp [baseTy]; omega

mutual
/-- Whether a type is of `PureTy`, with the type parameters `B`. -/
def pureCheck (S : CSig) (B : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TypeParameter a => B.contains a
  | .ADTType s args =>
    (match S.sorts.lookup s with
      | some (tps, _) => args.length == tps.length
      | none => false) && pureChecks S B args
  | .RefinementType x t p => pureCheck S B t &&
      Inox.CallPred.callCheck S.sig.calls (x :: predVars p) p p && (predVars p).all (· == x)
  | .MapType k t => pureCheck S B k && flatCheck k && pureCheck S B t && flatCheck t
  | .TupleType ts => pureAll S B ts
  | .SetType t => pureCheck S B t && flatCheck t
  | .SigmaType ps u => pureParams S B ps && pureCheck S B (baseTy u) && sigCheck S [] ps u
  | _ => false
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals (try have := sizeOf_baseTy_le u)
  all_goals omega
/-- Whether the types of parameters, without their refinements at the top, are of `PureTy`. -/
def pureParams (S : CSig) (B : List Id) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => pureCheck S B (baseTy t) && pureParams S B ps
termination_by ps => sizeOf ps
decreasing_by all_goals (simp_wf; first | omega | (have := sizeOf_baseTy_le t; omega))
def pureAll (S : CSig) (B : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => pureCheck S B t && pureAll S B ts
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
def pureChecks (S : CSig) (B : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => pureCheck S B t && kindEq (pureKind S.paramKind t) S.paramKind && pureChecks S B ts
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

mutual
theorem pureCheck_sound {S : CSig} {B : List Id} :
    ∀ {t : Ty}, pureCheck S B t = true →
      PureTy S.sig.sorts S.sig.ok (Inox.CallPred.Pred S.sig.calls) B t
  | .IntegerType, _ => .int B
  | .BooleanType, _ => .bool B
  | .UnitType, _ => .prim B .unit
  | .CharType, _ => .prim B .char
  | .RealType, _ => .prim B .real
  | .StringType, _ => .prim B .string
  | .BVType _ _, _ => .prim B (.bv _ _)
  | .FPType _ _, _ => .prim B (.fp _ _)
  | .RoundingModeType, _ => .prim B .rm
  | .TypeParameter a, h => .tparam (by simpa [pureCheck] using h)
  | .ADTType s args, h => by
    simp only [pureCheck, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · next tps ctors hl =>
      obtain ⟨ha, hok⟩ := pureChecks_sound h2
      exact .adt (by simpa [CSig.sig] using hl) (by simpa using h1) ha hok
    · cases h1
  | .RefinementType x t p, h => by
    simp only [pureCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    exact .refine (pureCheck_sound h.1.1) (Inox.CallPred.callCheck_sound h.1.2).2 h.2
  | .SigmaType ps u, h => by
    simp only [pureCheck, Bool.and_eq_true] at h
    exact .sigma (pureParams_sound h.1.1) (pureCheck_sound h.1.2) (sigCheck_sound h.2)
  | .BagType _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h => by
    simp [pureCheck] at h
  | .MapType k t, h => by
    simp only [pureCheck, Bool.and_eq_true] at h
    exact .map (pureCheck_sound h.1.1.1) (flatCheck_sound h.1.1.2) (pureCheck_sound h.1.2)
      (flatCheck_sound h.2)
  | .TupleType ts, h => by
    simp only [pureCheck] at h
    exact .tuple (pureAll_sound h)
  | .SetType t, h => by
    simp only [pureCheck, Bool.and_eq_true] at h
    exact .set (pureCheck_sound h.1) (flatCheck_sound h.2)
termination_by t _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals (try have := sizeOf_baseTy_le u)
  all_goals omega
theorem pureParams_sound {S : CSig} {B : List Id} :
    ∀ {ps : List Param}, pureParams S B ps = true →
      ∀ p ∈ ps, PureTy S.sig.sorts S.sig.ok (Inox.CallPred.Pred S.sig.calls) B (baseTy (paramTy p))
  | [], _ => by simp
  | .Param x t :: ps, h => by
    have key : pureCheck S B (baseTy t) = true ∧ pureParams S B ps = true := by
      simpa [pureParams] using h
    have p1 := pureCheck_sound key.1
    have p2 := pureParams_sound key.2
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · simpa [paramTy] using p1
    · exact p2 p hp
termination_by ps _ => sizeOf ps
decreasing_by
  all_goals simp_wf
  all_goals (have := sizeOf_baseTy_le t; omega)
theorem pureAll_sound {S : CSig} {B : List Id} :
    ∀ {ts : List Ty}, pureAll S B ts = true →
      ∀ t ∈ ts, PureTy S.sig.sorts S.sig.ok (Inox.CallPred.Pred S.sig.calls) B t
  | [], _ => by simp
  | t :: ts, h => by
    simp only [pureAll, Bool.and_eq_true] at h
    have p1 := pureCheck_sound h.1
    have p2 := pureAll_sound h.2
    intro t' ht'
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact p1
    · exact p2 t' ht'
termination_by ts _ => sizeOf ts
decreasing_by
  all_goals simp_wf
  all_goals omega
theorem pureChecks_sound {S : CSig} {B : List Id} :
    ∀ {ts : List Ty}, pureChecks S B ts = true →
      (∀ t ∈ ts, PureTy S.sig.sorts S.sig.ok (Inox.CallPred.Pred S.sig.calls) B t) ∧
        (∀ t ∈ ts, S.sig.ok t)
  | [], _ => ⟨by simp, by simp⟩
  | t :: ts, h => by
    simp only [pureChecks, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨g1, g2⟩ := pureChecks_sound h3
    have p1 := pureCheck_sound h1
    refine ⟨fun t' ht' => ?_, fun t' ht' => ?_⟩
    · rcases List.mem_cons.1 ht' with rfl | ht'
      · exact p1
      · exact g1 t' ht'
    · rcases List.mem_cons.1 ht' with rfl | ht'
      · exact kindEq_eq h2
      · exact g2 t' ht'
termination_by ts _ => sizeOf ts
decreasing_by all_goals simp_wf; omega
end

/-- The equality of lists of fields. -/
def fieldsEq : List (Id × Kind) → List (Id × Kind) → Bool
  | [], [] => true
  | (f, k) :: r, (f', k') :: r' => f == f' && kindEq k k' && fieldsEq r r'
  | _, _ => false

theorem fieldsEq_eq : ∀ {a b : List (Id × Kind)}, fieldsEq a b = true → a = b
  | [], [], _ => rfl
  | (f, k) :: r, (f', k') :: r', h => by
    simp only [fieldsEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, kindEq_eq h.1.2, fieldsEq_eq h.2]

/-- Whether the sorts of the signature are well formed and their constructors have the kinds of
their fields. -/
def sortOk (S : CSig) : Id × List Id × List (Id × List Param) → Bool
  | (s, tps, ctors) => ctors.all fun (c, ps) =>
    ps.all (fun p => pureCheck S tps (paramTy p)) &&
      match S.ctors.lookup c with
      | some (s', fs) => s' == s &&
          fieldsEq fs (ps.map fun p => (paramId p, pureKind S.paramKind (paramTy p)))
      | none => false

def sigOk (S : CSig) : Bool :=
  S.sorts.all (sortOk S) && S.invs.all (fun (_, f) => (S.calls.lookup f).isSome)

theorem sigOk_sound {S : CSig} (h : sigOk S = true) : S.sig.Ok := by
  have get : ∀ s tps ctors, S.sig.sorts s = some (tps, ctors) → ∀ c ps, (c, ps) ∈ ctors →
      (ps.all (fun p => pureCheck S tps (paramTy p)) &&
        match S.ctors.lookup c with
        | some (s', fs) => s' == s &&
            fieldsEq fs (ps.map fun p => (paramId p, pureKind S.paramKind (paramTy p)))
        | none => false) = true := by
    intro s tps ctors hs c ps hc
    have h1 := List.all_eq_true.1 (by simp only [sigOk, Bool.and_eq_true] at h; exact h.1) _
      (mem_of_lookup (by simpa [CSig.sig] using hs))
    exact List.all_eq_true.1 h1 _ hc
  refine ⟨fun s tps ctors hs c ps hc p hp => ?_, fun s tps ctors hs c ps hc => ?_,
    fun s f hf => ?_⟩
  rotate_left 2
  · simp only [sigOk, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 _ (mem_of_lookup (by simpa [CSig.sig] using hf))
    simp only [Option.isSome_iff_exists] at this
    obtain ⟨⟨ps, body⟩, hb⟩ := this
    exact ⟨ps, body, by simpa [CSig.sig] using hb⟩
  · have h2 := get s tps ctors hs c ps hc
    simp only [Bool.and_eq_true, List.all_eq_true] at h2
    exact pureCheck_sound (h2.1 p hp)
  · have h2 := get s tps ctors hs c ps hc
    simp only [Bool.and_eq_true] at h2
    obtain ⟨_, h2⟩ := h2
    split at h2
    · next s' fs hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨rfl, h3⟩ := h2
      simp only [CSig.sig, hl, fieldsEq_eq h3]
    · cases h2

/-- The equality of parameters. -/
def paramsEq : List Param → List Param → Bool
  | [], [] => true
  | .Param x t :: ps, .Param x' t' :: ps' => x == x' && tyEq t t' && paramsEq ps ps'
  | _, _ => false

theorem paramsEq_eq : ∀ {a b : List Param}, paramsEq a b = true → a = b
  | [], [], _ => rfl
  | .Param x t :: ps, .Param x' t' :: ps', h => by
    simp only [paramsEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, tyEq_eq h.1.2, paramsEq_eq h.2]

/-- Whether a type is of `Inhab`. -/
def inhabCheck (S : CSig) (Te : Types) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .TypeParameter a => Te.any fun p => tyEq p.2 (.TypeParameter a) && S.sig.quant p.1 &&
      inhKind (S.sig.elemKind p.1)
  | _ => false

theorem inhabCheck_sound {S : CSig} {Te : Types} : ∀ {t : Ty}, inhabCheck S Te t = true →
    Inhab S.sig (TeOf Te) t
  | .IntegerType, _ => .int
  | .BooleanType, _ => .bool
  | .TypeParameter a, h => by
    simp only [inhabCheck, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨i, T⟩, hm, ⟨hT, hq⟩, hi⟩ := h
    cases tyEq_eq hT
    exact .elem hm hq hi
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .RefinementType _ _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [inhabCheck] at h

/-- The variables other than `ids`. -/
def dropIds (ids : List Id) (Γ : List (Id × Kind)) : List (Id × Kind) :=
  Γ.filter fun p => !ids.contains p.1

theorem lookup_drop (ids : List Id) : ∀ (Γ : List (Id × Kind)) (x : Id),
    (dropIds ids Γ).lookup x = if x ∈ ids then none else Γ.lookup x
  | [], x => by simp [dropIds]
  | (y, k) :: Γ, x => by
    have ih := lookup_drop ids Γ x
    simp only [dropIds] at ih ⊢
    rw [List.filter_cons]
    by_cases hy : y ∈ ids
    · have hc : ids.contains y = true := by simpa using hy
      simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, ih]
      by_cases hx : x ∈ ids
      · simp [hx]
      · have hb : (x == y) = false := by simpa using (fun e : x = y => hx (e ▸ hy))
        simp [hx, List.lookup, hb]
    · have hc : ids.contains y = false := by simpa using hy
      simp only [hc, Bool.not_false, ite_true]
      by_cases hxy : x = y
      · subst hxy
        simp [List.lookup, hy]
      · have hb : (x == y) = false := by simpa using hxy
        simp only [List.lookup, hb, ih]

mutual
/-- Whether two types of quantified parameters are the same: equal types of `tyEq`, where
refinements, also in the arguments of sorts and in maps, may have equal predicates of
`CallExpr`. -/
def paramTyEq (S : CSig) : Ty → Ty → Bool
  | .RefinementType y b p, .RefinementType y' b' p' =>
    y == y' && paramTyEq S b b' &&
      (exprEq p p' || Inox.CallPred.callCheck S.sig.calls (y :: predVars p) p p')
  | .ADTType s as, .ADTType s' bs => s == s' && paramTysEq S as bs
  | .MapType k v, .MapType k' v' => paramTyEq S k k' && paramTyEq S v v'
  | .TupleType as, .TupleType bs => paramTysEq S as bs
  | .SetType a, .SetType b => paramTyEq S a b
  | .SigmaType ps u, .SigmaType ps' u' => paramPsEq S ps ps' && paramTyEq S u u'
  | t, t' => tyEq t t'
def paramTysEq (S : CSig) : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, t' :: ts' => paramTyEq S t t' && paramTysEq S ts ts'
  | _, _ => false
def paramPsEq (S : CSig) : List Param → List Param → Bool
  | [], [] => true
  | .Param x t :: ps, .Param x' t' :: ps' => x == x' && paramTyEq S t t' && paramPsEq S ps ps'
  | _, _ => false
end

theorem paramTyEq_eq {S : CSig} {t t' : Ty} : paramTyEq S t t' = true → t = t' := by
  induction t, t' using paramTyEq.induct (motive_3 := fun ts ts' =>
      paramTysEq S ts ts' = true → ts = ts') (motive_2 := fun ps ps' =>
      paramPsEq S ps ps' = true → ps = ps') with
  | case1 y b p y' b' p' ih =>
    intro h
    simp only [paramTyEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hb⟩, hp⟩ := h
    rw [ih hb]
    rcases hp with hp | hp
    · rw [exprEq_eq hp]
    · rw [(Inox.CallPred.callCheck_sound hp).1]
  | case2 s as s' bs ih =>
    intro h
    simp only [paramTyEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, ih h.2]
  | case3 k v k' v' ihk ihv =>
    intro h
    simp only [paramTyEq, Bool.and_eq_true] at h
    rw [ihk h.1, ihv h.2]
  | case4 as bs ih =>
    intro h
    simp only [paramTyEq] at h
    rw [ih h]
  | case5 a b ih =>
    intro h
    simp only [paramTyEq] at h
    rw [ih h]
  | case6 ps u ps' u' ihp ihu =>
    intro h
    simp only [paramTyEq, Bool.and_eq_true] at h
    rw [ihp h.1, ihu h.2]
  | case7 =>
    intro h
    unfold paramTyEq at h
    split at h <;> first | (exact tyEq_eq h) | (exfalso; solve_by_elim)
  | case8 => rfl
  | case9 t ts t' ts' ih ihs =>
    rename_i h
    simp only [paramTysEq, Bool.and_eq_true] at h
    rw [ih h.1, ihs h.2]
  | case10 =>
    rename_i h
    unfold paramTysEq at h
    split at h <;> first | (simp at h; done) | (exfalso; solve_by_elim)
  | case11 => rfl
  | case12 x t ps x' t' ps' ih ihs =>
    rename_i h
    simp only [paramPsEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, ih h.1.2, ihs h.2]
  | case13 =>
    rename_i h
    unfold paramPsEq at h
    split at h <;> first | (simp at h; done) | (exfalso; solve_by_elim)

mutual
/-- Whether a type is the type `T` or a refinement of it (`Refines`). -/
def refinesCheck (T : Ty) : Ty → Bool
  | .RefinementType x t p => tyEq T (.RefinementType x t p) || refinesCheck T t
  | .TupleType us => match T with
    | .TupleType ts => refinesChecks ts us
    | _ => false
  | .BagType u => match T with
    | .BagType t => refinesCheck t u
    | _ => false
  | .SetType u => match T with
    | .SetType t => refinesCheck t u
    | _ => false
  | .MapType k u => match T with
    | .MapType l t => refinesCheck l k && refinesCheck t u
    | _ => false
  | .ADTType s us => match T with
    | .ADTType s' ts => s' == s && refinesChecks ts us
    | _ => false
  | A => tyEq T A
/-- Whether types are of `Refines`, each of that at its position. -/
def refinesChecks (ts : List Ty) : List Ty → Bool
  | [] => ts.isEmpty
  | u :: us => match ts with
    | t :: ts => refinesCheck t u && refinesChecks ts us
    | [] => false
end

mutual
theorem refinesCheck_sound : ∀ {T A : Ty}, refinesCheck T A = true → Inox.Encoded.Refines T A
  | T, .RefinementType x t p, h => by
    simp only [refinesCheck, Bool.or_eq_true] at h
    rcases h with h | h
    · cases tyEq_eq h; exact .refl
    · exact .refine (refinesCheck_sound h)
  | T, .TupleType us, h => by
    simp only [refinesCheck] at h
    split at h
    · exact refinesChecks_sound h
    · cases h
  | T, .BagType u, h => by
    simp only [refinesCheck] at h
    split at h
    · exact .bag (refinesCheck_sound h)
    · cases h
  | T, .SetType u, h => by
    simp only [refinesCheck] at h
    split at h
    · exact .set (refinesCheck_sound h)
    · cases h
  | T, .MapType k u, h => by
    simp only [refinesCheck] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      exact .map (refinesCheck_sound h.1) (refinesCheck_sound h.2)
    · cases h
  | T, .ADTType s us, h => by
    simp only [refinesCheck] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact .adt (refinesChecks_sound h)
    · cases h
  | _, .IntegerType, h | _, .BooleanType, h | _, .UnitType, h | _, .CharType, h | _, .RealType, h
  | _, .StringType, h | _, .BVType _ _, h | _, .FPType _ _, h | _, .RoundingModeType, h
  | _, .TypeParameter _, h | _, .FunctionType _ _, h | _, .PropType, h | _, .PiType _ _, h
  | _, .SigmaType _ _, h => by
    simp only [refinesCheck] at h
    cases tyEq_eq h
    exact .refl
theorem refinesChecks_sound : ∀ {ts us : List Ty}, refinesChecks ts us = true →
    Inox.Encoded.Refines (.TupleType ts) (.TupleType us)
  | ts, [], h => by
    simp only [refinesChecks, List.isEmpty_iff] at h
    subst h; exact .refl
  | [], _ :: _, h => by simp [refinesChecks] at h
  | t :: ts, u :: us, h => by
    simp only [refinesChecks, Bool.and_eq_true] at h
    exact .tupleCons (refinesCheck_sound h.1) (refinesChecks_sound h.2)
end

/-- The kind `k` is that of the elements `i` of bags (`BagKind`). -/
def bagKindCheck (S : CSig) (i : Nat) (k : Kind) : Bool :=
  kindEq k (.elem i) || kindEq k (S.sig.elemKind i)

theorem bagKindCheck_sound {S : CSig} {i : Nat} {k : Kind} (h : bagKindCheck S i k = true) :
    BagKind S.sig i k := by
  simp only [bagKindCheck, Bool.or_eq_true] at h
  exact h.imp kindEq_eq kindEq_eq

mutual
/-- The kind of a parameter of a quantifier, of the type `t` in the input and `t'` in its encoding
(`ParamKind`). -/
def paramKindCheck (N : Inox.Bags.Names) (S : CSig) (Te : Types) : Ty → Ty → Option Kind
  | .TypeParameter a, .TypeParameter b =>
    if a == b then
      (Te.find? fun p => tyEq p.2 (.TypeParameter a) && S.sig.quant p.1).map
        fun p => S.sig.elemKind p.1
    else none
  | .BagType A, .ADTType s [A'] =>
    if s == N.wbag then
      (paramKindCheck N S Te A A').bind fun k =>
        (Te.find? fun p => refinesCheck p.2 A && refinesCheck (encTy N p.2) A' &&
          bagKindCheck S p.1 k).map fun p => .bag p.1
    else none
  | .TupleType ts, .TupleType ts' => (paramKindsCheck N S Te ts ts').map .tuple
  | t, t' => if paramTyEq S t t' && pureCheck S [] t then some (pureKind S.paramKind t) else none
/-- The kinds of the components of a tuple. -/
def paramKindsCheck (N : Inox.Bags.Names) (S : CSig) (Te : Types) :
    List Ty → List Ty → Option (List Kind)
  | [], [] => some []
  | t :: ts, t' :: ts' =>
    (paramKindCheck N S Te t t').bind fun k => (paramKindsCheck N S Te ts ts').map (k :: ·)
  | _, _ => none
end

mutual
theorem paramKindCheck_sound {N : Inox.Bags.Names} {S : CSig} {Te : Types} : ∀ {t t' : Ty} {k : Kind},
    paramKindCheck N S Te t t' = some k → ParamKind S.sig N (TeOf Te) t t' k := by
  intro t t' k h
  unfold paramKindCheck at h
  split at h
  · split at h
    · next hc =>
      obtain rfl := beq_iff_eq.1 hc
      obtain ⟨⟨i, T⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true] at hp
      have hm := List.mem_of_find?_eq_some hf
      rw [tyEq_eq hp.1] at hm
      exact .elem hm hp.2 (.inr rfl)
    · cases h
  · split at h
    · next hc =>
      obtain rfl := beq_iff_eq.1 hc
      obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨i, T⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true] at hp
      exact .bag (paramKindCheck_sound hk) (bagKindCheck_sound hp.2) (List.mem_of_find?_eq_some hf)
        (refinesCheck_sound hp.1.1) (refinesCheck_sound hp.1.2)
    · cases h
  · obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    exact paramKindsCheck_sound hk
  · split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      cases paramTyEq_eq hc.1
      cases h
      exact .pure (pureCheck_sound hc.2)
    · cases h
theorem paramKindsCheck_sound {N : Inox.Bags.Names} {S : CSig} {Te : Types} :
    ∀ {ts ts' : List Ty} {ks : List Kind}, paramKindsCheck N S Te ts ts' = some ks →
      ParamKind S.sig N (TeOf Te) (.TupleType ts) (.TupleType ts') (.tuple ks)
  | [], [], ks, h => by
    simp only [paramKindsCheck, Option.some.injEq] at h
    subst h
    exact .tupleNil
  | t :: ts, t' :: ts', ks, h => by
    simp only [paramKindsCheck] at h
    obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ks', h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact .tupleCons (paramKindCheck_sound hk) (paramKindsCheck_sound h')
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [paramKindsCheck] at h
end

/-- The kinds of the parameters of a quantifier (`ParamsOk`). -/
def paramsCheck (N : Inox.Bags.Names) (S : CSig) (Te : Types) :
    List Param → List Param → Option (List Kind)
  | [], [] => some []
  | .Param x t :: ps, .Param x' t' :: ps' =>
    if x == x' then
      (paramKindCheck N S Te t t').bind fun k => (paramsCheck N S Te ps ps').map (k :: ·)
    else none
  | _, _ => none

theorem paramsCheck_sound {N : Inox.Bags.Names} {S : CSig} {Te : Types} :
    ∀ {ps ps' : List Param} {ks : List Kind}, paramsCheck N S Te ps ps' = some ks →
      ParamsOk S.sig N (TeOf Te) ps ps' ks
  | [], [], ks, h => by
    simp only [paramsCheck, Option.some.injEq] at h
    subst h
    exact .nil
  | .Param x t :: ps, .Param x' t' :: ps', ks, h => by
    simp only [paramsCheck] at h
    split at h
    · next hc =>
      obtain rfl := beq_iff_eq.1 hc
      obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ks', h', rfl⟩ := Option.map_eq_some_iff.1 h
      exact .cons (paramKindCheck_sound hk) (paramsCheck_sound h')
    · cases h
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [paramsCheck] at h

/-- Every constructor of the sort `s` that has the field `sel` has it of the kind `k`. -/
def selOk (S : CSig) (s sel : Id) (k : Kind) : Bool :=
  S.ctors.all fun (_, s2, fs) => s2 != s ||
    match fieldKind fs sel with
    | none => true
    | some k' => kindEq k' k

theorem selOk_sound {S : CSig} {s sel : Id} {k : Kind} (h : selOk S s sel k = true) :
    ∀ c fs, S.sig.ctors c = some (s, fs) → ∀ k', fieldKind fs sel = some k' → k' = k := by
  intro c fs hc k' hk'
  have hmem : (c, s, fs) ∈ S.ctors := mem_of_lookup hc
  have := List.all_eq_true.1 h _ hmem
  simp [hk'] at this
  exact kindEq_eq this

/-- `selOk` where the type arguments of the sort have the kinds `ks`. -/
def selOkApp (S : CSig) (s : Id) (ks : List Kind) (sel : Id) (k : Kind) : Bool :=
  S.pctors.all fun (_, s2, fs) => s2 != s ||
    match fieldKind fs sel with
    | none => true
    | some k' => kindEq (substKind ks k') k

theorem selOkApp_sound {S : CSig} {s : Id} {ks : List Kind} {sel : Id} {k : Kind}
    (h : selOkApp S s ks sel k = true) :
    ∀ c fs, S.sig.pctors c = some (s, fs) → ∀ k', fieldKind fs sel = some k' →
      substKind ks k' = k := by
  intro c fs hc k' hk'
  have hmem : (c, s, fs) ∈ S.pctors := mem_of_lookup hc
  have := List.all_eq_true.1 h _ hmem
  simp [hk'] at this
  exact kindEq_eq this

theorem sizeOf_string_pos (c : String) : 0 < sizeOf c := by
  cases c; simp +arith

theorem sizeOf_expr_pos (e : Expr) : 0 < sizeOf e := by
  cases e <;> simp +arith

/-- The constructors of the sorts, with and without type parameters. -/
def CSig.allCtors (S : CSig) : List (Id × Id × List (Id × Kind)) := S.ctors ++ S.pctors

/-- Whether no constructor of the sorts `A` has a function in its fields. -/
def foSig (S : CSig) (A : List Id) : Bool :=
  S.allCtors.all fun (_, s, fs) => !A.contains s || foKinds A.contains (fs.map Prod.snd)

theorem foSig_sound {S : CSig} {A : List Id} (h : foSig S A = true) :
    S.sig.fo A.contains := by
  have key : ∀ c s fs, (c, s, fs) ∈ S.allCtors → A.contains s = true →
      foKinds A.contains (fs.map Prod.snd) = true := by
    intro c s fs hmem hs
    have h := List.all_eq_true.1 h _ hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    rw [hs] at h
    simpa using h
  exact ⟨fun c s fs hc => key c s fs (List.mem_append_left _ (mem_of_lookup hc)),
    fun c s fs hc => key c s fs (List.mem_append_right _ (mem_of_lookup hc))⟩

/-- The sorts that have no functions in them, removing those that do until none is left. -/
def foSorts (S : CSig) : List Id :=
  go (S.allCtors.length + 1) (S.allCtors.map (·.2.1))
where
  go : Nat → List Id → List Id
    | 0, A => A
    | n + 1, A =>
      let A' := A.filter fun s =>
        S.allCtors.all fun (_, s', fs) => s' != s || foKinds A.contains (fs.map Prod.snd)
      if A'.length == A.length then A else go n A'

/-- Whether no constructor of the sorts `B` has a bag in its fields. -/
def nbSig (S : CSig) (B : List Id) : Bool :=
  S.allCtors.all fun (_, s, fs) =>
    !B.contains s || nbKinds S.sig.flatElem B.contains (fs.map Prod.snd)

theorem nbSig_sound {S : CSig} {B : List Id} (h : nbSig S B = true) :
    S.sig.nb B.contains := by
  have key : ∀ c s fs, (c, s, fs) ∈ S.allCtors → B.contains s = true →
      nbKinds S.sig.flatElem B.contains (fs.map Prod.snd) = true := by
    intro c s fs hmem hs
    have h := List.all_eq_true.1 h _ hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    rw [hs] at h
    simpa using h
  exact ⟨fun c s fs hc => key c s fs (List.mem_append_left _ (mem_of_lookup hc)),
    fun c s fs hc => key c s fs (List.mem_append_right _ (mem_of_lookup hc))⟩

/-- The sorts that have no bags in them, removing those that do until none is left. -/
def nbSorts (S : CSig) : List Id :=
  go (S.allCtors.length + 1) (S.allCtors.map (·.2.1))
where
  go : Nat → List Id → List Id
    | 0, B => B
    | n + 1, B =>
      let B' := B.filter fun s => S.allCtors.all fun (_, s', fs) =>
        s' != s || nbKinds S.sig.flatElem B.contains (fs.map Prod.snd)
      if B'.length == B.length then B else go n B'

/-- Whether values of the kind `k` can be compared, and, where `u`, their encodings with no more
fuel. -/
def cmpCheck (S : CSig) (k : Kind) (u : Bool) : Bool :=
  (!S.extEq || foKind (foSorts S).contains k && foSig S (foSorts S)) &&
    (!u || nbKind S.sig.flatElem (nbSorts S).contains k && nbSig S (nbSorts S))

theorem cmpCheck_sound {S : CSig} {k : Kind} {u : Bool} (h : cmpCheck S k u = true) :
    Cmp S.sig k ∧ (u = true → Nb S.sig k) := by
  simp only [cmpCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨?_, fun hu => ?_⟩
  · rcases h.1 with hx | ⟨hk, hs⟩
    · exact ⟨fun _ => true, fun h' => by simp [CSig.sig, hx] at h', .inl hx⟩
    · exact ⟨_, fun _ => foSig_sound hs, .inr hk⟩
  · obtain ⟨hk, hs⟩ := h.2.resolve_left (by simp [hu])
    exact ⟨_, nbSig_sound hs, hk⟩

/-- The kind that an operand of a proposition is encoded at: that of propositions for one, which
its truth reads, and that of the Booleans for another expression, whose value is its truth. -/
def propKind (e : Expr) : Kind := if Inox.FMono.propForm e = true then .prop else .bool

theorem propKind_ok (e : Expr) : propKind e = .bool ∨ Inox.FMono.propForm e = true := by
  unfold propKind
  split
  · next h => exact .inr h
  · exact .inl rfl

/-- The variables that a function keeps: those that have the kind that they are listed with. -/
def keep (Γ : List (Id × Kind)) : List (Id × Kind) :=
  Γ.filter fun p => match Γ.lookup p.1 with | some k => kindEq k p.2 | none => false

theorem keep_sound {Γ : List (Id × Kind)} : ∀ p ∈ keep Γ, Γ.lookup p.1 = some p.2 := by
  intro p hp
  have h := (List.mem_filter.1 hp).2
  split at h
  · next k hl => rw [hl, kindEq_eq h]
  · cases h

/-- The variables of a context that satisfy `P` have the kinds that the whole context gives
them. -/
theorem lookup_filter_key {P : Id → Bool} {x : Id} (hx : P x = true) :
    ∀ Γ : List (Id × Kind), (Γ.filter fun q => P q.1).lookup x = Γ.lookup x
  | [] => rfl
  | (y, k) :: Γ => by
    by_cases hy : P y = true
    · simp only [List.filter_cons, hy, ite_true, List.lookup_cons]
      split <;> simp [lookup_filter_key hx Γ]
    · have hxy : x ≠ y := fun h => by subst h; exact hy hx
      simp only [List.filter_cons, hy, Bool.false_eq_true, ite_false, List.lookup_cons,
        lookup_filter_key hx Γ]
      split
      · next h => exact absurd (by simpa using h) hxy
      · rfl

/-- The variables kept from those of a context that satisfy `P` satisfy it. -/
theorem keep_free {P : Id → Bool} {Γ : List (Id × Kind)} :
    ∀ p ∈ keep (Γ.filter fun q => P q.1), P p.1 = true :=
  fun _p hp => (List.mem_filter.1 (List.mem_filter.1 hp).1).2

/-- The variables that a lambda keeps: those that it and its encoding have free. -/
def lamKeep (Γ : List (Id × Kind)) (l l' : Expr) : List (Id × Kind) :=
  keep (Γ.filter fun p => occurs_free p.1 l && occurs_free p.1 l')

theorem lamKeep_sound {Γ : List (Id × Kind)} {l l' : Expr} {p : Id × Kind}
    (hp : p ∈ lamKeep Γ l l') : Γ.lookup p.1 = some p.2 := by
  unfold lamKeep at hp
  have hk : (fun x => occurs_free x l && occurs_free x l') p.1 = true :=
    keep_free (P := fun x => occurs_free x l && occurs_free x l') p hp
  have e := lookup_filter_key (P := fun x => occurs_free x l && occurs_free x l') hk Γ
  exact e ▸ keep_sound p hp

theorem lamKeep_free {Γ : List (Id × Kind)} {l l' : Expr} {p : Id × Kind}
    (hp : p ∈ lamKeep Γ l l') : occurs_free p.1 l = true ∧ occurs_free p.1 l' = true := by
  unfold lamKeep at hp
  simpa using keep_free (P := fun x => occurs_free x l && occurs_free x l') p hp

/-- The bag that `t` is the operand of, when it is read as its tree: the bag of the field
`tree`, the bags of the branches of a conditional, and otherwise the bag built from `t`. -/
def unop (N : Names) (Te : Ty) : Expr → Expr
  | .ADTSelector x sel => if sel = N.tree then x else .ADT N.wrap [Te] [.ADTSelector x sel]
  | .IfExpr c p q => .IfExpr c (unop N Te p) (unop N Te q)
  | t => .ADT N.wrap [Te] [t]

theorem unop_operand {N : Names} {Te : Ty} (t : Expr) : IsOperand N (unop N Te t) t := by
  fun_induction unop N Te t <;> first
    | exact .wrapped _ _
    | exact .sel _
    | exact .ite (by assumption) (by assumption)

/-- `b'`, which `encodesCheck` accepts as the encoding of the bag `b` in one of the two
ways that `t` may be its operand, has `t` as its operand. -/
theorem operand_sound {N : Names} {Te : Ty} {P : Expr → Prop} {t : Expr} {c1 c2 : Bool}
    (h1 : c1 = true → P (unop N Te t)) (h2 : c2 = true → P (.ADT N.wrap [Te] [t]))
    (h : (c1 || c2) = true) : ∃ b', P b' ∧ IsOperand N b' t := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact ⟨_, h1 h, unop_operand t⟩
  · exact ⟨_, h2 h, .wrapped _ _⟩

/-- Whether `A` is a type of the elements `i` in the encoded program. -/
def encAt (N : Names) (Te : Types) (i : Nat) (A : Ty) : Bool :=
  Te.any fun p => p.1 == i && tyEq A (encTy N p.2)

theorem encAt_sound {N : Names} {Te : Types} {i : Nat} {A : Ty} (h : encAt N Te i A = true) :
    ∃ T, TeOf Te i T ∧ A = encTy N T := by
  simp only [encAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨j, T⟩, hm, rfl, ht⟩ := h
  exact ⟨T, hm, tyEq_eq ht⟩

/-- Whether `base` and `A` refine a type of the elements `i` in the input and in the encoded
program. -/
def litAt (N : Names) (Te : Types) (i : Nat) (base A : Ty) : Bool :=
  Te.any fun p => p.1 == i && refinesCheck p.2 base && refinesCheck (encTy N p.2) A

theorem litAt_sound {N : Names} {Te : Types} {i : Nat} {base A : Ty}
    (h : litAt N Te i base A = true) :
    ∃ T, TeOf Te i T ∧ Refines T base ∧ Refines (encTy N T) A := by
  simp only [litAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨j, T⟩, hm, ⟨rfl, h1⟩, h2⟩ := h
  exact ⟨T, hm, refinesCheck_sound h1, refinesCheck_sound h2⟩

/-- The class of the primitive values of a kind. -/
def primClass : Kind → Inox.Prim.PrimC
  | .prim c => c
  | _ => .real

set_option maxHeartbeats 1000000 in
/-- Whether `e'` is what the encoder of bags makes of `e`, an expression of the kind `k`.
`g` gives the kinds of subexpressions where the check needs one: the check holds for any `g`,
and accepts more with one that gives the right kinds. -/
def encodesCheck (N : Names) (S : CSig) (Te : Types) (g : List (Id × Kind) → Expr → Kind) :
    List (Id × Kind) → Expr → Expr → Kind → Bool → Bool
  | Γ, .Variable x, .Variable y, k, _ =>
    x == y && (match Γ.lookup x with | some k' => kindEq k' k | none => false)
  | _, .IntegerLiteral n, .IntegerLiteral m, .int, _ => n == m
  | _, .BooleanLiteral b, .BooleanLiteral c, .bool, _ => b == c
  | Γ, .Plus a b, .Plus a' b', .int, u =>
    encodesCheck N S Te g Γ a a' .int u && encodesCheck N S Te g Γ b b' .int u
  | Γ, .Minus a b, .Minus a' b', .int, u =>
    encodesCheck N S Te g Γ a a' .int u && encodesCheck N S Te g Γ b b' .int u
  | Γ, .Times a b, .Times a' b', .int, u =>
    encodesCheck N S Te g Γ a a' .int u && encodesCheck N S Te g Γ b b' .int u
  | Γ, .Division a b, .Division a' b', .int, u =>
    encodesCheck N S Te g Γ a a' .int u && encodesCheck N S Te g Γ b b' .int u
  | Γ, .Remainder a b, .Remainder a' b', .int, u =>
    encodesCheck N S Te g Γ a a' .int u && encodesCheck N S Te g Γ b b' .int u
  | Γ, .Modulo a b, .Modulo a' b', .int, u =>
    encodesCheck N S Te g Γ a a' .int u && encodesCheck N S Te g Γ b b' .int u
  | Γ, .UMinus a, .UMinus a', .int, u => encodesCheck N S Te g Γ a a' .int u
  | Γ, .LessThan a b, .LessThan a' b', .bool, u =>
    encodesCheck N S Te g Γ a a' .int u && encodesCheck N S Te g Γ b b' .int u ||
      encodesCheck N S Te g Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g Γ b b' (.prim (primClass (g Γ a))) u
  | Γ, .GreaterThan a b, .GreaterThan a' b', .bool, u =>
    encodesCheck N S Te g Γ a a' .int u && encodesCheck N S Te g Γ b b' .int u ||
      encodesCheck N S Te g Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g Γ b b' (.prim (primClass (g Γ a))) u
  | Γ, .LessEquals a b, .LessEquals a' b', .bool, u =>
    encodesCheck N S Te g Γ a a' .int u && encodesCheck N S Te g Γ b b' .int u ||
      encodesCheck N S Te g Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g Γ b b' (.prim (primClass (g Γ a))) u
  | Γ, .GreaterEquals a b, .GreaterEquals a' b', .bool, u =>
    encodesCheck N S Te g Γ a a' .int u && encodesCheck N S Te g Γ b b' .int u ||
      encodesCheck N S Te g Γ a a' (.prim (primClass (g Γ a))) u && encodesCheck N S Te g Γ b b' (.prim (primClass (g Γ a))) u
  | Γ, .Equals a b, .Equals a' b', .bool, u =>
    cmpCheck S (g Γ a) u &&
      encodesCheck N S Te g Γ a a' (g Γ a) u && encodesCheck N S Te g Γ b b' (g Γ a) u
  | Γ, .Not a, .Not a', .bool, u => encodesCheck N S Te g Γ a a' .bool u
  | _, .And [], .And [], .bool, _ => true
  | Γ, .And (a :: as), .And (a' :: as'), .bool, u =>
    encodesCheck N S Te g Γ a a' .bool u && encodesCheck N S Te g Γ (.And as) (.And as') .bool u
  | _, .Or [], .Or [], .bool, _ => true
  | Γ, .Or (a :: as), .Or (a' :: as'), .bool, u =>
    encodesCheck N S Te g Γ a a' .bool u && encodesCheck N S Te g Γ (.Or as) (.Or as') .bool u
  | Γ, .Implies a b, .Implies a' b', .bool, u =>
    encodesCheck N S Te g Γ a a' .bool u && encodesCheck N S Te g Γ b b' .bool u
  | Γ, .IfExpr c a b, .IfExpr c' a' b', k, u =>
    encodesCheck N S Te g Γ c c' .bool u && encodesCheck N S Te g Γ a a' k u &&
      encodesCheck N S Te g Γ b b' k u
  | Γ, .Let x a b, .Let y a' b', k, u =>
    x == y && encodesCheck N S Te g Γ a a' (g Γ a) u &&
      encodesCheck N S Te g ((x, g Γ a) :: Γ) b b' k u
  | Γ, .Assume p b, .Assume p' b', k, u =>
    encodesCheck N S Te g Γ p p' .bool u && encodesCheck N S Te g Γ b b' k u
  | _, .FiniteBag [] base, .ADT w [tw] [.ADT c [t] []], .bag i, false =>
    litAt N Te i base tw && (w == N.wrap && c == N.leaf && tyEq t tw)
  | Γ, .FiniteBag [.ExprPair e m] base,
      .ADT w [tw] [.IfExpr (.BooleanLiteral b) (.ADT c0 [t0] [])
        (.ADT c [t] [.IntegerLiteral op, .ADT c1 [t1] [], x])], .bag i, false =>
    litAt N Te i base tw && (w == N.wrap && !b && c0 == N.leaf && tyEq t0 tw && c == N.node && tyEq t tw && op == 0 &&
      c1 == N.leaf && tyEq t1 tw &&
      (match x with
        | .ADT c2 [t2] [e', .IntegerLiteral n'] =>
          c2 == N.elem && tyEq t2 tw &&
            (match m with | .IntegerLiteral n => n' == n && decide (0 < n) | _ => false) &&
            bagKindCheck S i (g Γ e) && encodesCheck N S Te g Γ e e' (g Γ e) false
        | .ADT c2 [t2] [] => c2 == N.leaf && tyEq t2 tw &&
            (match m with | .IntegerLiteral n => decide (n ≤ 0) | _ => false)
        | .IfExpr (.GreaterThan m' (.IntegerLiteral z)) (.ADT c2 [t2] [e', m''])
            (.ADT c3 [t3] []) =>
          z == 0 && c2 == N.elem && tyEq t2 tw && c3 == N.leaf && tyEq t3 tw &&
            bagKindCheck S i (g Γ e) && encodesCheck N S Te g Γ e e' (g Γ e) false &&
            encodesCheck N S Te g Γ m m' .int false && encodesCheck N S Te g Γ m m'' .int false
        | _ => false))
  | Γ, .BagAdd b e,
      .ADT w [tw] [.ADT c [t] [.IntegerLiteral op, b', .ADT c2 [t2] [e', .IntegerLiteral one]]],
      .bag i, false =>
    w == N.wrap && encAt N Te i tw &&
    c == N.node && tyEq t tw && op == 0 && c2 == N.elem && tyEq t2 tw && one == 1 &&
      (encodesCheck N S Te g Γ b (unop N tw b') (.bag i) false ||
        encodesCheck N S Te g Γ b (.ADT N.wrap [tw] [b']) (.bag i) false) &&
      bagKindCheck S i (g Γ e) && encodesCheck N S Te g Γ e e' (g Γ e) false
  | Γ, .BagUnion a b, .ADT w [tw] [.ADT c [t] [.IntegerLiteral op, a', b']], .bag i, false =>
    w == N.wrap && encAt N Te i tw && c == N.node && tyEq t tw && op == 0 &&
      (encodesCheck N S Te g Γ a (unop N tw a') (.bag i) false ||
        encodesCheck N S Te g Γ a (.ADT N.wrap [tw] [a']) (.bag i) false) &&
      (encodesCheck N S Te g Γ b (unop N tw b') (.bag i) false ||
        encodesCheck N S Te g Γ b (.ADT N.wrap [tw] [b']) (.bag i) false)
  | Γ, .BagDifference a b, .ADT w [tw] [.ADT c [t] [.IntegerLiteral op, a', b']], .bag i, false =>
    w == N.wrap && encAt N Te i tw && c == N.node && tyEq t tw && op == 1 &&
      (encodesCheck N S Te g Γ a (unop N tw a') (.bag i) false ||
        encodesCheck N S Te g Γ a (.ADT N.wrap [tw] [a']) (.bag i) false) &&
      (encodesCheck N S Te g Γ b (unop N tw b') (.bag i) false ||
        encodesCheck N S Te g Γ b (.ADT N.wrap [tw] [b']) (.bag i) false)
  | Γ, .BagIntersection a b, .ADT w [tw] [.ADT c [t] [.IntegerLiteral op, a', b']], .bag i, false =>
    w == N.wrap && encAt N Te i tw && c == N.node && tyEq t tw && op == 2 &&
      (encodesCheck N S Te g Γ a (unop N tw a') (.bag i) false ||
        encodesCheck N S Te g Γ a (.ADT N.wrap [tw] [a']) (.bag i) false) &&
      (encodesCheck N S Te g Γ b (unop N tw b') (.bag i) false ||
        encodesCheck N S Te g Γ b (.ADT N.wrap [tw] [b']) (.bag i) false)
  | Γ, .MultiplicityInBag e b, .FunctionInvocation f [t] [b', e'], .int, false =>
    match g Γ b with
    | .bag i =>
      f == N.get && encAt N Te i t && bagKindCheck S i (g Γ e) &&
        encodesCheck N S Te g Γ e e' (g Γ e) false &&
        (encodesCheck N S Te g Γ b (unop N t b') (.bag i) false ||
          encodesCheck N S Te g Γ b (.ADT N.wrap [t] [b']) (.bag i) false)
    | _ => false
  | _, .Tuple [], .Tuple [], .tuple [], _ => true
  | Γ, .Tuple (e :: es), .Tuple (e' :: es'), .tuple (k :: ks), u =>
    encodesCheck N S Te g Γ e e' k u &&
      encodesCheck N S Te g Γ (.Tuple es) (.Tuple es') (.tuple ks) u
  | Γ, .TupleSelect t i, .TupleSelect t' j, k, u =>
    i == j && (match g Γ t with
      | .tuple ks =>
        (match nthKind ks i with | some k' => kindEq k' k | none => false) &&
          encodesCheck N S Te g Γ t t' (.tuple ks) u
      | _ => false)
  | Γ, .ADT c tps es, .ADT c' tps' es', .adt s, u =>
    c == c' && tysEq tps' (encTys N tps) && noBags N tps && (match S.ctors.lookup c with
      | some (s2, fs) =>
        s == s2 && encodesCheck N S Te g Γ (.Tuple es) (.Tuple es') (.tuple (fs.map Prod.snd)) u
      | none => false)
  | Γ, .ADT c tps es, .ADT c' tps' es', .app s ks, u =>
    c == c' && tysEq tps' (encTys N tps) && noBags N tps && (match S.pctors.lookup c with
      | some (s2, fs) =>
        s == s2 && encodesCheck N S Te g Γ (.Tuple es) (.Tuple es')
          (.tuple ((substFields ks fs).map Prod.snd)) u
      | none => false)
  | Γ, .ADTSelector e sel, .ADTSelector e' sel', k, u =>
    sel == sel' && (match g Γ e with
      | .adt s => selOk S s sel k && encodesCheck N S Te g Γ e e' (.adt s) u
      | .app s ks => selOkApp S s ks sel k && encodesCheck N S Te g Γ e e' (.app s ks) u
      | _ => false)
  | Γ, .IsConstructor e c, .IsConstructor e' c', .bool, u =>
    c == c' && (match g Γ e with
      | .adt s => encodesCheck N S Te g Γ e e' (.adt s) u
      | .app s ks => encodesCheck N S Te g Γ e e' (.app s ks) u
      | _ => false)
  | Γ, .FunctionInvocation f tps es, .FunctionInvocation f' tps' es', k, u =>
    f == f' && tysEq tps' (encTys N tps) && noBags N tps && (match S.entry S.funs Te f tps u with
      | some (ks, k2) =>
        kindEq k2 k && encodesCheck N S Te g Γ (.Tuple es) (.Tuple es') (.tuple ks) u
      | none => !u && (match entryOf S.funsAt f tps with
        | some (ks, k2) =>
          kindEq k2 k && encodesCheck N S Te g Γ (.Tuple es) (.Tuple es') (.tuple ks) false
        | none => false))
  | Γ, .Lambda ps body, .Lambda ps' body', .fn ks k, _u =>
    decide (param_ids ps' = param_ids (encParams N ps)) &&
      tysEq (param_types ps') (param_types (encParams N ps)) && noBagPs N ps &&
      encodesCheck N S Te g
        ((param_ids ps).zip ks ++ lamKeep Γ (.Lambda ps body) (.Lambda ps' body')) body body' k
        true
  | Γ, .Application callee es, .Application callee' es', k, u =>
    (match g Γ callee with
      | .fn ks k2 =>
        kindEq k2 k && encodesCheck N S Te g Γ callee callee' (.fn ks k2) u &&
          encodesCheck N S Te g Γ (.Tuple es) (.Tuple es') (.tuple ks) u
      | _ => false)
  | Γ, .UninterpretedCall f tps es, .UninterpretedCall f' tps' es', k, u =>
    f == f' && tysEq tps' (encTys N tps) && noBags N tps && (match S.entry S.unint Te f tps u with
      | some (ks, k2) =>
        kindEq k2 k && encodesCheck N S Te g Γ (.Tuple es) (.Tuple es') (.tuple ks) u
      | none => false)
  | _, .Error, .Error, _, _ => true
  | Γ, .Forall ps body, .Forall ps' body', .prop, _ =>
    (match paramsCheck N S Te ps ps' with
      | some ks =>
        encodesCheck N S Te g ((param_ids ps).zip ks ++ Γ) body body' (propKind body) true
      | none => paramsEq ps ps' && ps.all (fun p => inhabCheck S Te (paramTy p)) &&
          encodesCheck N S Te g (dropIds (param_ids ps) Γ) body body' (propKind body) true)
  | _, .FractionLiteral n d, .FractionLiteral n' d', .prim .real, _ => n == n' && d == d'
  | _, .BVLiteral sg w x, .BVLiteral sg' w' x', .prim .bv, _ => sg == sg' && w == w' && x == x'
  | Γ, .Division a b, .Division a' b', .prim c, u =>
    encodesCheck N S Te g Γ a a' (.prim c) u && encodesCheck N S Te g Γ b b' (.prim c) u
  | Γ, .BVUnsignedToSigned a, .BVUnsignedToSigned a', .prim .bv, u =>
    encodesCheck N S Te g Γ a a' (.prim .bv) u
  | _, .StringLiteral cs, .StringLiteral cs', .prim .string, _ => cs == cs'
  | Γ, .StringConcat a b, .StringConcat a' b', .prim .string, u =>
    encodesCheck N S Te g Γ a a' (.prim .string) u && encodesCheck N S Te g Γ b b' (.prim .string) u
  | Γ, .StringLength a, .StringLength a', .int, u => encodesCheck N S Te g Γ a a' (.prim .string) u
  | Γ, .SubString a b c, .SubString a' b' c', .prim .string, u =>
    encodesCheck N S Te g Γ a a' (.prim .string) u && encodesCheck N S Te g Γ b b' .int u &&
      encodesCheck N S Te g Γ c c' .int u
  | Γ, .BVSignedToUnsigned a, .BVSignedToUnsigned a', .prim .bv, u =>
    encodesCheck N S Te g Γ a a' (.prim .bv) u
  | _, .CharLiteral c, .CharLiteral c', .prim .char, _ => c == c'
  | _, .UnitLiteral, .UnitLiteral, .prim .unit, _ => true
  | _, .FPLiteral e sg b, .FPLiteral e' sg' b', .prim .fp, _ => e == e' && sg == sg' && b == b'
  | _, .RoundNearestTiesToEven, .RoundNearestTiesToEven, .prim .rm, _ => true
  | _, .RoundNearestTiesToAway, .RoundNearestTiesToAway, .prim .rm, _ => true
  | _, .RoundTowardPositive, .RoundTowardPositive, .prim .rm, _ => true
  | _, .RoundTowardNegative, .RoundTowardNegative, .prim .rm, _ => true
  | _, .RoundTowardZero, .RoundTowardZero, .prim .rm, _ => true
  | Γ, .Plus a b, .Plus a' b', .prim c, u => encodesCheck N S Te g Γ a a' (.prim c) u && encodesCheck N S Te g Γ b b' (.prim c) u
  | Γ, .Minus a b, .Minus a' b', .prim c, u => encodesCheck N S Te g Γ a a' (.prim c) u && encodesCheck N S Te g Γ b b' (.prim c) u
  | Γ, .Times a b, .Times a' b', .prim c, u => encodesCheck N S Te g Γ a a' (.prim c) u && encodesCheck N S Te g Γ b b' (.prim c) u
  | Γ, .Remainder a b, .Remainder a' b', .prim c, u => encodesCheck N S Te g Γ a a' (.prim c) u && encodesCheck N S Te g Γ b b' (.prim c) u
  | Γ, .Modulo a b, .Modulo a' b', .prim c, u => encodesCheck N S Te g Γ a a' (.prim c) u && encodesCheck N S Te g Γ b b' (.prim c) u
  | Γ, .UMinus a, .UMinus a', .prim c, u => encodesCheck N S Te g Γ a a' (.prim c) u
  | Γ, .BVNot a, .BVNot a', .prim .bv, u => encodesCheck N S Te g Γ a a' (.prim .bv) u
  | Γ, .BVAnd a b, .BVAnd a' b', .prim .bv, u => encodesCheck N S Te g Γ a a' (.prim .bv) u && encodesCheck N S Te g Γ b b' (.prim .bv) u
  | Γ, .BVOr a b, .BVOr a' b', .prim .bv, u => encodesCheck N S Te g Γ a a' (.prim .bv) u && encodesCheck N S Te g Γ b b' (.prim .bv) u
  | Γ, .BVXor a b, .BVXor a' b', .prim .bv, u => encodesCheck N S Te g Γ a a' (.prim .bv) u && encodesCheck N S Te g Γ b b' (.prim .bv) u
  | Γ, .BVShiftLeft a b, .BVShiftLeft a' b', .prim .bv, u => encodesCheck N S Te g Γ a a' (.prim .bv) u && encodesCheck N S Te g Γ b b' (.prim .bv) u
  | Γ, .BVAShiftRight a b, .BVAShiftRight a' b', .prim .bv, u => encodesCheck N S Te g Γ a a' (.prim .bv) u && encodesCheck N S Te g Γ b b' (.prim .bv) u
  | Γ, .BVLShiftRight a b, .BVLShiftRight a' b', .prim .bv, u => encodesCheck N S Te g Γ a a' (.prim .bv) u && encodesCheck N S Te g Γ b b' (.prim .bv) u
  | Γ, .BVNarrowingCast a w, .BVNarrowingCast a' w', .prim .bv, u => w == w' && encodesCheck N S Te g Γ a a' (.prim .bv) u
  | Γ, .BVWideningCast a w, .BVWideningCast a' w', .prim .bv, u => w == w' && encodesCheck N S Te g Γ a a' (.prim .bv) u
  | Γ, .BVToInt a, .BVToInt a', .int, u => encodesCheck N S Te g Γ a a' (.prim .bv) u
  | Γ, .IntToBV w sg a, .IntToBV w' sg' a', .prim .bv, u => w == w' && sg == sg' && encodesCheck N S Te g Γ a a' .int u
  | Γ, .FPEquals a b, .FPEquals a' b', .bool, u => encodesCheck N S Te g Γ a a' (.prim .fp) u && encodesCheck N S Te g Γ b b' (.prim .fp) u
  | Γ, .FPAdd m a b, .FPAdd m' a' b', .prim .fp, u =>
    encodesCheck N S Te g Γ m m' (.prim .rm) u && encodesCheck N S Te g Γ a a' (.prim .fp) u && encodesCheck N S Te g Γ b b' (.prim .fp) u
  | Γ, .FPSub m a b, .FPSub m' a' b', .prim .fp, u =>
    encodesCheck N S Te g Γ m m' (.prim .rm) u && encodesCheck N S Te g Γ a a' (.prim .fp) u && encodesCheck N S Te g Γ b b' (.prim .fp) u
  | Γ, .FPMul m a b, .FPMul m' a' b', .prim .fp, u =>
    encodesCheck N S Te g Γ m m' (.prim .rm) u && encodesCheck N S Te g Γ a a' (.prim .fp) u && encodesCheck N S Te g Γ b b' (.prim .fp) u
  | Γ, .FPDiv m a b, .FPDiv m' a' b', .prim .fp, u =>
    encodesCheck N S Te g Γ m m' (.prim .rm) u && encodesCheck N S Te g Γ a a' (.prim .fp) u && encodesCheck N S Te g Γ b b' (.prim .fp) u
  | Γ, .FPFMA m a b c, .FPFMA m' a' b' c', .prim .fp, u =>
    encodesCheck N S Te g Γ m m' (.prim .rm) u && encodesCheck N S Te g Γ a a' (.prim .fp) u && encodesCheck N S Te g Γ b b' (.prim .fp) u && encodesCheck N S Te g Γ c c' (.prim .fp) u
  | Γ, .FPUMinus a, .FPUMinus a', .prim .fp, u => encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .FPAbs a, .FPAbs a', .prim .fp, u => encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .FPMax a b, .FPMax a' b', .prim .fp, u => encodesCheck N S Te g Γ a a' (.prim .fp) u && encodesCheck N S Te g Γ b b' (.prim .fp) u
  | Γ, .FPMin a b, .FPMin a' b', .prim .fp, u => encodesCheck N S Te g Γ a a' (.prim .fp) u && encodesCheck N S Te g Γ b b' (.prim .fp) u
  | Γ, .FPRound m a, .FPRound m' a', .prim .fp, u => encodesCheck N S Te g Γ m m' (.prim .rm) u && encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .Sqrt m a, .Sqrt m' a', .prim .fp, u => encodesCheck N S Te g Γ m m' (.prim .rm) u && encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .FPCast e sg m a, .FPCast e' sg' m' a', .prim .fp, u =>
    e == e' && sg == sg' && encodesCheck N S Te g Γ m m' (.prim .rm) u && encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .FPFromBinary e sg a, .FPFromBinary e' sg' a', .prim .fp, u =>
    e == e' && sg == sg' && encodesCheck N S Te g Γ a a' (.prim .bv) u
  | Γ, .FPToBV w sg m a, .FPToBV w' sg' m' a', .prim .bv, u =>
    w == w' && sg == sg' && encodesCheck N S Te g Γ m m' (.prim .rm) u && encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .FPToReal a, .FPToReal a', .prim .real, u => encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .FPLessThan a b, .FPLessThan a' b', .bool, u => encodesCheck N S Te g Γ a a' (.prim .fp) u && encodesCheck N S Te g Γ b b' (.prim .fp) u
  | Γ, .FPGreaterThan a b, .FPGreaterThan a' b', .bool, u => encodesCheck N S Te g Γ a a' (.prim .fp) u && encodesCheck N S Te g Γ b b' (.prim .fp) u
  | Γ, .FPLessEquals a b, .FPLessEquals a' b', .bool, u => encodesCheck N S Te g Γ a a' (.prim .fp) u && encodesCheck N S Te g Γ b b' (.prim .fp) u
  | Γ, .FPGreaterEquals a b, .FPGreaterEquals a' b', .bool, u => encodesCheck N S Te g Γ a a' (.prim .fp) u && encodesCheck N S Te g Γ b b' (.prim .fp) u
  | Γ, .FPIsZero a, .FPIsZero a', .bool, u => encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .FPIsInfinite a, .FPIsInfinite a', .bool, u => encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .FPIsNaN a, .FPIsNaN a', .bool, u => encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .FPIsNegative a, .FPIsNegative a', .bool, u => encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .FPIsPositive a, .FPIsPositive a', .bool, u => encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .FPIsNormal a, .FPIsNormal a', .bool, u => encodesCheck N S Te g Γ a a' (.prim .fp) u
  | Γ, .FPIsSubnormal a, .FPIsSubnormal a', .bool, u => encodesCheck N S Te g Γ a a' (.prim .fp) u
  | _, .FiniteSet [] t, .FiniteSet [] t', .set k, _ => tyEq t' (encTy N t) && noBag N t
  | Γ, .SetAdd a e, .SetAdd a' e', .set k, u =>
    cmpCheck S k u && encodesCheck N S Te g Γ a a' (.set k) u && encodesCheck N S Te g Γ e e' k u
  | Γ, .ElementOfSet e a, .ElementOfSet e' a', .bool, u =>
    cmpCheck S (g Γ e) u && encodesCheck N S Te g Γ e e' (g Γ e) u && encodesCheck N S Te g Γ a a' (.set (g Γ e)) u
  | Γ, .SubsetOf a b, .SubsetOf a' b', .bool, u =>
    match g Γ a with
    | .set k => cmpCheck S k u &&
      encodesCheck N S Te g Γ a a' (.set k) u && encodesCheck N S Te g Γ b b' (.set k) u
    | _ => false
  | Γ, .SetUnion a b, .SetUnion a' b', .set k, u =>
    cmpCheck S k u && encodesCheck N S Te g Γ a a' (.set k) u && encodesCheck N S Te g Γ b b' (.set k) u
  | Γ, .SetIntersection a b, .SetIntersection a' b', .set k, u =>
    cmpCheck S k u && encodesCheck N S Te g Γ a a' (.set k) u && encodesCheck N S Te g Γ b b' (.set k) u
  | Γ, .SetDifference a b, .SetDifference a' b', .set k, u =>
    cmpCheck S k u && encodesCheck N S Te g Γ a a' (.set k) u && encodesCheck N S Te g Γ b b' (.set k) u
  | Γ, .MapMerge m a b, .FunctionInvocation f _ [m', a', b'], .map kk kv, u =>
    !u && (match S.merge with | some (f0, _) => f == f0 | none => false) && cmpCheck S kk false && encodesCheck N S Te g Γ m m' (.set kk) false &&
      encodesCheck N S Te g Γ a a' (.map kk kv) false &&
      encodesCheck N S Te g Γ b b' (.map kk kv) false
  | Γ, .FiniteMap [] d kt vt, .FiniteMap [] d' kt' vt', .map kk kv, u =>
    tyEq kt' (encTy N kt) && noBag N kt && tyEq vt' (encTy N vt) && noBag N vt &&
      encodesCheck N S Te g Γ d d' kv u
  | Γ, .MapApply m k, .MapApply m' k', kv, u =>
    cmpCheck S (g Γ k) u && encodesCheck N S Te g Γ m m' (.map (g Γ k) kv) u && encodesCheck N S Te g Γ k k' (g Γ k) u
  | Γ, .MapUpdated m k w, .MapUpdated m' k' w', .map kk kv, u =>
    cmpCheck S kk u && encodesCheck N S Te g Γ m m' (.map kk kv) u && encodesCheck N S Te g Γ k k' kk u &&
      encodesCheck N S Te g Γ w w' kv u
  | Γ, .PropNot a, .PropNot a', .prop, u => encodesCheck N S Te g Γ a a' (propKind a) u
  | Γ, .PropImplies a b, .PropImplies a' b', .prop, u =>
    encodesCheck N S Te g Γ a a' (propKind a) u && encodesCheck N S Te g Γ b b' (propKind b) u
  | Γ, .PropEquals a b, .PropEquals a' b', .prop, u =>
    encodesCheck N S Te g Γ a a' (propKind a) u && encodesCheck N S Te g Γ b b' (propKind b) u
  | Γ, .PropIf c a b, .PropIf c' a' b', .prop, u =>
    encodesCheck N S Te g Γ c c' (propKind c) u && encodesCheck N S Te g Γ a a' (propKind a) u &&
      encodesCheck N S Te g Γ b b' (propKind b) u
  | _, .PropAnd [], .PropAnd [], .prop, _ => true
  | Γ, .PropAnd (a :: as), .PropAnd (a' :: as'), .prop, u =>
    encodesCheck N S Te g Γ a a' (propKind a) u &&
      encodesCheck N S Te g Γ (.PropAnd as) (.PropAnd as') .prop u
  | _, .PropOr [], .PropOr [], .prop, _ => true
  | Γ, .PropOr (a :: as), .PropOr (a' :: as'), .prop, u =>
    encodesCheck N S Te g Γ a a' (propKind a) u &&
      encodesCheck N S Te g Γ (.PropOr as) (.PropOr as') .prop u
  | Γ, .PropAssume p b, .PropAssume p' b', k, u =>
    encodesCheck N S Te g Γ p p' (propKind p) u && encodesCheck N S Te g Γ b b' k u
  | _, _, _, _, _ => false
termination_by _ e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := sizeOf_string_pos c; omega)
    | (have := sizeOf_string_pos f; omega)
    | (have := sizeOf_expr_pos callee; omega)

theorem encodesCheck_sound {N : Names} {S : CSig} {Te : Types}
    {g : List (Id × Kind) → Expr → Kind} {Γ : List (Id × Kind)} {e e' : Expr} {k : Kind}
    {u : Bool} : encodesCheck N S Te g Γ e e' k u = true →
      Encodes N S.sig Te (fun x => Γ.lookup x) e e' k u := by
  fun_induction encodesCheck N S Te g Γ e e' k u <;> intro h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hk⟩ := h
    split at hk
    · next k' hl => cases kindEq_eq hk; exact .var _ _ hl
    · cases hk
  · simp only [beq_iff_eq] at h
    subst h
    exact .int _
  · simp only [beq_iff_eq] at h
    subst h
    exact .bool _
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .plus (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .minus (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .times (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .idiv (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .irem (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .imod (iha h.1) (ihb h.2)
  · next iha => exact .uminus (iha h)
  · next iha ihb iha' ihb' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact .lt (iha h.1) (ihb h.2)
    · exact .primOp (.lt _ _ _ _) (.tupleCons (iha' h.1) (.tupleCons (ihb' h.2) .tupleNil)) rfl
  · next iha ihb iha' ihb' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact .gt (iha h.1) (ihb h.2)
    · exact .primOp (.gt _ _ _ _) (.tupleCons (iha' h.1) (.tupleCons (ihb' h.2) .tupleNil)) rfl
  · next iha ihb iha' ihb' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact .le (iha h.1) (ihb h.2)
    · exact .primOp (.le _ _ _ _) (.tupleCons (iha' h.1) (.tupleCons (ihb' h.2) .tupleNil)) rfl
  · next iha ihb iha' ihb' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact .ge (iha h.1) (ihb h.2)
    · exact .primOp (.ge _ _ _ _) (.tupleCons (iha' h.1) (.tupleCons (ihb' h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨h0, hn⟩, hu⟩, h1⟩, h2⟩ := h
    rcases h0 with hx | ⟨hk, hs⟩
    · exact .eq (A := fun _ => true) (fun h' => by simp [CSig.sig, hx] at h')
        (.inl (by simpa [CSig.sig] using hx)) (nbSig_sound hn)
        (fun e => hu.resolve_left (by simp [e])) (iha h1) (ihb h2)
    · exact .eq (fun _ => foSig_sound hs) (.inr hk) (nbSig_sound hn)
        (fun e => hu.resolve_left (by simp [e])) (iha h1) (ihb h2)
  · next iha => exact .not (iha h)
  · exact .andNil
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .andCons (iha h.1) (ihb h.2)
  · exact .orNil
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .orCons (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .implies (iha h.1) (ihb h.2)
  · next ihc iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .ite (ihc h.1.1) (iha h.1.2) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, ha⟩, hb⟩ := h
    simp only [lookup_cons] at ihb
    exact .let_ _ (iha ha) (ihb hb)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .assume (iha h.1) (ihb h.2)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hbase, ⟨⟨rfl, htw⟩, rfl⟩, ht⟩ := h
    cases tyEq_eq ht
    exact .empty (refinesCheck_sound hbase) (refinesCheck_sound htw)
  · rename_i ihe ihm
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨hbase, ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, rfl⟩, ht0⟩, rfl⟩, ht⟩, rfl⟩, rfl⟩, ht1⟩, hx⟩ := h
    cases tyEq_eq ht0
    cases tyEq_eq ht
    cases tyEq_eq ht1
    split at hx
    · simp only [Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨⟨⟨rfl, ht2⟩, hm⟩, hk⟩, he⟩ := hx
      cases tyEq_eq ht2
      split at hm
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
        obtain ⟨rfl, hn⟩ := hm
        exact .single (refinesCheck_sound hbase) (refinesCheck_sound htw) _ hn (bagKindCheck_sound hk) (ihe _ he)
      · cases hm
    · simp only [Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨rfl, ht2⟩, hm⟩ := hx
      cases tyEq_eq ht2
      split at hm
      · exact .singleZero (refinesCheck_sound hbase) (refinesCheck_sound htw) _ (by simpa using hm)
      · cases hm
    · simp only [Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, ht2⟩, rfl⟩, ht3⟩, hk⟩, he⟩, hm⟩, hm2⟩ := hx
      cases tyEq_eq ht2
      cases tyEq_eq ht3
      exact .singleIf (refinesCheck_sound hbase) (refinesCheck_sound htw) (bagKindCheck_sound hk) (ihe _ he) (ihm _ hm) (ihm _ hm2)
    · cases hx
  · next ihb1 ihb2 ihe =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, ht⟩, rfl⟩, rfl⟩, ht2⟩, rfl⟩, hb⟩, hk⟩, he⟩ := h
    cases tyEq_eq htw
    cases tyEq_eq ht
    cases tyEq_eq ht2
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (Te := Te) (P := fun x => Encodes N S.sig Te _ _ x .bag false) ihb1 ihb2 hb
    exact .add (bagKindCheck_sound hk) hb ob (ihe he)
  · next iha1 iha2 ihb1 ihb2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, ht⟩, rfl⟩, ha⟩, hb⟩ := h
    cases tyEq_eq htw
    cases tyEq_eq ht
    obtain ⟨_, ha, oa⟩ := operand_sound (N := N) (Te := Te) (P := fun x => Encodes N S.sig Te _ _ x .bag false) iha1 iha2 ha
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (Te := Te) (P := fun x => Encodes N S.sig Te _ _ x .bag false) ihb1 ihb2 hb
    exact .union ha oa hb ob
  · next iha1 iha2 ihb1 ihb2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, ht⟩, rfl⟩, ha⟩, hb⟩ := h
    cases tyEq_eq htw
    cases tyEq_eq ht
    obtain ⟨_, ha, oa⟩ := operand_sound (N := N) (Te := Te) (P := fun x => Encodes N S.sig Te _ _ x .bag false) iha1 iha2 ha
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (Te := Te) (P := fun x => Encodes N S.sig Te _ _ x .bag false) ihb1 ihb2 hb
    exact .difference ha oa hb ob
  · next iha1 iha2 ihb1 ihb2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, ht⟩, rfl⟩, ha⟩, hb⟩ := h
    cases tyEq_eq htw
    cases tyEq_eq ht
    obtain ⟨_, ha, oa⟩ := operand_sound (N := N) (Te := Te) (P := fun x => Encodes N S.sig Te _ _ x .bag false) iha1 iha2 ha
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (Te := Te) (P := fun x => Encodes N S.sig Te _ _ x .bag false) ihb1 ihb2 hb
    exact .intersection ha oa hb ob
  · next ihe ihb1 ihb2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, ht⟩, hk⟩, he⟩, hb⟩ := h
    cases tyEq_eq ht
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (Te := Te) (P := fun x => Encodes N S.sig Te _ _ x .bag false) ihb1 ihb2 hb
    exact .mult (bagKindCheck_sound hk) (ihe he) hb ob
  · exact .tupleNil
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .tupleCons (iha h.1) (ihb h.2)
  · next ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next ks hg =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hk, ht⟩ := h
      split at hk
      · next k' hn => cases kindEq_eq hk; exact .tupleSelect _ (ih ks ht) hn
      · cases hk
    · cases h
  · next ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, htp⟩, hte⟩, h⟩ := h
    cases tysEq_eq htp
    split at h
    · next s2 fs hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, ha⟩ := h
      exact .adt _ hl (fun t ht => tyEq_eq (List.all_eq_true.1 hte t ht)) (ih fs ha)
    · cases h
  · next ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, ht⟩, hnb⟩, h⟩ := h
    split at h
    · next s2 fs hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, ha⟩ := h
      exact .adtApp _ _ hl (ih fs ha) (tysEq_eq ht) hnb
    · cases h
  · next ih ih2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next s hg =>
      simp only [Bool.and_eq_true] at h
      exact .sel _ (ih s h.2) (selOk_sound h.1)
    · next s ks hg =>
      simp only [Bool.and_eq_true] at h
      exact .selApp _ (ih2 s ks h.2) (selOkApp_sound h.1)
    · cases h
  · next ih ih2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next s hg => exact .isCtor _ (ih s h)
    · next s ks hg => exact .isCtorApp _ (ih2 s ks h)
    · cases h
  · next ih ih' =>
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    rotate_left
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, ht⟩, he⟩, hnb⟩, h⟩ := h
      cases tysEq_eq ht
      split at h
      · next Tf ks k2 hl =>
        simp only [Bool.and_eq_true] at h
        cases kindEq_eq h.1
        exact .callAt hl
          (ih' ks h.2) (tysEq_eq he) hnb
      · cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hu, rfl⟩, h⟩ := h
    split at h
    · next A B ks k2 t0 t hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, ht0⟩, ht⟩, hk⟩, ha⟩ := h
      cases tyEq_eq ht0
      cases tyEq_eq ht
      cases kindEq_eq hk
      exact .callPoly hl (fun h1 => by subst h1; simpa [CSig.sig] using hu)
        (by simp only [hl] at ih; exact ih ha)
    · next Tf ks k2 _ hl =>
      simp only [Bool.and_eq_true] at h
      cases kindEq_eq h.1
      exact .callMono _ hl (fun h1 => by subst h1; simpa [CSig.sig] using hu)
        (by simp only [hl] at ih; exact ih h.2) rfl
    · cases h
  · next ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hps := params_eq_of h.1.1.1 (tysEq_eq h.1.1.2)
    exact .lambda _ (fun p hp => lamKeep_sound hp) (fun p hp => (lamKeep_free hp).1)
      (fun p hp => (lamKeep_free hp).2) (by rw [hps, param_ids_encParams]) (ih h.2) hps h.1.2
  · next ihf iha =>
    simp only [Bool.and_eq_true] at h
    cases kindEq_eq h.1.1
    exact .app (ihf h.1.2) (iha h.2)
  · cases h
  · next ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hu, rfl⟩, h⟩ := h
    split at h
    · next p ks k2 hl =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      cases tpsCheck_eq h1
      cases tpsCheck_eq h2
      cases kindEq_eq h3
      exact .uninterp hl (fun h1 => by subst h1; simpa [CSig.sig] using hu) (ih ks h4)
    · cases h
  · exact .error _
  · next ih =>
    have hok := paramsCheck_sound ‹paramsCheck N S Te _ _ = some _›
    have hb := ih h
    simp only [List.lookup_append] at hb
    exact .forall_ hok (propKind_ok _) hb
  · next ih =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hp, hi⟩, hne⟩, hnf⟩, hb⟩ := h
    cases paramsEq_eq hp
    have hb := ih hb
    simp only [lookup_drop] at hb
    exact .forallUnused (fun p hp => inhabCheck_sound (hi p hp)) hne
      (noFnCheck_sound hnf) (propKind_ok _) hb
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .frac _ _
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .bvLit _ _ _
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .div (iha h.1) (ihb h.2)
  · next iha => exact .toSigned (iha h)
  · simp only [beq_iff_eq] at h
    subst h
    exact .strLit _
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .strConcat (iha h.1) (ihb h.2)
  · next iha => exact .strLen (iha h)
  · next iha ihb ihc =>
    simp only [Bool.and_eq_true] at h
    exact .substr (iha h.1.1) (ihb h.1.2) (ihc h.2)
  · next iha => exact .toUnsigned (iha h)
  · simp only [beq_iff_eq] at h
    subst h
    exact .primOp (.char _) .tupleNil rfl
  · exact .primOp .unit .tupleNil rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .primOp (.fpLit _ _ _) .tupleNil rfl
  · exact .primOp .rne .tupleNil rfl
  · exact .primOp .rna .tupleNil rfl
  · exact .primOp .rtp .tupleNil rfl
  · exact .primOp .rtn .tupleNil rfl
  · exact .primOp .rtz .tupleNil rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.plus _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.minus _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.times _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.rem _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.mod _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha => exact .primOp (.uminus _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.bvNot _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.bvAnd _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.bvOr _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.bvXor _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.bvShl _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.bvAShr _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.bvLShr _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .primOp (.narrow _ _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .primOp (.widen _ _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.bvToInt _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact .primOp (.intToBV _ _ _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpEq _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next ihm iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpAdd _ _ _ _ _ _)
      (.tupleCons (ihm h.1.1) (.tupleCons (iha h.1.2) (.tupleCons (ihb h.2) .tupleNil))) rfl
  · next ihm iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpSub _ _ _ _ _ _)
      (.tupleCons (ihm h.1.1) (.tupleCons (iha h.1.2) (.tupleCons (ihb h.2) .tupleNil))) rfl
  · next ihm iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpMul _ _ _ _ _ _)
      (.tupleCons (ihm h.1.1) (.tupleCons (iha h.1.2) (.tupleCons (ihb h.2) .tupleNil))) rfl
  · next ihm iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpDiv _ _ _ _ _ _)
      (.tupleCons (ihm h.1.1) (.tupleCons (iha h.1.2) (.tupleCons (ihb h.2) .tupleNil))) rfl
  · next ihm iha ihb ihc =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpFMA _ _ _ _ _ _ _ _) (.tupleCons (ihm h.1.1.1)
      (.tupleCons (iha h.1.1.2) (.tupleCons (ihb h.1.2) (.tupleCons (ihc h.2) .tupleNil)))) rfl
  · next iha => exact .primOp (.fpNeg _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpAbs _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpMax _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpMin _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next ihm iha =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpRound _ _ _ _) (.tupleCons (ihm h.1) (.tupleCons (iha h.2) .tupleNil)) rfl
  · next ihm iha =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.sqrt _ _ _ _) (.tupleCons (ihm h.1) (.tupleCons (iha h.2) .tupleNil)) rfl
  · next ihm iha =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
    exact .primOp (.fpCast _ _ _ _ _ _) (.tupleCons (ihm h1) (.tupleCons (iha h2) .tupleNil)) rfl
  · next iha =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact .primOp (.fpFromBinary _ _ _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next ihm iha =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
    exact .primOp (.fpToBV _ _ _ _ _ _) (.tupleCons (ihm h1) (.tupleCons (iha h2) .tupleNil)) rfl
  · next iha => exact .primOp (.fpToReal _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpLt _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpGt _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpLe _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .primOp (.fpGe _ _ _ _) (.tupleCons (iha h.1) (.tupleCons (ihb h.2) .tupleNil)) rfl
  · next iha => exact .primOp (.fpIsZero _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpIsInfinite _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpIsNaN _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpIsNegative _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpIsPositive _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpIsNormal _ _) (.tupleCons (iha h) .tupleNil) rfl
  · next iha => exact .primOp (.fpIsSubnormal _ _) (.tupleCons (iha h) .tupleNil) rfl
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases tyEq_eq h1
    cases tyEq_eq h2
    exact .setEmpty h3
  · next iha ihe =>
    simp only [Bool.and_eq_true] at h
    exact .setAdd (iha h.1) (ihe h.2)
  · next ihe iha =>
    simp only [Bool.and_eq_true] at h
    exact .member (ihe h.1) (iha h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .subset (iha h.1) (ihb h.2)
  · simp at h
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .setUnion (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .setInter (iha h.1) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .setDiff (iha h.1) (ihb h.2)
  · next ihm iha ihb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hu, h0⟩, hk⟩, hv⟩, hm⟩, ha⟩, hb⟩ := h
    simp only [Bool.not_eq_true'] at hu
    subst hu
    split at h0
    · next f0 g hS =>
      simp only [beq_iff_eq] at h0
      subst h0
      exact .mapMerge hS hk hv (ihm hm) (iha ha) (ihb hb)
    · cases h0
  · next ihd =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨rfl, c1⟩ := closedSame_sound h1
    obtain ⟨rfl, c2⟩ := closedSame_sound h2
    exact .mapEmpty h3 h4 c1 c2 (ihd h5)
  · next ihm ihk =>
    simp only [Bool.and_eq_true] at h
    exact .mapApply (ihm h.1) (ihk h.2)
  · next ihm ihk ihw =>
    simp only [Bool.and_eq_true] at h
    exact .mapUpdated (ihm h.1.1) (ihk h.1.2) (ihw h.2)
  · next iha => exact .propNot (propKind_ok _) (iha h)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .propImplies (propKind_ok _) (iha h.1) (propKind_ok _) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .propEquals (propKind_ok _) (iha h.1) (propKind_ok _) (ihb h.2)
  · next ihc iha ihb =>
    simp only [Bool.and_eq_true] at h
    exact .propIf (propKind_ok _) (ihc h.1.1) (propKind_ok _) (iha h.1.2) (propKind_ok _) (ihb h.2)
  · exact .propAndNil
  · next iha ihr =>
    simp only [Bool.and_eq_true] at h
    exact .propAndCons (propKind_ok _) (iha h.1) (ihr h.2)
  · exact .propOrNil
  · next iha ihr =>
    simp only [Bool.and_eq_true] at h
    exact .propOrCons (propKind_ok _) (iha h.1) (ihr h.2)
  · next ihp ihb =>
    simp only [Bool.and_eq_true] at h
    exact .propAssume (propKind_ok _) (ihp h.1) (ihb h.2)
  · cases h

/-! ## Propositions of the input

The semantics has terms of their own for the propositions, which evaluation doesn't decide: the
quantifiers, and the connectives, conditions, equalities and assumptions of propositions. The
reader makes them as the embedding of Inox in the semantics does (`Embedding.isProposition`). -/

/-- Whether an expression that is read is a proposition, where the functions of `props` are
those whose bodies are propositions, so that their calls are too. -/
def isProp (e : Expr) (props : List Id := []) : Bool := match e with
  | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | .FunctionInvocation f _ _ => props.contains f
  | .IfExpr _ t f | .PropIf _ t f => isProp t props || isProp f props
  | .Assume _ b | .PropAssume _ b | .Let _ _ b => isProp b props
  | _ => false

def mkNot (a : Expr) (props : List Id := []) : Expr :=
  if isProp a props then .PropNot a else .Not a
def mkAnd (es : List Expr) (props : List Id := []) : Expr :=
  if es.any (isProp · props) then .PropAnd es else .And es
def mkOr (es : List Expr) (props : List Id := []) : Expr :=
  if es.any (isProp · props) then .PropOr es else .Or es
def mkImplies (a b : Expr) (props : List Id := []) : Expr :=
  if isProp a props || isProp b props then .PropImplies a b else .Implies a b
def mkEquals (a b : Expr) (props : List Id := []) : Expr :=
  if isProp a props || isProp b props then .PropEquals a b else .Equals a b
def mkIte (c a b : Expr) (props : List Id := []) : Expr :=
  if isProp c props then .PropIf c a b else .IfExpr c a b
def mkAssume (p b : Expr) (props : List Id := []) : Expr :=
  if isProp p props then .PropAssume p b else .Assume p b

/-! ## Reading the input -/

instance : Inhabited Kind := ⟨.int⟩

/-- The text of a string literal, up to a `[`. -/
def described (d : String) : String :=
  String.ofList (((d.toList.drop 1).dropLast).takeWhile (· != '['))

/-- A table of symbols: each symbol with its kind and what it is described with, and the sort
of each variable. -/
structure Table where
  rows : List (String × String × List String)
  sorts : List (String × Sexp) := []

def Table.of (symbols : List Sexp) : Table :=
  ⟨symbols.filterMap fun
    | .expr (.atom a :: .atom kind :: rest) =>
      some (a, kind, rest.filterMap fun | .atom d => some (described d) | _ => none)
    | _ => none,
  symbols.filterMap fun
    | .expr (.atom a :: .atom "variable" :: rest) => rest.getLast?.map (a, ·)
    | _ => none⟩

def Table.kind (t : Table) (a : String) : String := ((t.rows.lookup a).map (·.1)).getD ""

/-- The identifier of a constructor, a sort or a function, and the symbol itself otherwise. -/
def Table.id (t : Table) (a : String) : Id :=
  match t.rows.lookup a with
  | some (kind, d :: _) => if kind == "variable" then a else d
  | _ => a

/-- The name of the field of a selector: its constructor and its index. -/
def Table.field (t : Table) (a : String) : Id :=
  match t.rows.lookup a with
  | some (_, c :: rest) => c ++ "." ++ rest.getLast!
  | _ => a

/-- Where the elements are the values of the sort `s`, they are given as `(# s)`, which no sort
is: the values of `s` then have their own kind. This is that sort, or nothing. -/
def sortElem : Sexp → Option Sexp
  | .expr [.atom "#", s] => some s
  | _ => none

/-- A sort without its refinement. -/
def baseSort : Sexp → Sexp
  | .expr (.atom "!" :: s :: _) => baseSort s
  | s => s

/-- A sort without its refinements and those of its parts. -/
partial def eraseSort (s : Sexp) : Sexp :=
  match baseSort s with
  | .expr xs => .expr (xs.map eraseSort)
  | s => s

/-- The name of the type parameter that the elements are of, if they are of one. -/
def elemName : Sexp → String
  | .atom a => a
  | _ => ""

/-- What an expression is read with: the table of its symbols and the sort of the elements. -/
structure Ctx where
  table : Table
  elem : Sexp
  /-- Whether the elements are integers, which are then of the kind of integers. -/
  ints : Bool
  /-- The type parameters of a sort with several of them, whose fields are read. -/
  params : List String

/-- The kinds of the elements of the sets and of the keys and the values of the maps that are
read: those of `setKind`, and values of datatypes, which the checks of the encoding don't take
(`setKind`) but the link does. -/
def elemKind : Kind → Bool
  | .adt _ => true
  | k => setKind k

/-- The type of a floating-point sort, `(_ FloatingPoint e s)` or one of its abbreviations, or of
`RoundingMode`. -/
def fpSortTy : Sexp → Option Ty
  | .expr [.atom "_", .atom "FloatingPoint", .atom e, .atom s] =>
    if !e.isEmpty && e.all Char.isDigit && !s.isEmpty && s.all Char.isDigit then
      some (.FPType e.toNat! s.toNat!)
    else none
  | .atom "Float16" => some (.FPType 5 11)
  | .atom "Float32" => some (.FPType 8 24)
  | .atom "Float64" => some (.FPType 11 53)
  | .atom "Float128" => some (.FPType 15 113)
  | .atom "RoundingMode" => some .RoundingModeType
  | _ => none

/-- The kind of a sort of the input. -/
def kindOfSort (c : Ctx) : Nat → Sexp → Except String Kind
  | 0, _ => .error "a sort too deep"
  | n + 1, s =>
    match s with
    | .atom "Int" => .ok .int
    | .atom "Bool" => .ok .bool
    | .atom "Real" => .ok (.prim .real)
    | .atom "String" => .ok (.prim .string)
    | .atom "Char" => .ok (.prim .char)
    | .atom "UnitTuple" => .ok (.prim .unit)
    | .expr [.atom "_", .atom "BitVec", _] => .ok (.prim .bv)
    | .atom "RoundingMode" => .ok (.prim .rm)
    | .expr [.atom "_", .atom "FloatingPoint", _, _] | .atom "Float16" | .atom "Float32"
    | .atom "Float64" | .atom "Float128" => .ok (.prim .fp)
    | .atom a =>
      if let some i := c.params.idxOf? a then .ok (.param i)
      else if .atom a == c.elem then .ok (if c.ints then .int else .elem)
      else if c.table.kind a == "sort" then .ok (.adt (c.table.id a))
      -- another type parameter of the input
      else if c.table.kind a == "" && a.contains '!' then .ok (.other a)
      else .error s!"the sort {a}"
    | .expr [.atom "Bag", x] =>
      if baseSort x == c.elem || some (eraseSort x) == sortElem c.elem then .ok .bag
      else .error "a bag of other than elements"
    | .expr [.atom "Set", x] => do
      let k ← kindOfSort c n x
      if elemKind k then pure (.set k) else .error "a set of other than elements"
    | .expr (.atom "Tuple" :: xs) => do pure (.tuple (← xs.mapM (kindOfSort c n)))
    | .expr [.atom "Array", k, v] => do
      let a ← kindOfSort c n k
      let b ← kindOfSort c n v
      if elemKind a && elemKind b then pure (.map a b) else .error "a map of other than elements"
    -- the kind of a refinement is that of its base
    | .expr (.atom "!" :: base :: _) => kindOfSort c n base
    | .expr (.atom "->" :: xs) => do
      let ks ← xs.mapM (kindOfSort c n)
      match ks.reverse with
      | k :: rest => pure (.fn rest.reverse k)
      | [] => .error "a sort"
    | .expr (.atom a :: xs) =>
      if c.table.kind a == "sort" && (xs.length ≥ 2 || !xs.all (baseSort · == c.elem)) then do
        pure (.app (c.table.id a) (← xs.mapM (kindOfSort c n)))
      else if c.table.kind a == "sort" && xs.all (baseSort · == c.elem) then
        .ok (.adt (c.table.id a))
      else .error s!"the sort {a}"
    | _ => .error "a sort"

/-- The type that a sort is read as, where the checks compare types: `Int` and the atoms. -/
def readTy : Sexp → Ty
  | .atom "Int" => .IntegerType
  | .atom "Bool" => .BooleanType
  | .atom a => .TypeParameter a
  | _ => .UnitType

mutual
/-- The type of the values of a kind, with `elem` the type parameter of the elements. -/
def kindTy (elem : Id) : Kind → Ty
  | .elem => .TypeParameter elem
  | .int => .IntegerType
  | .bool => .BooleanType
  | .bag => .BagType (.TypeParameter elem)
  | .adt s => .ADTType s [.TypeParameter elem]
  | .tuple ks => .TupleType (kindTys elem ks)
  | .fn ks k => .FunctionType (kindTys elem ks) (kindTy elem k)
  | .set k => .SetType (kindTy elem k)
  | .other a => .TypeParameter a
  | .map k v => .MapType (kindTy elem k) (kindTy elem v)
  | .prim .char => .CharType
  | .prim .real => .RealType
  | .prim .string => .StringType
  | .prim .bv => .BVType false 1
  | .prim .fp => .FPType 5 11
  | .prim .rm => .RoundingModeType
  | .prim .unit | .app _ _ | .param _ | .prop => .UnitType
def kindTys (elem : Id) : List Kind → List Ty
  | [] => []
  | k :: ks => kindTy elem k :: kindTys elem ks
end

/-- The kind of the values of a type that `kindTy` gives. -/
partial def tyKind : Ty → Kind
  | .IntegerType => .int
  | .BooleanType => .bool
  | .BagType _ => .bag
  | .ADTType s _ => .adt s
  | .TupleType ts => .tuple (ts.map tyKind)
  | .FunctionType ts t => .fn (ts.map tyKind) (tyKind t)
  | .SetType t => .set (tyKind t)
  | .MapType k v => .map (tyKind k) (tyKind v)
  | .UnitType => .prim .unit
  | .CharType => .prim .char
  | .RealType => .prim .real
  | .StringType => .prim .string
  | .BVType _ _ => .prim .bv
  | .FPType _ _ => .prim .fp
  | .RoundingModeType => .prim .rm
  | _ => .elem

/-- The predicate of a refinement: one of `PureExpr`, or with equalities, connectives,
assumptions, calls, applications and selections, as the refinements of parameters have. -/
def readPure (c : Ctx) : Nat → Sexp → Option Expr
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .atom a =>
      if !a.isEmpty && a.all Char.isDigit then some (.IntegerLiteral a.toNat!)
      else if a == "true" then some (.BooleanLiteral true)
      else if a == "false" then some (.BooleanLiteral false)
      -- the variables of the input, and those of the refinements of the types of typing symbols,
      -- which their names name by their depth (`Inox.alphaType`)
      else if a.contains '!' || a.startsWith "_r" then some (.Variable a)
      else none
    | .expr [.atom "not", a] => do pure (.Not (← readPure c n a))
    | .expr [.atom "+", a, b] => do pure (.Plus (← readPure c n a) (← readPure c n b))
    | .expr [.atom "-", a, b] => do pure (.Minus (← readPure c n a) (← readPure c n b))
    | .expr [.atom "-", a] => do pure (.UMinus (← readPure c n a))
    | .expr [.atom "*", a, b] => do pure (.Times (← readPure c n a) (← readPure c n b))
    | .expr [.atom "ite", a, b, d] => do
      pure (.IfExpr (← readPure c n a) (← readPure c n b) (← readPure c n d))
    | .expr [.atom "<", a, b] => do pure (.LessThan (← readPure c n a) (← readPure c n b))
    | .expr [.atom ">", a, b] => do pure (.GreaterThan (← readPure c n a) (← readPure c n b))
    | .expr [.atom "<=", a, b] => do pure (.LessEquals (← readPure c n a) (← readPure c n b))
    | .expr [.atom ">=", a, b] => do pure (.GreaterEquals (← readPure c n a) (← readPure c n b))
    | .expr [.atom "=", a, b] => do pure (.Equals (← readPure c n a) (← readPure c n b))
    | .expr (.atom "and" :: as) => do pure (.And (← as.mapM (readPure c n)))
    | .expr (.atom "or" :: as) => do pure (.Or (← as.mapM (readPure c n)))
    | .expr [.atom "=>", a, b] => do pure (.Implies (← readPure c n a) (← readPure c n b))
    | .expr [.atom "assume", a, b] => do pure (.Assume (← readPure c n a) (← readPure c n b))
    | .expr (.atom f :: args@(_ :: _)) =>
      if c.table.kind f == "function" then do
        pure (.FunctionInvocation (c.table.id f) [] (← args.mapM (readPure c n)))
      else if c.table.kind f == "uninterpreted" then do
        pure (.UninterpretedCall (c.table.id f) [] (← args.mapM (readPure c n)))
      else if c.table.kind f == "selector" then
        match args with
        | [e] => do pure (.ADTSelector (← readPure c n e) (c.table.field f))
        | _ => none
      else none
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom k], _], e] => do
      pure (.IsConstructor (← readPure c n e) (c.table.id k))
    | .expr [.expr [.atom "_", .atom "is", .atom k], e] => do
      pure (.IsConstructor (← readPure c n e) (c.table.id k))
    | .expr [.expr [.atom "as", .atom k, _], e] =>
      if c.table.kind k == "selector" then do
        pure (.ADTSelector (← readPure c n e) (c.table.field k))
      else if k == "@" then do pure (.Application (← readPure c n e) [])
      else none
    | .expr (.expr [.atom "as", .atom "@", _] :: f :: args) => do
      pure (.Application (← readPure c n f) (← args.mapM (readPure c n)))
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "tuple.select", .atom i], _], e] => do
      pure (.TupleSelect (← readPure c n e) (i.toNat! + 1))
    | _ => none

/-- Whether the atom `a` occurs in `s`. -/
partial def sexpMentions (a : String) : Sexp → Bool
  | .atom b => b == a
  | .expr xs => xs.any (sexpMentions a)

/-- No component of a tuple sort before the last is only named, and no later one mentions its name:
the names are those of the refinements of the components, on their own. -/
def ownRefinements (xs : List Sexp) : Bool :=
  !xs.dropLast.zipIdx.any fun
    | (.expr [.atom "!", _, .atom ":var", .atom _], _) => true
    | (.expr [.atom "!", _, .atom ":var", .atom y, .atom ":restrict", _], i) =>
      (xs.drop (i + 1)).any (sexpMentions y)
    | _ => false

mutual
/-- The type that a sort reads as, of integers, booleans, the type parameters `B`, the elements,
sorts and refinements, where it is one of these. -/
def readSortTy (c : Ctx) (B : List String) : Nat → Sexp → Option Ty
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .atom "Int" => some .IntegerType
    | .atom "Bool" => some .BooleanType
    | .atom "Real" => some .RealType
    | .atom "String" => some .StringType
    | .atom "Char" => some .CharType
    | .atom "UnitTuple" => some .UnitType
    | .expr [.atom "_", .atom "BitVec", .atom w] =>
      if !w.isEmpty && w.all Char.isDigit then some (.BVType true w.toNat!) else none
    | .expr [.atom "!", .expr [.atom "_", .atom "BitVec", .atom w], .atom ":unsigned"] =>
      if !w.isEmpty && w.all Char.isDigit then some (.BVType false w.toNat!) else none
    | .atom a =>
      if let some t := fpSortTy (.atom a) then some t else
      if B.contains a then some (.TypeParameter a)
      else if .atom a == c.elem then some (if c.ints then .IntegerType else .TypeParameter a)
      else if c.table.kind a == "sort" then some (.ADTType (c.table.id a) [])
      else if c.table.kind a == "usort" then some (.TypeParameter a)
      else none
    | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
      pure (.RefinementType y (← readSortTy c B n base) (← readPure c 100 p))
    | .expr [.atom "_", .atom "FloatingPoint", e, s] =>
      fpSortTy (.expr [.atom "_", .atom "FloatingPoint", e, s])
    | .expr [.atom "Array", k, v] => do
      pure (.MapType (← readSortTy c B n k) (← readSortTy c B n v))
    | .expr [.atom "Set", a] => do pure (.SetType (← readSortTy c B n a))
    | .expr [.atom "Bag", a] => do pure (.BagType (← readElemTy c B n a))
    | .expr (.atom "Tuple" :: xs) => do
      -- a component that is named may be refined, and the components after it may depend on it
      let cs ← xs.mapM fun
        | .expr [.atom "!", base, .atom ":var", .atom y] => do
          pure (some y, ← readSortTy c B n base)
        | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
          pure (some y, .RefinementType y (← readSortTy c B n base) (← readPure c 100 p))
        | s => do pure (none, ← readSortTy c B n s)
      match cs.reverse with
      | (_, U) :: rest =>
        -- as Inox reads it, the tuple is dependent where a component before the last is named
        if rest.all (·.1.isNone) then pure (.TupleType (cs.map (·.2)))
        else do
          let ps ← rest.reverse.mapM fun
            | (some y, T) => some (Param.Param y T)
            | (none, _) => none
          pure (.SigmaType ps U)
      | [] => pure (.TupleType [])
    | .expr (.atom "->" :: xs) =>
      -- a function sort with a parameter that is only named, or whose name a later sort mentions,
      -- is dependent: its parameters are all named, and the sorts after one may depend on it
      let named := fun (i : Nat) (p : Sexp) => match p with
        | .expr [.atom "!", _, .atom ":var", .atom _] => true
        | .expr [.atom "!", _, .atom ":var", .atom y, .atom ":restrict", _] =>
          (xs.drop (i + 1)).any (sexpMentions y)
        | _ => false
      if xs.dropLast.zipIdx.any (fun (p, i) => named i p)
      then do
        let ps ← xs.dropLast.mapM fun
          | .expr [.atom "!", base, .atom ":var", .atom y] => do
            pure (Param.Param y (← readSortTy c B n base))
          | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
            pure (Param.Param y (.RefinementType y (← readSortTy c B n base) (← readPure c 100 p)))
          | _ => none
        pure (.PiType ps (← readSortTy c B n (← xs.getLast?)))
      else do
        let Ts ← xs.mapM (readSortTy c B n)
        match Ts.reverse with
        | U :: rest => pure (.FunctionType rest.reverse U)
        | [] => none
    | .expr (.atom a :: args) =>
      if c.table.kind a == "sort" then do
        -- the encoder's sorts of bags and of their trees have the sort of the elements
        let arg := if ["Bag", "BagTree"].contains (c.table.id a |>.takeWhile (· != '$')).toString
          then readElemTy c B n else readSortTy c B n
        pure (.ADTType (c.table.id a) (← args.mapM arg))
      else none
    | _ => none

/-- The type that a sort of the elements of bags reads as. Inox prints a tuple of refined types and a
dependent tuple alike, which have the same values: where no component depends on another, it is read as
the former, which `Inox.Encoded.Refines` relates to the type of the elements. -/
def readElemTy (c : Ctx) (B : List String) : Nat → Sexp → Option Ty
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .expr (.atom "Tuple" :: xs) =>
      if ownRefinements xs then do pure (.TupleType (← xs.mapM (readElemTy c B n)))
      else readSortTy c B n s
    | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
      pure (.RefinementType y (← readElemTy c B n base) (← readPure c 100 p))
    | s => readSortTy c B n s
end

/-- Whether a part of the sort is refined or named, which its kind doesn't keep. -/
def refinedIn : Nat → Sexp → Bool
  | 0, _ => true
  | _, .atom _ => false
  | _, .expr (.atom "!" :: _) => true
  | n + 1, .expr xs => xs.any (refinedIn n)

/-- The type that a type argument of a call reads as. -/
def tyOf (c : Ctx) (s : Sexp) : Ty :=
  if s == c.elem then readTy s else (readSortTy c [] 100 s).getD (readTy s)

/-- The type of the elements: that of `elem`, or of the sort that it gives (`sortElem`). -/
def elemTy (t : Table) (elem : Sexp) : Ty :=
  match sortElem elem with
  | some s => tyOf ⟨t, elem, false, []⟩ s
  | none => readTy elem

/-- The sort `s` where the atom `a` is `u`. -/
partial def substSort (a : String) (u : Sexp) : Sexp → Sexp
  | .atom b => if b == a then u else .atom b
  | .expr xs => .expr (xs.map (substSort a u))

/-- The calls of functions at one type argument in `s`: the function and the argument. -/
partial def callsIn (t : Table) : Sexp → List (String × Sexp)
  | .expr [.atom "as", .atom k, .expr [u]] => if t.kind k == "function" then [(k, u)] else []
  | .expr xs => xs.flatMap (callsIn t)
  | _ => []

/-- The characters of a string literal of printable characters without quotes or escapes. -/
def strChars (a : String) : Option (List Int) :=
  let body := (a.toList.drop 1).dropLast
  if a.length ≥ 2 && a.startsWith "\"" && a.endsWith "\"" &&
      body.all (fun ch => ch != '"' && ch != '\\' && ' ' ≤ ch && ch ≤ '~') then
    some (body.map fun ch => (ch.toNat : Int))
  else none

/-- The width of the bit-vectors of a sort. -/
def sortWidth : Sexp → Option Int
  | .expr [.atom "_", .atom "BitVec", .atom w] =>
    if !w.isEmpty && w.all Char.isDigit then some w.toNat! else none
  | .expr (.atom "!" :: s :: _) => sortWidth s
  | _ => none

/-- The value of a numeral. -/
def numeral (a : String) : Option Int :=
  if !a.isEmpty && a.all Char.isDigit then some a.toNat! else none

/-- The bits of a binary literal `#b...`, with their number. -/
def binLit (a : String) : Option (Nat × Int) :=
  if a.startsWith "#b" then
    let bits := a.toList.drop 2
    some (bits.length, bits.foldl (fun n b => 2 * n + if b == '1' then 1 else 0) 0)
  else none

/-- The rounding modes, as Inox prints them. -/
def roundingMode : String → Option Expr
  | "roundNearestTiesToEven" | "RNE" => some .RoundNearestTiesToEven
  | "roundNearestTiesToAway" | "RNA" => some .RoundNearestTiesToAway
  | "roundTowardPositive" | "RTP" => some .RoundTowardPositive
  | "roundTowardNegative" | "RTN" => some .RoundTowardNegative
  | "roundTowardZero" | "RTZ" => some .RoundTowardZero
  | _ => none

/-- The bits of `v` at the width `w`, as a binary literal. -/
def binOf (w : Nat) (v : Int) : String :=
  "#b" ++ String.ofList ((List.range w).reverse.map fun i =>
    if (v % (2 ^ w : Int)).toNat.testBit i then '1' else '0')

/-- Whether `l` is the literal of `v` at the width `w`, signed where `sg`, as Inox prints it. -/
def bvLitOf (sg : Bool) (w : Nat) (v : Int) : Sexp → Bool
  | .atom a => sg && a == binOf w v
  | .expr [.atom "!", .atom a, .atom ":unsigned"] => !sg && a == binOf w v
  | _ => false

/-- The width, the signedness and the rounding mode of a conversion of the floating-point number
`x` to a bit-vector, of which `b` is the term, as Inox prints it:
SMT-LIB leaves the conversion of NaN, of infinities and of the numbers out of range unspecified,
so Inox prints them as its semantics has them, NaN as `0` and the others saturated, around the
conversion of SMT-LIB. -/
def fpToBVOf (x : Sexp) : Sexp → Option (Int × Bool × Sexp)
  | .expr [.atom "ite", .expr [.atom "fp.isNaN", x1], z,
      .expr [.atom "ite", .expr [.atom "fp.geq", r1,
          .expr [.expr [.atom "_", .atom "to_fp", .atom ne1, .atom ns1], .atom "roundTowardPositive",
            hiB]], hiV,
        .expr [.atom "ite", .expr [.atom "fp.lt", r2,
            .expr [.expr [.atom "_", .atom "to_fp", .atom ne2, .atom ns2],
              .atom "roundTowardNegative", loB]], loV,
          .expr [.expr [.atom "_", .atom op, .atom ws], m, x2]]]] =>
    match numeral ws with
    | some w =>
      let sg := op == "fp.to_sbv"
      let wn := w.toNat
      let lo : Int := if sg then -(2 ^ (wn - 1) : Int) else 0
      let hi : Int := if sg then (2 ^ (wn - 1) : Int) else 2 ^ wn
      let r := Sexp.expr [.atom "fp.roundToIntegral", m, x]
      if (op == "fp.to_sbv" || op == "fp.to_ubv") && 0 < w && x1 == x && x2 == x && r1 == r &&
          r2 == r && ne1 == ne2 && ns1 == ns2 && bvLitOf sg wn 0 z && bvLitOf sg wn (hi - 1) hiV &&
          bvLitOf sg wn lo loV && bvLitOf true (wn + 2) hi hiB && bvLitOf true (wn + 2) lo loB then
        some (w, sg, m)
      else none
    | none => none
  | _ => none
/-- The value of the hexadecimal digits of a literal. -/
def hexValue (ds : List Char) : Int :=
  ds.foldl (fun n d => 16 * n +
    if '0' ≤ d && d ≤ '9' then (d.toNat - '0'.toNat : Nat)
    else if 'a' ≤ d && d ≤ 'f' then (d.toNat - 'a'.toNat + 10 : Nat)
    else if 'A' ≤ d && d ≤ 'F' then (d.toNat - 'A'.toNat + 10 : Nat) else 0) 0

/-- The operations on bit-vectors whose result has the width of their first operand. -/
def bvSameWidth : List String :=
  ["bvadd", "bvsub", "bvmul", "bvneg", "bvnot", "bvand", "bvor", "bvxor", "bvshl", "bvashr",
    "bvlshr", "bvudiv", "bvsdiv", "bvurem", "bvsrem", "bvsmod"]

/-- The width of the bit-vectors that a term of the input is, where the term tells it: the
sort of a variable, the digits of a literal, and the operations on bit-vectors. -/
def widthOf (c : Ctx) : Nat → Sexp → Option Int
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .atom a =>
      if a.startsWith "#b" then some (a.length - 2)
      else if a.startsWith "#x" then some (4 * (a.length - 2))
      else (c.table.sorts.lookup a).bind sortWidth
    | .expr [.atom "!", e, .atom ":signed"] | .expr [.atom "!", e, .atom ":unsigned"] =>
      widthOf c n e
    | .expr [.expr [.atom "_", .atom "extract", .atom i, .atom "0"], _] => (numeral i).map (· + 1)
    | .expr [.expr [.atom "_", .atom "int2bv", .atom w], _] => numeral w
    | .expr [.expr [.atom "_", .atom "zero_extend", .atom k], e]
    | .expr [.expr [.atom "_", .atom "sign_extend", .atom k], e] => do
      pure ((← numeral k) + (← widthOf c n e))
    | .expr [.atom "ite", _, a, _] => widthOf c n a
    | .expr (.atom op :: a :: _) => if bvSameWidth.contains op then widthOf c n a else none
    | _ => none

/-- The expression that `s` reads as, or what it has that isn't read. A sum or a product of more
than two operands, which the printer and the lowering make of nested ones, is read nested to the
right, which is the same where they are integers. -/
def readExpr (c : Ctx) : Nat → Sexp → Except String Expr
  | 0, _ => .error "a term too deep"
  | n + 1, s =>
    match s with
    | .atom a =>
      if !a.isEmpty && a.all Char.isDigit then .ok (.IntegerLiteral a.toNat!)
      else if a == "true" then .ok (.BooleanLiteral true)
      else if a == "false" then .ok (.BooleanLiteral false)
      -- the value of the unit type, which the certificate writes `tuple.unit`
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
      else .error a
    | .expr [.atom "not", a] => do pure (mkNot (← readExpr c n a))
    | .expr [.atom "+", a, b] => do pure (.Plus (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "-", a, b] => do pure (.Minus (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "-", a] => do pure (.UMinus (← readExpr c n a))
    | .expr [.atom "*", a, b] => do pure (.Times (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvadd", a, b] => do pure (.Plus (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "str.++", a, b] => do
      pure (.StringConcat (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "str.len", a] => do pure (.StringLength (← readExpr c n a))
    | .expr [.atom "str.substr", a, b, d] => do
      pure (.SubString (← readExpr c n a) (← readExpr c n b) (← readExpr c n d))
    | .expr (.atom "+" :: a :: b :: d :: es) => do
      pure (.Plus (← readExpr c n a) (← readExpr c n (.expr (.atom "+" :: b :: d :: es))))
    | .expr (.atom "*" :: a :: b :: d :: es) => do
      pure (.Times (← readExpr c n a) (← readExpr c n (.expr (.atom "*" :: b :: d :: es))))
    | .expr [.atom "div", a, b] => do pure (.Division (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "mod", a, b] => do pure (.Modulo (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "<", a, b] => do pure (.LessThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom ">", a, b] => do pure (.GreaterThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "<=", a, b] => do pure (.LessEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom ">=", a, b] => do
      pure (.GreaterEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "=", a, b] => do pure (mkEquals (← readExpr c n a) (← readExpr c n b))
    | .expr (.atom "and" :: as) => do pure (mkAnd (← as.mapM (readExpr c n)))
    | .expr (.atom "or" :: as) => do pure (mkOr (← as.mapM (readExpr c n)))
    | .expr [.atom "=>", a, b] => do pure (mkImplies (← readExpr c n a) (← readExpr c n b))
    | e@(.expr [.atom "ite", i, a, b]) =>
      -- the conversion of a floating-point number to a bit-vector repeats the number
      match i with
      | .expr [.atom "fp.isNaN", x] =>
        match fpToBVOf x e with
        | some (w, sg, m) => do pure (.FPToBV w sg (← readExpr c n m) (← readExpr c n x))
        | none => do pure (mkIte (← readExpr c n i) (← readExpr c n a) (← readExpr c n b))
      | _ => do pure (mkIte (← readExpr c n i) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "let", .expr [.expr [.atom x, a]], b] =>
      -- as Inox printed the conversion before it repeated the number
      match fpToBVOf (.atom x) b with
      | some (w, sg, m) => do pure (.FPToBV w sg (← readExpr c n m) (← readExpr c n a))
      | none => do pure (.Let x (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "let", .expr (bs@(_ :: _)), b] => do
      let ps ← bs.mapM fun
        | .expr [.atom x, a] => .ok (x, a)
        | _ => .error "a let binding"
      -- SMT-LIB `let` binds in parallel; nesting `Let` matches it when no later value mentions
      -- an earlier bound name
      if ps.zipIdx.any fun ((x, _), i) =>
          (ps.drop (i + 1)).any fun (_, a) => sexpMentions x a then
        .error "a parallel let binding"
      else
        ps.foldrM (fun (x, a) acc => do pure (.Let x (← readExpr c n a) acc)) (← readExpr c n b)
    | .expr [.atom "assume", p, b] => do pure (mkAssume (← readExpr c n p) (← readExpr c n b))
    | .expr [.atom "as", .atom "bag.empty", t] => pure (.FiniteBag [] (tyOf c t))
    -- a bag of one element, of the elements, which Inox prints without its sort
    | .expr [.atom "bag.singleton", e, k] => do
      pure (.FiniteBag [.ExprPair (← readExpr c n e) (← readExpr c n k)]
        (if c.ints then .IntegerType else elemTy c.table c.elem))
    | .expr [.atom "as", .atom "emptyset", t] => pure (.FiniteSet [] (tyOf c t))
    | .expr [.atom "/", .expr [.atom "-", .atom a], .atom b] =>
      if !a.isEmpty && a.all Char.isDigit && !b.isEmpty && b.all Char.isDigit then
        pure (.FractionLiteral (-(a.toNat! : Int)) b.toNat!)
      else do
        pure (.Division (.UMinus (← readExpr c n (.atom a))) (← readExpr c n (.atom b)))
    | .expr [.atom "/", .atom a, .atom b] =>
      if !a.isEmpty && a.all Char.isDigit && !b.isEmpty && b.all Char.isDigit then
        pure (.FractionLiteral a.toNat! b.toNat!)
      else do pure (.Division (← readExpr c n (.atom a)) (← readExpr c n (.atom b)))
    | .expr [.atom "/", a, b] => do pure (.Division (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvudiv", a, b] | .expr [.atom "bvsdiv", a, b] => do
      pure (.Division (← readExpr c n a) (← readExpr c n b))
    -- floating point: a literal of its sign, exponent and significand, whose integer is that of
    -- their bits in this order, with the hidden bit in the width of the significand
    | .expr [.atom "fp", .atom sg, .atom ex, .atom sig] =>
      match binLit sg, binLit ex, binLit sig with
      | some (1, b), some (e, x), some (m, y) =>
        pure (.FPLiteral e (m + 1) ((b * 2 ^ e + x) * 2 ^ m + y))
      | _, _, _ => .error "fp"
    | .expr [.atom "fp.eq", a, b] => do pure (.FPEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.lt", a, b] => do pure (.FPLessThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.gt", a, b] => do
      pure (.FPGreaterThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.leq", a, b] => do
      pure (.FPLessEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.geq", a, b] => do
      pure (.FPGreaterEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.isZero", a] => do pure (.FPIsZero (← readExpr c n a))
    | .expr [.atom "fp.isInfinite", a] => do pure (.FPIsInfinite (← readExpr c n a))
    | .expr [.atom "fp.isNaN", a] => do pure (.FPIsNaN (← readExpr c n a))
    | .expr [.atom "fp.isNegative", a] => do pure (.FPIsNegative (← readExpr c n a))
    | .expr [.atom "fp.isPositive", a] => do pure (.FPIsPositive (← readExpr c n a))
    | .expr [.atom "fp.isNormal", a] => do pure (.FPIsNormal (← readExpr c n a))
    | .expr [.atom "fp.isSubnormal", a] => do pure (.FPIsSubnormal (← readExpr c n a))
    | .expr [.atom "fp.add", m, a, b] => do
      pure (.FPAdd (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.sub", m, a, b] => do
      pure (.FPSub (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.mul", m, a, b] => do
      pure (.FPMul (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.div", m, a, b] => do
      pure (.FPDiv (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.fma", m, a, b, d] => do
      pure (.FPFMA (← readExpr c n m) (← readExpr c n a) (← readExpr c n b) (← readExpr c n d))
    | .expr [.atom "fp.neg", a] => do pure (.FPUMinus (← readExpr c n a))
    | .expr [.atom "fp.abs", a] => do pure (.FPAbs (← readExpr c n a))
    | .expr [.atom "fp.max", a, b] => do pure (.FPMax (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.min", a, b] => do pure (.FPMin (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.sqrt", m, a] => do pure (.Sqrt (← readExpr c n m) (← readExpr c n a))
    | .expr [.atom "fp.roundToIntegral", m, a] => do
      pure (.FPRound (← readExpr c n m) (← readExpr c n a))
    | .expr [.atom "fp.to_real", a] => do pure (.FPToReal (← readExpr c n a))
    -- a conversion from another format, or from a bit-vector, and the bits of a bit-vector
    | .expr [.expr [.atom "_", .atom "to_fp", .atom e, .atom s], m, a] =>
      match numeral e, numeral s with
      | some e, some s => do pure (.FPCast e s (← readExpr c n m) (← readExpr c n a))
      | _, _ => .error "to_fp"
    | .expr [.expr [.atom "_", .atom "to_fp_unsigned", .atom e, .atom s], m, a] =>
      match numeral e, numeral s with
      | some e, some s => do pure (.FPCast e s (← readExpr c n m) (← readExpr c n a))
      | _, _ => .error "to_fp_unsigned"
    | .expr [.expr [.atom "_", .atom "to_fp", .atom e, .atom s], a] =>
      match numeral e, numeral s with
      | some e, some s => do pure (.FPFromBinary e s (← readExpr c n a))
      | _, _ => .error "to_fp"
    -- the operations on bit-vectors, of operands of the signedness of the operation, as Inox
    -- prints them
    | .expr [.atom "bvsub", a, b] => do pure (.Minus (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvmul", a, b] => do pure (.Times (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvneg", a] => do pure (.UMinus (← readExpr c n a))
    | .expr [.atom "bvurem", a, b] | .expr [.atom "bvsrem", a, b] => do
      pure (.Remainder (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvsmod", a, b] => do pure (.Modulo (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvult", a, b] | .expr [.atom "bvslt", a, b] => do
      pure (.LessThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvule", a, b] | .expr [.atom "bvsle", a, b] => do
      pure (.LessEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvugt", a, b] | .expr [.atom "bvsgt", a, b] => do
      pure (.GreaterThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvuge", a, b] | .expr [.atom "bvsge", a, b] => do
      pure (.GreaterEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvnot", a] => do pure (.BVNot (← readExpr c n a))
    | .expr [.atom "bvand", a, b] => do pure (.BVAnd (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvor", a, b] => do pure (.BVOr (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvxor", a, b] => do pure (.BVXor (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvshl", a, b] => do
      pure (.BVShiftLeft (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvashr", a, b] => do
      pure (.BVAShiftRight (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvlshr", a, b] => do
      pure (.BVLShiftRight (← readExpr c n a) (← readExpr c n b))
    -- the conversions between bit-vectors and integers
    | .expr [.atom "bv2nat", a] => do pure (.BVToInt (← readExpr c n a))
    | .expr [.expr [.atom "_", .atom "int2bv", .atom w], a] =>
      match numeral w with
      | some w => do pure (.IntToBV w true (← readExpr c n a))
      | none => .error "int2bv"
    -- a narrowing, which Inox prints as the extraction of the low bits
    | .expr [.expr [.atom "_", .atom "extract", .atom i, .atom "0"], e] =>
      match numeral i with
      | some i => do pure (.BVNarrowingCast (← readExpr c n e) (i + 1))
      | none => .error "extract"
    -- a widening, by the sign of a signed bit-vector and by zeros of an unsigned one, to the
    -- width of the operand and the extension
    | .expr [.expr [.atom "_", .atom "zero_extend", .atom k], e]
    | .expr [.expr [.atom "_", .atom "sign_extend", .atom k], e] =>
      match numeral k, widthOf c 100 e with
      | some k, some w => do pure (.BVWideningCast (← readExpr c n e) (k + w))
      | _, _ => .error "an extension of a bit-vector of unknown width"
    | .expr [.atom "!", .atom a, .atom ":char"] =>
      if a.startsWith "#x" && a.length == 6 then .ok (.CharLiteral (hexValue (a.toList.drop 2)))
      else .error "a character"
    | .expr [.atom "!", e, .atom ":unsigned"] => do pure (.BVSignedToUnsigned (← readExpr c n e))
    | .expr [.atom "!", e, .atom ":signed"] => do pure (.BVUnsignedToSigned (← readExpr c n e))
    | .expr [.expr [.atom "as", .atom "const", .expr [.atom "Array", k, v]], d] => do
      pure (.FiniteMap [] (← readExpr c n d) (tyOf c k) (tyOf c v))
    | .expr [.atom "select", m, k] => do pure (.MapApply (← readExpr c n m) (← readExpr c n k))
    | .expr [.atom "store", m, k, w] => do
      pure (.MapUpdated (← readExpr c n m) (← readExpr c n k) (← readExpr c n w))
    | .expr [.atom "insert", a, e] => do pure (.SetAdd (← readExpr c n a) (← readExpr c n e))
    | .expr (.atom "insert" :: a :: e :: e' :: es) => do
      (e' :: es).foldlM (fun acc x => do pure (.SetAdd acc (← readExpr c n x)))
        (.SetAdd (← readExpr c n a) (← readExpr c n e))
    | .expr [.atom "member", e, a] => do
      pure (.ElementOfSet (← readExpr c n e) (← readExpr c n a))
    | .expr [.atom "subset", a, b] => do pure (.SubsetOf (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "union", a, b] => do pure (.SetUnion (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "intersection", a, b] => do
      pure (.SetIntersection (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "setminus", a, b] => do
      pure (.SetDifference (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bag.insert", b, e] => do
      pure (.BagAdd (← readExpr c n b) (← readExpr c n e))
    | .expr [.atom "bag.union", a, b] => do
      pure (.BagUnion (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bag.difference", a, b] => do
      pure (.BagDifference (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bag.intersection", a, b] => do
      pure (.BagIntersection (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "map.merge", m, a, b] => do
      pure (.MapMerge (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bag.multiplicity", e, b] => do
      pure (.MultiplicityInBag (← readExpr c n e) (← readExpr c n b))
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom k], _], e] => do
      pure (.IsConstructor (← readExpr c n e) (c.table.id k))
    | .expr [.expr [.atom "_", .atom "is", .atom k], e] => do
      pure (.IsConstructor (← readExpr c n e) (c.table.id k))
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "tuple.select", .atom i], _], e] => do
      pure (.TupleSelect (← readExpr c n e) (i.toNat! + 1))
    | .expr (.expr [.atom "as", .atom "tuple", _] :: args) => do
      pure (.Tuple (← args.mapM (readExpr c n)))
    | .expr [.atom "lambda", .expr ps, b] => do
      let ps ← ps.mapM fun
        | .expr [.atom x, sort] =>
          -- a sort with refinements is read with them, as the kind of a sort is that of its
          -- base, of which the lambda would take more values
          match readSortTy c [] 100 sort, sort with
          | some t, _ => pure (Param.Param x t)
          | none, .expr (.atom "!" :: _) => .error s!"the refined parameter {x}"
          | none, _ =>
            if refinedIn 100 sort then .error s!"the refined parameter {x}"
            else do pure (Param.Param x (kindTy (elemName c.elem) (← kindOfSort c n sort)))
        | _ => .error "a parameter"
      pure (.Lambda ps (← readExpr c n b))
    | .expr [.atom "forall", .expr ps, b] | .expr [.atom "exists", .expr ps, b] => do
      let q := match s with
        | .expr (.atom q :: _) => q
        | _ => ""
      let ps ← ps.mapM fun
        | .expr [.atom x, sort] =>
          match readSortTy c [] 100 sort, sort with
          | some t, _ => pure (Param.Param x t)
          | none, .expr (.atom "!" :: _) => .error s!"the refined parameter {x}"
          | none, _ =>
            -- the kind of a sort is that of its base, which the values of a parameter of a
            -- quantifier aren't all of where a part of the sort is refined
            if refinedIn 100 sort then .error s!"the refined parameter {x}"
            else do pure (Param.Param x (kindTy (elemName c.elem) (← kindOfSort c n sort)))
        | _ => .error "a parameter"
      let b ← readExpr c n b
      -- an existential quantifier is the negation of the universal one of the negation
      pure (if q == "forall" then .Forall ps b else .PropNot (.Forall ps (mkNot b)))
    | .expr (.expr [.atom "as", .atom "@", _] :: f :: args) => do
      pure (.Application (← readExpr c n f) (← args.mapM (readExpr c n)))
    | .expr [.atom "as", .atom k, .expr (.atom t :: ts)] =>
      if c.table.kind k == "constructor" then pure (.ADT (c.table.id k) (ts.map (tyOf c)) [])
      else if c.table.kind k == "function" then
        pure (.FunctionInvocation (c.table.id k) ((Sexp.atom t :: ts).map (tyOf c)) [])
      else if c.table.kind k == "uninterpreted" then
        pure (.UninterpretedCall (c.table.id k) ((Sexp.atom t :: ts).map (tyOf c)) [])
      else .error (c.table.kind k ++ " " ++ k)
    | .expr (.expr [.atom "as", .atom k, .expr ts] :: args) => do
      let args ← args.mapM (readExpr c n)
      match c.table.kind k, args with
      | "constructor", _ => pure (.ADT (c.table.id k) ((ts.drop 1).map (tyOf c)) args)
      | "selector", [e] => pure (.ADTSelector e (c.table.field k))
      | "function", _ => pure (.FunctionInvocation (c.table.id k) (ts.map (tyOf c)) args)
      | "uninterpreted", _ => pure (.UninterpretedCall (c.table.id k) (ts.map (tyOf c)) args)
      | kind, _ => .error (kind ++ " " ++ k)
    | .expr [.atom "error", _, _] => pure .Error
    | .expr (.atom k :: args) =>
      if c.table.kind k == "function" then do
        pure (.FunctionInvocation (c.table.id k) [] (← args.mapM (readExpr c n)))
      else if c.table.kind k == "uninterpreted" then do
        pure (.UninterpretedCall (c.table.id k) [] (← args.mapM (readExpr c n)))
      else if c.table.kind k == "constructor" then do
        pure (.ADT (c.table.id k) [] (← args.mapM (readExpr c n)))
      else if c.table.kind k == "selector" then do
        match ← args.mapM (readExpr c n) with
        | [e] => pure (.ADTSelector e (c.table.field k))
        | _ => .error k
      else .error k
    | .expr (.expr [.atom "as", .atom a, _] :: _) => .error a
    | .expr (.expr [.atom "as", .expr (.atom "_" :: .atom a :: _), _] :: _) => .error a
    | _ => .error s!"the term {String.ofList (s.serialize.toList.take 60)}"

/-- The kind of a field of some constructor of the sort `s`. -/
def fieldOf (S : CSig) (s sel : Id) : Option Kind :=
  S.ctors.findSome? fun (_, s2, fs) => if s2 == s then fieldKind fs sel else none

/-- `fieldOf` for a sort with type parameters, whose fields refer to them by position. -/
def fieldOfP (S : CSig) (s sel : Id) : Option Kind :=
  S.pctors.findSome? fun (_, s2, fs) => if s2 == s then fieldKind fs sel else none

/-- The number of type parameters that a kind of a field refers to. -/
partial def paramsOf : Kind → Nat
  | .param i => i + 1
  | .tuple ks | .app _ ks => ks.foldl (fun n k => max n (paramsOf k)) 0
  | .fn ks k => (k :: ks).foldl (fun n k => max n (paramsOf k)) 0
  | .set k => paramsOf k
  | _ => 0

/-- The kinds of the type parameters that a kind of a field `k` has, as a kind `l`. -/
partial def matchKind : Kind → Kind → List (Nat × Kind) → List (Nat × Kind)
  | .param i, l, σ => if (σ.lookup i).isSome then σ else (i, l) :: σ
  | .tuple ks, .tuple ls, σ | .app _ ks, .app _ ls, σ =>
    (ks.zip ls).foldl (fun σ (k, l) => matchKind k l σ) σ
  | .fn ks k, .fn ls l, σ => ((k :: ks).zip (l :: ls)).foldl (fun σ (k, l) => matchKind k l σ) σ
  | .set k, .set l, σ => matchKind k l σ
  | _, _, σ => σ

/-- The kind that an expression of the input has, where it is of the fragment. -/
partial def kindOf (S : CSig) (Γ : List (Id × Kind)) : Expr → Kind
  | .Variable x => (Γ.lookup x).getD .int
  | .BooleanLiteral _ | .LessThan _ _ | .GreaterThan _ _ | .LessEquals _ _
  | .GreaterEquals _ _ | .Equals _ _ | .Not _ | .And _ | .Or _ | .Implies _ _
  | .IsConstructor _ _ | .ElementOfSet _ _ | .SubsetOf _ _ | .FPEquals _ _ | .FPLessThan _ _
  | .FPGreaterThan _ _ | .FPLessEquals _ _ | .FPGreaterEquals _ _ | .FPIsZero _ | .FPIsInfinite _
  | .FPIsNaN _ | .FPIsNegative _ | .FPIsPositive _ | .FPIsNormal _ | .FPIsSubnormal _ => .bool
  | .Forall _ _ | .PropNot _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropEquals _ _ => .prop
  | .FiniteSet _ t => .set (tyKind t)
  | .FractionLiteral _ _ | .FPToReal _ => .prim .real
  | .StringLiteral _ | .StringConcat _ _ | .SubString _ _ _ => .prim .string
  | .CharLiteral _ => .prim .char
  | .UnitLiteral => .prim .unit
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => .prim .rm
  | .BVLiteral _ _ _ | .BVUnsignedToSigned _ | .BVSignedToUnsigned _ | .BVNot _ | .BVAnd _ _
  | .BVOr _ _ | .BVXor _ _ | .BVShiftLeft _ _ | .BVAShiftRight _ _ | .BVLShiftRight _ _
  | .BVNarrowingCast _ _ | .BVWideningCast _ _ | .IntToBV _ _ _ | .FPToBV _ _ _ _ => .prim .bv
  | .FPLiteral _ _ _ | .FPAdd _ _ _ | .FPSub _ _ _ | .FPMul _ _ _ | .FPDiv _ _ _
  | .FPFMA _ _ _ _ | .FPUMinus _ | .FPAbs _ | .FPMax _ _ | .FPMin _ _ | .FPRound _ _ | .Sqrt _ _
  | .FPCast _ _ _ _ | .FPFromBinary _ _ _ => .prim .fp
  | .StringLength _ | .BVToInt _ => .int
  | .Division a _ | .Plus a _ | .Minus a _ | .Times a _ | .Remainder a _ | .Modulo a _
  | .UMinus a => kindOf S Γ a
  | .FiniteMap _ _ kt vt => .map (tyKind kt) (tyKind vt)
  | .MapApply m _ => match kindOf S Γ m with | .map _ v => v | _ => .int
  | .MapUpdated m _ _ => kindOf S Γ m
  | .MapMerge _ a _ => kindOf S Γ a
  | .SetAdd a _ | .SetUnion a _ | .SetIntersection a _ | .SetDifference a _ => kindOf S Γ a
  | .FiniteBag _ _ | .BagAdd _ _ | .BagUnion _ _ | .BagDifference _ _
  | .BagIntersection _ _ => .bag
  | .IfExpr _ a b => match a with | .Error => kindOf S Γ b | _ => kindOf S Γ a
  | .Let x a b => kindOf S ((x, kindOf S Γ a) :: Γ) b
  | .Assume _ b | .PropAssume _ b => kindOf S Γ b
  | .Tuple es => .tuple (es.map (kindOf S Γ))
  | .TupleSelect t i =>
    match kindOf S Γ t with
    | .tuple ks => (nthKind ks i).getD .int
    | _ => .int
  | .ADT c _ es =>
    match S.ctors.lookup c with
    | some (s, fs) =>
      -- the type arguments of a sort with several, from the kinds of the arguments
      let σ := (fs.map (·.2)).zip (es.map (kindOf S Γ)) |>.foldl
        (fun σ (k, l) => matchKind k l σ) []
      match fs.map (·.2) |>.foldl (fun n k => max n (paramsOf k)) 0 with
      | 0 => .adt s
      | n => .app s ((List.range n).map fun i => (σ.lookup i).getD .int)
    | none => .adt ""
  | .ADTSelector e sel =>
    match kindOf S Γ e with
    | .adt s => (fieldOf S s sel).getD .int
    | .app s ks => ((fieldOfP S s sel).map (substKind ks)).getD .int
    | _ => .int
  | .FunctionInvocation f tps _ =>
    match S.inst f tps with
    | some (_, _, k) => k
    | none => ((S.funs.lookup f).map (·.2.2.2)).getD .int
  | .UninterpretedCall f _ _ => ((S.unint.lookup f).map (·.2.2)).getD .int
  | .Lambda ps b =>
    let ks := ps.map fun | .Param _ t => tyKind t
    .fn ks (kindOf S ((param_ids ps).zip ks ++ Γ) b)
  | .Application f _ =>
    match kindOf S Γ f with
    | .fn _ k => k
    | _ => .int
  | _ => .int

/-- The sections of a certificate of the given name. -/
def sectionOf (certificate : Sexp) (name : String) : List Sexp :=
  match certificate with
  | .expr sections => sections.flatMap fun
    | .expr (.atom a :: rest) => if a == name then rest else []
    | _ => []
  | _ => []

/-- The constructors that the declarations of datatypes of the input give, with their sort
and the names and the kinds of their fields. -/
def ctorsOf (t : Table) (ints : Bool) (top : Sexp) (definitions : List Sexp) (poly : Bool := false) :
    List (Id × Id × List (Id × Kind)) :=
  definitions.flatMap fun
    | .expr [.atom "declare-datatypes", .expr sorts, .expr decls] =>
      (sorts.zip decls).flatMap fun
      | (.expr [.atom sort, _], decl) =>
      -- the fields of a sort with several type parameters refer to them by their position, as
      -- those of a sort with one do where `poly`, and the others are left out then
      let (elem, params, ctors) : Sexp × List String × List Sexp := match decl with
        | .expr [.atom "par", .expr [.atom a], .expr ctors] =>
          if poly then (.atom "", [a], ctors) else (.atom a, [], ctors)
        | .expr [.atom "par", .expr tps, .expr ctors] =>
          (.atom "", tps.filterMap (fun | .atom a => some a | _ => none), ctors)
        -- where the elements are of a sort, a sort applied to it is one of elements
        | .expr ctors => (top, [], if poly then [] else ctors)
        | _ => (.atom "", [], [])
      ctors.filterMap fun
        | .expr (.atom k :: fields) =>
          let fs := fields.mapM fun
            | .expr [.atom f, sort] =>
              match kindOfSort ⟨t, elem, ints, params⟩ 100 sort with
              | .ok kind => some (t.field f, kind)
              | .error _ => none
            | _ => none
          fs.map fun fs => (t.id k, t.id sort, fs)
        | _ => none
      | _ => []
    | _ => []

/-- The sorts of the input whose fields are read as types, with their type parameters and
their constructors. -/
def sortsOf (t : Table) (ints : Bool) (top : Sexp) (definitions : List Sexp) :
    List (Id × List Id × List (Id × List Param)) :=
  definitions.filterMap fun
    | .expr [.atom "declare-datatypes", .expr [.expr [.atom sort, _]], .expr [decl]] =>
      let (tps, ctors) : List String × List Sexp := match decl with
        | .expr [.atom "par", .expr tps, .expr ctors] =>
          (tps.filterMap fun | .atom a => some a | _ => none, ctors)
        | .expr ctors => ([], ctors)
        | _ => ([], [])
      let ctors := ctors.mapM fun (ctor : Sexp) => match ctor with
        | .expr (.atom k :: fields) => do
          let ps ← fields.mapM fun (field : Sexp) => match field with
            | .expr [.atom f, s] =>
              (readSortTy ⟨t, top, ints, []⟩ tps 100 s).map (Param.Param (t.field f))
            | _ => none
          pure (t.id k, ps)
        | _ => none
      ctors.map fun ctors => (t.id sort, tps, ctors)
    | _ => none

/-- A function of the input as it is read: its name, its type parameters, the type of the
elements in its body, the kinds of its parameters and of its result, its parameters and its
body. -/
structure Fun where
  name : Id
  tparams : List Id
  elem : Ty
  kinds : List Kind
  kind : Kind
  params : List Id
  body : Sexp
  ctx : Ctx
  /-- The sorts of its parameters and its result, as the definition gives them. -/
  sorts : List Sexp
  ret : Sexp

/-- The entry of a function in a signature. -/
def Fun.entry (f : Fun) : Id × List Id × Ty × List Kind × Kind :=
  (f.name, f.tparams, f.elem, f.kinds, f.kind)

/-- The functions that the definitions of the input give, where their sorts have kinds. -/
def funsOf (t : Table) (ints : Bool) (top : Sexp) (definitions : List Sexp) : List Fun :=
  definitions.filterMap fun d =>
    let read (tparams : List String) (elem : Sexp) (f : String) (params : List Sexp)
        (ret body : Sexp) : Option Fun :=
      -- the sorts of the parameters, which give the widths of the bit-vectors (`widthOf`)
      let ss := params.filterMap fun | .expr [.atom p, sort] => some (p, sort) | _ => none
      let c : Ctx := ⟨{ t with sorts := ss ++ t.sorts }, elem, ints, []⟩
      match params.mapM fun
        | .expr [.atom p, sort] => (kindOfSort c 100 sort).toOption.map fun k => (p, k)
        | _ => none, (kindOfSort c 100 ret).toOption with
      | some ps, some k =>
        some ⟨t.id f, tparams, elemTy t elem, ps.map (·.2), k, ps.map (·.1), body, c,
          params.map (fun | .expr [_, sort] => sort | p => p), ret⟩
      | _, _ => none
    match d with
    | .expr [.atom def_, .expr [.atom "par", .expr [.atom a],
        .expr [.atom f, .expr params, ret, body]]] =>
      if def_ == "define-fun" || def_ == "define-fun-rec" then read [a] (.atom a) f params ret body
      else none
    | .expr [.atom def_, .atom f, .expr params, ret, body] =>
      if def_ == "define-fun" || def_ == "define-fun-rec" then read [] top f params ret body
      else none
    | _ => none

/-- The body of each function after the encoders, as the `function` lines of the input give
it, by the symbol of the function. -/
def encodedBodies (input : List Sexp) : List (String × Sexp) :=
  input.filterMap fun
    | .expr (.atom "function" :: head :: .expr [.atom "encoded", body] :: _) =>
      let name := match head with
        | .expr (.expr [.atom "as", .atom f, _] :: _) => some f
        | .expr [.atom "as", .atom f, _] => some f
        | .expr (.atom f :: _) => some f
        | .atom f => some f
        | _ => none
      name.map fun f => (f, body)
    | _ => none

/-- The first sort of a free variable of the input that is a symbol without a declaration:
the type parameter that the elements are of. -/
def elemOf (symbols : List Sexp) : String :=
  let rec atoms : Nat → Sexp → List String
    | 0, _ => []
    | _ + 1, .atom a => [a]
    | n + 1, .expr (.atom "!" :: base :: _) => atoms n base
    | n + 1, .expr l => l.flatMap (atoms n)
  let t := Table.of symbols
  let sorts := symbols.flatMap fun
    | .expr [.atom _, .atom "variable", _, _, sort] => atoms 100 sort
    | _ => []
  (sorts.find? fun a => a.contains '!' && t.kind a == "").getD ""

/-- The symbols that the certificate says the encoders made. -/
def encoderSymbols (certificate : Sexp) : List String :=
  (sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "encoders" :: rows) => rows.flatMap fun
      | .expr (_ :: symbols) => symbols.filterMap fun | .atom a => some a | _ => none
      | _ => []
    | _ => []

/-- The row of the table of the kind `kind` that Inox names `name`: among the symbols `made`,
which the encoders made, if one of them is such a row, as the input may use the same name. -/
def Table.named (t : Table) (made : List String) (kind name : String) :
    Option (String × String × List String) :=
  let rows := t.rows.filter fun (_, k, ds) => k == kind &&
    (ds.head?.map fun d => String.ofList (d.toList.takeWhile (· != '$'))) == some name
  (rows.find? fun (a, _, _) => made.contains a).or rows.head?

/-- The names of the encoder: the identifiers of its sorts, of their constructors, of the field
`tree` of its bags and of `treeGet` in the table of the encoded program, where the encoders made
the symbols `made`. The other names are not in the terms that are checked. -/
def namesOf (t : Table) (made : List String := []) : Names :=
  let find (kind name : String) := ((t.named made kind name).map fun (a, _, _) => t.id a).getD name
  let bag := find "sort" "BagTree"
  let wbag := find "sort" "Bag"
  -- the constructor of the sort `sort` that Inox names `name`
  let ctor (sort name : String) :=
    ((t.rows.find? fun (_, k, ds) => k == "constructor" && ds.getLast? == some sort &&
      (ds.head?.map fun d => String.ofList (d.toList.takeWhile (· != '$'))) == some name).map
        fun (a, _, _) => t.id a).getD name
  let wrap := ctor wbag "Bag"
  let tree := ((t.rows.find? fun (_, k, ds) => k == "selector" && ds.head? == some wrap).map
    fun (a, _, _) => t.field a).getD "tree"
  { bag, wbag, wrap, tree,
    node := ctor bag "Node", elem := ctor bag "Elem", leaf := ctor bag "Leaf", op := "op", left := "left", right := "right",
    key := "key", value := "value", get := find "function" "treeGet", T := "T", b := "b",
    x := "x", v1 := "v1", v2 := "v2" }

/-- What `covers_encoded` is about for a certificate: the names of the encoder, the signature
of the input, its functions with their bodies in the input and after the encoders, the type
of the elements and the kinds of the free variables of the constraints, and the constraints
that are read and that the check accepts, with their encoded terms. It also gives the number
of constraints, and what the first that isn't covered has that isn't read. -/
structure Coverage where
  names : Names
  sig : CSig
  defs : List (Id × List Id × Expr × Expr)
  elem : Ty
  vars : List (Id × Kind)
  covered : List (Expr × Expr)
  constraints : Nat
  first : Option String

/-- Whether each function that predicates may call is a function of the signature without
type parameters, whose body is of `CallExpr` and the same before and after the encoders. -/
def callsCheck (S : CSig) (defs : List (Id × List Id × Expr × Expr)) : Bool :=
  S.calls.all fun (f, ps, body) =>
    Inox.CallPred.callCheck S.sig.calls ps body body &&
    (match S.funs.lookup f with | some ([], _, _, _) => true | _ => false) &&
    match defs.lookup f with
    | some (ps', b, b') =>
      ps' == ps && Inox.CallPred.callCheck S.sig.calls ps body b &&
        Inox.CallPred.callCheck S.sig.calls ps body b'
    | none => false

/-- Whether the body after the encoders of each function of the signature is what the
encoder makes of its body in the input, and the functions that predicates may call are checked (`callsCheck`). -/
def defsCheck (N : Names) (S : CSig) (defs : List (Id × List Id × Expr × Expr)) : Bool :=
  ((S.funs.all fun (f, _, Tf, ks, k) =>
    match defs.lookup f with
    | some (params, body, body') =>
      encodesCheck N S Tf (kindOf S) (params.zip ks) body body' k (S.flat.contains f)
    | none => false) &&
  S.funsAt.all fun (f, _, Tf, ks, k) =>
    match defs.lookup f with
    | some (params, body, body') =>
      encodesCheck N S Tf (kindOf S) (params.zip ks) body body' k false
    | none => false) &&
  callsCheck S defs

theorem inst_mem {S : CSig} {f : Id} {tps : List Ty} {x : Ty × List Kind × Kind}
    (h : S.inst f tps = some x) : (f, tps, x) ∈ S.funsAt := by
  unfold CSig.inst at h
  cases he : S.funsAt.find? (fun e => e.1 == f && tysEq e.2.1 tps) with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    cases h
    have hm := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨h1, h2⟩ := hp
    cases tysEq_eq h2
    obtain ⟨a, b, c⟩ := e
    simp only at h1
    subst h1
    exact hm

def Coverage.none (n : Nat) (why : String) : Coverage :=
  { names := namesOf ⟨[], []⟩, sig := ⟨[], [], [], [], [], .int, true, [], [], Option.none, [], []⟩, defs := [],
    elem := .UnitType, vars := [],
    covered := [], constraints := n, first := some why }

/-- What the checks give of a coverage. -/
def Coverage.Ok (C : Coverage) : Prop :=
  sigOk C.sig = true ∧ defsCheck C.names C.sig C.defs = true ∧
    ∀ p ∈ C.covered,
      encodesCheck C.names C.sig C.elem (kindOf C.sig) C.vars p.1 p.2 (propKind p.1) false = true

/-- The coverage of the constraints among `pairs` that the check accepts, where the functions
are checked. -/
def gate (N : Names) (S : CSig) (defs : List (Id × List Id × Expr × Expr)) (Te : Ty)
    (Γ : List (Id × Kind)) (pairs : List (Expr × Expr)) (n : Nat) (first : Option String) :
    Coverage :=
  if sigOk S && defsCheck N S defs then
    { names := N, sig := S, defs := defs, elem := Te, vars := Γ,
      covered := pairs.filter fun p =>
        encodesCheck N S Te (kindOf S) Γ p.1 p.2 (propKind p.1) false,
      constraints := n, first := first }
  else Coverage.none n "its functions are not checked"

theorem gate_ok (N : Names) (S : CSig) (defs : List (Id × List Id × Expr × Expr)) (Te : Ty)
    (Γ : List (Id × Kind)) (pairs : List (Expr × Expr)) (n : Nat) (first : Option String) :
    (gate N S defs Te Γ pairs n first).Ok := by
  unfold gate
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1, h.2, fun p hp => (List.mem_filter.1 hp).2⟩
  · exact ⟨by simp [Coverage.none, sigOk, flatKCheck], by simp [Coverage.none, defsCheck, callsCheck],
      fun p hp => by simp [Coverage.none] at hp⟩

/-- `covers` where the elements are of the sort `top`, with the names `names` of the encoder
where they are given, and otherwise those that `namesOf` finds by the names Inox gives them. -/
def coversAt (certificate : Sexp) (top : Sexp) (names : Option Names := none) : Coverage :=
  let input := sectionOf certificate "input"
  let symbols := input.flatMap fun | .expr (.atom "symbols" :: rows) => rows | _ => []
  let definitions := input.flatMap fun | .expr (.atom "definitions" :: ds) => ds | _ => []
  -- whether the input may compare functions: unless the certificate says that it doesn't
  let extEq := !(sectionOf certificate "simplifications").contains
    (.expr [.atom "function-equality", .atom "none"])
  let constraints := input.filterMap fun
    | .expr (.atom "constraint" :: i :: .expr [.atom "encoded", e] :: _) => some (i, e)
    | _ => none
  let tin := Table.of symbols
  let tout := Table.of (sectionOf certificate "source-symbols")
  let made := encoderSymbols certificate
  let N := names.getD (namesOf tout made)
  let ints := top == .atom "Int"
  let ctors := ctorsOf tin ints top definitions
  let pctors := ctorsOf tin ints top definitions true
  -- the function that the encoder of merges of maps calls, and the function that it calls
  let merge : Option (Id × Id) :=
    let find := tout.named made
    match find "function" "mapMerge", find "uninterpreted" "merged" with
    | some (f, _, _), some (g, _, _) => some (tout.id f, tout.id g)
    | _, _ => none
  -- the elements are integers, the values of a sort, or those of a type parameter
  let κ : Kind := if ints then .int else match sortElem top with
    | some s => (kindOfSort ⟨tin, top, ints, []⟩ 100 s).toOption.getD .elem
    | none => .elem
  -- the sorts that are checked, removing the others until none is removed
  let rec okSorts : Nat → List (Id × List Id × List (Id × List Param)) →
      List (Id × List Id × List (Id × List Param))
    | 0, ss => ss
    | n + 1, ss =>
      let kept := ss.filter (sortOk ⟨ctors, [], [], [], ss, κ, true, [], pctors, none, [], []⟩)
      if kept.length == ss.length then ss else okSorts n kept
  let sorts := okSorts (definitions.length + 1) (sortsOf tin ints top definitions)
  let bodies := encodedBodies input
  -- the uninterpreted functions, and whether they have a type parameter
  let unint (poly : Bool) (elem : Sexp) (f : String) (params : List Sexp) (ret : Sexp) :=
    let c : Ctx := ⟨tin, elem, ints, []⟩
    let sortOf : Sexp → Sexp := fun | .expr [.atom _, sort] => sort | sort => sort
    match params.mapM (fun p => (kindOfSort c 100 (sortOf p)).toOption),
      (kindOfSort c 100 ret).toOption
    with
    | some ks, some k => some (tin.id f, poly, ks, k)
    | _, _ => none
  let unints := definitions.filterMap fun
    | .expr [.atom "declare-fun", .atom f, .expr params, ret] => unint false top f params ret
    | .expr [.atom "declare-fun", .expr [.atom "par", .expr [.atom a],
        .expr [.atom f, .expr params, ret]]] => unint true (.atom a) f params ret
    | _ => none
  -- the invariants of the datatypes, by the names of their functions after the encoders
  let invNames : List (String × String) := (sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "invariants" :: rows) => rows.filterMap fun
      | .expr [.atom sort, .atom g] => some (sort, g)
      | _ => none
    | _ => []
  -- their functions, of one parameter of the sort, read on both sides
  let invFuns := definitions.filterMap fun
    | .expr [.atom "datatype-invariant", .atom p, .atom sort, body] => do
      let g ← invNames.lookup sort
      let c : Ctx := ⟨{ tin with sorts := [(p, .atom sort)] ++ tin.sorts }, top, ints, []⟩
      let k ← (kindOfSort c 100 (.atom sort)).toOption
      let body' ← bodies.lookup g
      let f : Fun := ⟨tout.id g, [], elemTy tin top, [k], .bool, [p], body, c, [.atom sort],
        .atom "Bool"⟩
      match readExpr c 1000 body, readExpr ⟨tout, top, ints, []⟩ 1000 body' with
      | .ok b, .ok b' => some (f, b, b')
      | _, _ => none
    | _ => none
  -- the functions whose bodies are read on both sides
  let read := invFuns ++ (funsOf tin ints top definitions).filterMap fun f =>
    let symbol := (tin.rows.find? fun (_, k, ds) => k == "function" && ds.head? == some f.name)
    match symbol.bind fun (a, _, _) => bodies.lookup a, readExpr f.ctx 1000 f.body with
    | some body', .ok body =>
      match readExpr ⟨tout, f.ctx.elem, ints, []⟩ 1000 body' with
      | .ok body' => some (f, body, body')
      | .error _ => none
    | _, _ => none
  -- those whose encoded bodies are what the encoder makes of them, given the others, and
  -- among them those whose bodies have no operations of bags (`flat`)
  let rec keep : Nat → List (Fun × Expr × Expr) → List Id →
      List (Fun × Expr × Expr) × List Id
    | 0, fs, flat => (fs, flat)
    | n + 1, fs, flat =>
      let S : CSig :=
        ⟨ctors, fs.map (fun (f, _, _) => f.entry), unints, flat, sorts, κ, extEq, [], pctors, merge, [], []⟩
      let check (u : Bool) : Fun × Expr × Expr → Bool := fun (f, body, body') =>
        encodesCheck N S f.elem (kindOf S) (f.params.zip f.kinds) body body' f.kind u
      let flat' := unints.map (·.1) ++ (fs.filter (check true)).map (·.1.name)
      let kept := fs.filter fun p => check (flat'.contains p.1.name) p
      if kept.length == fs.length && flat'.length == flat.length then (fs, flat)
      else keep n kept flat'
  let (funs, flat) := keep (2 * read.length + 2) read
    (unints.map (·.1) ++ read.map fun (f, _, _) => f.name)
  let S0 : CSig :=
    ⟨ctors, funs.map (fun (f, _, _) => f.entry), unints, flat, sorts, κ, extEq, [], pctors, merge, [], []⟩
  let cin : Ctx := ⟨tin, top, ints, []⟩
  let Te := elemTy tin top
  -- the functions with a type parameter that the constraints call at other types than the
  -- elements, at these types, where their bodies are checked
  let insts := ((constraints.flatMap fun (i, _) => callsIn tin i).eraseDups).filterMap
    fun (k, u) =>
      (read.find? fun (f, _, _) => f.name == tin.id k).bind fun (f, body, body') =>
        match f.tparams with
        | [a] =>
          if tyEq (tyOf cin u) Te then none else
          match f.sorts.mapM (fun s => (kindOfSort cin 100 (substSort a u s)).toOption),
            (kindOfSort cin 100 (substSort a u f.ret)).toOption with
          | some ks, some kr => some ((f.name, [tyOf cin u], Te, ks, kr), f.params, body, body')
          | _, _ => none
        | _ => none
  let rec keepAt : Nat → List ((Id × List Ty × Ty × List Kind × Kind) × List Id × Expr × Expr) →
      List ((Id × List Ty × Ty × List Kind × Kind) × List Id × Expr × Expr)
    | 0, is => is
    | n + 1, is =>
      let S' : CSig := { S0 with funsAt := is.map (·.1) }
      let kept := is.filter fun ((_, _, Tf, ks, k), params, body, body') =>
        encodesCheck N S' Tf (kindOf S') (params.zip ks) body body' k false
      if kept.length == is.length then is else keepAt n kept
  let insts := keepAt (insts.length + 1) insts
  -- the functions that predicates may call: those without type parameters whose bodies are the
  -- same on both sides and call only such functions, removing the others until none is removed
  let rec keepCalls : Nat → List (Id × List Id × Expr) → List (Id × List Id × Expr)
    | 0, cs => cs
    | n + 1, cs =>
      let kept := cs.filter fun (_, ps, body) =>
        Inox.CallPred.callCheck (fun f => cs.lookup f) ps body body
      if kept.length == cs.length then cs else keepCalls n kept
  let calls := keepCalls (funs.length + 1) (funs.filterMap fun (f, body, body') =>
    if f.tparams.isEmpty && Inox.CallPred.callCheck (fun _ => some ([], body)) f.params body body'
    then some (f.name, f.params, body) else none)
  -- the invariants of the sorts whose functions predicates may call
  let invs := invNames.filterMap fun (sort, g) =>
    if calls.any (·.1 == tout.id g) then some (tin.id sort, tout.id g) else none
  let S : CSig := { S0 with funsAt := insts.map (·.1), calls := calls, invs := invs }
  let defs := funs.map (fun (f, body, body') => (f.name, f.params, body, body')) ++
    (insts.filter fun ((f, _), _) => !(funs.any fun (g, _, _) => g.name == f)).map
      fun ((f, _), params, body, body') => (f, params, body, body')
  let Γ := symbols.filterMap fun
    | .expr [.atom x, .atom "variable", _, _, sort] =>
      (kindOfSort cin 100 sort).toOption.map fun k => (x, k)
    | _ => none
  let checked := constraints.map fun (i, e) =>
    match readExpr cin 1000 i, readExpr ⟨tout, top, ints, []⟩ 1000 e with
    | .error what, _ => Except.error s!"`{what}` is not read"
    | _, .error what => Except.error s!"`{what}` is not read in its encoded term"
    | .ok i, .ok e =>
      if encodesCheck N S Te (kindOf S) Γ i e (propKind i) false then .ok (i, e)
      else .error "it is read, and its encoded term is not what the theorem expects"
  gate N S defs Te Γ (checked.filterMap fun r => r.toOption) constraints.length
    (checked.findSome? fun | .error why => some why | .ok _ => none)

theorem coversAt_ok (certificate : Sexp) (top : Sexp) (names : Option Names := none) :
    (coversAt certificate top names).Ok := by
  unfold coversAt
  exact gate_ok _ _ _ _ _ _ _ _

/-- The coverage that covers the most constraints among `C` and those where the elements are of
the sorts `tops`. -/
def bestAt (certificate : Sexp) (C : Coverage) (tops : List Sexp) : Coverage :=
  tops.foldl (fun C a =>
    let C' := coversAt certificate a
    if C.covered.length < C'.covered.length then C' else C) C

theorem bestAt_ok (certificate : Sexp) : ∀ (tops : List Sexp) {C : Coverage}, C.Ok →
    (bestAt certificate C tops).Ok
  | [], _, h => h
  | a :: tops, C, h => by
    unfold bestAt
    simp only [List.foldl_cons]
    apply bestAt_ok certificate tops
    split
    · exact coversAt_ok _ _
    · exact h

/-- The elements are of the first sort of the variables that is a type parameter, or else
integers, or the values of a sort that the input has bags of, if more constraints are covered so.
Where no variable has one, they may be of the type parameter of an uninterpreted function
instead, if more constraints are covered so. -/
def covers (certificate : Sexp) : Coverage :=
  let symbols := (sectionOf certificate "input").flatMap fun
    | .expr (.atom "symbols" :: rows) => rows
    | _ => []
  -- the sorts whose values are the elements of bags, other than integers and type parameters
  let datatypes := ((sectionOf certificate "input").flatMap fun
    | .expr (.atom "definitions" :: ds) => ds
    | _ => []).flatMap fun
      | .expr (.atom "declare-datatypes" :: .expr heads :: _) => heads.filterMap fun
        | .expr (.atom a :: _) => some a
        | _ => none
      | _ => []
  -- the encoder's sorts of bags and of their trees, whose arguments are these sorts too, as a bag
  -- of one element is printed without its sort
  let tout := Table.of (sectionOf certificate "source-symbols")
  let N := namesOf tout (encoderSymbols certificate)
  let ofBags (a : String) : Bool :=
    a == "Bag" || (tout.kind a == "sort" && (tout.id a == N.wbag || tout.id a == N.bag))
  let rec bagSorts : Nat → Sexp → List Sexp
    | 0, _ => []
    | n + 1, .expr l =>
      let own := match l with
        | [.atom a, x] =>
          if ofBags a then
            match eraseSort x with
            | .atom a => if a == "Int" || (a.contains '!' && !datatypes.contains a) then []
              else [.expr [.atom "#", .atom a]]
            | x => [.expr [.atom "#", x]]
          else []
        | _ => []
      own ++ l.flatMap (bagSorts n)
    | _ + 1, _ => []
  let sorts := ((sectionOf certificate "input").flatMap (bagSorts 100)).eraseDups
  match elemOf symbols with
  | "" =>
    let C := bestAt certificate (coversAt certificate (.atom "Int")) sorts
    let tparams := symbols.filterMap fun
      | .expr [.atom _, .atom "uninterpreted", _, .expr [.atom a]] => some a
      | _ => none
    match tparams with
    | a :: _ =>
      let C' := coversAt certificate (.atom a)
      if C.covered.length < C'.covered.length then C' else C
    | [] => C
  | a => bestAt certificate (coversAt certificate (.atom a)) sorts

theorem covers_ok (certificate : Sexp) : (covers certificate).Ok := by
  unfold covers
  dsimp only
  split
  · split
    · split
      · exact coversAt_ok _ _
      · exact bestAt_ok _ _ (coversAt_ok _ _)
    · exact bestAt_ok _ _ (coversAt_ok _ _)
  · exact bestAt_ok _ _ (coversAt_ok _ _)

/-- Where the constraints of the input that are covered all evaluate to `true` in the program
`Ps` of the input, so do their encoded terms in the encoded program `P`: `P` defines the
datatype of the encoder as the encoder does, both programs have the constructors that are
read and each function that is read, with its body in the input for `Ps` and its body after
the encoders for `P` (`hdefs`), and the values of the free variables relate (`hΓ`). -/
theorem Coverage.encoded {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program}
    {K : Value → Prop} {E : Value → Value → Bool} {T0 : Ty} {Ko : Value → Prop}
    {inv bi eq b1 b2 : Id}
    (hB : Base O Ps P C.names K E T0 Ko C.sig.sig inv bi eq b1 b2)
    (hdefs : ∀ f tparams Tf ks k params body body',
      C.sig.funs.lookup f = some (tparams, Tf, ks, k) →
      C.defs.lookup f = some (params, body, body') →
        FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
          (tparams = [] → O.resolve_all [] [Tf] = [T0]))
    (hints : ∀ f p ks k, C.sig.unint.lookup f = some (p, ks, k) →
      ∃ params body body' Tu, InterpIn f (if p then [T0] else []) params body Ps ∧
        InterpIn f (if p then [T0] else []) params body' P ∧
        Encodes C.names C.sig.sig Tu (fun x => (params.zip ks).lookup x) body body' k
          (C.sig.flat.contains f) ∧ O.resolve_all [] [Tu] = [T0])
    (hinsts : ∀ f tps Tf ks k params body body', C.sig.inst f tps = some (Tf, ks, k) →
      C.defs.lookup f = some (params, body, body') →
        ∃ tparams, FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
          ∀ tys, O.resolve_all (bind_types tparams tps tys) [Tf] = [T0])
    {env env' : Env}
    (hT : O.resolve_all (env_types env) [C.elem] = [T0] ∧
      O.resolve_all (env_types env') [C.elem] = [T0] ∧ TysRel C.names (env_types env) (env_types env'))
    (hΓ : ∀ x k, C.vars.lookup x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P C.names K E T0 Ko C.sig.sig k v v')
    (hsol : ∀ p ∈ C.covered, ∃ n, ftruth noGraph O Ps n env p.1 = .Ok true) :
    ∀ p ∈ C.covered, ∃ n, ftruth noGraph O P n env' p.2 = .Ok true := by
  have hF : Funs O Ps P C.names T0 C.sig.sig := by
    have hD := hC.2.1
    simp only [defsCheck, Bool.and_eq_true] at hD
    refine ⟨fun f tparams Tf ks k hf => ?_, hints, fun f tps Tf ks k hf => ?_, ?_⟩
    rotate_left 2
    · have hc : ∀ f ps body, C.sig.sig.calls f = some (ps, body) →
          Inox.CallPred.CallExpr C.sig.sig.calls ps body ∧ FunIn f [] ps body Ps ∧
            FunIn f [] ps body P := by
        intro f ps body hf
        have hall := List.all_eq_true.1 hD.2 _ (mem_of_lookup hf)
        simp only [Bool.and_eq_true] at hall
        obtain ⟨⟨hb, hfun⟩, hdef⟩ := hall
        have hcall := (Inox.CallPred.callCheck_sound hb).2
        split at hfun
        · next Tf ks k hl =>
          split at hdef
          · next ps' b b' hd =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hdef
            obtain ⟨⟨rfl, h1⟩, h2⟩ := hdef
            obtain ⟨rfl, -⟩ := Inox.CallPred.callCheck_sound h1
            obtain ⟨rfl, -⟩ := Inox.CallPred.callCheck_sound h2
            obtain ⟨g1, g2, -⟩ := hdefs f [] Tf ks k _ _ _ hl hd
            exact ⟨hcall, g1, g2⟩
          · cases hdef
        · cases hfun
      refine ⟨fun f ps body hf => ⟨(hc f ps body hf).1, ?_⟩,
        fun f ps body hf => ⟨(hc f ps body hf).1, ?_⟩⟩
      · have := (hc f ps body hf).2.1
        cases Ps; exact this
      · have := (hc f ps body hf).2.2
        cases P; exact this
    · have hall := List.all_eq_true.1 hD.1.1 _ (mem_of_lookup hf)
      simp only [] at hall
      split at hall
      · next params body body' hd =>
        obtain ⟨h1, h2, h3⟩ := hdefs f tparams Tf ks k params body body' hf hd
        exact ⟨params, body, body', h1, h2, encodesCheck_sound hall, h3⟩
      · cases hall
    · have hall := List.all_eq_true.1 hD.1.2 _ (inst_mem (S := C.sig) (tps := tps) hf)
      simp only [] at hall
      split at hall
      · next params body body' hd =>
        obtain ⟨tparams, h1, h2, h3⟩ := hinsts f tps Tf ks k params body body' hf hd
        exact ⟨tparams, params, body, body', h1, h2, encodesCheck_sound hall, h3⟩
      · cases hall
  intro p hp
  obtain ⟨n, hn⟩ := hsol p hp
  obtain ⟨m, hm⟩ := encodes_truth hB (sigOk_sound hC.1) hF
    (encodesCheck_sound (hC.2.2 p hp)) (propKind_ok _) hT hΓ hn
  exact ⟨m, hm m (Int.le_refl m)⟩

/-- `Coverage.encoded` for the constraints of a certificate that `covers` gives. -/
theorem covers_encoded (certificate : Sexp) {O : Oracle} {Ps P : Program}
    {K : Value → Prop} {E : Value → Value → Bool} {T0 : Ty} {Ko : Value → Prop}
    {inv bi eq b1 b2 : Id}
    (hB : Base O Ps P (covers certificate).names K E T0 Ko (covers certificate).sig.sig
      inv bi eq b1 b2)
    (hdefs : ∀ f tparams Tf ks k params body body',
      (covers certificate).sig.funs.lookup f = some (tparams, Tf, ks, k) →
      (covers certificate).defs.lookup f = some (params, body, body') →
        FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
          (tparams = [] → O.resolve_all [] [Tf] = [T0]))
    (hints : ∀ f p ks k, (covers certificate).sig.unint.lookup f = some (p, ks, k) →
      ∃ params body body' Tu, InterpIn f (if p then [T0] else []) params body Ps ∧
        InterpIn f (if p then [T0] else []) params body' P ∧
        Encodes (covers certificate).names (covers certificate).sig.sig Tu
          (fun x => (params.zip ks).lookup x) body body' k
          ((covers certificate).sig.flat.contains f) ∧ O.resolve_all [] [Tu] = [T0])
    (hinsts : ∀ f tps Tf ks k params body body',
      (covers certificate).sig.inst f tps = some (Tf, ks, k) →
      (covers certificate).defs.lookup f = some (params, body, body') →
        ∃ tparams, FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
          ∀ tys, O.resolve_all (bind_types tparams tps tys) [Tf] = [T0])
    {env env' : Env}
    (hT : O.resolve_all (env_types env) [(covers certificate).elem] = [T0] ∧
      O.resolve_all (env_types env') [(covers certificate).elem] = [T0] ∧
      TysRel (covers certificate).names (env_types env) (env_types env'))
    (hΓ : ∀ x k, (covers certificate).vars.lookup x = some k → ∃ v v',
      lookup_var (env_vars env) x = .Ok v ∧ lookup_var (env_vars env') x = .Ok v' ∧
        Rel O P (covers certificate).names K E T0 Ko (covers certificate).sig.sig k v v')
    (hsol : ∀ p ∈ (covers certificate).covered,
      ∃ n, ftruth noGraph O Ps n env p.1 = .Ok true) :
    ∀ p ∈ (covers certificate).covered, ∃ n, ftruth noGraph O P n env' p.2 = .Ok true :=
  Coverage.encoded (covers_ok certificate) hB hdefs hints hinsts hT hΓ hsol

end Inox.Input
