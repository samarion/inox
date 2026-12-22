/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Encoded
import Inox.ExprEq

/-!
# The check of the encoding of bags

`encodesCheck` decides whether an expression is what the encoder of bags makes of another
(`Inox.Encoded.Encodes`), for a signature `CSig` that the check computes with and the types of
the elements of bags (`Types`), and `sigOk` whether a signature is well formed. `Inox.Input` reads
these of a certificate.
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Typing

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
  | Γ, .Lambda ps body, .Lambda ps' body', .fn ks k, u =>
    decide (param_ids ps' = param_ids (encParams N ps)) &&
      tysEq (param_types ps') (param_types (encParams N ps)) && noBagPs N ps &&
      encodesCheck N S Te g
        ((param_ids ps).zip ks ++ lamKeep Γ (.Lambda ps body) (.Lambda ps' body')) body body' k u
  | Γ, .Application callee es, .Application callee' es', k, u =>
    (match g Γ callee with
      | .fn ks k2 =>
        !u && kindEq k2 k && encodesCheck N S Te g Γ callee callee' (.fn ks k2) u &&
          encodesCheck N S Te g Γ (.Tuple es) (.Tuple es') (.tuple ks) u
      | _ => false)
  | Γ, .UninterpretedCall f tps es, .UninterpretedCall f' tps' es', k, u =>
    f == f' && tysEq tps' (encTys N tps) && noBags N tps && (match S.entry S.unint Te f tps u with
      | some (ks, k2) =>
        kindEq k2 k && encodesCheck N S Te g Γ (.Tuple es) (.Tuple es') (.tuple ks) u
      | none => false)
  | _, .Error, .Error, _, _ => true
  | Γ, .Forall ps body, .Forall ps' body', .prop, u =>
    (match paramsCheck N S Te ps ps' with
      | some ks =>
        encodesCheck N S Te g ((param_ids ps).zip ks ++ Γ) body body' (propKind body) u
      | none => paramsEq ps ps' && ps.all (fun p => inhabCheck S Te (paramTy p)) &&
          encodesCheck N S Te g (dropIds (param_ids ps) Γ) body body' (propKind body) u)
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
  | _, .FiniteSet [] t, .FiniteSet [] t', .set _k, _ => tyEq t' (encTy N t) && noBag N t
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
  | Γ, .FiniteMap [] d kt vt, .FiniteMap [] d' kt' vt', .map _kk kv, u =>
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
      Encodes N S.sig (TeOf Te) (fun x => Γ.lookup x) e e' k u := by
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
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hu⟩ := cmpCheck_sound h.1.1
    exact .eq hc hu (iha h.1.2) (ihb h.2)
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
    obtain ⟨hl, ⟨rfl, rfl⟩, ht⟩ := h
    cases tyEq_eq ht
    obtain ⟨T, hT, hbase, htw⟩ := litAt_sound hl
    exact .empty _ hT hbase htw
  · rename_i ihe ihm
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨hl, ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, ht0⟩, rfl⟩, ht⟩, rfl⟩, rfl⟩, ht1⟩, hx⟩ := h
    obtain ⟨T, hT, hbase, htw⟩ := litAt_sound hl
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
        exact .single _ hT hbase htw _ hn (bagKindCheck_sound hk) (ihe _ he)
      · cases hm
    · simp only [Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨rfl, ht2⟩, hm⟩ := hx
      cases tyEq_eq ht2
      split at hm
      · exact .singleZero _ hT hbase htw _ (by simpa using hm)
      · cases hm
    · simp only [Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, ht2⟩, rfl⟩, ht3⟩, hk⟩, he⟩, hm⟩, hm2⟩ := hx
      cases tyEq_eq ht2
      cases tyEq_eq ht3
      exact .singleIf _ hT hbase htw (bagKindCheck_sound hk) (ihe _ he) (ihm _ hm) (ihm _ hm2)
    · cases hx
  · next ihb1 ihb2 ihe =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, ht⟩, rfl⟩, rfl⟩, ht2⟩, rfl⟩, hb⟩, hk⟩, he⟩ := h
    obtain ⟨T, hT, rfl⟩ := encAt_sound htw
    cases tyEq_eq ht
    cases tyEq_eq ht2
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ x (.bag _) false) ihb1 ihb2 hb
    exact .add _ hT (bagKindCheck_sound hk) hb ob (ihe he)
  · next iha1 iha2 ihb1 ihb2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, ht⟩, rfl⟩, ha⟩, hb⟩ := h
    obtain ⟨T, hT, rfl⟩ := encAt_sound htw
    cases tyEq_eq ht
    obtain ⟨_, ha, oa⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ x (.bag _) false) iha1 iha2 ha
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ x (.bag _) false) ihb1 ihb2 hb
    exact .union _ hT ha oa hb ob
  · next iha1 iha2 ihb1 ihb2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, ht⟩, rfl⟩, ha⟩, hb⟩ := h
    obtain ⟨T, hT, rfl⟩ := encAt_sound htw
    cases tyEq_eq ht
    obtain ⟨_, ha, oa⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ x (.bag _) false) iha1 iha2 ha
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ x (.bag _) false) ihb1 ihb2 hb
    exact .difference _ hT ha oa hb ob
  · next iha1 iha2 ihb1 ihb2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, htw⟩, rfl⟩, ht⟩, rfl⟩, ha⟩, hb⟩ := h
    obtain ⟨T, hT, rfl⟩ := encAt_sound htw
    cases tyEq_eq ht
    obtain ⟨_, ha, oa⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ x (.bag _) false) iha1 iha2 ha
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N) (P := fun x => Encodes N S.sig (TeOf Te) _ _ x (.bag _) false) ihb1 ihb2 hb
    exact .intersection _ hT ha oa hb ob
  · next ihe ihb1 ihb2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, ht⟩, hk⟩, he⟩, hb⟩ := h
    obtain ⟨T, hT, rfl⟩ := encAt_sound ht
    obtain ⟨_, hb, ob⟩ := operand_sound (N := N)
      (P := fun x => Encodes N S.sig (TeOf Te) _ _ x (.bag _) false) ihb1 ihb2 hb
    exact .mult _ hT (bagKindCheck_sound hk) (ihe he) hb ob
  · cases h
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
    obtain ⟨⟨⟨rfl, ht⟩, hnb⟩, h⟩ := h
    split at h
    · next s2 fs hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, ha⟩ := h
      exact .adt _ _ hl (tysEq_eq ht) hnb (ih fs ha)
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
  · next ih1 ih2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, ht⟩, hnb⟩, h⟩ := h
    cases tysEq_eq ht
    split at h
    · next ks k2 hl =>
      simp only [Bool.and_eq_true] at h
      cases kindEq_eq h.1
      obtain ⟨is, he, hts, hu⟩ := S.entry_sound hl
      exact .callPoly he hts hnb hu (ih1 _ h.2)
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hu, h⟩ := h
      subst hu
      split at h
      · next ks k2 ha =>
        simp only [Bool.and_eq_true] at h
        cases kindEq_eq h.1
        exact .callAt ha (ih2 _ h.2) hnb
      · cases h
  · next ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hps := params_eq_of h.1.1.1 (tysEq_eq h.1.1.2)
    exact .lambda (fun hu => hu.elim (fun h => by simp [CSig.sig] at h) id) _
      (fun p hp => lamKeep_sound hp) (fun p hp => (lamKeep_free hp).1)
      (fun p hp => (lamKeep_free hp).2) (by rw [hps, param_ids_encParams]) (ih h.2) hps h.1.2
  · next ihf iha =>
    simp only [Bool.and_eq_true] at h
    cases kindEq_eq h.1.1.2
    exact .app (fun hu => by simp [hu] at h) (ihf h.1.2) (iha h.2)
  · cases h
  · next ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, ht⟩, hnb⟩, h⟩ := h
    split at h
    · next ks k2 hl =>
      simp only [Bool.and_eq_true] at h
      cases tysEq_eq ht
      cases kindEq_eq h.1
      obtain ⟨is, he, hts, hu⟩ := S.entry_sound hl
      exact .uninterp he hts hnb hu (ih ks h.2)
    · cases h
  · exact .error _
  · next ih =>
    have hok := paramsCheck_sound ‹paramsCheck N S Te _ _ = some _›
    have hb := ih h
    simp only [List.lookup_append] at hb
    exact .forall_ id hok (propKind_ok _) hb
  · next ih =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hp, hi⟩, hb⟩ := h
    cases paramsEq_eq hp
    have hb := ih hb
    simp only [lookup_drop] at hb
    exact .forallUnused id (fun p hp => inhabCheck_sound (hi p hp)) (propKind_ok _) hb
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
    cases tyEq_eq h.1
    exact .setEmpty _ h.2
  · next iha ihe =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hu⟩ := cmpCheck_sound h.1.1
    exact .setAdd hc hu (iha h.1.2) (ihe h.2)
  · next ihe iha =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hu⟩ := cmpCheck_sound h.1.1
    exact .member hc hu (ihe h.1.2) (iha h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hu⟩ := cmpCheck_sound h.1.1
    exact .subset hc hu (iha h.1.2) (ihb h.2)
  · simp at h
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hu⟩ := cmpCheck_sound h.1.1
    exact .setUnion hc hu (iha h.1.2) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hu⟩ := cmpCheck_sound h.1.1
    exact .setInter hc hu (iha h.1.2) (ihb h.2)
  · next iha ihb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hu⟩ := cmpCheck_sound h.1.1
    exact .setDiff hc hu (iha h.1.2) (ihb h.2)
  · next ihm iha ihb =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hu, h0⟩, hk⟩, hm⟩, ha⟩, hb⟩ := h
    simp only [Bool.not_eq_true'] at hu
    subst hu
    split at h0
    · next f0 g hS =>
      simp only [beq_iff_eq] at h0
      subst h0
      exact .mapMerge hS (cmpCheck_sound hk).1 (ihm hm) (iha ha) (ihb hb)
    · cases h0
  · next ihd =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    cases tyEq_eq h1
    cases tyEq_eq h3
    exact .mapEmpty h2 h4 (ihd h5)
  · next ihm ihk =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hu⟩ := cmpCheck_sound h.1.1
    exact .mapApply hc hu (ihm h.1.2) (ihk h.2)
  · next ihm ihk ihw =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hc, hu⟩ := cmpCheck_sound h.1.1.1
    exact .mapUpdated hc hu (ihm h.1.1.2) (ihk h.1.2) (ihw h.2)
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

end Inox.Input
