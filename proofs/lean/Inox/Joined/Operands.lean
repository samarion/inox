/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Subst
import Inox.Joined.LamInstances
import Inox.Joined.LamRen
import Inox.Joined.PropKinds
import Inox.Joined.TypeOfBridge
import Inox.Lowered.Check

/-!
# The operands of extensional equalities, memberships and inclusions

An operand of an extensional equality of function values is any expression that has the type of a
dispatcher of the link, a type of functions at which extensional equality is the equality of
classes (`extTy`), and that the ordinary lowering takes to an expression of the query (`fkE`):
a variable, a lambda with whatever it captures, a field of a datatype, a call. Its variables have
the types of the kinds at which they are lowered (`kindVTy`), so the same check serves the
operands inside quantifiers, whose parameters the query witnesses. Then its value is a function
value of the dispatcher's type, whose lowering is its code there (`fkE_sound`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The variables of the query that name the closures of the lambdas of `lm` and the codes of
those of `lc`, as `Link.lmArgs`, where `all`, also those whose closures capture the witnesses
`Link.ωg` that the query doesn't have. -/
def Link.lmArgsW (L : Link) (all : Bool) : List (Id × List Id) :=
  ((L.lm ++ L.lc).filter fun q => all ||
      ((L.la.lookup q.1).getD []).all fun p => !L.ωg.any (·.2 == p.2)).map
    fun q => (q.1, ((L.la.lookup q.1).getD []).map Prod.snd)

/-- The conjunct `e` of the query with the constants that name the closures of lambdas
(`Link.lmArgsW`) read as calls, where `e` binds none of them, makes no closure and quantifies
over nothing; otherwise `e`. The graph answers these calls with the values that the query's
variables have (`Inox.Subst.feval_substC`). -/
def lamSubW (L : Link) (all : Bool) (e : Expr) : Expr :=
  if Inox.Subst.subOk (L.lmArgsW all) e then Inox.Subst.substC (L.lmArgsW all) e else e

/-- `lamSubW` for the lambdas that capture only variables of the query. -/
def lamSub (L : Link) (e : Expr) : Expr := lamSubW L false e

mutual
/-- The type of the values of the kind `k`, where the kind tells one: `Fn g` for the function
values of the dispatcher `g`, and `Dt s` for the data of the sort `s`. -/
def kindVTyOf (Fn Dt : Id → Option Ty) : LK → Option Ty
  | .int => some .IntegerType
  | .bool => some .BooleanType
  | .real => some .RealType
  | .unit => some .UnitType
  | .char => some .CharType
  | .str => some .StringType
  | .rm => some .RoundingModeType
  | .bv s w => some (.BVType s w)
  | .sbv w => some (.BVType true w)
  | .fp e s => if 1 ≤ e ∧ 2 ≤ s then some (.FPType e s) else none
  | .code g | .fn g _ => Fn g
  | .data s => Dt s
  | .tuple ks => (kindVTysOf Fn Dt ks).map .TupleType
  | _ => none
/-- `kindVTyOf` of each kind. -/
def kindVTysOf (Fn Dt : Id → Option Ty) : List LK → Option (List Ty)
  | [] => some []
  | k :: ks => (kindVTyOf Fn Dt k).bind fun T => (kindVTysOf Fn Dt ks).map (T :: ·)
end

/-- The type of the values of the kind `k` in the link (`tcv_of_has`): that of its dispatcher for
function values, and that of the sort for data without function values. -/
def kindVTy (R : InputRead) (L : Link) : LK → Option Ty :=
  kindVTyOf (L.appTy R) fun s =>
    if plainField (L.plainSorts R) (L.instTargs R) (.ADTType s (L.instTargs R s)) then
      some (.ADTType s (L.instTargs R s)) else none

/-- The types of the free variables of `e`, those of the kinds at which `Γ` lowers them. -/
def opCtx (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (e : Expr) : List (Id × Ty) :=
  (fvsE e).filterMap fun x => (Γ x).bind fun p => (kindVTy R L p.2).map (x, ·)

/-- The expression `a` type checks at the type of the function values of the kind `k`, where its
variables have the types of their kinds. -/
def opTyped (R : InputRead) (L : Link) (Γ : Id → Option (Expr × LK)) (a : Expr) (k : LK) : Bool :=
  match tcE R.ctors R.sorts (instL (lamGt R a)) [] (opCtx R L Γ a) a with
  | some T => ebeq T (erase (kindTy R L k))
  | none => false

/-- The variable `y` of the query (of `Γt`) names the closure of a lambda, or stands for a variable of
function values of the input: the closures that are its values have the parameters `fnParams`. -/
def fnVarOk (R : InputRead) (L : Link) (Γt : List (Id × Ty)) (y : Id) : Bool :=
  (Γt.lookup y).isSome && match L.pre y with
  | some x => (R.vars.lookup x).any isFunTy
  | none => (L.lm.lookup y).isSome

/-- An expression of the query whose values that are closures are those of the variables of
`ok`. -/
def closShape (ok : Id → Bool) : Expr → Bool
  | .Variable y => ok y
  | .IfExpr _ a b => closShape ok a && closShape ok b
  | .Assume _ a => closShape ok a
  | _ => false

/-- The operand `a` of an extensional equality is lowered to `a'` at the kind `k` of function
values of a type of `extTy`, where `Γ` lowers its variables. -/
def fkE (S : LSig) (R : InputRead) (L : Link) (all : Bool) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (Γ : Id → Option (Expr × LK)) (a a' : Expr) (k : LK) : Bool :=
  (match k with
    | .fn _ _ => arrowTyB (tyE D Sq Γt a') && closShape (fnVarOk R L Γt) a'
    | .code _ => true
    | _ => false) &&
  isArrow (kindTy R L k) && extTy R.program (erase (kindTy R L k)) &&
  lowersCheck S 1000 Γ a (lamSubW L all a') k && opTyped R L Γ a k

/-- `fkE`, or `fkE` of the renaming of the parameters of a lambda that the link names. -/
def fkR (S : LSig) (R : InputRead) (L : Link) (all : Bool) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (Γ : Id → Option (Expr × LK)) (a a' : Expr) (k : LK) : Bool :=
  fkE S R L all D Sq Γt Γ a a' k ||
  match a, a' with
  | .Lambda ps b, .Variable c => match L.lm.lookup c <|> L.lc.lookup c with
    | some (ps', b', _) => lamRen ps b ps' b' && fkE S R L all D Sq Γt Γ (.Lambda ps' b') a' k
    | none => false
  | _, _ => false

theorem fkR_spec {S : LSig} {R : InputRead} {L : Link} {all : Bool} {D : List Data}
    {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {a a' : Expr} {k : LK}
    (h : fkR S R L all D Sq Γt Γ a a' k = true) :
    fkE S R L all D Sq Γt Γ a a' k = true ∨ ∃ ps b ps' b', a = .Lambda ps b ∧
      lamRen ps b ps' b' = true ∧ fkE S R L all D Sq Γt Γ (.Lambda ps' b') a' k = true := by
  simp only [fkR, Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl h
  · split at h
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .inr ⟨_, _, _, _, rfl, h.1, h.2⟩
      · cases h
    · cases h

/-- The operands of `fkE` are at a kind `.fn` of a type of function values of the query, or at a
kind `.code`. -/
theorem fkE_kind {S : LSig} {R : InputRead} {L : Link} {all : Bool} {D : List Data}
    {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {a a' : Expr} {k : LK}
    (h : fkE S R L all D Sq Γt Γ a a' k = true) :
    (∃ g n, k = .fn g n ∧ arrowTyB (tyE D Sq Γt a') = true) ∨ ∃ g, k = .code g := by
  simp only [fkE, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩ := h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact .inl ⟨_, _, rfl, h.1⟩
  · exact .inr ⟨_, rfl⟩
  · cases h

/-- `fkE_kind` for `fkR`. -/
theorem fkR_kind {S : LSig} {R : InputRead} {L : Link} {all : Bool} {D : List Data}
    {Sq : List Sig} {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {a a' : Expr} {k : LK}
    (h : fkR S R L all D Sq Γt Γ a a' k = true) :
    (∃ g n, k = .fn g n ∧ arrowTyB (tyE D Sq Γt a') = true) ∨ ∃ g, k = .code g := by
  rcases fkR_spec h with h | ⟨_, _, _, _, _, _, h⟩ <;> exact fkE_kind h

/-- The operands of extensional propositions outside quantifiers, where the input has extensional
equalities of function values: where it hasn't, there are none to lower. -/
def fkX (R : InputRead) (L : Link) (D : List Data) (Sq : List Sig) (Γt : List (Id × Ty))
    (a a' : Expr) (k : LK) : Bool :=
  R.extEq && fkR (L.sig R) R L false D Sq Γt (L.ctx R) a a' k

end Inox.Joined
