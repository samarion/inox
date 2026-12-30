/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SetUnfold
public import Inox.Joined.Typings
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The refinements of the parts of the variables of the query

The typing that the query assumes of a variable of the type of a datatype at refined type arguments,
such as `Bag[{y: Int | 0 < y}]`, states the refinements of the fields of its constructors at their
selections from the variable, such as `0 < y.tree.key` where the tree is an `Elem`. The type of the input
at a part of a variable (`inTyAt`) is found along the selections, from the type of the variable of the input
that the variable of the query stands for, with the type arguments of each datatype in place of the type
parameters in the types of its fields. `refAtom` accepts the predicate of a refinement there, of
`Inox.Typing.PureExpr`, at the part, and `refAtoms_of` proves it where the predicate holds of the values
of the parts.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Typing (PureExpr scalarOut)

/-- `p` is of `PureExpr z`. -/
def pureB (z : Id) : Expr → Bool
  | .Variable x => x == z
  | .IntegerLiteral _ => true
  | .BooleanLiteral _ => true
  | .Plus a b => pureB z a && pureB z b
  | .Minus a b => pureB z a && pureB z b
  | .LessThan a b => pureB z a && pureB z b
  | .GreaterThan a b => pureB z a && pureB z b
  | .LessEquals a b => pureB z a && pureB z b
  | .GreaterEquals a b => pureB z a && pureB z b
  | .Not a => pureB z a
  | .Times a b => pureB z a && pureB z b
  | .Implies a b => pureB z a && pureB z b
  | .Equals a b => pureB z a && pureB z b && (scalarOut a || scalarOut b)
  | .Assume a b => pureB z a && pureB z b
  | _ => false

theorem pureB_spec {z : Id} {p : Expr} (h : pureB z p = true) : PureExpr z p := by
  cases p with
  | Variable x =>
    simp only [pureB, beq_iff_eq] at h
    subst h
    exact .var
  | IntegerLiteral n => exact .int n
  | BooleanLiteral b => exact .bool b
  | Plus a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .plus (pureB_spec h.1) (pureB_spec h.2)
  | Minus a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .minus (pureB_spec h.1) (pureB_spec h.2)
  | LessThan a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .lt (pureB_spec h.1) (pureB_spec h.2)
  | GreaterThan a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .gt (pureB_spec h.1) (pureB_spec h.2)
  | LessEquals a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .le (pureB_spec h.1) (pureB_spec h.2)
  | GreaterEquals a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .ge (pureB_spec h.1) (pureB_spec h.2)
  | Not a =>
    simp only [pureB] at h; exact .not (pureB_spec h)
  | Times a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .times (pureB_spec h.1) (pureB_spec h.2)
  | Implies a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .implies (pureB_spec h.1) (pureB_spec h.2)
  | Equals a b =>
    simp only [pureB, Bool.and_eq_true, Bool.or_eq_true] at h
    exact .eq (pureB_spec h.1.1) (pureB_spec h.1.2) h.2
  | Assume a b =>
    simp only [pureB, Bool.and_eq_true] at h; exact .assume (pureB_spec h.1) (pureB_spec h.2)
  | _ => simp [pureB] at h

/-- The first part of a variable in `c`, through the operations of `PureExpr`. -/
def firstPart : Expr → Option Expr
  | .Variable y => some (.Variable y)
  | .ADTSelector a x => some (.ADTSelector a x)
  | .TupleSelect a i => some (.TupleSelect a i)
  | .Plus a b => (firstPart a).or (firstPart b)
  | .Minus a b => (firstPart a).or (firstPart b)
  | .LessThan a b => (firstPart a).or (firstPart b)
  | .GreaterThan a b => (firstPart a).or (firstPart b)
  | .LessEquals a b => (firstPart a).or (firstPart b)
  | .GreaterEquals a b => (firstPart a).or (firstPart b)
  | .Not a => firstPart a
  | .Times a b => (firstPart a).or (firstPart b)
  | .Implies a b => (firstPart a).or (firstPart b)
  | .Equals a b => (firstPart a).or (firstPart b)
  | .Assume a b => (firstPart a).or (firstPart b)
  | _ => none

/-- A type without its refinements at the top. -/
def unRef : Ty → Ty
  | .RefinementType _ T _ => unRef T
  | T => T

/-- The constructor of the input that `κ` matches with the constructor `c'` of the query, where it
matches it with no other. -/
def ctorOfQ (κ : List ((Id × Id) × Id)) (c' : Id) : Option Id :=
  match κ.find? (·.2 == c') with
  | some ((c, _), _) => if (κ.filter (·.2 == c')).all (·.1.1 == c) then some c else none
  | none => none

/-- The type of the input of the part `e` of a variable of the type `T` of the input, along the
selections of `e`: the field of a selector of a constructor of the query `D`, from a type of `ok`, is that of
the constructor of the input that `κ` matches with it, at the position of the selector, with the type arguments of the
datatype in place of the type parameters of its sort. -/
def inTyAt (cs : List Constructor) (ss : List ADTSort) (κ : List ((Id × Id) × Id)) (ok : Ty → Bool)
    (D : List Data) (T : Ty) : Expr → Option Ty
  | .Variable _ => some T
  | .ADTSelector a x => match inTyAt cs ss κ ok D T a, findSel D x with
    | some U, some (d, i, j, _) => if !ok (unRef U) then none else match unRef U, d.ctors[i]? with
      | .ADTType s tps, some (c', _) => match ctorOfQ κ c' with
        | some c => match lookup_ctor cs c, lookup_sort ss s with
          | .Ok (.Constructor _ s' fs), .Ok (.Sort _ ps _ _) =>
            if s' == s && ps.length == tps.length then
              (fs[j]?).map fun | .Param _ F => Inox.Simplified.substTy (ps.zip tps) F
            else none
          | _, _ => none
        | none => none
      | _, _ => none
    | _, _ => none
  | .TupleSelect a i => match inTyAt cs ss κ ok D T a with
    | some U => match unRef U with
      | .TupleType Ts => if 1 ≤ i then Ts[(i - 1).toNat]? else none
      | _ => none
    | none => none
  | _ => none

/-- The atom `c` of a typing, where `K` holds, is the predicate of the refinement of the type of the input
at a part of a variable of `Γ`, at the part, where `ity` gives the type of the input of the variable. -/
def refAtom (cs : List Constructor) (ss : List ADTSort) (κ : List ((Id × Id) × Id)) (ok : Ty → Bool)
    (D : List Data)
    (Γ : List (Id × Ty)) (ity : Id → Option Ty) (K : List (Expr × Id)) (c : Expr) : Bool :=
  match firstPart c with
  | some a => (varPart D Γ K a).isSome && match partRoot a with
    | some y => match ity y with
      | some T => match inTyAt cs ss κ ok D T a with
        | some (.RefinementType z _ p) => pureB z p && Inox.Lowered.exprEq 0 (substVar z a p) c
        | _ => false
      | none => false
    | none => false
  | none => false

section
variable [FunTyping] {G : Graph} {O : Oracle} {P Q : Program} {D : List Data}

/-- **The refinements that `refAtom` accepts hold** where their predicates hold of the values of the parts
of the variables. -/
theorem refAtoms_of [G.Reads] (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {cs : List Constructor} {ss : List ADTSort} {κ : List ((Id × Id) × Id)} {ok : Ty → Bool}
    {ity : Id → Option Ty}
    (H : ∀ a y T z B p w, partRoot a = some y → ity y = some T →
      inTyAt cs ss κ ok D T a = some (.RefinementType z B p) → partV D (lookup_var bs) a = .Ok w →
      ∃ M : Int, ∀ m, M ≤ m → eval O Q true m (.Env [] [.Binding z w]) p = .Ok (.BoolV true)) :
    RefAtoms G O P (.Env [] bs) (refAtom cs ss κ ok D Γ ity) := by
  intro K c h hK
  unfold refAtom at h
  split at h
  · next a ha =>
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨U, hU⟩, h⟩ := h
    split at h
    · next y hy =>
      split at h
      · next T hT =>
        split at h
        · next z B p hp =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨hpu, he⟩ := h
          obtain rfl := Inox.Lowered.exprEq_eq _ _ _ he
          obtain ⟨w, hx, -, hw, -⟩ := varPart_eval hD hPD hvs hbs hK a hU
          obtain ⟨M, hM⟩ := H a y T z B p w hy hT hp hw
          refine ⟨M, fun m hm => ?_⟩
          rw [feval_boolA, feval_substVar hO (Q' := Q) (hx m) (pureB_spec hpu) [] [], hM m hm]
        · cases h
      · cases h
    · cases h
  · cases h

end
end Inox.Joined
