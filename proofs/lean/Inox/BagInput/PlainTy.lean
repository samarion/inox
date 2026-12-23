/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SortTyping
import Inox.Joined.FoEq

/-!
# Types whose typing is structural

The types of `plainTy`: primitive types, type parameters, tuples, sets, bags and maps of such types,
and datatypes of sorts without invariants whose fields are of such types, given the type parameters
of the sort. Inox types their values by their shapes alone, without evaluating anything: the
typing at such a type is determined, and doesn't depend on the variables or on the environment that
gives the type (`fixed_plain`), and the values of the type are those of `valTy`
(`valTy_of_plain`).
-/

namespace Inox.BagInput.PlainTy

open Inox.Semantics Inox.Encoded Inox.Joined Inox.Simplified

/-- The primitive types, whose formats exist. -/
def primTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType => true
  | .BVType _ w => decide (0 < w)
  | .FPType e s => fp_format e s
  | _ => false

/-- The sort `s` takes `n` type parameters. -/
def sortArity (ss : List ADTSort) (s : Id) (n : Nat) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => tparams.length == n
  | _ => false

mutual
/-- Types whose typing is structural, given the sorts `S` whose fields are of such types and the
type parameters `bd`. -/
def plainTy (ss : List ADTSort) (S : List Id) (bd : Id → Bool) : Ty → Bool
  | .TypeParameter x => bd x
  | .TupleType Ts => plainTys ss S bd Ts
  | .SetType T => plainTy ss S bd T
  | .BagType T => plainTy ss S bd T
  | .MapType K V => plainTy ss S bd K && plainTy ss S bd V
  | .ADTType s Ts => S.contains s && sortArity ss s Ts.length && plainTys ss S bd Ts
  | T => primTy T

/-- `plainTy` of each type. -/
def plainTys (ss : List ADTSort) (S : List Id) (bd : Id → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => plainTy ss S bd T && plainTys ss S bd Ts
end

/-- The sort `s` has no invariant, and the fields of its constructors are of `plainTy` given `S`
and its type parameters. -/
def sortFieldsPlain (cs : List Constructor) (ss : List ADTSort) (S : List Id) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams none _) => cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all (plainTy ss S (tparams.contains ·))
  | _ => false

/-- Removes, `k` times, the sorts of `S` whose fields are not of `plainTy` given `S`. -/
def plainSortsIter (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, S => S
  | k + 1, S => plainSortsIter cs ss k (S.filter (sortFieldsPlain cs ss S))

/-- The sorts whose fields are of `plainTy` given these sorts: the greatest such set, computed from
all sorts, and checked. -/
def plainSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let S := plainSortsIter cs ss (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
  if S.all (sortFieldsPlain cs ss S) then S else []

/-- The closed types of `plainTy` of the program. -/
abbrev Plain (P : Program) (T : Ty) : Prop :=
  plainTy (pSs P) (plainSorts (pCs P) (pSs P)) (fun _ => true) T = true

theorem plainSorts_ok {cs : List Constructor} {ss : List ADTSort} {s : Id}
    (h : s ∈ plainSorts cs ss) : sortFieldsPlain cs ss (plainSorts cs ss) s = true := by
  unfold plainSorts at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hall
    rw [ite_eq_left hall]
    exact List.all_eq_true.mp hall s h
  · simp at h

mutual
theorem erase_plain {ss : List ADTSort} {S : List Id} {bd : Id → Bool} :
    ∀ {T : Ty}, plainTy ss S bd T = true → erase T = T
  | .TypeParameter _, _ => rfl
  | .TupleType _, h => by
    simp only [plainTy] at h
    simp only [erase, erase_plains h]
  | .SetType _, h => by
    simp only [plainTy] at h
    simp only [erase, erase_plain h]
  | .BagType _, h => by
    simp only [plainTy] at h
    simp only [erase, erase_plain h]
  | .MapType _ _, h => by
    simp only [plainTy, Bool.and_eq_true] at h
    simp only [erase, erase_plain h.1, erase_plain h.2]
  | .ADTType _ _, h => by
    simp only [plainTy, Bool.and_eq_true] at h
    simp only [erase, erase_plains h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ | .BVType _ _, _ | .FPType _ _, _ => rfl
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h
  | .RefinementType _ _ _, h => by simp [plainTy, primTy] at h

theorem erase_plains {ss : List ADTSort} {S : List Id} {bd : Id → Bool} :
    ∀ {Ts : List Ty}, plainTys ss S bd Ts = true → erase_all Ts = Ts
  | [], _ => rfl
  | _ :: _, h => by
    simp only [plainTys, Bool.and_eq_true] at h
    simp only [erase_all, erase_plain h.1, erase_plains h.2]
end

section
variable {O : Oracle}

/-- **The typing at a type of `plainTy` is determined**, at any size, in any environment that gives
the type, whatever the variables. -/
theorem fixed_plain (hO : O.Sound) {P : Program} {T : Ty} (hT : Plain P T) (n : Nat) :
    Fixed O P T n := by
  sorry

/-- **The values of a type of `plainTy` are of `valTy`.** -/
theorem valTy_of_plain (hO : O.Sound) {P : Program} {T : Ty} (hT : Plain P T) {v : Value}
    (h : O.has_type P (.Env [] []) v T = true) : valTy (pCs P) (pSs P) T v = true := by
  sorry

/-- **The values that `OfTy` gives a first-order type of `plainTy` are of `valTy`.** -/
theorem valTy_of_ofTy_plain {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (hT : plainTy ss (plainSorts cs ss) (fun _ => true) T = true)
    (hfo : foTy ss (foSorts cs ss) T = true) {v : Value} (h : OfTy cs ss T v) :
    valTy cs ss T v = true := by
  sorry

end

end Inox.BagInput.PlainTy
