/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Admissible
import Inox.Joined.GtOf
import Inox.Joined.LamsPure
import Inox.Joined.Read
import Inox.Joined.ScopedTyping
import Inox.Joined.TcvEquiv
import Inox.Joined.TypeOfBridge
import Inox.TypeCheck

/-!
# The instances of the functions that a lambda calls

The type check of the body of a lambda reads the types of the functions that it calls at their
type arguments. `lamGt` computes these instances, and those that their bodies call, and they are
as Inox checks them (`lamGt_ok`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.TypeCheck (lookupInterpC lookupInterpC_eq)

/-- `instances-ok`, with the type check of `tcE` and the comparisons of types of `ebeq`. -/
def gtOkB : Program → List Inst → List Inst → Bool
  | .Program fs cs ss is _ _, gt, insts => insts.all fun
    | .Instance g tps ts u => match lookup_fun fs g with
      | .Ok (.FunDef _ tparams ids pts r body) =>
        ids_fit_exactly ids ts && ids_fit_exactly tparams tps && declared_types ss tps &&
        ebeqs (erase_all ts) (erase_all (subst_types (zip_params tparams tps) pts)) &&
        ebeq (erase u) (erase (subst_type (zip_params tparams tps) r)) &&
        match tcE cs ss (instL gt) (ctxL (zip_params tparams tps)) (ctxL (zip_params ids ts))
            body with
        | some T => ebeq T (erase u)
        | none => false
      | _ => false
    | .Interp f tps ts u => declared_types ss tps && match lookupInterpC is f (erase_all tps) with
      | .Ok (.Interpretation _ _ params pts r body) =>
        ids_fit_exactly params ts && ebeqs (erase_all ts) (erase_all pts) && ebeq (erase u) (erase r) &&
        match tcE cs ss (instL gt) [] (ctxL (zip_params params ts)) body with
        | some T => ebeq T (erase u)
        | none => false
      | _ => false

theorem instances_ok_of_gtOkB {P : Program} {gt : List Inst} :
    ∀ {insts : List Inst}, gtOkB P gt insts = true → instances_ok P gt insts = true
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
      obtain ⟨⟨⟨⟨⟨hf, hf'⟩, hd⟩, he⟩, hr⟩, ht⟩ := h1
      rw [type_of_eq _ _ _ _ _ _ gt _ body (Nat.lt_succ_self _)]
      split at ht
      · rename_i T hT
        rw [hT, ebeq_sound ht, ebeqs_sound he, ebeq_sound hr]
        simp [hf, hf', hd, program_sorts, is_type]
      · cases ht
    · cases h1
  | .Interp g tps ts u :: rest, h => by
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
    simp only [gtOkB, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨hd, h1⟩, h2⟩ := h
    rw [lookupInterpC_eq] at h1
    have ih := instances_ok_of_gtOkB (P := .Program fs cs ss is eqs x) (gt := gt)
      (insts := rest) (by simpa [gtOkB] using h2)
    simp only [instances_ok, ih, Bool.and_true]
    split at h1
    · rename_i f' us params pts r body hl
      simp only [hl]
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨hf, he⟩, hr⟩, ht⟩ := h1
      rw [type_of_eq _ _ _ _ _ _ gt _ body (Nat.lt_succ_self _)]
      split at ht
      · rename_i T hT
        rw [show ctxL [] = [] from rfl, hT, ebeq_sound ht, ebeqs_sound he, ebeq_sound hr]
        simp [hf, hd, program_sorts, is_type]
      · cases ht
    · cases h1

/-- The instances of the functions that the body `b` of a lambda calls, if `gtOkB` accepts them. -/
def lamGt (R : InputRead) (b : Expr) : List Inst :=
  let gt := (gtOf R.funs R.ctors R.sorts b).map tupInst
  if gtOkB R.program gt gt then gt else []

theorem lamGt_ok (R : InputRead) (b : Expr) : instances_ok R.program (lamGt R b) (lamGt R b) = true := by
  unfold lamGt
  dsimp only
  split
  · exact instances_ok_of_gtOkB (by assumption)
  · simp [instances_ok]

/-- The expression `e`, a lambda or lets around one, names no type parameter and only variables of
`Γ`, and it type checks at `T` without refinements, with the instances of the functions that it
calls (`lamGt`), where the variables of `Γ` have their types, erased, and its lambdas are of
`lamsPure`: its values in environments
of values of the same codes are then function values of `T` of the same code (`let_val`). -/
def lamWfB (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) : Bool :=
  lamClosedIn (Γ.map Prod.fst) [] e &&
    (match tcE R.ctors R.sorts (instL (lamGt R e)) []
        (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e with
    | some U => ebeq U (erase T)
    | none => false) &&
    lamsPure R.ctors R.sorts (instL (lamGt R e)) []
      (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) (.Lambda [] e)

end Inox.Joined
