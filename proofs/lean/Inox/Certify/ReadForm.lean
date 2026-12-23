/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.QuotTypes
import Inox.Quotient.ReadCallsSound

/-!
# The inputs that select representations directly

The solver's assumption of quotients is of the reads by read functions (`QuotientAssumption`). An
input that selects a representation in place, as in `(a (rep q))`, is checked as the one where these
selections are calls of read functions (`InputRead.readForm`), which has all its solutions
(`readForm_solution`). `InputRead.QuotientsAssumed` is the assumption of this form of the input.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge
open Inox.Quotient (HasQuotients ReadNames rwE rwInterp freshRead readNamesOk rdInputOk readCalls_ctors
  readCalls_solution)

/-- The representations of the quotients of the input: the fields of the constructors of the sorts with
an equality. -/
def InputRead.repSels (R : InputRead) : List Id :=
  (R.ctors.filterMap fun
    | .Constructor _ s [.Param sel _] =>
      if R.sorts.any (fun | .Sort s' _ _ eq => s' == s && eq.isSome) then some sel else none
    | _ => none).eraseDups

/-- The names of the read functions of the quotients of the input. -/
def InputRead.selNames (R : InputRead) : ReadNames :=
  R.repSels.map fun sel => (sel, freshRead R.funs sel)

/-- Whether the input selects a representation outside of a read function. -/
def InputRead.selects (R : InputRead) : Bool :=
  let N := R.selNames
  let sel e := !Inox.Lowered.exprEq 1000 (rwE N e) e
  R.query.any sel ||
    R.funs.any fun f => !readsQuot R.sorts f && match f with | .FunDef _ _ _ _ _ b => sel b

/-- The input `R` where the selections of representations are calls of read functions, if it has some
and is in the fragment where these keep its solutions. -/
def InputRead.readForm (R : InputRead) : InputRead :=
  if R.selects && readNamesOk R R.selNames && rdInputOk R then R.readCalls R.selNames else R

theorem readForm_solution {O : Oracle} {R : InputRead} {vs : List Value} (hO : O.Sound)
    (hS : InputSolution O R vs) : InputSolution O R.readForm vs := by
  unfold InputRead.readForm
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    exact readCalls_solution hO h.1.2 h.2 hS
  · exact hS

theorem readForm_interps (R : InputRead) (is : List Interpretation) :
    ∃ is', ({ R with interps := is } : InputRead).readForm = { R.readForm with interps := is' } := by
  have hc : (({ R with interps := is } : InputRead).selects && readNamesOk { R with interps := is }
      ({ R with interps := is } : InputRead).selNames && rdInputOk { R with interps := is }) =
      (R.selects && readNamesOk R R.selNames && rdInputOk R) := rfl
  unfold InputRead.readForm
  rw [hc]
  split
  · exact ⟨is.map (rwInterp R.selNames), rfl⟩
  · exact ⟨is, rfl⟩

/-- An input has quotients where its form with read functions has some. -/
theorem hasQuotients_readForm {R : InputRead} (h : HasQuotients R.readForm.program) :
    HasQuotients R.program := by
  unfold InputRead.readForm at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨c, f, h⟩ := h
    refine ⟨c, f, ?_⟩
    simp only [InputRead.program, sort_equality, readCalls_ctors hc.2] at h ⊢
    exact h
  · exact h

/-- What the solver assumes of the quotients of the input `R`, if it has some: of its reads by read
functions, and of its selections of representations as if they were such reads. -/
def InputRead.QuotientsAssumed (O : Oracle) (R : InputRead) : Prop :=
  HasQuotients R.program → R.readForm.QuotientsOk O

/-- An input whose sorts have no equality of their own has no quotients. -/
theorem quotientsAssumed_of_none {O : Oracle} {R : InputRead}
    (h : ∀ c, sort_equality R.program c = none) : R.QuotientsAssumed O :=
  fun ⟨c, f, hc⟩ => by rw [h c] at hc; cases hc

/-- The function values of the values `vs` of the variables of the input `R` are congruent, if it has
quotients: they take equivalent arguments to equivalent results. The solver only looks for such values.
It says nothing of an input that has no quotients or no variables of functions. -/
def InputRead.CongruentValues (O : Oracle) (R : InputRead) (vs : List Value) : Prop :=
  HasQuotients R.program → ∀ v ∈ vs, R.readForm.Congruent O v

/-- An input without quotients satisfies it. -/
theorem congruentValues_of_none {O : Oracle} {R : InputRead}
    (h : ∀ c, sort_equality R.program c = none) (vs : List Value) : R.CongruentValues O vs :=
  fun ⟨c, f, hc⟩ => by rw [h c] at hc; cases hc

/-- The congruence of the values doesn't depend on the kinds of the functions that the input is read with. -/
theorem congruentValues_kinds {O : Oracle} {R : InputRead} {sigs reading} {vs : List Value}
    (h : R.CongruentValues O vs) :
    ({ R with sigs := sigs, reading := reading } : InputRead).CongruentValues O vs := by
  intro hq v hv
  have h := h hq v hv
  have hc : (({ R with sigs := sigs, reading := reading } : InputRead).selects &&
      readNamesOk { R with sigs := sigs, reading := reading }
        ({ R with sigs := sigs, reading := reading } : InputRead).selNames &&
      rdInputOk { R with sigs := sigs, reading := reading }) =
      (R.selects && readNamesOk R R.selNames && rdInputOk R) := rfl
  unfold InputRead.readForm at h ⊢
  rw [hc]
  split
  · next h' => rw [ite_eq_left h'] at h; exact h
  · next h' => rw [ite_eq_right h'] at h; exact h

/-- The assumption doesn't depend on the kinds of the functions that the input is read with. -/
theorem quotientsAssumed_kinds {O : Oracle} {R : InputRead} {sigs reading}
    (h : R.QuotientsAssumed O) :
    ({ R with sigs := sigs, reading := reading } : InputRead).QuotientsAssumed O := by
  intro hq
  have h := h hq
  have hc : (({ R with sigs := sigs, reading := reading } : InputRead).selects &&
      readNamesOk { R with sigs := sigs, reading := reading }
        ({ R with sigs := sigs, reading := reading } : InputRead).selNames &&
      rdInputOk { R with sigs := sigs, reading := reading }) =
      (R.selects && readNamesOk R R.selNames && rdInputOk R) := rfl
  unfold InputRead.readForm at h ⊢
  rw [hc]
  split
  · next h' => rw [ite_eq_left h'] at h; exact ⟨h.quots, h.lams, h.builts⟩
  · next h' => rw [ite_eq_right h'] at h; exact ⟨h.quots, h.lams, h.builts⟩

end Inox.Joined
