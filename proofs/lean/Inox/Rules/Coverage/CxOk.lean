/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Check
import all Inox.Certify.Check
import all Inox.Certify.Cover
import all Inox.Rules.Arrange
import all Inox.Rules.CxVacuous
import all Inox.Reached.Check
import all Inox.FnEq

@[expose] public section

/-!
# The counterexamples of a certificate need no premise

`rulesCheck` asks that the counterexamples `r.skolems` are ones (`cxsOk`), but the checker runs it on the
steps of `choicesOf`, which keep only those that are shown to be ones (`keepOk`). So it holds of every
certificate, whatever Inox prints (`cxsOk_choicesOf`): the others are read as any constants, and nothing
that is accepted relies on them.
-/

namespace Inox.Certify

open Inox.Joined Inox.BagInput Inox.Bridge

/-- Whether a counterexample is one doesn't depend on which others there are. -/
theorem cxQueryB_skolems (r : TermSteps) (k : List (Eo.Term × Eo.Term × Eo.Term × Eo.Term))
    (s : Eo.Term × Eo.Term × Eo.Term × Eo.Term) :
    cxQueryB { r with skolems := k } s = cxQueryB r s := by
  have hD : dataOf { r with skolems := k } = dataOf r := rfl
  have hS : sigsR { r with skolems := k } = sigsR r := rfl
  have hA : appIds { r with skolems := k } = appIds r := rfl
  simp only [cxQueryB, Inox.Justified.cxVacB, cxAllB, Bridge.pathsOf, queryEv, plainQuery, hD, hS, hA]

theorem cxsOk_keepOk (r : TermSteps) : cxsOk (keepOk r) = true :=
  List.all_eq_true.mpr fun s hs => (cxQueryB_skolems r _ s).trans (List.mem_filter.mp hs).2

/-- **The counterexamples of a certificate need no premise**: the steps that the checker runs the rules on
keep only the counterexamples that are shown to be ones. -/
theorem cxsOk_choicesOf [ByResults] {R : InputRead} {r r' : TermSteps} {L : Link} (h : r' ∈ choicesOf R r L) :
    cxsOk r' = true := by
  obtain ⟨b, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨r1, -, rfl⟩ := List.mem_map.mp h
  exact cxsOk_keepOk _

end Inox.Certify
