/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Steps
public import Inox.Rules.Equality
public import Inox.ClassCodes
public import Inox.FEquivalent
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Function values with the same code apply alike, for the coding by classes

With the coding of function values by the classes of equivalent values (`FunCodes.classes`), two
function values of a type with the same code are closures of one class, and `fapply` gives
results of one class to them, at the same fuel (`Inox.FEquivalent.fapply_same`), which are the
same value of Logos (`AppInj`), where the graph answers equivalent arguments with equivalent results and the oracle
decides equivalent questions alike (`FRespects`).
-/

set_option linter.unusedVariables false

namespace Inox.Rules

open Inox.Semantics
open Inox.Bridge
open Inox.FEquivalent
open Inox.Model

variable [FunTyping]

section
variable [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data}

variable (G O P D) in
/-- Function values of the type of the first parameter of the dispatcher `s` that have the same
code have the same results: where one gives a value at a list of arguments with some fuel, the
other gives, with some fuel, a value that is the same value of Logos. The coding tells apart the
function values that applying them tells apart. For the coding by classes of equivalent closures
the two values are equivalent, not equal, which is why only their codes are the same. -/
def AppInj (s : Sig) : Prop :=
  ∀ T f g, s.params.head?.map Prod.snd = some T → HasV D f T → HasV D g T →
    trV D f = trV D g → ∀ vs a, (∃ n, fapply G O P n f vs = .Ok a) →
      ∃ n a', fapply G O P n g vs = .Ok a' ∧ trV D a' = trV D a

end

/-- **AppInj, for the coding by classes.** Function values with the same code have results that
are the same values of Logos. -/
theorem appInj_classes {G : Graph} [G.Unfolds] {O : Oracle} {P : Program} {D : List Data}
    (h : FRespects G O P) (s : Sig) : @AppInj _ FunCodes.classes G O P D s := by
  intro T f g _ hf hg htr vs a ⟨n, hn⟩
  cases f
  case ClosureV ps b env =>
    cases T <;> try (simp [HasV] at hf; done)
    cases g <;> try (simp [HasV] at hg; done)
    simp only [trV, Smtm.SmtValue.Numeral.injEq] at htr
    obtain ⟨a', ha', hs⟩ := (fapply_same h (funCode_eq_iff.1 htr)).1 n vs a hn
    exact ⟨n, a', ha', (trV_same D hs).symm⟩
  all_goals (simp [fapplyA, Graph.Unfolds.app] at hn)

end Inox.Rules
