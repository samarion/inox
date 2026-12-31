/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.ModelCheck
import all Cpc.SmtEval

@[expose] public section

/-!
# Whether the constants of the blockers come before them

What `Coverage/SemMeant.lean` (`enablesMeant_of_check`) takes of the certificate, as a check of its
steps that `inox-solution --blockers` runs (`blockerMisses`).
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-- Whether the step is no `outside` step. -/
def notOutside : Step → Bool
  | .outside .. => false
  | _ => true

/-- **Whether the constants of the blockers come before them**: each constant of each blocker of an
`Enables` step of `r` is mentioned by a clause of `modelBase r`, or is the constant of a step of
`r.fresh` that is no `outside` step. -/
def blockerConstsB (r : TermSteps) : Bool :=
  r.fresh.all fun st => match st with
    | .enables _ bs => bs.all fun b => (addConsts [] (__eo_to_smt b)).all fun p =>
        (modelBase r).any (fun a => mentions p.1 p.2 (__eo_to_smt a)) ||
          r.fresh.any fun st' => notOutside st' && decide (__eo_to_smt st'.const = .UConst p.1 p.2)
    | _ => true

/-- The names of the constants of the blockers that `blockerConstsB` finds before none of them. -/
def blockerMisses (r : TermSteps) : List String :=
  (r.fresh.flatMap fun st => match st with
    | .enables _ bs => bs.flatMap fun b => (addConsts [] (__eo_to_smt b)).filterMap fun p =>
        if ((modelBase r).any (fun a => mentions p.1 p.2 (__eo_to_smt a)) ||
            r.fresh.any fun st' => notOutside st' && decide (__eo_to_smt st'.const = .UConst p.1 p.2)) then none
        else some (String.ofList (p.1.map Char.ofNat))
    | _ => []).eraseDups

end Inox.Rules
