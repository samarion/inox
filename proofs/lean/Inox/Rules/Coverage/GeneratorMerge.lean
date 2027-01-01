/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorInv
public import Inox.Rules.Coverage.GeneratorCone

@[expose] public section

/-!
# The merge of calls keeps the steps ranked

`mergeCalls` (the end of the `ite` case of `rec`) replaces the calls of a function in both branches by
one call, whose arguments and blocker it defines after the clauses of the branches.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Inox

variable {X : Ctx}

end Inox.Rules.Coverage.Gen
