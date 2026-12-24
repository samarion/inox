/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelMain
public import Inox.InputRelTypes
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelResp
import all Inox.InputRelExt
import all Inox.InputRelTypes
import all Inox.InputRelMain

@[expose] public section

/-!
# The oracle conditions of the read-back theorem, from soundness

The conditions of `readBack_truth_rel` on the oracle, for the relation `RB` of the read-back
input, where the program runs no code to compare values or check plain types: `RespR` where no
sort has an equality of its own (`respR_rb`), `ExtR` where moreover no functions are compared
extensionally (`extR_rb`), and `TypesR` on parameters whose checks run no code in the type bindings of
the environment (`typesROn_rb`), such as ground parameters in any environment
(`typesROn_rb_ground`), where the sorts are plain.
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.InputEval Inox.InputPrint

variable {N : Names} {c : Inox.Input.Ctx} {O : Oracle} {P : Program}
  (hP : GoodP (EvalOk4 (AB N c O P) O P (PB N c P) N c) P)
include hP

theorem respR_rb (hO : O.SoundRest) (hEq : ∀ c, sort_equality P c = none) :
    RespR (RB N c O P) O P (PB N c P) :=
  respR_of_noEq hO (progR_rb hP) hEq

theorem extR_rb (hO : O.Sound) (hF : ExtFree P) : ExtR (RB N c O P) O P (PB N c P) :=
  extR_of_extFree hO (progR_rb hP) hF

theorem typesROn_rb (hO : O.Sound) (hRs : O.Respects) (hEq : ∀ c, sort_equality P c = none)
    (hPl : PlainProg P) : TypesROn (RB N c O P) O P (PB N c P) TyOkParams :=
  typesROn_tyOk hO hRs (progR_rb hP) rb_refl hEq hPl

theorem typesROn_rb_ground (hO : O.Sound) (hRs : O.Respects)
    (hEq : ∀ c, sort_equality P c = none) (hPl : PlainProg P) :
    TypesROn (RB N c O P) O P (PB N c P) GroundParams :=
  typesROn_ground hO hRs (progR_rb hP) rb_refl hEq hPl

end Inox.InputNorm
