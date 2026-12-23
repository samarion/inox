/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AdmissibleIff
public import Inox.Joined.ChainCodes
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Evaluation keeps the values that the semantics admits

`KeepsAdmitted O P` holds of an oracle that admits every closure (`Oracle.TypingWF`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- An oracle that admits every closure admits those that type check. -/
theorem admitted_of_typingWF {O : Oracle} {P : Program} (hTW : O.TypingWF P) (T : Ty)
    (ps : List Param) (b : Expr) (e : Env)
    (h : admissible O P (O.lambdas P) T (.ClosureV ps b e) = true) :
    admitted O P T (.ClosureV ps b e) = true := by
  unfold admitted
  simp [h, hTW.admits]

/-- `KeepsAdmitted`, where the operations on collections keep their elements distinct, and evaluation
the closures that the semantics admits. -/
theorem keepsAdmitted_of_typingWF {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (hC : ∀ {O' : Oracle}, O'.SoundRest → CollsOk (.admitted O P) O' P)
    (hE : EvalAdmits (.admitted O P) P) : KeepsAdmitted O P :=
  have hD : DistinctEv O P := distinctEv_of_respecting hO.toSoundRest hTW.respecting
  have hAd := admitted_of_typingWF hTW
  have hc := askChecked_of_admits hD hAd
  have he := askEv_of_admits hD hAd
  { admitsCaptured hO.toSoundRest hc he with
    distinct := hD
    checked := hc
    admits := hE
    ev := he
    colls := hC hO.toSoundRest
    collsWith := fun _ => hC (Oracle.soundRest_withAnswers hO.toSoundRest _) }

end Inox.Joined
