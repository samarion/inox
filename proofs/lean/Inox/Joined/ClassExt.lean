/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassClo
public import Inox.Joined.ClassLower
public import Inox.Joined.LamTCongr
public import Inox.Joined.IbValues
public import Inox.Joined.PropCodes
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
# Classes of integers and Booleans

The class of an integer or a Boolean at its type holds only itself (`csame_ib_eq`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program} {br : ByResults}

/-- Members of a class at the integer or the Boolean type are the same. -/
theorem csame_ib_eq {U : Ty} (hU : intOrBool U = true) {a b : Value} (h : CSame O P U a b) :
    a = b :=
  csame_plain h (.inl (by
    have hv := tcv_valTy (csame_self h).1.tcv
    cases U <;> simp only [intOrBool, Bool.false_eq_true] at hU <;>
      cases a <;> simp [valTy, baseV] at hv <;> simp [Plain]))

end Inox.Joined
