/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.CheckEquiv
import Inox.ScopedSubst
import Inox.Joined.ClassExt
import Inox.Joined.Read

/-!
# Lambdas under any type environment

A lambda of parameters of integers and Booleans whose body is in scope of some variables names no
type, so its closures over the same values are the same function value whatever types their
environments bind: they are equivalent (`ev_lam_tys`).
-/

namespace Inox.Joined

variable [Inox.Bridge.FunTyping]

open Inox.Semantics

omit [Inox.Bridge.FunTyping] in
theorem plainTy_of_intOrBool {T : Ty} (h : intOrBool T = true) :
    Inox.TypeSubst.plainTy T = true := by
  cases T <;> simp_all [intOrBool, Inox.TypeSubst.plainTy]

omit [Inox.Bridge.FunTyping] in
theorem ev_lam_tys {ps : List Param} {b : Expr} {X : List Id}
    (hpi : (param_types ps).all intOrBool = true) (hsc : Inox.Scoped.inScope X b = true)
    (tys tys' : List TypeBinding) (vs : List Binding) :
    Inox.Equivalent.EV (.ClosureV ps b (.Env tys vs)) (.ClosureV ps b (.Env tys' vs)) :=
  Inox.TypeSubst.ev_tyfree_clo
    (Inox.TypeSubst.psubst_plain _ (List.all_eq_true.mpr fun T hT =>
      plainTy_of_intOrBool (List.all_eq_true.mp hpi T hT)))
    (Inox.TypeSubst.esubst_scoped _ _ b _ (Nat.lt_succ_self _) hsc) tys tys' vs

end Inox.Joined
