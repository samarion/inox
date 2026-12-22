/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.CheckEquiv
import Inox.ScopedSubst
import Inox.Joined.ClassExt
import Inox.Joined.Read

/-!
# Lambdas under any type environment

A lambda of parameters of integers and Booleans whose body is in scope of some variables names no
type, so its closures over the same values are the same function value whatever types their
environments bind: they are equivalent (`ev_lam_tys`), function values of the same types
(`funPlain_tys`, `ibFun_tys`), and have one code (`chainCodeT_tys`).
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

/-- `FunPlain` of the closures of such a lambda doesn't depend on the types that they bind. -/
theorem funPlain_tys {O : Oracle} (hO : O.Sound) {R : InputRead} {Ts : List Ty} {U : Ty}
    {ps : List Param} {b : Expr} {X : List Id} (hpi : (param_types ps).all intOrBool = true)
    (hsc : Inox.Scoped.inScope (param_ids ps ++ X) b = true) {tys : List TypeBinding}
    (tys' : List TypeBinding) {vs : List Binding}
    (h : FunPlain O R (.FunctionType Ts U) (.ClosureV ps b (.Env tys vs))) :
    FunPlain O R (.FunctionType Ts U) (.ClosureV ps b (.Env tys' vs)) := by
  have hb := intOrBool_base (List.all_eq_true.mp hpi)
  obtain ⟨hA, ⟨ps0, b0, e0, he, hpe⟩, hr⟩ := h
  cases he
  refine ⟨?_, ⟨ps, b, _, rfl, ?_⟩, fun xs hxs qa hqa n r hap => hr xs hxs qa hqa n r ?_⟩
  · rw [← hA]
    exact Inox.QEquiv.admissible_ev hO.toSoundRest R.program _ (ev_lam_tys hpi hsc tys' tys vs)
  · simp only [env_types, Inox.Bridge.resolve_all_base hO _ hb] at hpe ⊢
    exact hpe
  · exact (Inox.Scoped.apply_with_scoped hO hsc (fun _ _ => rfl) xs r).1 hap

/-- `IbFun` of the closures of such a lambda doesn't depend on the types that they bind. -/
theorem ibFun_tys {O : Oracle} (hO : O.Sound) {P : Program} {As : List Ty} {U : Ty}
    {ps : List Param} {b : Expr} {X : List Id} (hpi : (param_types ps).all intOrBool = true)
    (hsc : Inox.Scoped.inScope (param_ids ps ++ X) b = true) {tys : List TypeBinding}
    (tys' : List TypeBinding) {vs : List Binding}
    (h : IbFun O P As U (.ClosureV ps b (.Env tys vs))) :
    IbFun O P As U (.ClosureV ps b (.Env tys' vs)) := by
  have hb := intOrBool_base (List.all_eq_true.mp hpi)
  obtain ⟨-, hp, hr⟩ := h
  refine ⟨⟨_, _, _, rfl⟩, ?_, fun xs hxs a ⟨n, ha⟩ => hr xs hxs a ⟨n, ?_⟩⟩
  · simpa only [Inox.Bridge.ptypes, env_types, Inox.Bridge.resolve_all_base hO _ hb] using hp
  · exact (Inox.Scoped.apply_scoped hO hsc (fun _ _ => rfl) xs a).1 ha

/-- The closures of such a lambda, of function values of integers and Booleans, have one code
whatever types they bind. -/
theorem chainCodeT_tys {O : Oracle} (hO : O.Sound) {P : Program} {As : List Ty} {U : Ty}
    (hAs : ∀ A ∈ As, intOrBool A = true) (hU : intOrBool U = true)
    {ps : List Param} {b : Expr} {X : List Id} (hpi : (param_types ps).all intOrBool = true)
    (hsc : Inox.Scoped.inScope (param_ids ps ++ X) b = true) (tys tys' : List TypeBinding)
    {vs : List Binding} (h : IbFun O P As U (.ClosureV ps b (.Env tys vs))) :
    chainCodeT O P (.FunctionType As U) (.ClosureV ps b (.Env tys vs)) =
      chainCodeT O P (.FunctionType As U) (.ClosureV ps b (.Env tys' vs)) :=
  chainCodeT_eq ((csame_ib_iff hO hAs hU h (ibFun_tys hO hpi hsc tys' h)).2 fun xs _ a =>
    ⟨fun ⟨n, ha⟩ => ⟨n, (Inox.Scoped.apply_scoped hO hsc (fun _ _ => rfl) xs a).1 ha⟩,
      fun ⟨n, ha⟩ => ⟨n, (Inox.Scoped.apply_scoped hO hsc (fun _ _ => rfl) xs a).2 ha⟩⟩)

end Inox.Joined
