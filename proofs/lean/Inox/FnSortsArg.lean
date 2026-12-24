/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnTyAdmits
public import Inox.DataResults
public import Inox.SortClosDet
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
# The types of functions in the types of functions

The types of functions in a type of `FnsTy`, with the derivations of their types (`Owns`), from which `fnTy_alike`,
`fnTy_det`, `fnTy_back` and `fnTy_admits` get what they need of the functions of these types.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing Inox.Local

section
/-- The types of `G` that are of `FnsTy` with the sorts `Y`, without refinements, and of kinds whose arguments have no
functions but in types of functions: those whose derivations the types of functions in a type of `FnsTy` carry. -/
def Owns (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (ok : Ty → Prop) (G : Ty → Kind → Prop)
    (Y : Bool → Id → List Ty → Kind → Prop) (A : Id → Bool) (t : Ty) (k : Kind) : Prop :=
  G t k ∧ FnsTy S N Te ok G Y t k ∧ erase t = t ∧ argFo A k = true

/-- The types of functions in a type of `FnsTy` are of `Owns`. -/
theorem FnsTyAt.owns {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {ok : Ty → Prop} {G : Ty → Kind → Prop}
    {Y : Bool → Id → List Ty → Kind → Prop} {A : Id → Bool} {b : Bool} {t : Ty} {k : Kind}
    (h : FnsTyAt S N Te ok G Y b t k)
    (ht : erase t = t) (hk : argFo A k = true) : FnsTyAt S N Te ok (Owns S N Te ok G Y A) Y b t k := by
  induction h with
  | base h ho => exact .base h ho
  | sort h hb => exact .sort h hb
  | @fn b ts u ks k hg hc hts hu iht ihu =>
    have ht0 := ht
    have hk0 := hk
    simp only [erase, Ty.FunctionType.injEq] at ht
    simp only [argFo, Bool.and_eq_true] at hk
    exact .fn ⟨hg, .fn hg hc hts hu, ht0, hk0⟩ hc
      (iht (by simp only [erase, ht.1]) (by simp only [argFo]; exact hk.1)) (ihu ht.2 hk.2)
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    simp only [argFo, argFos, Bool.and_eq_true] at hk
    exact .tupleCons (ih ht.1 hk.1) (ihr (by simp only [erase, ht.2]) (by simp only [argFo]; exact hk.2))

end

end Inox.Encoded
