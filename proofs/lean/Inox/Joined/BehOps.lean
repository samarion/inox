/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HelperBnd
import all Inox.Semantics

@[expose] public section

/-!
# The operations on sets, bags and maps keep Howe's closure

Given an oracle that compares related values alike (`HResp`), the operations of the evaluator on
sets, bags and maps give eventually related results on related arguments.
-/

namespace Inox.Joined
open Inox.Semantics
open Inox.Equivalent (RR scalar)

/-- The oracle's assumptions have the same truth in environments related by Howe's closure. -/
structure HRespB (O : Oracle) (P : Program) : Prop where
  assumption_holds : ∀ tys vs ws e, HE O P vs ws →
    O.assumption_holds P (.Env tys vs) e = O.assumption_holds P (.Env tys ws) e
  assumption_fails : ∀ tys vs ws e, HE O P vs ws →
    O.assumption_fails P (.Env tys vs) e = O.assumption_fails P (.Env tys ws) e

/-- The oracle answers alike at fuel `n` on values related by Howe's closure: the comparisons of
values give eventually the same answers, and map lookups eventually related values. -/
structure HRespN (O : Oracle) (P : Program) (n : Int) : Prop extends HRespB O P where
  value_eq : ∀ a a' b b', HV O P a a' → HV O P b b' →
    ER2 Eq (O.value_eq P n a b) (fun m => O.value_eq P m a' b')
  set_contains : ∀ xs ys v w, HL O P xs ys → HV O P v w →
    ER2 Eq (O.set_contains P n xs v) (fun m => O.set_contains P m ys w)
  subset : ∀ xs xs' ys ys', HL O P xs xs' → HL O P ys ys' →
    ER2 Eq (O.subset P n xs ys) (fun m => O.subset P m xs' ys')
  bag_get : ∀ xs ys v w, HB O P xs ys → HV O P v w →
    ER2 Eq (O.bag_get P n xs v) (fun m => O.bag_get P m ys w)
  map_get : ∀ xs ys k k' d d', HM O P xs ys → HV O P k k' → HV O P d d' →
    ER2 (HV O P) (O.map_get P n xs k d) (fun m => O.map_get P m ys k' d')

variable {O : Oracle} {P : Program} {n : Int} (hR : HRespN O P n)

theorem er2_eq_bnd {α γ δ : Type} {R : γ → δ → Prop} {r : Result α} {G : Int → Result α}
    {K : α → Result γ} {K' : Int → α → Result δ} (h : ER2 Eq r G)
    (k : ∀ x, ER2 R (K x) (fun m => K' m x)) :
    ER2 R (bnd r K) (fun m => bnd (G m) (K' m)) :=
  er2_bnd h fun x y hxy => by subst hxy; exact k x

include hR

omit hR

section
variable {gd : Bool} {e1 e2 : Env} {a : Expr}

end

end Inox.Joined
