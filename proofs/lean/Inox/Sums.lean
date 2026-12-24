/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Tidy
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# Encodings whose bags all give their keys positive multiplicities

`Sums` is `Tidy` at the types without refinements, where every bag counts, whatever its elements: at
each position of the type that holds a bag, also in the results of functions, the tree gives each of
its keys a positive multiplicity. The encodings of the functions that drop the keys of multiplicity 0
from the bags they give are of `Sums` at their types without refinements, and `Sums.tidy` gives that
they are then tidy at each type that erases to these.
-/

namespace Inox.Bags

open Inox.Semantics Inox.Encoded

mutual
/-- The type has no bags, also in the results of functions, at the positions that `Tidy` looks at. -/
def bagFree : Ty → Bool
  | .RefinementType _ t _ => bagFree t
  | .FunctionType _ u => bagFree u
  | .PiType _ u => bagFree u
  | .TupleType ts => bagFrees ts
  | .SigmaType ps u => bagFreePs ps && bagFree u
  | .BagType _ => false
  | .SetType A => bagFree A
  | .MapType A B => bagFree A && bagFree B
  | .ADTType _ ts => bagFrees ts
  | _ => true
def bagFrees : List Ty → Bool
  | [] => true
  | t :: ts => bagFree t && bagFrees ts
def bagFreePs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => bagFree t && bagFreePs ps
end

/-- The types of functions without refinements whose encodings drop the keys of multiplicity 0 from the bags they
give: those whose results are bags of elements at whose encoded type the signature has a function that does. -/
def dropsAt (N : Names) (S : Sig) : Ty → Bool
  | .FunctionType _ (.BagType A) => S.drop.isSome && S.dropTys (encTy N A)
  | _ => false

/-- The encodings of the encoded program `P` at a type without refinements whose bags, at the
positions that `Tidy` looks at, give each of their keys a positive multiplicity. -/
inductive Sums (O : Oracle) (P : Program) (N : Names) : Ty → Value → Prop
  | free {T : Ty} {v : Value} (h : bagFree T = true) : Sums O P N T v
  | bag {A : Ty} {tps : List Ty} {t : Value} (h : SumTree N t) : Sums O P N (.BagType A) (.ADTV N.wrap tps [t])
  | fn {ts : List Ty} {u : Ty} {f : Value}
      (h : ∀ qa, O.ConsistentC qa → ∀ vs n r, apply_with O qa P true n f vs = .Ok r → Sums O P N u r) :
      Sums O P N (.FunctionType ts u) f
  | tupleCons {t : Ty} {ts : List Ty} {v : Value} {vs : List Value} (h : Sums O P N t v)
      (hr : Sums O P N (.TupleType ts) (.TupleV vs)) (hl : vs.length = ts.length) :
      Sums O P N (.TupleType (t :: ts)) (.TupleV (v :: vs))

theorem bagFrees_append : ∀ (ts us : List Ty), bagFrees (ts ++ us) = (bagFrees ts && bagFrees us)
  | [], _ => by simp [bagFrees]
  | t :: ts, us => by simp only [List.cons_append, bagFrees, bagFrees_append ts us, Bool.and_assoc]

theorem erase_params_append_types (ps : List Param) (u : Ty) :
    append_types (erase_params ps) [erase u] = erase_params ps ++ [erase u] := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p; simp only [erase_params, append_types, ih, List.cons_append]

mutual
theorem tidyFree_of_bagFree : ∀ (T : Ty), bagFree (erase T) = true → tidyFree T = true
  | .RefinementType x u p, h => by
    simp only [erase] at h; simp only [tidyFree]; exact tidyFree_of_bagFree u h
  | .FunctionType ts u, h => by
    simp only [erase, bagFree] at h; simp only [tidyFree]; exact tidyFree_of_bagFree u h
  | .PiType ps u, h => by
    simp only [erase, bagFree] at h; simp only [tidyFree]; exact tidyFree_of_bagFree u h
  | .SigmaType ps u, h => by
    simp only [erase, bagFree, erase_params_append_types, bagFrees_append, bagFrees, Bool.and_true,
      Bool.and_eq_true] at h
    simp only [tidyFree, Bool.and_eq_true]
    exact ⟨tidyFreePs_of_bagFree ps h.1, tidyFree_of_bagFree u h.2⟩
  | .TupleType ts, h => by
    simp only [erase, bagFree] at h; simp only [tidyFree]; exact tidyFrees_of_bagFree ts h
  | .ADTType _ ts, h => by
    simp only [erase, bagFree] at h; simp only [tidyFree]; exact tidyFrees_of_bagFree ts h
  | .BagType A, h => by simp [erase, bagFree] at h
  | .SetType A, h => by
    simp only [erase, bagFree] at h; simp only [tidyFree]; exact tidyFree_of_bagFree A h
  | .MapType A B, h => by
    simp only [erase, bagFree, Bool.and_eq_true] at h
    simp only [tidyFree, Bool.and_eq_true]; exact ⟨tidyFree_of_bagFree A h.1, tidyFree_of_bagFree B h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => by
    simp [tidyFree]
theorem tidyFrees_of_bagFree : ∀ (ts : List Ty), bagFrees (erase_all ts) = true → tidyFrees ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [erase_all, bagFrees, Bool.and_eq_true] at h
    simp only [tidyFrees, Bool.and_eq_true]; exact ⟨tidyFree_of_bagFree t h.1, tidyFrees_of_bagFree ts h.2⟩
theorem tidyFreePs_of_bagFree : ∀ (ps : List Param), bagFrees (erase_params ps) = true → tidyFreePs ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [erase_params, bagFrees, Bool.and_eq_true] at h
    simp only [tidyFreePs, Bool.and_eq_true]; exact ⟨tidyFree_of_bagFree t h.1, tidyFreePs_of_bagFree ps h.2⟩
end

section
variable {O : Oracle} {P : Program} {N : Names}

/-- What holds of the types that erase to `t` that aren't refinements holds of those that are. -/
theorem tidy_of_core {v : Value} {t : Ty}
    (H : ∀ T, erase T = t → (∀ x u p, T ≠ .RefinementType x u p) → Tidy O P N T v) :
    ∀ T, erase T = t → Tidy O P N T v
  | .RefinementType x u p, e => .refine (tidy_of_core H u (by simpa only [erase] using e))
  | .IntegerType, e | .BooleanType, e | .UnitType, e | .CharType, e | .RealType, e | .StringType, e
  | .BVType _ _, e | .FPType _ _, e | .RoundingModeType, e | .TypeParameter _, e | .PropType, e
  | .TupleType _, e | .SetType _, e | .BagType _, e | .MapType _ _, e | .FunctionType _ _, e
  | .ADTType _ _, e | .PiType _ _, e | .SigmaType _ _, e => H _ e (by intros; simp)

/-- **The values of `Sums` at the erasure of a type are tidy at it.** -/
theorem Sums.tidy {t : Ty} {v : Value} (h : Sums O P N t v) : ∀ T, erase T = t → Tidy O P N T v := by
  induction h with
  | free hf => exact fun T e => .free (tidyFree_of_bagFree T (e ▸ hf))
  | @bag A tps t hs =>
    refine tidy_of_core fun T e hn => ?_
    cases T with
    | BagType _ => exact .bag hs
    | RefinementType x u p => exact absurd rfl (hn x u p)
    | _ => simp [erase] at e
  | @fn ts u f _ ih =>
    refine tidy_of_core fun T e hn => ?_
    cases T with
    | FunctionType ts' u' =>
      simp only [erase, Ty.FunctionType.injEq] at e
      exact .fn (fun qa hq vs n r hr => ih qa hq vs n r hr u' e.2)
    | «PiType» ps u' =>
      simp only [erase, Ty.FunctionType.injEq] at e
      exact .pi (fun qa hq vs n r hr => ih qa hq vs n r hr u' e.2)
    | RefinementType x u p => exact absurd rfl (hn x u p)
    | _ => simp [erase] at e
  | @tupleCons t ts v vs _ _ hl ih1 ih2 =>
    refine tidy_of_core fun T e hn => ?_
    cases T with
    | TupleType Ts =>
      cases Ts with
      | nil => simp [erase, erase_all] at e
      | cons T1 Ts =>
        simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at e
        exact .tupleCons (ih1 T1 e.1) (ih2 (.TupleType Ts) (by simp only [erase, e.2]))
    | SigmaType ps U =>
      simp only [erase, erase_params_append_types, Ty.TupleType.injEq] at e
      cases ps with
      | nil =>
        simp only [erase_params, List.nil_append, List.cons.injEq] at e
        obtain ⟨e1, rfl⟩ := e
        cases vs with
        | nil => exact .sigmaLast (ih1 U e1)
        | cons => simp at hl
      | cons p ps =>
        cases p with
        | Param x A =>
        simp only [erase_params, List.cons_append, List.cons.injEq] at e
        exact .sigmaCons (ih1 A e.1) (ih2 (.SigmaType ps U) (by
          simp only [erase, erase_params_append_types, e.2]))
    | RefinementType x u p => exact absurd rfl (hn x u p)
    | _ => simp [erase] at e

/-- **A closure whose body drops the keys of multiplicity 0 from a bag is of `Sums`** at a type of functions that
give bags, where the program interprets `walk` and `drop` only as `dropInterps` does. -/
theorem sums_drop_closure (hN : N.Distinct) {walk drop : Id} (hD : DropOnly N walk drop P) {ts : List Ty} {A : Ty}
    {ps : List Param} {tps : List Ty} {args : List Expr} {env : Env} :
    Sums O P N (.FunctionType ts (.BagType A)) (.ClosureV ps (.UninterpretedCall drop tps args) env) := by
  refine .fn fun qa _ vs n r hr => ?_
  rw [← Inox.Encoded.fapply_with] at hr
  cases env with
  | Env tys vars =>
  rw [fapplyA] at hr
  split at hr
  · cases hr
  split at hr
  · obtain ⟨tps', t', rfl, hs⟩ := drop_sums hN hD hr
    exact .bag hs
  · cases hr
  · cases hr

end

end Inox.Bags
