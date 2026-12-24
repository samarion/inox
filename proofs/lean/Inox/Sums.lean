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

/-- The results of the types of `dropsAt` are bags of elements that `keptAt` doesn't take. -/
theorem keptAt_of_dropsAt {N : Names} {S : Sig} {ts : List Ty} {A : Ty}
    (h : dropsAt N S (.FunctionType ts (.BagType A)) = true) : keptAt N S A = false := by
  simp only [dropsAt, Bool.and_eq_true] at h
  simp only [keptAt, h.2, Bool.not_true]

/-- The encodings of the encoded program `P` at a type without refinements whose bags, at the
positions that `Tidy` looks at, give each of their keys a positive multiplicity. -/
inductive Sums (O : Oracle) (P : Program) (N : Names) : Ty → Value → Prop
  | free {T : Ty} {v : Value} (h : bagFree T = true) : Sums O P N T v
  | bag {A : Ty} {tps : List Ty} {t : Value} (h : SumTree N t) (hk : ∀ k ∈ tkeys N t, Sums O P N A k) :
      Sums O P N (.BagType A) (.ADTV N.wrap tps [t])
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
theorem tidyFree_of_bagFree {ow : Ty → Bool} : ∀ (T : Ty), bagFree (erase T) = true → tidyFree ow T = true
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
theorem tidyFrees_of_bagFree {ow : Ty → Bool} : ∀ (ts : List Ty), bagFrees (erase_all ts) = true → tidyFrees ow ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [erase_all, bagFrees, Bool.and_eq_true] at h
    simp only [tidyFrees, Bool.and_eq_true]; exact ⟨tidyFree_of_bagFree t h.1, tidyFrees_of_bagFree ts h.2⟩
theorem tidyFreePs_of_bagFree {ow : Ty → Bool} : ∀ (ps : List Param), bagFrees (erase_params ps) = true → tidyFreePs ow ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [erase_params, bagFrees, Bool.and_eq_true] at h
    simp only [tidyFreePs, Bool.and_eq_true]; exact ⟨tidyFree_of_bagFree t h.1, tidyFreePs_of_bagFree ps h.2⟩
end

theorem tidyFrees_append {ow : Ty → Bool} : ∀ (ts us : List Ty),
    tidyFrees ow (ts ++ us) = (tidyFrees ow ts && tidyFrees ow us)
  | [], _ => by simp [tidyFrees]
  | t :: ts, us => by simp only [List.cons_append, tidyFrees, tidyFrees_append ts us, Bool.and_assoc]

mutual
/-- The types that erase a type without bags of refined elements, nor of elements that `ow` doesn't take, have none. -/
theorem tidyFree_erase {ow : Ty → Bool} : ∀ (T : Ty), tidyFree ow T = true → tidyFree ow (erase T) = true
  | .RefinementType _ u _, h => by simp only [tidyFree] at h; simp only [erase]; exact tidyFree_erase u h
  | .FunctionType ts u, h => by
    simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFree_erase u h
  | .PiType ps u, h => by
    simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFree_erase u h
  | .SigmaType ps u, h => by
    simp only [tidyFree, Bool.and_eq_true] at h
    simp only [erase, tidyFree, erase_params_append_types, tidyFrees_append, tidyFrees, Bool.and_true,
      Bool.and_eq_true]
    exact ⟨tidyFreePs_erase ps h.1, tidyFree_erase u h.2⟩
  | .TupleType ts, h => by simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFrees_erase ts h
  | .ADTType _ ts, h => by simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFrees_erase ts h
  | .BagType A, h => by
    simp only [tidyFree, Bool.and_eq_true] at h
    have e : erase A = A := Inox.Input.tyEq_eq h.1
    simp only [erase, tidyFree, Bool.and_eq_true]
    rw [e]; exact h
  | .SetType A, h => by simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFree_erase A h
  | .MapType A B, h => by
    simp only [tidyFree, Bool.and_eq_true] at h
    simp only [erase, tidyFree, Bool.and_eq_true]; exact ⟨tidyFree_erase A h.1, tidyFree_erase B h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => by
    simp [erase, tidyFree]
theorem tidyFrees_erase {ow : Ty → Bool} : ∀ (ts : List Ty), tidyFrees ow ts = true → tidyFrees ow (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tidyFrees, Bool.and_eq_true] at h
    simp only [erase_all, tidyFrees, Bool.and_eq_true]; exact ⟨tidyFree_erase t h.1, tidyFrees_erase ts h.2⟩
theorem tidyFreePs_erase {ow : Ty → Bool} : ∀ (ps : List Param), tidyFreePs ow ps = true →
    tidyFrees ow (erase_params ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [tidyFreePs, Bool.and_eq_true] at h
    simp only [erase_params, tidyFrees, Bool.and_eq_true]; exact ⟨tidyFree_erase t h.1, tidyFreePs_erase ps h.2⟩
end

mutual
/-- The types that the encoder leaves as they are have no bags. -/
theorem bagFree_of_enc {N : Names} : ∀ (t : Ty), encTy N t = t → bagFree t = true
  | .BagType _, h => by simp [encTy] at h
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [encTy, Ty.TupleType.injEq, Ty.ADTType.injEq, true_and] at h
    simp only [bagFree]; exact bagFrees_of_enc ts h
  | .SetType t, h => by
    simp only [encTy, Ty.SetType.injEq] at h
    simp only [bagFree]; exact bagFree_of_enc t h
  | .MapType a b, h => by
    simp only [encTy, Ty.MapType.injEq] at h
    simp only [bagFree, Bool.and_eq_true]; exact ⟨bagFree_of_enc a h.1, bagFree_of_enc b h.2⟩
  | .FunctionType _ u, h => by
    simp only [encTy, Ty.FunctionType.injEq] at h
    simp only [bagFree]; exact bagFree_of_enc u h.2
  | .RefinementType _ u _, h => by
    simp only [encTy, Ty.RefinementType.injEq, true_and, and_true] at h
    simp only [bagFree]; exact bagFree_of_enc u h
  | .PiType _ u, h => by
    simp only [encTy, Ty.PiType.injEq] at h
    simp only [bagFree]; exact bagFree_of_enc u h.2
  | .SigmaType ps u, h => by
    simp only [encTy, Ty.SigmaType.injEq] at h
    simp only [bagFree, Bool.and_eq_true]; exact ⟨bagFreePs_of_enc ps h.1, bagFree_of_enc u h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => by
    simp [bagFree]
theorem bagFrees_of_enc {N : Names} : ∀ (ts : List Ty), encTys N ts = ts → bagFrees ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [encTys, List.cons.injEq] at h
    simp only [bagFrees, Bool.and_eq_true]; exact ⟨bagFree_of_enc t h.1, bagFrees_of_enc ts h.2⟩
theorem bagFreePs_of_enc {N : Names} : ∀ (ps : List Param), encParams N ps = ps → bagFreePs ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [encParams, List.cons.injEq, Param.Param.injEq, true_and] at h
    simp only [bagFreePs, Bool.and_eq_true]; exact ⟨bagFree_of_enc t h.1, bagFreePs_of_enc ps h.2⟩
end

/-- The types without refinements that the encoder leaves as they are have only tidy values. -/
theorem tidyFree_of_enc {N : Names} {ow : Ty → Bool} {t : Ty} (he : erase t = t) (h : encTy N t = t) :
    tidyFree ow t = true :=
  tidyFree_of_bagFree t (by rw [he]; exact bagFree_of_enc t h)

section
variable {O : Oracle} {P : Program} {N : Names} {ow : Ty → Bool}

/-- What holds of the types that erase to `t` that aren't refinements holds of those that are. -/
theorem tidy_of_core {v : Value} {t : Ty}
    (H : ∀ T, erase T = t → (∀ x u p, T ≠ .RefinementType x u p) → Tidy O P N ow T v) :
    ∀ T, erase T = t → Tidy O P N ow T v
  | .RefinementType x u p, e => .refine (tidy_of_core H u (by simpa only [erase] using e))
  | .IntegerType, e | .BooleanType, e | .UnitType, e | .CharType, e | .RealType, e | .StringType, e
  | .BVType _ _, e | .FPType _ _, e | .RoundingModeType, e | .TypeParameter _, e | .PropType, e
  | .TupleType _, e | .SetType _, e | .BagType _, e | .MapType _ _, e | .FunctionType _ _, e
  | .ADTType _ _, e | .PiType _ _, e | .SigmaType _ _, e => H _ e (by intros; simp)

/-- **The values of `Sums` at the erasure of a type are tidy at it.** -/
theorem Sums.tidy {t : Ty} {v : Value} (h : Sums O P N t v) : ∀ T, erase T = t → Tidy O P N ow T v := by
  induction h with
  | free hf => exact fun T e => .free (tidyFree_of_bagFree T (e ▸ hf))
  | @bag A tps t hs _ ih =>
    refine tidy_of_core fun T e hn => ?_
    cases T with
    | BagType A' =>
      simp only [erase, Ty.BagType.injEq] at e
      exact .bag hs fun k hk => ih k hk A' e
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

/-- **The tidy values at a type are tidy at its erasure.** -/
theorem _root_.Inox.Encoded.Tidy.erase {T : Ty} {v : Value} (h : Tidy O P N ow T v) : Tidy O P N ow (erase T) v := by
  induction h with
  | free h => exact .free (tidyFree_erase _ h)
  | bag h _ ih => exact .bag h ih
  | refine _ ih => simpa only [Inox.Semantics.erase] using ih
  | fn _ ih => exact .fn ih
  | pi _ ih => exact .fn ih
  | tupleCons _ _ ih ihr => exact .tupleCons ih (by simpa only [Inox.Semantics.erase] using ihr)
  | sigmaLast _ ih =>
    simp only [Inox.Semantics.erase, erase_params, append_types]
    exact .tupleCons ih (.free rfl)
  | sigmaCons _ _ ih ihr =>
    simp only [Inox.Semantics.erase, erase_params_append_types, erase_params] at ihr ⊢
    rw [← erase_params_append_types] at ihr
    exact .tupleCons ih ihr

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
