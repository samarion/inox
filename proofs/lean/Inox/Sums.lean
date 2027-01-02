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


/-- The results of the types of `dropsAt` are bags of elements that `keptAt` doesn't take. -/
theorem keptAt_of_dropsAt {N : Names} {S : Sig} {ts : List Ty} {A : Ty}
    (h : dropsAt N S (.FunctionType ts (.BagType A)) = true) : keptAt N S false A = false := by
  simp only [dropsAt, Bool.and_eq_true] at h
  simp only [keptAt, h.1.2, Bool.not_true]

/-- The encodings of the encoded program `P` at a type without refinements whose bags, at the
positions that `Tidy` looks at, give each of their keys a positive multiplicity. -/
inductive Sums (O : Oracle) (P : Program) (N : Names) : Ty → Value → Prop
  | free {T : Ty} {v : Value} (h : bagFree T = true) : Sums O P N T v
  | bag {A : Ty} {tps : List Ty} {t : Value} (h : SumTree N t) (hk : ∀ k ∈ tkeys N t, WSum N (encTy N A) k) :
      Sums O P N (.BagType A) (.ADTV N.wrap tps [t])
  | fn {ts : List Ty} {u : Ty} {f : Value}
      (h : ∀ qa, O.ConsistentC qa → ∀ vs n r, apply_with O qa P true n f vs = .Ok r → Sums O P N u r) :
      Sums O P N (.FunctionType ts u) f
  | tupleCons {t : Ty} {ts : List Ty} {v : Value} {vs : List Value} (h : Sums O P N t v)
      (hr : Sums O P N (.TupleType ts) (.TupleV vs)) (hl : vs.length = ts.length) :
      Sums O P N (.TupleType (t :: ts)) (.TupleV (v :: vs))
  | adt {s : Id} {ts : List Ty} {v : Value} (hts : bagFrees ts = true)
      (h : ∀ c tps vs, v = .ADTV c tps vs → FieldSums P N s tps c vs) : Sums O P N (.ADTType s ts) v

theorem bagFrees_append : ∀ (ts us : List Ty), bagFrees (ts ++ us) = (bagFrees ts && bagFrees us)
  | [], _ => by simp [bagFrees]
  | t :: ts, us => by simp only [List.cons_append, bagFrees, bagFrees_append ts us, Bool.and_assoc]

theorem erase_params_append_types (ps : List Param) (u : Ty) :
    append_types (erase_params ps) [erase u] = erase_params ps ++ [erase u] := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p; simp only [erase_params, append_types, ih, List.cons_append]

mutual
theorem tidyFree_of_bagFree {ow : Bool → Ty → Bool} : ∀ (T : Ty), bagFree (erase T) = true → tidyFree ow T = true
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
  | .ADTType _ _, h => by simp [erase, bagFree] at h
  | .BagType A, h => by simp [erase, bagFree] at h
  | .SetType A, h => by
    simp only [erase, bagFree] at h; simp only [tidyFree]; exact tidyFree_of_bagFree A h
  | .MapType A B, h => by
    simp only [erase, bagFree, Bool.and_eq_true] at h
    simp only [tidyFree, Bool.and_eq_true]; exact ⟨tidyFree_of_bagFree A h.1, tidyFree_of_bagFree B h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => by
    simp [tidyFree]
theorem tidyFrees_of_bagFree {ow : Bool → Ty → Bool} : ∀ (ts : List Ty), bagFrees (erase_all ts) = true → tidyFrees ow ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [erase_all, bagFrees, Bool.and_eq_true] at h
    simp only [tidyFrees, Bool.and_eq_true]; exact ⟨tidyFree_of_bagFree t h.1, tidyFrees_of_bagFree ts h.2⟩
theorem tidyFreePs_of_bagFree {ow : Bool → Ty → Bool} : ∀ (ps : List Param), bagFrees (erase_params ps) = true → tidyFreePs ow ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [erase_params, bagFrees, Bool.and_eq_true] at h
    simp only [tidyFreePs, Bool.and_eq_true]; exact ⟨tidyFree_of_bagFree t h.1, tidyFreePs_of_bagFree ps h.2⟩
end

theorem tidyFrees_append {ow : Bool → Ty → Bool} : ∀ (ts us : List Ty),
    tidyFrees ow (ts ++ us) = (tidyFrees ow ts && tidyFrees ow us)
  | [], _ => by simp [tidyFrees]
  | t :: ts, us => by simp only [List.cons_append, tidyFrees, tidyFrees_append ts us, Bool.and_assoc]

mutual
/-- The types that erase a type without bags of refined elements, nor of elements that `ow` doesn't take, have none. -/
theorem tidyFree_erase {ow : Bool → Ty → Bool} (hw : ∀ T, erase T = T → ow true T = true) : ∀ (T : Ty), tidyFree ow T = true → tidyFree ow (erase T) = true
  | .RefinementType _ u _, h => by simp only [tidyFree] at h; simp only [erase]; exact tidyFree_erase hw u h
  | .FunctionType ts u, h => by
    simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFree_erase hw u h
  | .PiType ps u, h => by
    simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFree_erase hw u h
  | .SigmaType ps u, h => by
    simp only [tidyFree, Bool.and_eq_true] at h
    simp only [erase, tidyFree, erase_params_append_types, tidyFrees_append, tidyFrees, Bool.and_true,
      Bool.and_eq_true]
    exact ⟨tidyFreePs_erase hw ps h.1, tidyFree_erase hw u h.2⟩
  | .TupleType ts, h => by simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFrees_erase hw ts h
  | .ADTType s ts, h => by
    simp only [tidyFree, Bool.and_eq_true] at h
    simp only [erase, tidyFree, Bool.and_eq_true]
    exact ⟨tidyFrees_erase hw ts h.1, hw _ (by simp only [erase, erase_all_erase_all])⟩
  | .BagType A, h => by
    simp only [tidyFree, Bool.and_eq_true] at h
    have e : erase A = A := Inox.Input.tyEq_eq h.1
    simp only [erase, tidyFree, Bool.and_eq_true]
    rw [e]; exact h
  | .SetType A, h => by simp only [tidyFree] at h; simp only [erase, tidyFree]; exact tidyFree_erase hw A h
  | .MapType A B, h => by
    simp only [tidyFree, Bool.and_eq_true] at h
    simp only [erase, tidyFree, Bool.and_eq_true]; exact ⟨tidyFree_erase hw A h.1, tidyFree_erase hw B h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .PropType, _ => by
    simp [erase, tidyFree]
theorem tidyFrees_erase {ow : Bool → Ty → Bool} (hw : ∀ T, erase T = T → ow true T = true) : ∀ (ts : List Ty), tidyFrees ow ts = true → tidyFrees ow (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tidyFrees, Bool.and_eq_true] at h
    simp only [erase_all, tidyFrees, Bool.and_eq_true]; exact ⟨tidyFree_erase hw t h.1, tidyFrees_erase hw ts h.2⟩
theorem tidyFreePs_erase {ow : Bool → Ty → Bool} (hw : ∀ T, erase T = T → ow true T = true) : ∀ (ps : List Param), tidyFreePs ow ps = true →
    tidyFrees ow (erase_params ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [tidyFreePs, Bool.and_eq_true] at h
    simp only [erase_params, tidyFrees, Bool.and_eq_true]; exact ⟨tidyFree_erase hw t h.1, tidyFreePs_erase hw ps h.2⟩
end

mutual
/-- The types without refinements that the encoder leaves as they are have only tidy values, where `ow` takes the
datatypes without refinements. -/
theorem tidyFree_of_enc {N : Names} {ow : Bool → Ty → Bool} (hw : ∀ T, erase T = T → ow true T = true) :
    ∀ (t : Ty), erase t = t → encTy N t = t → tidyFree ow t = true
  | .RefinementType x u p, h, _ => absurd h (by simp only [erase]; exact erase_ne_ref u x u p)
  | .FunctionType ts u, h, h' => by
    simp only [erase, Ty.FunctionType.injEq] at h
    simp only [encTy, Ty.FunctionType.injEq] at h'
    simp only [tidyFree]; exact tidyFree_of_enc hw u h.2 h'.2
  | .PiType _ _, h, _ => by simp [erase] at h
  | .SigmaType _ _, h, _ => by simp [erase] at h
  | .TupleType ts, h, h' => by
    simp only [erase, Ty.TupleType.injEq] at h
    simp only [encTy, Ty.TupleType.injEq] at h'
    simp only [tidyFree]; exact tidyFrees_of_enc hw ts h h'
  | .ADTType s ts, h, h' => by
    simp only [erase, Ty.ADTType.injEq, true_and] at h
    simp only [encTy, Ty.ADTType.injEq, true_and] at h'
    simp only [tidyFree, Bool.and_eq_true]
    exact ⟨tidyFrees_of_enc hw ts h h', hw _ (by simp only [erase, h])⟩
  | .BagType _, _, h' => by simp [encTy] at h'
  | .SetType A, h, h' => by
    simp only [erase, Ty.SetType.injEq] at h
    simp only [encTy, Ty.SetType.injEq] at h'
    simp only [tidyFree]; exact tidyFree_of_enc hw A h h'
  | .MapType A B, h, h' => by
    simp only [erase, Ty.MapType.injEq] at h
    simp only [encTy, Ty.MapType.injEq] at h'
    simp only [tidyFree, Bool.and_eq_true]
    exact ⟨tidyFree_of_enc hw A h.1 h'.1, tidyFree_of_enc hw B h.2 h'.2⟩
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ | .TypeParameter _, _, _
  | .PropType, _, _ => by simp [tidyFree]
theorem tidyFrees_of_enc {N : Names} {ow : Bool → Ty → Bool} (hw : ∀ T, erase T = T → ow true T = true) :
    ∀ (ts : List Ty), erase_all ts = ts → encTys N ts = ts → tidyFrees ow ts = true
  | [], _, _ => rfl
  | t :: ts, h, h' => by
    simp only [erase_all, List.cons.injEq] at h
    simp only [encTys, List.cons.injEq] at h'
    simp only [tidyFrees, Bool.and_eq_true]; exact ⟨tidyFree_of_enc hw t h.1 h'.1, tidyFrees_of_enc hw ts h.2 h'.2⟩
end

/-- `keptAt` takes the datatypes without refinements. -/
theorem keptAt_erased {N : Names} {S : Sig} {T : Ty} (h : erase T = T) : keptAt N S true T = true := by
  simp only [keptAt, h, Inox.Input.tyEq, tyBeq_refl, Bool.true_or]

section
variable {O : Oracle} {P : Program} {N : Names} {ow : Bool → Ty → Bool}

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
  | @bag A tps t hs hk =>
    refine tidy_of_core fun T e hn => ?_
    cases T with
    | BagType A' =>
      simp only [erase, Ty.BagType.injEq] at e
      exact .bag hs fun k hk' => (wsum_erase N _ k).1 (by rw [erase_enc, e]; exact hk k hk')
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
  | @adt s ts v hts h =>
    refine tidy_of_core fun T e hn => ?_
    cases T with
    | ADTType s' ts' =>
      simp only [erase, Ty.ADTType.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact .adt (tidyFrees_of_bagFree ts' hts) h
    | RefinementType x u p => exact absurd rfl (hn x u p)
    | _ => simp [erase] at e

/-- **The tidy values at a type are tidy at its erasure.** -/
theorem _root_.Inox.Encoded.Tidy.erase (hw : ∀ T, erase T = T → ow true T = true) {T : Ty} {v : Value}
    (h : Tidy O P N ow T v) : Tidy O P N ow (erase T) v := by
  induction h with
  | free h => exact .free (tidyFree_erase hw _ h)
  | adt hts h => exact .adt (tidyFrees_erase hw _ hts) h
  | bag h hk => exact .bag h fun k hk' => by rw [← erase_enc]; exact (wsum_erase N _ k).2 (hk k hk')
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

theorem erase_ne_refinement : ∀ (X : Ty) {x : Id} {Z : Ty} {p : Expr}, erase X ≠ .RefinementType x Z p
  | .RefinementType _ X _, _, _, _ => by simp only [erase]; exact erase_ne_refinement X
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _ | .RealType, _, _, _
  | .StringType, _, _, _ | .BVType _ _, _, _, _ | .FPType _ _, _, _, _ | .RoundingModeType, _, _, _
  | .TypeParameter _, _, _, _ | .PropType, _, _, _ | .TupleType _, _, _, _ | .SetType _, _, _, _
  | .BagType _, _, _, _ | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _ | .ADTType _ _, _, _, _
  | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ => by simp [erase]

/-- The values of `DeepSum` at a type of `D` without refinements, where `D` takes the types of the elements of the
encoder's bags that it takes, wrap trees whose keys are of `WSum`. -/
theorem deepSum_wsum {D : Ty → Bool} (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true)
    (hres : ∀ T, D T = true → erase T = T) :
    ∀ (T : Ty) {r : Value}, D T = true → DeepSum N D T r →
      ∃ tps t, r = .ADTV N.wrap tps [t] ∧ SumTree N t ∧ ∀ k ∈ tkeys N t, WSum N T k
  | .ADTType s [Y], r, hT, ⟨tps, t, e, hs, hk⟩ => by
    refine ⟨tps, t, e, hs, fun k hk' => ?_⟩
    simp only [WSum]
    rintro rfl
    have hY := hcl Y hT
    exact deepSum_wsum hcl hres Y hY (hk ⟨rfl, hY⟩ k hk')
  | .RefinementType x X p, _, hT, _ => absurd (hres _ hT) (erase_ne_refinement X)
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h | .RealType, _, _, h
  | .StringType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h | .RoundingModeType, _, _, h
  | .TypeParameter _, _, _, h | .PropType, _, _, h | .TupleType _, _, _, h | .SetType _, _, _, h
  | .BagType _, _, _, h | .MapType _ _, _, _, h | .FunctionType _ _, _, _, h | .ADTType _ [], _, _, h
  | .ADTType _ (_ :: _ :: _), _, _, h | .PiType _ _, _, _, h | .SigmaType _ _, _, _, h => by
    obtain ⟨tps, t, e, hs⟩ := h
    exact ⟨tps, t, e, hs, fun _ _ => by simp [WSum]⟩

/-- **A closure whose body drops the keys of multiplicity 0 from a bag is of `Sums`** at a type of functions that
give bags of elements `A` whose encoding `D` takes, where the body drops them at that encoding and the program
interprets `walk` and `drop` only as `dropInterps` does at the types of `D`, which are closed and take the types of
the elements of the encoder's bags that they take. -/
theorem sums_drop_closure (hO : O.Sound) (hN : N.Distinct) {walk drop : Id} {D : Ty → Bool}
    (hD : DropOnly N walk drop D P) (hres : ∀ T, D T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true) {ts : List Ty} {A : Ty} (hA : D (encTy N A) = true)
    {ps : List Param} {args : List Expr} {env : Env} :
    Sums O P N (.FunctionType ts (.BagType A)) (.ClosureV ps (.UninterpretedCall drop [encTy N A] args) env) := by
  have hres0 : ∀ T, D T = true → erase_all (O.resolve_all [] [T]) = [T] := fun T hT => by
    rw [resolve_all_closed hO [] [T] (by simp [closedTys, (hres T hT).1]), erase_all, erase_all, (hres T hT).2]
  refine .fn fun qa _ vs n r hr => ?_
  rw [← Inox.Encoded.fapply_with] at hr
  cases env with
  | Env tys vars =>
  rw [fapplyA] at hr
  dsimp only at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs _
    obtain ⟨T, eT, hT, hd⟩ := drop_deep hD hN hres0 hr
    rw [resolve_all_closed hO _ [_] (by simp [closedTys, (hres _ hA).1]), erase_all, erase_all, (hres _ hA).2] at eT
    simp only [List.cons.injEq, and_true] at eT
    subst eT
    obtain ⟨tps', t', rfl, hs, hk⟩ := deepSum_wsum hcl (fun T h => (hres T h).2) _ hA hd
    exact .bag hs hk
  · cases hr
  · cases hr


theorem feval_list_length {A : Asm} {G : Graph} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P fuel env es = .Ok vs → vs.length = es.length
  | [], _, h => by rw [ev_nil h]; rfl
  | _ :: _, _, h => by
    obtain ⟨v, vs', rfl, -, h2⟩ := ev_cons h
    simp only [List.length_cons, feval_list_length h2]

/-- The values of the components of such a tuple are of `Sums`. -/
theorem dropComps_sums (hO : O.Sound) (hN : N.Distinct) {walk drop : Id} {D : Ty → Bool}
    (hD : DropOnly N walk drop D P) (hres : ∀ T, D T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true) {A : Asm} {fuel : Int} {env : Env} :
    ∀ (ts : List Ty) (cs : List Expr) (rs : List Value), (∀ t ∈ ts, (rebuildT N D t).isSome = true ∨ encTy N t = t ∧ bagFree t = true) →
      Pairs (DropComp drop) cs (ts.map (rebuildT N D)) →
      feval_listA A noGraph O P fuel env cs = .Ok rs → Sums O P N (.TupleType ts) (.TupleV rs)
  | [], [], rs, _, _, h => by rw [ev_nil h]; exact .free rfl
  | t :: ts, c :: cs, rs, hts, .cons hc hcs, h => by
    have hres0 : ∀ T, D T = true → erase_all (O.resolve_all [] [T]) = [T] := fun T hT => by
      rw [resolve_all_closed hO [] [T] (by simp [closedTys, (hres T hT).1]), erase_all, erase_all, (hres T hT).2]
    obtain ⟨r, rs', rfl, h1, h2⟩ := ev_cons h
    have ih := dropComps_sums hO hN hD hres hcl ts cs rs' (fun t ht => hts t (List.mem_cons_of_mem _ ht)) hcs h2
    have hl : rs'.length = ts.length := by
      rw [feval_list_length h2, pairs_length hcs, List.length_map]
    refine .tupleCons ?_ ih hl
    cases hT : rebuildT N D t with
    | none =>
      have he := (hts t List.mem_cons_self).resolve_left (by simp [hT])
      exact .free he.2
    | some B =>
      obtain ⟨args, rfl⟩ := hc B hT
      obtain ⟨A0, rfl, rfl, hA, -⟩ := rebuildT_some hT
      obtain ⟨T, eT, hT', hd⟩ := drop_deep hD hN hres0 h1
      rw [resolve_all_closed hO _ [_] (by simp [closedTys, (hres _ hA).1]), erase_all, erase_all, (hres _ hA).2] at eT
      simp only [List.cons.injEq, and_true] at eT
      subst eT
      obtain ⟨tps', t', rfl, hs, hk⟩ := deepSum_wsum hcl (fun T h => (hres T h).2) _ hA hd
      exact .bag hs hk
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by cases h

/-- **A closure whose body gives a tuple whose bags drop the keys of multiplicity 0 is of `Sums`** at a type of
functions that give tuples whose components are bags of elements whose encoding `D` takes, where the body calls the
function that drops them, or of types that the encoder leaves as they are, as `sums_drop_closure`. -/
theorem sums_tuple_closure (hO : O.Sound) (hN : N.Distinct) {walk drop : Id} {D : Ty → Bool}
    (hD : DropOnly N walk drop D P) (hres : ∀ T, D T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true) {ts us : List Ty}
    (hus : ∀ t ∈ us, (rebuildT N D t).isSome = true ∨ encTy N t = t ∧ bagFree t = true) {cs : List Expr}
    (hcs : Pairs (DropComp drop) cs (us.map (rebuildT N D))) {ps : List Param} {env : Env} :
    Sums O P N (.FunctionType ts (.TupleType us)) (.ClosureV ps (.Tuple cs) env) := by
  refine .fn fun qa _ vs n r hr => ?_
  rw [← Inox.Encoded.fapply_with] at hr
  cases env with
  | Env tys vars =>
  rw [fapplyA] at hr
  dsimp only at hr
  split at hr
  · cases hr
  split at hr
  · simp only [fevalA] at hr
    split at hr
    · rename_i rs hrs
      cases hr
      exact dropComps_sums hO hN hD hres hcl us cs rs hus hcs hrs
    · cases hr
    · cases hr
  · cases hr
  · cases hr

/-- `sums_tuple_closure` of a closure that rebuilds the tuple (`rebuildTuple`). -/
theorem sums_rebuild_closure (hO : O.Sound) (hN : N.Distinct) {walk drop : Id} {D : Ty → Bool}
    (hD : DropOnly N walk drop D P) (hres : ∀ T, D T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true) {ts us : List Ty}
    (hus : ∀ t ∈ us, (rebuildT N D t).isSome = true ∨ encTy N t = t ∧ bagFree t = true)
    {ps : List Param} {e : Expr} {env : Env} :
    Sums O P N (.FunctionType ts (.TupleType us))
      (.ClosureV ps (rebuildTuple drop (us.map (rebuildT N D)) e) env) :=
  sums_tuple_closure hO hN hD hres hcl hus (rebuildComps_dropComp 1 _)

theorem construct_tps {A : Asm} {G : Graph} {fuel : Int} {env : Env} {c : Id} {tps : List Ty} {vs : List Value}
    {r : Value} (h : fconstructA A G O P fuel env c tps vs = .Ok r) :
    r = .ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs := by
  rw [fconstructA] at h
  repeat' (split at h)
  all_goals first | (cases h; rfl) | cases h

/-- The type of the elements of the encoder's bags that a type is, under refinements. -/
def wbagElem (N : Names) : Ty → Option Ty
  | .ADTType s [Y] => if s = N.wbag then some Y else none
  | .RefinementType _ X _ => wbagElem N X
  | _ => none

theorem wsum_of_wbagElem_none {v : Value} : ∀ (F : Ty), wbagElem N F = none → WSum N F v
  | .ADTType s [Y], h => by
    simp only [wbagElem] at h
    split at h
    · cases h
    · next hs => simp only [WSum]; intro e; exact absurd e hs
  | .RefinementType _ X _, h => by simp only [wbagElem] at h; simp only [WSum]; exact wsum_of_wbagElem_none X h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ | .TupleType _, _ | .SetType _, _
  | .BagType _, _ | .MapType _ _, _ | .FunctionType _ _, _ | .ADTType _ [], _
  | .ADTType _ (_ :: _ :: _), _ | .PiType _ _, _ | .SigmaType _ _, _ => by simp [WSum]

theorem wsum_of_wbagElem_some {v : Value} {Y : Ty}
    (hv : ∃ tps t, v = .ADTV N.wrap tps [t] ∧ SumTree N t ∧ ∀ k ∈ tkeys N t, WSum N Y k) :
    ∀ (F : Ty), wbagElem N F = some Y → WSum N F v
  | .ADTType s [Y'], h => by
    simp only [wbagElem] at h
    split at h
    · cases h; simp only [WSum]; exact fun _ => hv
    · cases h
  | .RefinementType _ X _, h => by simp only [wbagElem] at h; simp only [WSum]; exact wsum_of_wbagElem_some hv X h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .PropType, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ [], h
  | .ADTType _ (_ :: _ :: _), h | .PiType _ _, h | .SigmaType _ _, h => by simp [wbagElem] at h

/-- The argument `e` of a constructor at a field of type `F` calls the function that drops the keys of multiplicity 0
from the bags of elements `Y` when `F` is a bag of the encoder of elements `Y`, at which `D` takes `Y`. -/
def FieldDrop (N : Names) (D : Ty → Bool) (drop : Id) (e : Expr) (F : Ty) : Prop :=
  ∀ Y, wbagElem N F = some Y → D Y = true ∧ ∃ args, e = .UninterpretedCall drop [Y] args

/-- The values of such arguments are of `WSum` at the types of their fields. -/
theorem fieldDrops_wsum (hO : O.Sound) (hN : N.Distinct) {walk drop : Id} {D : Ty → Bool}
    (hD : DropOnly N walk drop D P) (hres : ∀ T, D T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true) {A : Asm} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {fs : List Ty} {vs : List Value}, Pairs (FieldDrop N D drop) es fs →
      feval_listA A noGraph O P fuel env es = .Ok vs → ∀ F v, (F, v) ∈ fs.zip vs → WSum N F v
  | [], [], vs, .nil, h => by rw [ev_nil h]; simp
  | e :: es, F :: fs, vs, .cons he hes, h => by
    have hres0 : ∀ T, D T = true → erase_all (O.resolve_all [] [T]) = [T] := fun T hT => by
      rw [resolve_all_closed hO [] [T] (by simp [closedTys, (hres T hT).1]), erase_all, erase_all, (hres T hT).2]
    obtain ⟨r, rs', rfl, h1, h2⟩ := ev_cons h
    intro F' v' hm
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · cases hY : wbagElem N F' with
      | none => exact wsum_of_wbagElem_none F' hY
      | some Y =>
        obtain ⟨hDY, args, rfl⟩ := he Y hY
        obtain ⟨T, eT, hT', hd⟩ := drop_deep hD hN hres0 h1
        rw [resolve_all_closed hO _ [_] (by simp [closedTys, (hres _ hDY).1]), erase_all, erase_all,
          (hres _ hDY).2] at eT
        simp only [List.cons.injEq, and_true] at eT
        subst eT
        exact wsum_of_wbagElem_some (deepSum_wsum hcl (fun T h => (hres T h).2) _ hDY hd) F' hY
    · exact fieldDrops_wsum hO hN hD hres hcl hes h2 F' v' hm

/-- The arguments `es` of a constructor `c` at the type arguments `tps` of the sort `s` are of `FieldDrop` at the types
of its fields in the program `P`. -/
def FieldDrops (P : Program) (N : Names) (D : Ty → Bool) (drop s : Id) (tps : List Ty) (c : Id) (es : List Expr) :
    Prop :=
  match P with
  | .Program _ cs ss _ _ _ => ∀ fs, field_types cs ss s tps c = some fs → Pairs (FieldDrop N D drop) es fs

/-- The bodies that give values of the sort `s` whose bags drop the keys of multiplicity 0: constructors at closed type
arguments whose arguments are of `FieldDrops`, under conditionals and bindings. -/
inductive DropLit (P : Program) (N : Names) (D : Ty → Bool) (drop s : Id) : Expr → Prop
  | adt {c : Id} {tps : List Ty} {es : List Expr} (htc : closedTys tps = true)
      (h : FieldDrops P N D drop s (erase_all tps) c es) : DropLit P N D drop s (.ADT c tps es)
  | ite {cnd a b : Expr} (ha : DropLit P N D drop s a) (hb : DropLit P N D drop s b) :
      DropLit P N D drop s (.IfExpr cnd a b)
  | letE {x : Id} {v b : Expr} (hb : DropLit P N D drop s b) : DropLit P N D drop s (.Let x v b)

/-- The values of such bodies are of `FieldSums`. -/
theorem dropLit_fieldSums (hO : O.Sound) (hN : N.Distinct) {walk drop : Id} {D : Ty → Bool}
    (hD : DropOnly N walk drop D P) (hres : ∀ T, D T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true) {A : Asm} {fuel : Int} {s : Id} :
    ∀ {e : Expr} {env : Env} {r : Value}, DropLit P N D drop s e → fevalA A noGraph O P fuel env e = .Ok r →
      ∀ c tps vs, r = .ADTV c tps vs → FieldSums P N s tps c vs
  | _, env, r, .adt (c := c0) (tps := tps0) (es := es) htc hfd, h => by
    simp only [fevalA] at h
    split at h
    · rename_i rs hrs
      have hrv := construct_tps h
      rw [resolve_all_closed hO _ tps0 htc] at hrv
      subst hrv
      intro c' tps' vs' e
      simp only [Value.ADTV.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have hfd' := @fieldDrops_wsum O _ N hO hN walk drop D hD hres hcl
      revert hfd hfd'
      cases P with
      | Program _ cs ss _ _ _ =>
      intro hfd hfd'
      exact fun fs hfs => hfd' (hfd fs hfs) hrs
    · cases h
    · cases h
  | _, env, r, .ite ha hb, h => by
    obtain ⟨b, -, h⟩ := ev_if h
    cases b
    · exact dropLit_fieldSums hO hN hD hres hcl hb h
    · exact dropLit_fieldSums hO hN hD hres hcl ha h
  | _, env, r, .letE hb, h => by
    obtain ⟨w, -, h⟩ := ev_let h
    exact dropLit_fieldSums hO hN hD hres hcl hb h

/-- **A closure whose body builds values of a datatype whose bags drop the keys of multiplicity 0 is of `Sums`** at a
type of functions that give that datatype at types that have no bags, where the body is of `DropLit`, as
`sums_drop_closure`. -/
theorem sums_lit_closure (hO : O.Sound) (hN : N.Distinct) {walk drop : Id} {D : Ty → Bool}
    (hD : DropOnly N walk drop D P) (hres : ∀ T, D T = true → closedTy T = true ∧ erase T = T)
    (hcl : ∀ Y, D (.ADTType N.wbag [Y]) = true → D Y = true) {ts us : List Ty} {s : Id}
    (hus : bagFrees us = true) {e : Expr} (he : DropLit P N D drop s e) {ps : List Param} {env : Env} :
    Sums O P N (.FunctionType ts (.ADTType s us)) (.ClosureV ps e env) := by
  refine .fn fun qa _ vs n r hr => ?_
  rw [← Inox.Encoded.fapply_with] at hr
  cases env with
  | Env tys vars =>
  rw [fapplyA] at hr
  dsimp only at hr
  split at hr
  · cases hr
  split at hr
  · exact .adt hus (dropLit_fieldSums hO hN hD hres hcl he hr)
  · cases hr
  · cases hr

end

end Inox.Bags
