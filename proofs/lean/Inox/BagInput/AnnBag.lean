-- SPDX-License-Identifier: Apache-2.0
import Inox.BagInput.FitSub
import Inox.BagInput.FitBase
import Inox.AnnChecks

/-!
# The hook of bags of `Ann` for the configuration of a coverage

`bagHook_of`: the bags whose elements the encoder of a coverage takes (`okTy` of the erased type of
the elements) have the elements that `Ann.bag` asks: the encoder takes them (`elemOk`), and the type
of their elements is that of the elements of the index that `K_of C` gives them.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {C : Coverage}

mutual
/-- A substitution leaves a type without type parameters as it is, up to erasure. -/
theorem subst_closed (s : List Param) : ∀ t : Ty, closedTy t = true → subst_type s t = erase t
  | .TupleType ts, h => by simp only [closedTy] at h; simp only [subst_type, erase, substs_closed s ts h]
  | .SetType u, h => by simp only [closedTy] at h; simp only [subst_type, erase, subst_closed s u h]
  | .BagType u, h => by simp only [closedTy] at h; simp only [subst_type, erase, subst_closed s u h]
  | .MapType u w, h => by
    simp only [closedTy, Bool.and_eq_true] at h
    simp only [subst_type, erase, subst_closed s u h.1, subst_closed s w h.2]
  | .ADTType _ ts, h => by simp only [closedTy] at h; simp only [subst_type, erase, substs_closed s ts h]
  | .RefinementType _ u _, h => by simp only [closedTy] at h; simp only [subst_type, erase, subst_closed s u h]
  | .SigmaType ps u, h => by
    simp only [closedTy, Bool.and_eq_true] at h
    simp only [subst_type, erase, substPs_closed s ps h.1, subst_closed s u h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp [subst_type, erase]
  | .TypeParameter _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h => by simp [closedTy] at h
theorem substs_closed (s : List Param) : ∀ ts : List Ty, closedTys ts = true →
    subst_types s ts = erase_all ts
  | [], _ => by simp [subst_types, erase_all]
  | t :: ts, h => by
    simp only [closedTys, Bool.and_eq_true] at h
    simp only [subst_types, erase_all, subst_closed s t h.1, substs_closed s ts h.2]
theorem substPs_closed (s : List Param) : ∀ ps : List Param, closedPs ps = true →
    subst_params s ps = erase_params ps
  | [], _ => by simp [subst_params, erase_params]
  | .Param _ t :: ps, h => by
    simp only [closedPs, Bool.and_eq_true] at h
    simp only [subst_params, erase_params, subst_closed s t h.1, substPs_closed s ps h.2]
end

/-- `okTy` of the erasure is kept by erasure and substitution. -/
theorem okTy_erase {u : Ty} (h : okTy C (erase u) = true) : okTy C (erase (erase u)) = true := by
  rwa [erase_erase]

theorem okTy_subst (s : List Param) {u : Ty} (h : okTy C (erase u) = true) :
    okTy C (erase (subst_type s u)) = true := by
  have hc : closedTy (erase u) = true := by
    simp only [okTy, Bool.and_eq_true] at h; exact h.2
  rwa [← Inox.QEquiv.subst_erase s u, subst_closed s _ hc, erase_erase, erase_erase]

theorem bagHook_of (hel : elemsOk C.plain = true) {P : Program} {O : Oracle} {gt : List Instance}
    {L : List LambdaEntry} {u t : Ty} {xs : List BagEntry} (hok : okTy C (erase u) = true)
    (hc : value_checks O P gt L (.BagType u) (.BagV t xs) = true) :
    (K_of C).elemOk u = true ∧ erase t = erase (elemsAt C ((K_of C).bag (erase u))) := by
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := hc
  refine ⟨hok, ?_⟩
  have h := (elemsAt_bagOf hel (erase u) (erase_erase u) hok).1
  show erase t = erase (elemsAt C (bagOf C (erase u)))
  rw [h, he, erase_erase]

/-- `AnnHooks` for the configuration of a coverage, at the types without the datatype of the encoder
and without propositions whose bags have elements that the encoder takes, where the fields of the
constructors are such types and the hook of closures holds. -/
theorem annHooks_of (hel : elemsOk C.plain = true) {O : Oracle} {P : Program} {N : Names}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {Ko : Value → Prop} {S : Sig}
    {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation}
    {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Instance} {L : List LambdaEntry}
    {Q : Ty → Value → Prop}
    {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}
    (hcs : ∀ c c' srt fields, lookup_ctor cs c = .Ok (.Constructor c' srt fields) →
      noBagPs N fields = true ∧ noPropPs fields = true ∧
        bagElsPs (fun u => okTy C (erase u)) fields = true)
    (hclo : ∀ ts u ps b tys vars, NoBagPropQ N (fun u => okTy C (erase u)) (.FunctionType ts u) →
      value_checks O (Pin fs cs ss is' eqv ft) gt L (.FunctionType ts u)
        (.ClosureV ps b (.Env tys vars)) = true →
      (pure_expr b = true → ∀ c, ctx_bound c vars = true →
          captured_typed O (Pin fs cs ss is' eqv ft) gt L c [] vars = true →
          gapFree N (K_of C) (.Lambda ps b) = true ∧
          bagsOk (K_of C) (Pin fs cs ss is' eqv ft) gt (env_subst O tys) c (.Lambda ps b) = true ∧
          ∃ Te : Nat → Ty → Prop, TysAt O N Te (elemsAt C) tys (encTBs N tys) ∧
            Fit N S Te (K_of C) cs ss gt (env_subst O tys) ∧
          (S.cmpArgs (kindsOf (K_of C) (erase_all (subst_types (env_subst O tys) (param_types ps)))) = true →
            ArgTy S N (fun i T => T = elemsAt C i) (erase (O.resolve tys (.TupleType (param_types ps))))
              (.tuple (kindsOf (K_of C) (erase_all (subst_types (env_subst O tys) (param_types ps))))))) ∧
        LamEnc O N S (elemsAt C) (K_of C) (Pin fs cs ss is' eqv ft) gt L QL ps b tys ∧
        ∀ c x t, ctx_bound c vars = true → captured_typed O (Pin fs cs ss is' eqv ft) gt L c [] vars = true →
          occurs_free x (.Lambda ps b) = true → ctx_type c x = some t →
          NoBagPropQ N (fun u => okTy C (erase u)) (erase t)) :
    AnnHooks O P N R E (elemsAt C) Ko S (K_of C) fs cs ss is' eqv ft gt L Q QL
      (NoBagPropQ N (fun u => okTy C (erase u))) :=
  annHooks_noBag (fun _ h => okTy_erase h) (fun s _ h => okTy_subst s h) hcs
    (fun _ _ _ _ hq hc => bagHook_of hel hq hc) hclo

/-- The types of the elements are erased. -/
theorem elemsAt_erase (hel : elemsOk C.plain = true) (i : Nat) : erase (elemsAt C i) = elemsAt C i := by
  by_cases h : i < top C
  · rw [elemsAt_lt h]
    simp only [elemsOk, Bool.and_eq_true, List.all_eq_true] at hel
    have := hel.2 i (List.mem_range.2 (by simpa [top, Coverage.plain, CSig.noPreds] using h))
    simp only [elemOk, Bool.and_eq_true] at this
    exact tyEq_eq this.1.1.1.1.2
  · exact (elemsAt_ge h).1

/-- The part of a closure's hook on the signature: at type bindings whose bound types are erased
and have no bags, the types of elements that `teAt` gives relate the bindings to their encoding, the
configuration fits the program, and the arguments of compared functions are of `ArgTy`. -/
theorem closureFit_of {R0 : InputRead} (N : Names) (hel : elemsOk C.plain = true)
    (hf : fitCheck C R0 = true) {gt : List Instance} (hgt : instances_ok R0.program gt gt = true)
    {O : Oracle} (hO : O.Sound) {tys : List TypeBinding} (htys : ErTBs O tys)
    (hn : nbTBs N tys = true) :
    ∃ Te : Nat → Ty → Prop, TysAt O N Te (elemsAt C) tys (encTBs N tys) ∧
      Fit N (sigOf C) Te (K_of C) R0.ctors R0.sorts gt (env_subst O tys) ∧
      ∀ ps : List Param,
        (sigOf C).cmpArgs (kindsOf (K_of C) (erase_all (subst_types (env_subst O tys) (param_types ps)))) = true →
        ArgTy (sigOf C) N (fun i T => T = elemsAt C i) (erase (O.resolve tys (.TupleType (param_types ps))))
          (.tuple (kindsOf (K_of C) (erase_all (subst_types (env_subst O tys) (param_types ps))))) :=
  have hT := tysAt_at (C := C) hO N hn
  have hF := fit_at N hel hf hgt hO htys
  ⟨teAt C O tys, hT, hF, fun ps h => argTy_resolved hO (elemsAt_erase hel) hT (hF.cmp ps h)⟩

/-- `closureFit_of` for the closures without type bindings, as pure closures are. -/
theorem closureFit_nil {R0 : InputRead} (N : Names) (hel : elemsOk C.plain = true)
    (hf : fitCheck C R0 = true) {gt : List Instance} (hgt : instances_ok R0.program gt gt = true)
    {O : Oracle} (hO : O.Sound) :
    ∃ Te : Nat → Ty → Prop, TysAt O N Te (elemsAt C) [] (encTBs N []) ∧
      Fit N (sigOf C) Te (K_of C) R0.ctors R0.sorts gt (env_subst O []) ∧
      ∀ ps : List Param,
        (sigOf C).cmpArgs (kindsOf (K_of C) (erase_all (subst_types (env_subst O []) (param_types ps)))) = true →
        ArgTy (sigOf C) N (fun i T => T = elemsAt C i) (erase (O.resolve [] (.TupleType (param_types ps))))
          (.tuple (kindsOf (K_of C) (erase_all (subst_types (env_subst O []) (param_types ps))))) :=
  closureFit_of N hel hf hgt hO (fun _ _ _ _ h => by simp [lookup_type] at h) rfl

end

end Inox.BagInput
