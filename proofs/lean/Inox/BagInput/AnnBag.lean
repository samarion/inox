/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Fit
import Inox.BagInput.FitBase
import Inox.AnnChecks

/-!
# The hooks of `Ann` for the configuration of a coverage

`annHooks_of` gives `AnnHooks` for `K_of C`, at the types without the datatype of the encoder and
without propositions. The hook of bags comes from the check of the bag itself: the rule of typing on
the elements of bags (`bag_elem_type`) gives the kind without functions that `okTy` asks
(`foKind_eq_type`), where the sorts with a custom equality aren't sorts with type arguments of the
coverage (`eqSortsCheck`). `closureFit_nil` gives the part of the hook of closures on the signature,
at the type bindings of pure closures, which are empty.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {C : Coverage}

section
variable {ss : List ADTSort} {es : List Id}

mutual
/-- The types with an equality have kinds without functions or propositions. -/
theorem foKind_eq_type (hgen : ∀ s, sort_has_equality ss s = true → genOf C s = false) : ∀ t : Ty, eq_type ss es t = true →
    foKind (fun _ => true) (kindOf (K0 C) t) = true
  | .TupleType ts, h => by
    simp only [eq_type] at h; simp only [Encoded.kindOf, foKind]; exact foKinds_eq_types hgen ts h
  | .SetType u, h => by
    simp only [eq_type] at h; simp only [Encoded.kindOf, foKind]; exact foKind_eq_type hgen u h
  | .BagType _, _ => by simp [Encoded.kindOf, foKind]
  | .MapType k w, h => by
    simp only [eq_type, Bool.and_eq_true] at h
    simp only [Encoded.kindOf, foKind, Bool.and_eq_true]
    exact ⟨foKind_eq_type hgen k h.1, foKind_eq_type hgen w h.2⟩
  | .ADTType s tps, h => by
    simp only [Encoded.kindOf]
    cases hg : (K0 C).gen s with
    | false => simp [foKind]
    | true =>
      simp only [eq_type, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨-, h⟩
      · have : genOf C s = false := hgen s h
        simp only [K0] at hg
        rw [this] at hg; cases hg
      · simp only [↓reduceIte, foKind, Bool.true_and]; exact foKinds_eq_types hgen tps h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => by simp [Encoded.kindOf, foKind, K0]
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [eq_type] at h
theorem foKinds_eq_types (hgen : ∀ s, sort_has_equality ss s = true → genOf C s = false) : ∀ ts : List Ty, eq_types ss es ts = true →
    foKinds (fun _ => true) (kindsOf (K0 C) ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [eq_types, Bool.and_eq_true] at h
    simp only [Encoded.kindsOf, foKinds, Bool.and_eq_true]
    exact ⟨foKind_eq_type hgen t h.1, foKinds_eq_types hgen ts h.2⟩
end

end

/-- The hook of bags: the encoder takes the bags that check at a type without its datatype, and
the type of their elements is that of the elements of the index that `K_of C` gives them. -/
theorem bagHook_of (hel : elemsOk C.plain = true) {O : Oracle} {fs : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality}
    {ft : FunctionTypes} {gt : List Instance} {L : List LambdaEntry}
    (hgen : ∀ s, sort_has_equality ss s = true → genOf C s = false) {u t : Ty} {xs : List BagEntry}
    (hn : noBag C.names u = true)
    (hc : value_checks O (.Program fs cs ss is' eqv ft) gt L (.BagType u) (.BagV t xs) = true) :
    (K_of C).elemOk u = true ∧ erase t = erase (elemsAt C ((K_of C).bag (erase u))) := by
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨he, hb⟩, -⟩, -⟩ := hc
  simp only [bag_elem_type] at hb
  have hok : okTy C (erase u) = true := by
    simp only [okTy, Bool.and_eq_true]
    exact ⟨noBag_erase _ u hn, foKind_eq_type hgen _ hb⟩
  refine ⟨hok, ?_⟩
  have h := (elemsAt_bagOf hel (erase u) (erase_erase u) hok).1
  show erase t = erase (elemsAt C (bagOf C (erase u)))
  rw [h, he, erase_erase]

/-- `AnnHooks` for the configuration of a coverage, at the types without the datatype of the encoder
and without propositions, where the fields of the constructors are such types, the sorts with a
custom equality aren't sorts with type arguments of the coverage, and the hook of closures holds. -/
theorem annHooks_of (hel : elemsOk C.plain = true) {O : Oracle} {P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {Ko : Value → Prop} {S : Sig}
    {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation}
    {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Instance} {L : List LambdaEntry}
    {Q : Ty → Value → Prop}
    {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}
    (hgen : ∀ s, sort_has_equality ss s = true → genOf C s = false)
    (hcs : ∀ c c' srt fields, lookup_ctor cs c = .Ok (.Constructor c' srt fields) →
      noBagPs C.names fields = true ∧ noPropPs fields = true)
    (hclo : ∀ ts u ps b tys vars, NoBagProp C.names (.FunctionType ts u) →
      value_checks O (Pin fs cs ss is' eqv ft) gt L (.FunctionType ts u)
        (.ClosureV ps b (.Env tys vars)) = true →
      (pure_expr b = true → ∀ c, ctx_bound c vars = true →
          captured_typed O (Pin fs cs ss is' eqv ft) gt L c [] vars = true →
          gapFree C.names (K_of C) (.Lambda ps b) = true ∧
          bagsOk (K_of C) (Pin fs cs ss is' eqv ft) gt (env_subst O tys) c (.Lambda ps b) = true ∧
          ∃ Te : Nat → Ty → Prop, TysAt O C.names Te (elemsAt C) tys (encTBs C.names tys) ∧
            Fit C.names S Te (K_of C) cs ss gt (env_subst O tys) ∧
          (S.cmpArgs (kindsOf (K_of C) (erase_all (subst_types (env_subst O tys) (param_types ps)))) = true →
            ArgTy S C.names (fun i T => T = elemsAt C i) (erase (O.resolve tys (.TupleType (param_types ps))))
              (.tuple (kindsOf (K_of C) (erase_all (subst_types (env_subst O tys) (param_types ps))))))) ∧
        LamEnc O C.names S (elemsAt C) (K_of C) (Pin fs cs ss is' eqv ft) gt L QL ps b tys ∧
        ∀ c x t, ctx_bound c vars = true → captured_typed O (Pin fs cs ss is' eqv ft) gt L c [] vars = true →
          occurs_free x (.Lambda ps b) = true → ctx_type c x = some t → NoBagProp C.names (erase t)) :
    AnnHooks O P C.names R E (elemsAt C) Ko S (K_of C) fs cs ss is' eqv ft gt L Q QL (NoBagProp C.names) :=
  annHooks_noBag hcs (fun _ _ _ h hc => bagHook_of hel hgen (by simpa [noBag] using h.1) hc) hclo

/-- The types of the elements are erased. -/
theorem elemsAt_erase (hel : elemsOk C.plain = true) (i : Nat) : erase (elemsAt C i) = elemsAt C i := by
  by_cases h : i < top C
  · rw [elemsAt_lt h]
    simp only [elemsOk, Bool.and_eq_true, List.all_eq_true] at hel
    have := hel.2 i (List.mem_range.2 (by simpa [top, Coverage.plain, CSig.noPreds] using h))
    simp only [elemOk, Bool.and_eq_true] at this
    exact tyEq_eq this.1.1.1.1.2
  · exact (elemsAt_ge h).1

/-- The sorts with a custom equality of the input aren't sorts with type arguments of the coverage,
from `fitCheck`. -/
theorem fitCheck_gen {R0 : InputRead} (hf : fitCheck C R0 = true) {s : Id}
    (hs : sort_has_equality R0.sorts s = true) : genOf C s = false := by
  simp only [fitCheck, Bool.and_eq_true] at hf
  exact eqSortsCheck_sound hf.2 hs

/-- The part of the hook of a closure without type bindings on the signature, as for pure
closures: the types of elements of `sigOf C` relate the empty bindings to themselves, the
configuration fits the program, and the arguments of compared functions are of `ArgTy`. -/
theorem closureFit_nil {R0 : InputRead} (N : Names) (hel : elemsOk C.plain = true)
    (hf : fitCheck C R0 = true) {gt : List Instance} (hgt : instances_ok R0.program gt gt = true)
    {O : Oracle} (hO : O.Sound) :
    ∃ Te : Nat → Ty → Prop, TysAt O N Te (elemsAt C) [] (encTBs N []) ∧
      Fit N (sigOf C) Te (K_of C) R0.ctors R0.sorts gt (env_subst O []) ∧
      ∀ ps : List Param,
        (sigOf C).cmpArgs (kindsOf (K_of C) (erase_all (subst_types (env_subst O []) (param_types ps)))) = true →
        ArgTy (sigOf C) N (fun i T => T = elemsAt C i) (erase (O.resolve [] (.TupleType (param_types ps))))
          (.tuple (kindsOf (K_of C) (erase_all (subst_types (env_subst O []) (param_types ps))))) :=
  have hT := tysAt_nil (C := C) hO N
  have hF := fit_of N hel hf hgt
  ⟨teOf C, hT, hF, fun ps h => argTy_resolved hO (elemsAt_erase hel) hT (hF.cmp ps h)⟩

end

end Inox.BagInput
