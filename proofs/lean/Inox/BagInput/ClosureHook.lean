/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.AnnBag
import Inox.BagInput.LamEncOf
import Inox.BagInput.GapFreePure
import Inox.BagInput.BagsOkTyped
import Inox.Joined.LamTy

/-!
# The hook of closures of `Ann` for a coverage

`closureHook_of` gives the hook of closures of `annHooks_of`: for a pure closure, `gapFree` from
`pure_expr` (`gapFree_pure`), the signature from `closureFit_nil`, and `bagsOk` as given; for the
closures of the lambdas of the input, `LamEnc` from `lamEnc_of`; and at the captured types, the
types without the datatype of the encoder or propositions, from `declared_params` where the
datatype of the encoder isn't a sort of the program.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section Declared
variable {ss : List ADTSort} {N : Inox.Bags.Names}

mutual
/-- A declared type doesn't mention the datatype of the encoder, where it isn't a sort. -/
theorem declared_noBag (hW : ∀ a, lookup_sort ss N.wbag ≠ .Ok a) :
    ∀ t : Ty, declared_type ss t = true → noBag N t = true
  | .TupleType ts, h => by simp only [declared_type, noBag] at h ⊢; exact declared_noBags hW ts h
  | .SetType u, h => by simp only [declared_type, noBag] at h ⊢; exact declared_noBag hW u h
  | .BagType u, h => by simp only [declared_type, noBag] at h ⊢; exact declared_noBag hW u h
  | .MapType u w, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBag hW u h.1, declared_noBag hW w h.2⟩
  | .FunctionType ts u, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBags hW ts h.1, declared_noBag hW u h.2⟩
  | .ADTType s ts, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    refine ⟨?_, declared_noBags hW ts h.2⟩
    have h1 := h.1
    split at h1
    · rename_i a ha
      simp only [bne_iff_ne, ne_eq]
      rintro rfl
      exact hW a ha
    · cases h1
  | .RefinementType _ u _, h => by simp only [declared_type, noBag] at h ⊢; exact declared_noBag hW u h
  | .PiType ps u, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBagPs hW ps h.1, declared_noBag hW u h.2⟩
  | .SigmaType ps u, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBagPs hW ps h.1, declared_noBag hW u h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [noBag]
theorem declared_noBags (hW : ∀ a, lookup_sort ss N.wbag ≠ .Ok a) :
    ∀ ts : List Ty, declared_types ss ts = true → noBags N ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [declared_types, noBags, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBag hW t h.1, declared_noBags hW ts h.2⟩
theorem declared_noBagPs (hW : ∀ a, lookup_sort ss N.wbag ≠ .Ok a) :
    ∀ ps : List Param, declared_params ss ps = true → noBagPs N ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [declared_params, noBagPs, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBag hW t h.1, declared_noBagPs hW ps h.2⟩
end

mutual
/-- A declared type has no propositions. -/
theorem declared_noProp : ∀ t : Ty, declared_type ss t = true → noProp t = true
  | .TupleType ts, h => by simp only [declared_type, noProp] at h ⊢; exact declared_noProps ts h
  | .SetType u, h => by simp only [declared_type, noProp] at h ⊢; exact declared_noProp u h
  | .BagType u, h => by simp only [declared_type, noProp] at h ⊢; exact declared_noProp u h
  | .MapType u w, h => by
    simp only [declared_type, noProp, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noProp u h.1, declared_noProp w h.2⟩
  | .FunctionType ts u, h => by
    simp only [declared_type, noProp, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noProps ts h.1, declared_noProp u h.2⟩
  | .ADTType s ts, h => by
    simp only [declared_type, noProp, Bool.and_eq_true] at h ⊢; exact declared_noProps ts h.2
  | .RefinementType _ u _, h => by simp only [declared_type, noProp] at h ⊢; exact declared_noProp u h
  | .PiType ps u, h => by
    simp only [declared_type, noProp, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noPropPs ps h.1, declared_noProp u h.2⟩
  | .SigmaType ps u, h => by
    simp only [declared_type, noProp, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noPropPs ps h.1, declared_noProp u h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => by simp [noProp]
  | .PropType, h => by simp [declared_type] at h
theorem declared_noProps : ∀ ts : List Ty, declared_types ss ts = true → noProps ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [declared_types, noProps, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noProp t h.1, declared_noProps ts h.2⟩
theorem declared_noPropPs : ∀ ps : List Param, declared_params ss ps = true → noPropPs ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [declared_params, noPropPs, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noProp t h.1, declared_noPropPs ps h.2⟩
end

/-- The types of a declared context are declared. -/
theorem declared_ctx_type : ∀ {c : List Param} {x : Id} {t : Ty}, declared_params ss c = true →
    ctx_type c x = some t → declared_type ss t = true
  | [], _, _, _, h => by simp [ctx_type] at h
  | .Param y u :: c, x, t, hd, h => by
    simp only [declared_params, Bool.and_eq_true] at hd
    simp only [ctx_type] at h
    split at h
    · cases h; exact hd.1
    · exact declared_ctx_type hd.2 h

/-- A declared type, erased, is of `NoBagProp`. -/
theorem declared_noBagProp (hW : ∀ a, lookup_sort ss N.wbag ≠ .Ok a) {t : Ty}
    (h : declared_type ss t = true) : NoBagProp N (erase t) :=
  ⟨noBag_erase N t (declared_noBag hW t h), noProp_erase t (declared_noProp t h)⟩

end Declared

section Unerase
variable {N : Inox.Bags.Names}

theorem noBags_append_inv : ∀ {ts us : List Ty}, noBags N (append_types ts us) = true →
    noBags N ts = true ∧ noBags N us = true
  | [], _, h => by simpa [append_types, noBags] using h
  | t :: ts, us, h => by
    simp only [append_types, noBags, Bool.and_eq_true] at h ⊢
    have := noBags_append_inv h.2
    exact ⟨⟨h.1, this.1⟩, this.2⟩

mutual
/-- A type whose erasure doesn't mention the datatype of the encoder doesn't either. -/
theorem noBag_unerase : ∀ t : Ty, noBag N (erase t) = true → noBag N t = true
  | .BagType t, h => by simp only [noBag, erase] at h ⊢; exact noBag_unerase t h
  | .TupleType ts, h => by simp only [noBag, erase] at h ⊢; exact noBags_unerase ts h
  | .SetType t, h => by simp only [noBag, erase] at h ⊢; exact noBag_unerase t h
  | .MapType k v, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢; exact ⟨noBag_unerase k h.1, noBag_unerase v h.2⟩
  | .FunctionType ts t, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢
    exact ⟨noBags_unerase ts h.1, noBag_unerase t h.2⟩
  | .ADTType s ts, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, noBags_unerase ts h.2⟩
  | .RefinementType y t p, h => by simp only [noBag, erase] at h ⊢; exact noBag_unerase t h
  | .PiType ps t, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢
    exact ⟨noBagPs_unerase ps h.1, noBag_unerase t h.2⟩
  | .SigmaType ps t, h => by
    simp only [noBag, erase, Bool.and_eq_true] at h ⊢
    have := noBags_append_inv h
    simp only [noBags, Bool.and_true] at this
    exact ⟨noBagPs_unerase ps this.1, noBag_unerase t this.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [noBag]
theorem noBags_unerase : ∀ ts : List Ty, noBags N (erase_all ts) = true → noBags N ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noBags, erase_all, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_unerase t h.1, noBags_unerase ts h.2⟩
theorem noBagPs_unerase : ∀ ps : List Param, noBags N (erase_params ps) = true → noBagPs N ps = true
  | [], _ => rfl
  | .Param x t :: ps, h => by
    simp only [noBagPs, erase_params, noBags, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_unerase t h.1, noBagPs_unerase ps h.2⟩
end

end Unerase

section Pure
variable {C : Coverage} {R0 : InputRead} {O : Oracle} {fs : List FunDef} {is' : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Instance} {L : List LambdaEntry}

/-- What `closure_rel` asks of the pure closures that check at a type without the datatype of the
encoder, where the bags of their bodies pass `bagsOk` by their typing. -/
theorem pureEnc_of (hel : elemsOk C.plain = true) (hf : fitCheck C R0 = true) (hO : O.Sound)
    (hgt : instances_ok R0.program gt gt = true)
    (hgen : EqSorts C R0.sorts (eq_sorts R0.ctors R0.sorts true))
    (hW : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ R0.ctors →
      (s != C.names.wbag) = true ∧ noBagPs C.names fl = true)
    (hgtB : ∀ g us ts u, Instance.Instance g us ts u ∈ gt → noBag C.names u = true)
    {ts : List Ty} {u : Ty} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vars : List Binding} (hD : NoBagProp C.names (.FunctionType ts u))
    (hc : value_checks O (Pin fs R0.ctors R0.sorts is' eqv ft) gt L (.FunctionType ts u)
      (.ClosureV ps b (.Env tys vars)) = true) :
    PureEnc O C.names (sigOf C) (elemsAt C) (K_of C) R0.ctors R0.sorts
      (Pin fs R0.ctors R0.sorts is' eqv ft) gt L u ps b tys vars := by
  intro c hpc
  obtain ⟨hp, rfl, hd, -, -, hty⟩ := hpc
  simp only [program_sorts] at hp hd
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hpts := hc.1
  simp only [env_subst, subst_nils] at hpts hty ⊢
  have hts : noBags C.names ts = true := by
    have := hD.1; simp only [noBag, Bool.and_eq_true] at this; exact this.1
  have hpn : noBags C.names (param_types ps) = true :=
    noBags_unerase _ (noBags_unerase _ (by rw [hpts]; exact noBags_erase _ ts hts))
  have hq : ∀ t, declared_type R0.sorts t = true → noBag C.names t = true :=
    fun t ht => declared_noBag hW t ht
  have hg : gapFree C.names (K_of C) b = true := gapFree_pure hq hp
  refine ⟨?_, ?_, ?_⟩
  · simp only [gapFree, anyE, gapE, Bool.false_or, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, by simpa [gapFree] using hg⟩
    simp only [List.any_eq_false, Bool.not_eq_true']
    exact fun t ht => by simp [noBags_mem hpn t ht]
  · simp only [bagsOk]
    refine bagsOk_K_of_typed (K' := K_of C) hgen hcs hgtB (by simp [ctx_type]) (fun x t hx => ?_) hg hty
    rw [ctx_type_append'] at hx
    split at hx
    · rename_i t' ht'
      cases hx
      have hm := ctx_type_zip_mem ht'
      simp only [subst_nils] at hm
      rw [hpts] at hm
      exact noBags_mem (noBags_erase _ ts hts) _ hm
    · exact hq t (declared_ctx_type hd hx)
  · obtain ⟨Te, hT, hF, hA⟩ := closureFit_nil (C := C) C.names hel hf hgt hO
    have := hA ps
    simp only [env_subst, subst_nils] at this hT hF
    exact ⟨Te, hT, hF, this⟩

end Pure

/-- The types of the context of an entry, in a substitution, are those of the entry's own
context, substituted. -/
theorem ctx_type_entry (s : List Param) : ∀ {ctx : List Param} {x : Id} {t : Ty},
    ctx_type (zip_params (param_ids ctx) (subst_params s ctx)) x = some t →
      ∃ T, Param.Param x T ∈ ctx ∧ t = subst_type s T
  | [], _, _, h => by simp [param_ids, zip_params, ctx_type] at h
  | .Param y T :: ctx, x, t, h => by
    simp only [param_ids, subst_params, zip_params, ctx_type] at h
    split at h
    · rename_i hxy
      cases h; subst hxy; exact ⟨T, List.mem_cons_self, rfl⟩
    · obtain ⟨T', hm, rfl⟩ := ctx_type_entry s h
      exact ⟨T', List.mem_cons_of_mem _ hm, rfl⟩

section Hook
variable {C : Coverage} {R0 : InputRead} {O : Oracle} {fs : List FunDef} {is' : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Instance} {L : List LambdaEntry}
  {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}

/-- The hook of closures of `annHooks_of` for a coverage. Pure closures take theirs from
`pureEnc_of`; the closures of the lambdas `L` take `LamEnc` as given (`lamEnc_of` gives it from a
certificate); the captured values of a pure closure have declared types, and those of an entry of
`L` have the types of its context, without the datatype of the encoder or propositions (`hL`), in a
declared substitution. -/
theorem closureHook_of (hel : elemsOk C.plain = true) (hf : fitCheck C R0 = true) (hO : O.Sound)
    (hgt : instances_ok R0.program gt gt = true)
    (hgen : EqSorts C R0.sorts (eq_sorts R0.ctors R0.sorts true))
    (hW : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hcs : ∀ c s fl, Constructor.Constructor c s fl ∈ R0.ctors →
      (s != C.names.wbag) = true ∧ noBagPs C.names fl = true)
    (hgtB : ∀ g us ts u, Instance.Instance g us ts u ∈ gt → noBag C.names u = true)
    (hL : ∀ ps b ctx, mem_lambda ps b ctx L = true → ∀ x T, Param.Param x T ∈ ctx →
      occurs_free x (.Lambda ps b) = true → NoBagProp C.names (erase T))
    (hlam : ∀ ts u ps b tys vars, NoBagProp C.names (.FunctionType ts u) →
      value_checks O (Pin fs R0.ctors R0.sorts is' eqv ft) gt L (.FunctionType ts u)
        (.ClosureV ps b (.Env tys vars)) = true →
      LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) (Pin fs R0.ctors R0.sorts is' eqv ft) gt L QL ps b tys) :
    ∀ ts u ps b tys vars, NoBagProp C.names (.FunctionType ts u) →
      value_checks O (Pin fs R0.ctors R0.sorts is' eqv ft) gt L (.FunctionType ts u)
        (.ClosureV ps b (.Env tys vars)) = true →
      PureEnc O C.names (sigOf C) (elemsAt C) (K_of C) R0.ctors R0.sorts
          (Pin fs R0.ctors R0.sorts is' eqv ft) gt L u ps b tys vars ∧
        LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) (Pin fs R0.ctors R0.sorts is' eqv ft) gt L QL ps b tys ∧
        ∀ c x t, PureCtx O (Pin fs R0.ctors R0.sorts is' eqv ft) gt L u ps b tys vars c ∨
              LamCtx O (Pin fs R0.ctors R0.sorts is' eqv ft) gt L u ps b tys vars c →
          occurs_free x (.Lambda ps b) = true → ctx_type c x = some t → NoBagProp C.names (erase t) := by
  intro ts u ps b tys vars hD hc
  refine ⟨pureEnc_of hel hf hO hgt hgen hW hcs hgtB hD hc, hlam ts u ps b tys vars hD hc, ?_⟩
  intro c x t hcc hx ht
  rcases hcc with ⟨-, -, hd, -⟩ | ⟨⟨ctx, hm, rfl⟩, hd, -⟩
  · simp only [program_sorts] at hd
    exact declared_noBagProp hW (declared_ctx_type hd ht)
  · simp only [program_sorts] at hd
    obtain ⟨T, hT, rfl⟩ := ctx_type_entry _ ht
    obtain ⟨hb, hp⟩ := hL ps b ctx hm x T hT hx
    have hs : ∀ y w, ctx_type (env_subst O tys) y = some w → declared_type R0.sorts w = true :=
      fun _ _ h => declared_ctx_type hd h
    rw [← Inox.QEquiv.subst_erase]
    exact ⟨noBag_erase _ _ (noBag_subst (fun y w h => declared_noBag hW w (hs y w h)) _ hb),
      noProp_erase _ (noProp_subst (fun y w h => declared_noProp w (hs y w h)) _ hp)⟩

end Hook

/-- What the hooks of `Ann` take of the input with bags: the datatype of the encoder isn't one of its
sorts, and its constructors aren't of it and have fields without it or propositions. -/
def plainCheck (N : Inox.Bags.Names) (R0 : InputRead) : Bool :=
  (match lookup_sort R0.sorts N.wbag with | .Ok _ => false | _ => true) &&
    R0.ctors.all fun | .Constructor _ s fl => (s != N.wbag) && noBagPs N fl && noPropPs fl

theorem ctor_mem_of_lookup : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d s fs :: cs, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctor_mem_of_lookup h)

section Plain
variable {N : Inox.Bags.Names} {R0 : InputRead} (h : plainCheck N R0 = true)
include h

theorem plainCheck_sort : ∀ a, lookup_sort R0.sorts N.wbag ≠ .Ok a := by
  intro a ha
  simp only [plainCheck, ha, Bool.false_and] at h
  cases h

theorem plainCheck_mem : ∀ c s fl, Constructor.Constructor c s fl ∈ R0.ctors →
    (s != N.wbag) = true ∧ noBagPs N fl = true ∧ noPropPs fl = true := by
  intro c s fl hm
  simp only [plainCheck, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ hm
  simp only at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem plainCheck_ctor : ∀ c c' srt fields, lookup_ctor R0.ctors c = .Ok (.Constructor c' srt fields) →
    noBagPs N fields = true ∧ noPropPs fields = true := by
  intro c c' srt fields hl
  have := plainCheck_mem h _ _ _ (ctor_mem_of_lookup hl)
  exact ⟨this.2.1, this.2.2⟩

end Plain

end Inox.BagInput
