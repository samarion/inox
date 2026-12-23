/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ValueEncodes

/-!
# The annotations of values that check

`ann_of_checks`: a value that `value_checks` accepts at a type of `D` has the annotation `Ann`, where
`D` holds of the parts of its types (`AnnHooks`), and gives the conditions of `Ann` that the check
doesn't decide: the encodings of the datatypes, the kinds of the elements of bags, the encodings of
propositions, and of closures and the types of their captured values.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

section NoProp

mutual
/-- The type has no propositions at any depth. -/
def noProp : Ty → Bool
  | .PropType => false
  | .BagType t => noProp t
  | .TupleType ts => noProps ts
  | .SetType t => noProp t
  | .MapType k v => noProp k && noProp v
  | .FunctionType ts t => noProps ts && noProp t
  | .ADTType _ ts => noProps ts
  | .RefinementType _ t _ => noProp t
  | .PiType ps t => noPropPs ps && noProp t
  | .SigmaType ps t => noPropPs ps && noProp t
  | _ => true
def noProps : List Ty → Bool
  | [] => true
  | t :: ts => noProp t && noProps ts
def noPropPs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => noProp t && noPropPs ps
end

theorem noProps_append : ∀ {ts us : List Ty}, noProps ts = true → noProps us = true →
    noProps (append_types ts us) = true
  | [], _, _, h => by simpa [append_types] using h
  | t :: ts, us, h, h' => by
    simp only [noProps, append_types, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noProps_append h.2 h'⟩

mutual
theorem noProp_erase : ∀ t : Ty, noProp t = true → noProp (erase t) = true
  | .BagType t, h => by simp only [noProp, erase] at h ⊢; exact noProp_erase t h
  | .TupleType ts, h => by simp only [noProp, erase] at h ⊢; exact noProps_erase ts h
  | .SetType t, h => by simp only [noProp, erase] at h ⊢; exact noProp_erase t h
  | .MapType k v, h => by
    simp only [noProp, erase, Bool.and_eq_true] at h ⊢; exact ⟨noProp_erase k h.1, noProp_erase v h.2⟩
  | .FunctionType ts t, h => by
    simp only [noProp, erase, Bool.and_eq_true] at h ⊢
    exact ⟨noProps_erase ts h.1, noProp_erase t h.2⟩
  | .ADTType s ts, h => by simp only [noProp, erase] at h ⊢; exact noProps_erase ts h
  | .RefinementType y t p, h => by simp only [noProp, erase] at h ⊢; exact noProp_erase t h
  | .PiType ps t, h => by
    simp only [noProp, erase, Bool.and_eq_true] at h ⊢
    exact ⟨noPropPs_erase ps h.1, noProp_erase t h.2⟩
  | .SigmaType ps t, h => by
    simp only [noProp, erase, Bool.and_eq_true] at h ⊢
    exact noProps_append (noPropPs_erase ps h.1) (by simp [noProps, noProp_erase t h.2])
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => by simp [noProp, erase]
  | .PropType, h => by simp [noProp] at h
theorem noProps_erase : ∀ ts : List Ty, noProps ts = true → noProps (erase_all ts) = true
  | [], _ => by simp [erase_all, noProps]
  | t :: ts, h => by
    simp only [noProps, erase_all, Bool.and_eq_true] at h ⊢
    exact ⟨noProp_erase t h.1, noProps_erase ts h.2⟩
theorem noPropPs_erase : ∀ ps : List Param, noPropPs ps = true → noProps (erase_params ps) = true
  | [], _ => by simp [erase_params, noProps]
  | .Param x t :: ps, h => by
    simp only [noPropPs, erase_params, noProps, Bool.and_eq_true] at h ⊢
    exact ⟨noProp_erase t h.1, noPropPs_erase ps h.2⟩
end

section
variable {s : List Param}
mutual
theorem noProp_subst (h : ∀ x u, ctx_type s x = some u → noProp u = true) :
    ∀ t : Ty, noProp t = true → noProp (subst_type s t) = true
  | .TypeParameter x, _ => by
    simp only [subst_type]
    cases hx : ctx_type s x with
    | none => rfl
    | some u => exact h x u hx
  | .TupleType ts, ht => by
    simp only [subst_type, noProp] at ht ⊢; exact noProps_subst h ts ht
  | .SetType u, ht => by simp only [subst_type, noProp] at ht ⊢; exact noProp_subst h u ht
  | .BagType u, ht => by simp only [subst_type, noProp] at ht ⊢; exact noProp_subst h u ht
  | .MapType u w, ht => by
    simp only [subst_type, noProp, Bool.and_eq_true] at ht ⊢
    exact ⟨noProp_subst h u ht.1, noProp_subst h w ht.2⟩
  | .FunctionType ts u, ht => by
    simp only [subst_type, noProp, Bool.and_eq_true] at ht ⊢
    exact ⟨noProps_subst h ts ht.1, noProp_subst h u ht.2⟩
  | .ADTType srt ts, ht => by
    simp only [subst_type, noProp] at ht ⊢; exact noProps_subst h ts ht
  | .RefinementType _ u _, ht => by simp only [subst_type, noProp] at ht ⊢; exact noProp_subst h u ht
  | .PiType ps u, ht => by
    simp only [subst_type, noProp, Bool.and_eq_true] at ht ⊢
    exact ⟨noPropPs_subst h ps ht.1, noProp_subst h u ht.2⟩
  | .SigmaType ps u, ht => by
    simp only [subst_type, noProp, Bool.and_eq_true] at ht ⊢
    exact noProps_append (noPropPs_subst h ps ht.1) (by simp [noProps, noProp_subst h u ht.2])
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [subst_type, noProp]
  | .PropType, ht => by simp [noProp] at ht
theorem noProps_subst (h : ∀ x u, ctx_type s x = some u → noProp u = true) :
    ∀ ts : List Ty, noProps ts = true → noProps (subst_types s ts) = true
  | [], _ => rfl
  | t :: ts, ht => by
    simp only [subst_types, noProps, Bool.and_eq_true] at ht ⊢
    exact ⟨noProp_subst h t ht.1, noProps_subst h ts ht.2⟩
theorem noPropPs_subst (h : ∀ x u, ctx_type s x = some u → noProp u = true) :
    ∀ ps : List Param, noPropPs ps = true → noProps (subst_params s ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, ht => by
    simp only [subst_params, noPropPs, noProps, Bool.and_eq_true] at ht ⊢
    exact ⟨noProp_subst h t ht.1, noPropPs_subst h ps ht.2⟩
end
end

theorem noProps_mem : ∀ {ts : List Ty}, noProps ts = true → ∀ t ∈ ts, noProp t = true
  | [], _, _, h => by cases h
  | t :: ts, h, u, hu => by
    simp only [noProps, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact noProps_mem h.2 u hu

theorem noProps_param_types : ∀ {ps : List Param}, noPropPs ps = true → noProps (param_types ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [noPropPs, param_types, noProps, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noProps_param_types h.2⟩

end NoProp

section BagEls
variable (q : Ty → Bool)

mutual
/-- The elements of the bags in the type, at any depth, are of `q`. -/
def bagEls : Ty → Bool
  | .BagType t => q t && bagEls t
  | .TupleType ts => bagElss ts
  | .SetType t => bagEls t
  | .MapType k v => bagEls k && bagEls v
  | .FunctionType ts t => bagElss ts && bagEls t
  | .ADTType _ ts => bagElss ts
  | .RefinementType _ t _ => bagEls t
  | .PiType ps t => bagElsPs ps && bagEls t
  | .SigmaType ps t => bagElsPs ps && bagEls t
  | _ => true
def bagElss : List Ty → Bool
  | [] => true
  | t :: ts => bagEls t && bagElss ts
def bagElsPs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => bagEls t && bagElsPs ps
end

variable {q}

theorem bagElss_append : ∀ {ts us : List Ty}, bagElss q ts = true → bagElss q us = true →
    bagElss q (append_types ts us) = true
  | [], _, _, h => by simpa [append_types] using h
  | t :: ts, us, h, h' => by
    simp only [bagElss, append_types, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, bagElss_append h.2 h'⟩

mutual
theorem bagEls_erase (hq : ∀ u, q u = true → q (erase u) = true) : ∀ t : Ty, bagEls q t = true → bagEls q (erase t) = true
  | .BagType t, h => by
    simp only [bagEls, erase, Bool.and_eq_true] at h ⊢; exact ⟨hq t h.1, bagEls_erase hq t h.2⟩
  | .TupleType ts, h => by simp only [bagEls, erase] at h ⊢; exact bagElss_erase hq ts h
  | .SetType t, h => by simp only [bagEls, erase] at h ⊢; exact bagEls_erase hq t h
  | .MapType k v, h => by
    simp only [bagEls, erase, Bool.and_eq_true] at h ⊢; exact ⟨bagEls_erase hq k h.1, bagEls_erase hq v h.2⟩
  | .FunctionType ts t, h => by
    simp only [bagEls, erase, Bool.and_eq_true] at h ⊢
    exact ⟨bagElss_erase hq ts h.1, bagEls_erase hq t h.2⟩
  | .ADTType s ts, h => by simp only [bagEls, erase] at h ⊢; exact bagElss_erase hq ts h
  | .RefinementType y t p, h => by simp only [bagEls, erase] at h ⊢; exact bagEls_erase hq t h
  | .PiType ps t, h => by
    simp only [bagEls, erase, Bool.and_eq_true] at h ⊢
    exact ⟨bagElsPs_erase hq ps h.1, bagEls_erase hq t h.2⟩
  | .SigmaType ps t, h => by
    simp only [bagEls, erase, Bool.and_eq_true] at h ⊢
    exact bagElss_append (bagElsPs_erase hq ps h.1) (by simp [bagElss, bagEls_erase hq t h.2])
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [bagEls, erase]
theorem bagElss_erase (hq : ∀ u, q u = true → q (erase u) = true) : ∀ ts : List Ty, bagElss q ts = true → bagElss q (erase_all ts) = true
  | [], _ => by simp [erase_all, bagElss]
  | t :: ts, h => by
    simp only [bagElss, erase_all, Bool.and_eq_true] at h ⊢
    exact ⟨bagEls_erase hq t h.1, bagElss_erase hq ts h.2⟩
theorem bagElsPs_erase (hq : ∀ u, q u = true → q (erase u) = true) : ∀ ps : List Param, bagElsPs q ps = true → bagElss q (erase_params ps) = true
  | [], _ => by simp [erase_params, bagElss]
  | .Param x t :: ps, h => by
    simp only [bagElsPs, erase_params, bagElss, Bool.and_eq_true] at h ⊢
    exact ⟨bagEls_erase hq t h.1, bagElsPs_erase hq ps h.2⟩
end

section
variable {s : List Param}
mutual
theorem bagEls_subst (hq : ∀ u, q u = true → q (subst_type s u) = true) (h : ∀ x u, ctx_type s x = some u → bagEls q u = true) :
    ∀ t : Ty, bagEls q t = true → bagEls q (subst_type s t) = true
  | .TypeParameter x, _ => by
    simp only [subst_type]
    cases hx : ctx_type s x with
    | none => rfl
    | some u => exact h x u hx
  | .TupleType ts, ht => by
    simp only [subst_type, bagEls] at ht ⊢; exact bagElss_subst hq h ts ht
  | .SetType u, ht => by simp only [subst_type, bagEls] at ht ⊢; exact bagEls_subst hq h u ht
  | .BagType u, ht => by
    simp only [subst_type, bagEls, Bool.and_eq_true] at ht ⊢
    exact ⟨hq u ht.1, bagEls_subst hq h u ht.2⟩
  | .MapType u w, ht => by
    simp only [subst_type, bagEls, Bool.and_eq_true] at ht ⊢
    exact ⟨bagEls_subst hq h u ht.1, bagEls_subst hq h w ht.2⟩
  | .FunctionType ts u, ht => by
    simp only [subst_type, bagEls, Bool.and_eq_true] at ht ⊢
    exact ⟨bagElss_subst hq h ts ht.1, bagEls_subst hq h u ht.2⟩
  | .ADTType srt ts, ht => by
    simp only [subst_type, bagEls] at ht ⊢; exact bagElss_subst hq h ts ht
  | .RefinementType _ u _, ht => by simp only [subst_type, bagEls] at ht ⊢; exact bagEls_subst hq h u ht
  | .PiType ps u, ht => by
    simp only [subst_type, bagEls, Bool.and_eq_true] at ht ⊢
    exact ⟨bagElsPs_subst hq h ps ht.1, bagEls_subst hq h u ht.2⟩
  | .SigmaType ps u, ht => by
    simp only [subst_type, bagEls, Bool.and_eq_true] at ht ⊢
    exact bagElss_append (bagElsPs_subst hq h ps ht.1) (by simp [bagElss, bagEls_subst hq h u ht.2])
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp [subst_type, bagEls]
theorem bagElss_subst (hq : ∀ u, q u = true → q (subst_type s u) = true) (h : ∀ x u, ctx_type s x = some u → bagEls q u = true) :
    ∀ ts : List Ty, bagElss q ts = true → bagElss q (subst_types s ts) = true
  | [], _ => rfl
  | t :: ts, ht => by
    simp only [subst_types, bagElss, Bool.and_eq_true] at ht ⊢
    exact ⟨bagEls_subst hq h t ht.1, bagElss_subst hq h ts ht.2⟩
theorem bagElsPs_subst (hq : ∀ u, q u = true → q (subst_type s u) = true) (h : ∀ x u, ctx_type s x = some u → bagEls q u = true) :
    ∀ ps : List Param, bagElsPs q ps = true → bagElss q (subst_params s ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, ht => by
    simp only [subst_params, bagElsPs, bagElss, Bool.and_eq_true] at ht ⊢
    exact ⟨bagEls_subst hq h t ht.1, bagElsPs_subst hq h ps ht.2⟩
end
end

theorem bagElss_mem : ∀ {ts : List Ty}, bagElss q ts = true → ∀ t ∈ ts, bagEls q t = true
  | [], _, _, h => by cases h
  | t :: ts, h, u, hu => by
    simp only [bagElss, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact bagElss_mem h.2 u hu

theorem bagElss_param_types : ∀ {ps : List Param}, bagElsPs q ps = true →
    bagElss q (param_types ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [bagElsPs, param_types, bagElss, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, bagElss_param_types h.2⟩

end BagEls

section
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig} {K : EncCfg}
  {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Instance} {L : List LambdaEntry}
  {Q : Ty → Value → Prop}
  {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}

/-- What `ann_of_checks` takes of the types `D`: the parts of types of `D` are of `D`, and the values
that check at them have what `Ann` asks beyond the check. -/
structure AnnHooks (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig) (K : EncCfg)
    (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (is' : List Interpretation)
    (eqv : FunctionEquality) (ft : FunctionTypes) (gt : List Instance) (L : List LambdaEntry)
    (Q : Ty → Value → Prop)
    (QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop)
    (D : Ty → Prop) : Prop where
  tuple : ∀ ts, D (.TupleType ts) → ∀ t ∈ ts, D t
  adt : ∀ s tps c fts, D (.ADTType s tps) → field_types cs ss s tps c = some fts →
    ∀ t ∈ erase_all fts, D t
  adtEnc : ∀ s tps, D (.ADTType s tps) →
    (encTys N (erase_all tps) = erase_all tps ∨ noBags N (erase_all tps) = true) ∧
      (K.gen s = true → noBags N (erase_all tps) = true)
  set : ∀ u, D (.SetType u) → D u ∧ (encTy N (erase u) = erase u ∨ noBag N (erase u) = true)
  bag : ∀ u t xs, D (.BagType u) →
    value_checks O (Pin fs cs ss is' eqv ft) gt L (.BagType u) (.BagV t xs) = true →
    D u ∧ K.elemOk u = true ∧ erase t = erase (T0 (K.bag (erase u)))
  map : ∀ k w, D (.MapType k w) → D k ∧ D w ∧
    (encTy N (erase k) = erase k ∨ noBag N (erase k) = true) ∧
    (encTy N (erase w) = erase w ∨ noBag N (erase w) = true)
  refine : ∀ x u p, D (.RefinementType x u p) → D u
  prop : ∀ e env, D .PropType →
    value_checks O (Pin fs cs ss is' eqv ft) gt L .PropType (.PropV e env) = true →
    ∃ v', Rel O P N R E T0 Ko S .prop (.PropV e env) v' ∧ Q .PropType v'
  closure : ∀ ts u ps b tys vars, D (.FunctionType ts u) →
    value_checks O (Pin fs cs ss is' eqv ft) gt L (.FunctionType ts u)
      (.ClosureV ps b (.Env tys vars)) = true →
    (pure_expr b = true → ∀ c, ctx_bound c vars = true →
        captured_typed O (Pin fs cs ss is' eqv ft) gt L c [] vars = true →
        gapFree N K (.Lambda ps b) = true ∧
        bagsOk K (Pin fs cs ss is' eqv ft) gt (env_subst O tys) c (.Lambda ps b) = true ∧
        ∃ Te : Nat → Ty → Prop, TysAt O N Te T0 tys (encTBs N tys) ∧ Fit N S Te K cs ss gt (env_subst O tys) ∧
        (S.cmpArgs (kindsOf K (erase_all (subst_types (env_subst O tys) (param_types ps)))) = true →
          ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps))))
            (.tuple (kindsOf K (erase_all (subst_types (env_subst O tys) (param_types ps))))))) ∧
      LamEnc O N S T0 K (Pin fs cs ss is' eqv ft) gt L QL ps b tys ∧
      ∀ c x t, ctx_bound c vars = true → captured_typed O (Pin fs cs ss is' eqv ft) gt L c [] vars = true →
        occurs_free x (.Lambda ps b) = true → ctx_type c x = some t → D (erase t)

private theorem lookup_size : ∀ {vars : List Binding} {x : Id} {a : Value},
    lookup_var vars x = .Ok a → sizeOf a < sizeOf vars
  | [], _, _, h => by simp [lookup_var] at h
  | .Binding y w :: rest, x, a, h => by
    simp only [lookup_var] at h
    split at h
    · cases h; simp; omega
    · have := lookup_size h; simp; omega

private theorem prim_base {v : Value} {t : Ty} (h : prim_has_type v t = true) : base_value t v = true := by
  cases t <;> cases v <;> simp_all [prim_has_type, base_value]

/-- **A value that checks at a type of `D` has the annotation `Ann`.** -/
theorem ann_of_checks {D : Ty → Prop}
    (hH : AnnHooks O P N R E T0 Ko S K fs cs ss is' eqv ft gt L Q QL D) :
    ∀ (n : Nat) (v : Value), sizeOf v < n → ∀ (m : Nat) (t : Ty), sizeOf t < m → D t →
      value_checks O (Pin fs cs ss is' eqv ft) gt L t v = true →
      Ann O P N R E T0 Ko S K fs cs ss is' eqv ft gt L Q QL t v := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
  intro v hv m
  induction m with
  | zero => intro t ht; omega
  | succ m ihm =>
  intro t ht hD hc
  have hrec : ∀ (w : Value), sizeOf w < sizeOf v → ∀ u, D u →
      value_checks O (Pin fs cs ss is' eqv ft) gt L u w = true →
      Ann O P N R E T0 Ko S K fs cs ss is' eqv ft gt L Q QL u w :=
    fun w hw u hu hcu => ihn w (by omega) _ u (Nat.lt_succ_self _) hu hcu
  cases t with
  | TupleType ts =>
    cases v with
    | TupleV xs =>
      simp only [value_checks] at hc
      obtain ⟨-, hcs⟩ := values_check_mem hc
      refine .tuple ts xs fun p hp => hrec p.2 ?_ p.1 (hH.tuple ts hD p.1 (List.of_mem_zip hp).1) (hcs p hp)
      have := List.sizeOf_lt_of_mem (List.of_mem_zip hp).2
      simp only [Value.TupleV.sizeOf_spec]; omega
    | _ => simp [value_checks] at hc
  | ADTType s tps =>
    cases v with
    | ADTV c vtps xs =>
      have hc0 := hc
      simp only [value_checks] at hc
      cases hft : field_types cs ss s tps c with
      | none => simp [hft] at hc
      | some fts =>
        simp only [hft, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, hcs⟩ := hc
        obtain ⟨-, hcs⟩ := values_check_mem hcs
        obtain ⟨hn, hg⟩ := hH.adtEnc s tps hD
        refine .adt s tps c _ xs hn hg fun fts' hft' p hp => ?_
        rw [hft] at hft'; cases hft'
        refine hrec p.2 ?_ p.1 (hH.adt s tps c fts hD hft p.1 (List.of_mem_zip hp).1) (hcs p hp)
        have := List.sizeOf_lt_of_mem (List.of_mem_zip hp).2
        simp only [Value.ADTV.sizeOf_spec]; omega
    | _ => simp [value_checks] at hc
  | PropType =>
    cases v with
    | PropV e env => exact .prop e env (hH.prop e env hD hc)
    | _ => simp [value_checks] at hc
  | SetType u =>
    cases v with
    | SetV a xs =>
      have hc0 := hc
      simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨he, hcs⟩, -⟩ := hc
      obtain ⟨hu, hn⟩ := hH.set u hD
      refine .set u a xs (by rw [he]; exact hn) fun x hx => hrec x ?_ u hu (all_checks_mem hcs x hx)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.SetV.sizeOf_spec]; omega
    | _ => simp [value_checks] at hc
  | BagType u =>
    cases v with
    | BagV a xs =>
      have hc0 := hc
      simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨-, -⟩, hcs⟩, -⟩ := hc
      obtain ⟨hu, hok, ht⟩ := hH.bag u a xs hD hc0
      refine .bag u a xs hok ht fun x k hx => hrec x ?_ u hu (bag_check_mem hcs x k hx).2
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.BagV.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at this ⊢; omega
    | _ => simp [value_checks] at hc
  | MapType k w =>
    cases v with
    | MapV ka wa xs d =>
      simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hka, hwa⟩, hcs, hd⟩, -⟩ := hc
      obtain ⟨hk, hw, hnk, hnw⟩ := hH.map k w hD
      refine .map k w ka wa xs d (by rw [hka]; exact hnk) (by rw [hwa]; exact hnw)
        (fun a b hx => hrec a ?_ k hk (map_checks_mem hcs a b hx).1)
        (fun a b hx => hrec b ?_ w hw (map_checks_mem hcs a b hx).2)
        (hrec d (by simp only [Value.MapV.sizeOf_spec]; omega) w hw hd)
      · have := List.sizeOf_lt_of_mem hx
        simp only [Value.MapV.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at this ⊢; omega
      · have := List.sizeOf_lt_of_mem hx
        simp only [Value.MapV.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at this ⊢; omega
    | _ => simp [value_checks] at hc
  | RefinementType x u p =>
    simp only [value_checks] at hc
    refine .refine x u p v (ihm u ?_ (hH.refine x u p hD) hc)
    simp only [Ty.RefinementType.sizeOf_spec] at ht; omega
  | FunctionType ts u =>
    cases v with
    | ClosureV ps b env =>
      obtain ⟨tys, vars⟩ := env
      obtain ⟨hpure, hlam, hD'⟩ := hH.closure ts u ps b tys vars hD hc
      refine .closure ts u ps b tys vars hpure hlam fun c x w t hb hct hf hl hty => ?_
      refine hrec w ?_ _ (hD' c x t hb hct hf hty)
        (captured_typed_lookup hct x w t (by simp [mem_id]) hl hty)
      have := lookup_size hl
      simp only [Value.ClosureV.sizeOf_spec, Env.Env.sizeOf_spec]; omega
    | _ => simp [value_checks] at hc
  | _ =>
    simp only [value_checks] at hc
    first
    | exact .base _ v (prim_base hc)
    | exact .base _ v hc

end

/-! ## The hooks at the types that don't mention the datatype of the encoder -/

section Subst
variable {N : Names} {s : List Param}

mutual
theorem noBag_subst (h : ∀ x u, ctx_type s x = some u → noBag N u = true) :
    ∀ t : Ty, noBag N t = true → noBag N (subst_type s t) = true
  | .TypeParameter x, _ => by
    simp only [subst_type]
    cases hx : ctx_type s x with
    | none => rfl
    | some u => exact h x u hx
  | .TupleType ts, ht => by
    simp only [subst_type, noBag] at ht ⊢; exact noBags_subst h ts ht
  | .SetType u, ht => by simp only [subst_type, noBag] at ht ⊢; exact noBag_subst h u ht
  | .BagType u, ht => by simp only [subst_type, noBag] at ht ⊢; exact noBag_subst h u ht
  | .MapType u w, ht => by
    simp only [subst_type, noBag, Bool.and_eq_true] at ht ⊢
    exact ⟨noBag_subst h u ht.1, noBag_subst h w ht.2⟩
  | .FunctionType ts u, ht => by
    simp only [subst_type, noBag, Bool.and_eq_true] at ht ⊢
    exact ⟨noBags_subst h ts ht.1, noBag_subst h u ht.2⟩
  | .ADTType srt ts, ht => by
    simp only [subst_type, noBag, Bool.and_eq_true] at ht ⊢
    exact ⟨ht.1, noBags_subst h ts ht.2⟩
  | .RefinementType _ u _, ht => by simp only [subst_type, noBag] at ht ⊢; exact noBag_subst h u ht
  | .PiType ps u, ht => by
    simp only [subst_type, noBag, Bool.and_eq_true] at ht ⊢
    exact ⟨noBagPs_subst h ps ht.1, noBag_subst h u ht.2⟩
  | .SigmaType ps u, ht => by
    simp only [subst_type, noBag, Bool.and_eq_true] at ht ⊢
    exact noBags_append N (noBagPs_subst h ps ht.1) (by simp [noBags, noBag_subst h u ht.2])
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp [subst_type, noBag]
theorem noBags_subst (h : ∀ x u, ctx_type s x = some u → noBag N u = true) :
    ∀ ts : List Ty, noBags N ts = true → noBags N (subst_types s ts) = true
  | [], _ => rfl
  | t :: ts, ht => by
    simp only [subst_types, noBags, Bool.and_eq_true] at ht ⊢
    exact ⟨noBag_subst h t ht.1, noBags_subst h ts ht.2⟩
theorem noBagPs_subst (h : ∀ x u, ctx_type s x = some u → noBag N u = true) :
    ∀ ps : List Param, noBagPs N ps = true → noBags N (subst_params s ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, ht => by
    simp only [subst_params, noBagPs, noBags, Bool.and_eq_true] at ht ⊢
    exact ⟨noBag_subst h t ht.1, noBagPs_subst h ps ht.2⟩
end

end Subst

theorem ctx_type_zip_mem : ∀ {xs : List Id} {ts : List Ty} {x : Id} {u : Ty},
    ctx_type (zip_params xs ts) x = some u → u ∈ ts
  | [], _, _, _, h => by simp [zip_params, ctx_type] at h
  | _ :: _, [], _, _, h => by simp [zip_params, ctx_type] at h
  | y :: xs, t :: ts, x, u, h => by
    simp only [zip_params, ctx_type] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctx_type_zip_mem h)

theorem noBags_mem {N : Names} : ∀ {ts : List Ty}, noBags N ts = true → ∀ t ∈ ts, noBag N t = true
  | [], _, _, h => by cases h
  | t :: ts, h, u, hu => by
    simp only [noBags, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact noBags_mem h.2 u hu

theorem noBags_param_types {N : Names} : ∀ {ps : List Param}, noBagPs N ps = true →
    noBags N (param_types ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [noBagPs, param_types, noBags, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noBags_param_types h.2⟩

section
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig} {K : EncCfg}
  {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Instance} {L : List LambdaEntry}
  {Q : Ty → Value → Prop}
  {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}

/-- The types of `annHooks_noBag`: without the datatype of the encoder and without propositions at
any depth. -/
def NoBagProp (N : Names) (t : Ty) : Prop := noBag N t = true ∧ noProp t = true

/-- The types of `annHooks_noBag` whose bags have elements of `q`. -/
def NoBagPropQ (N : Names) (q : Ty → Bool) (t : Ty) : Prop := NoBagProp N t ∧ bagEls q t = true

/-- `AnnHooks` at the types without the datatype of the encoder (`noBag`) and without propositions
(`noProp`), where the fields of the constructors have neither, and the hooks of bags and closures
hold. Propositions are left out: what a captured proposition is encoded to is not a matter of its
check. -/
theorem annHooks_noBag {q : Ty → Bool} (hqe : ∀ u, q u = true → q (erase u) = true)
    (hqs : ∀ s u, q u = true → q (subst_type s u) = true)
    (hcs : ∀ c c' srt fields, lookup_ctor cs c = .Ok (.Constructor c' srt fields) →
      noBagPs N fields = true ∧ noPropPs fields = true ∧ bagElsPs q fields = true)
    (hbag : ∀ u t xs, NoBagProp N (.BagType u) → q u = true →
      value_checks O (Pin fs cs ss is' eqv ft) gt L (.BagType u) (.BagV t xs) = true →
      K.elemOk u = true ∧ erase t = erase (T0 (K.bag (erase u))))
    (hclo : ∀ ts u ps b tys vars, NoBagPropQ N q (.FunctionType ts u) →
      value_checks O (Pin fs cs ss is' eqv ft) gt L (.FunctionType ts u)
        (.ClosureV ps b (.Env tys vars)) = true →
      (pure_expr b = true → ∀ c, ctx_bound c vars = true →
          captured_typed O (Pin fs cs ss is' eqv ft) gt L c [] vars = true →
          gapFree N K (.Lambda ps b) = true ∧
          bagsOk K (Pin fs cs ss is' eqv ft) gt (env_subst O tys) c (.Lambda ps b) = true ∧
          ∃ Te : Nat → Ty → Prop, TysAt O N Te T0 tys (encTBs N tys) ∧ Fit N S Te K cs ss gt (env_subst O tys) ∧
          (S.cmpArgs (kindsOf K (erase_all (subst_types (env_subst O tys) (param_types ps)))) = true →
            ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps))))
              (.tuple (kindsOf K (erase_all (subst_types (env_subst O tys) (param_types ps))))))) ∧
        LamEnc O N S T0 K (Pin fs cs ss is' eqv ft) gt L QL ps b tys ∧
        ∀ c x t, ctx_bound c vars = true → captured_typed O (Pin fs cs ss is' eqv ft) gt L c [] vars = true →
          occurs_free x (.Lambda ps b) = true → ctx_type c x = some t → NoBagPropQ N q (erase t)) :
    AnnHooks O P N R E T0 Ko S K fs cs ss is' eqv ft gt L Q QL (NoBagPropQ N q) where
  tuple ts h t ht := by
    simp only [NoBagPropQ, NoBagProp, noBag, noProp, bagEls] at h
    exact ⟨⟨noBags_mem h.1.1 t ht, noProps_mem h.1.2 t ht⟩, bagElss_mem h.2 t ht⟩
  adt srt tps c fts h hft t ht := by
    simp only [NoBagPropQ, NoBagProp, noBag, noProp, bagEls, Bool.and_eq_true] at h
    unfold field_types at hft
    split at hft
    · rename_i fields hc
      split at hft
      · rename_i tparams _ _ _
        split at hft
        · cases hft
          have hf := hcs _ _ _ _ hc
          exact ⟨⟨noBags_mem (noBags_erase N _ (noBags_subst (fun x u hx => noBags_mem h.1.1.2 u
            (ctx_type_zip_mem hx)) _ (noBags_param_types hf.1))) t ht,
            noProps_mem (noProps_erase _ (noProps_subst (fun x u hx => noProps_mem h.1.2 u
            (ctx_type_zip_mem hx)) _ (noProps_param_types hf.2.1))) t ht⟩,
            bagElss_mem (bagElss_erase hqe _ (bagElss_subst (hqs _) (fun x u hx => bagElss_mem h.2 u
            (ctx_type_zip_mem hx)) _ (bagElss_param_types hf.2.2))) t ht⟩
        · cases hft
      · cases hft
    · cases hft
  adtEnc srt tps h := by
    have h := h.1.1
    simp only [noBag, Bool.and_eq_true] at h
    exact ⟨.inr (noBags_erase N _ h.2), fun _ => noBags_erase N _ h.2⟩
  set u h := by
    simp only [NoBagPropQ, NoBagProp, noBag, noProp, bagEls] at h
    exact ⟨h, .inr (noBag_erase N u h.1.1)⟩
  bag u t xs h hc := by
    simp only [NoBagPropQ, NoBagProp, noBag, noProp, bagEls, Bool.and_eq_true] at h
    exact ⟨⟨h.1, h.2.2⟩, hbag u t xs (by simpa [NoBagProp, noBag, noProp] using h.1) h.2.1 hc⟩
  map k w h := by
    simp only [NoBagPropQ, NoBagProp, noBag, noProp, bagEls, Bool.and_eq_true] at h
    exact ⟨⟨⟨h.1.1.1, h.1.2.1⟩, h.2.1⟩, ⟨⟨h.1.1.2, h.1.2.2⟩, h.2.2⟩, .inr (noBag_erase N k h.1.1.1),
      .inr (noBag_erase N w h.1.1.2)⟩
  refine x u p h := by simpa only [NoBagPropQ, NoBagProp, noBag, noProp, bagEls] using h
  prop e env h _ := by simp [NoBagPropQ, NoBagProp, noProp] at h
  closure := hclo

end

end Inox.Encoded
