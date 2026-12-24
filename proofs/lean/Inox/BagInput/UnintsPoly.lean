/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.Unints
public import Inox.BagInput.AnnBag
public import Inox.CheckEquiv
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
# The uninterpreted functions with type parameters of a coverage at `sigOf C`

`unints_sigOf_fit` covers the uninterpreted functions without type parameters. Those with type
parameters are in the signature of the coverage at elements `is` that stand for their type
parameters, and the input interprets them at the types of these elements. `unints_sigOf_poly` gives
`UnintsAt` for these: the encoded input interprets the function at the encodings of these types as
what the encoder makes of the interpretation of the input (`encInterpAt`), and the check
`unintsAtCheckP` asks that the kinds of the entry be those of the type of the function, with the
types of the elements for its type parameters.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The type of a function of the type parameters `xs` and the type `T`, at the types of the elements
`is` of the coverage. -/
noncomputable def tyAtElems (C : Coverage) (xs : List Id) (T : Ty) (is : List Nat) : Ty :=
  subst_type (zip_params xs (is.map (elemsAt C))) T

/-- The uninterpreted functions of the coverage, at the elements `is` for their type parameters, aren't
flat, and have the kinds of the types of their parameters and of their results in the input, with the
types of the elements `is` for their type parameters. -/
def unintsAtCheckP (C : Coverage) (R0 : InputRead) : Bool :=
  C.sig.unint.all fun (f, is, ks, k) => is.all (fun i => decide (i < top C)) && !C.sig.flat.contains (f, is) &&
    match unintTyAt R0 f with
    | some (xs, T) =>
      let T' := subst_type (zip_params xs (is.map (elemTy C.elems))) T
      match pkinds C [] (erase_all (paramTysOf T')), pkind C [] (erase (resTyOf T')) with
      | some ks', some k' => kindsEq ks ks' && kindEq k k'
      | _, _ => false
    | none => false

/-- **The interpretations of the uninterpreted functions of the coverage are pure and typed**, at the
types of the elements of their entries. -/
def InterpsEncodableP (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ f is ks k, (f, is, ks, k) ∈ C.sig.unint → ∀ xs T, unintTyAt R0 f = some (xs, T) →
    ∃ ps pts r b gt, lookup_interpretation R0.interps f (is.map (elemsAt C)) =
        .Ok (.Interpretation f (is.map (elemsAt C)) ps pts r b) ∧
      InterpEncodable C R0 (tyAtElems C xs T is) ps b gt

/-- The interpretation of the uninterpreted function `f` at the elements `is` in the encoded input:
at the encodings of the types of the elements, what the encoder makes of its interpretation in the
input. -/
noncomputable def encInterpAt (C : Coverage) (R0 : InputRead) (f : Id) (is : List Nat) : Option Interpretation :=
  match lookup_interpretation R0.interps f (is.map (elemsAt C)), unintTyAt R0 f with
  | .Ok (.Interpretation _ _ ps _ _ b), some (xs, T) =>
    some (.Interpretation f (is.map fun i => encTy C.names (elemsAt C i)) ps
      (encTys C.names (erase_all (paramTysOf (tyAtElems C xs T is))))
      (encTy C.names (erase (resTyOf (tyAtElems C xs T is))))
      (enc C.names (K_of C) R0.program (interpInsts C R0 (tyAtElems C xs T is) ps b) []
        (interpCtx (tyAtElems C xs T is) ps) b))
  | _, _ => none

/-- The interpretations of the uninterpreted functions of the coverage in the encoded input, at the
elements of their entries. -/
noncomputable def encInterpsAt (C : Coverage) (R0 : InputRead) : List Interpretation :=
  C.sig.unint.filterMap fun u => encInterpAt C R0 u.1 u.2.1

theorem ctx_type_zip_lookup : ∀ (xs : List Id) (us : List Ty) (a : Id),
    ctx_type (zip_params xs us) a = (xs.zip us).lookup a
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, u :: us, a => by
    simp only [zip_params, ctx_type, List.zip_cons_cons, List.lookup]
    by_cases h : a = x
    · subst h; simp
    · have : (a == x) = false := by simpa using h
      simp only [h, ↓reduceDIte, this, ctx_type_zip_lookup xs us a]

section
variable {σ : List (Id × Ty)} {s : List Param}

mutual
/-- The erasure of a type where `σ` gives the type parameters is the type where `s` gives their
erasures. -/
theorem erase_substTy (hσ : ∀ a, (σ.lookup a).map erase = ctx_type s a) : ∀ t : Ty, erase (Simplified.substTy σ t) = subst_type s t
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => by simp [Simplified.substTy, erase, subst_type]
  | .TypeParameter a => by
    have h := hσ a
    simp only [Simplified.substTy, subst_type]
    cases hl : σ.lookup a with
    | none => rw [hl] at h; simp only [Option.map_none] at h; rw [← h]; rfl
    | some v => rw [hl] at h; simp only [Option.map_some] at h; rw [← h]; rfl
  | .TupleType ts => by simp only [Simplified.substTy, erase, subst_type, erase_substTys hσ ts]
  | .SetType t => by simp only [Simplified.substTy, erase, subst_type, erase_substTy hσ t]
  | .BagType t => by simp only [Simplified.substTy, erase, subst_type, erase_substTy hσ t]
  | .MapType k v => by simp only [Simplified.substTy, erase, subst_type, erase_substTy hσ k, erase_substTy hσ v]
  | .FunctionType ts t => by simp only [Simplified.substTy, erase, subst_type, erase_substTys hσ ts, erase_substTy hσ t]
  | .ADTType n ts => by simp only [Simplified.substTy, erase, subst_type, erase_substTys hσ ts]
  | .RefinementType _ t _ => by simp only [Simplified.substTy, erase, subst_type, erase_substTy hσ t]
  | .PiType ps t => by simp only [Simplified.substTy, erase, subst_type, erase_substPs hσ ps, erase_substTy hσ t]
  | .SigmaType ps t => by simp only [Simplified.substTy, erase, subst_type, erase_substPs hσ ps, erase_substTy hσ t]
theorem erase_substTys (hσ : ∀ a, (σ.lookup a).map erase = ctx_type s a) : ∀ ts : List Ty, erase_all (Simplified.substTys σ ts) = subst_types s ts
  | [] => rfl
  | t :: ts => by simp only [Simplified.substTys, erase_all, subst_types, erase_substTy hσ t, erase_substTys hσ ts]
theorem erase_substPs (hσ : ∀ a, (σ.lookup a).map erase = ctx_type s a) : ∀ ps : List Param, erase_params (Simplified.substPs σ ps) = subst_params s ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [Simplified.substPs, erase_params, subst_params, erase_substTy hσ t, erase_substPs hσ ps]
end
end

theorem zip_lookup_erase_all : ∀ (xs : List Id) (us : List Ty) (a : Id),
    ((xs.zip us).lookup a).map erase = ctx_type (zip_params xs (erase_all us)) a
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, u :: us, a => by
    simp only [List.zip_cons_cons, List.lookup, erase_all, zip_params, ctx_type]
    by_cases h : a = x
    · subst h; simp
    · have : (a == x) = false := by simpa using h
      simp only [this, h, ↓reduceDIte, zip_lookup_erase_all xs us a]

theorem lookup_zip_mem : ∀ {xs : List Id} {us : List Ty} {a : Id} {v : Ty}, (xs.zip us).lookup a = some v → v ∈ us
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, u :: us, a, v, h => by
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_zip_mem h)

/-- The substitution of erased type arguments for type parameters, as `tyAt` and `subst_type` make it. -/
theorem zip_lookup_erase {xs : List Id} {us : List Ty} (he : ∀ u ∈ us, erase u = u) (a : Id) :
    ((xs.zip us).lookup a).map erase = ctx_type (zip_params xs us) a := by
  rw [ctx_type_zip_lookup]
  cases h : (xs.zip us).lookup a with
  | none => rfl
  | some v =>
    simp only [Option.map_some, Option.some.injEq]
    exact he v (lookup_zip_mem h)

theorem param_types_substParams (σ : List (Id × Ty)) : ∀ ps : List Param,
    param_types (Simplified.substParams σ ps) = Simplified.substTys σ (param_types ps)
  | [] => rfl
  | .Param _ t :: ps => by
    simp only [Simplified.substParams, param_types, Simplified.substTys, param_types_substParams σ ps]

/-- The types of the parameters of a type of functions at type arguments, without refinements. -/
theorem paramTys_tyAt {σ : List (Id × Ty)} {s : List Param} (hσ : ∀ a, (σ.lookup a).map erase = ctx_type s a)
    {T : Ty} (hT : isArrow T = true) : erase_all (paramTysOf (tyAt σ T)) = subst_types s (paramTysOf T) := by
  cases T <;> simp only [isArrow, Bool.false_eq_true] at hT
  · simp only [tyAt, paramTysOf, erase_substTys hσ]
  · simp only [tyAt, paramTysOf, param_types_substParams, erase_substTys hσ]

/-- The type of the result of a type of functions at type arguments, without refinements. -/
theorem resTy_tyAt {σ : List (Id × Ty)} {s : List Param} (hσ : ∀ a, (σ.lookup a).map erase = ctx_type s a)
    {T : Ty} (hT : isArrow T = true) : erase (resTyOf (tyAt σ T)) = subst_type s (resTyOf T) := by
  cases T <;> simp only [isArrow, Bool.false_eq_true] at hT
  · simp only [tyAt, resTyOf, erase_substTy hσ]
  · simp only [tyAt, resTyOf, erase_substTy hσ]

theorem lookup_interpretation_cases : ∀ (is : List Interpretation) (f : Id) (tps : List Ty),
    (∃ i, lookup_interpretation is f tps = .Ok i) ∨ lookup_interpretation is f tps = .Stuck
  | [], _, _ => .inr rfl
  | .Interpretation g us _ _ _ _ :: is, f, tps => by
    rw [lookup_interpretation]
    split
    · exact .inl ⟨_, rfl⟩
    · exact lookup_interpretation_cases is f tps

theorem encTys_map (N : Names) : ∀ ts : List Ty, encTys N ts = ts.map (encTy N)
  | [] => rfl
  | t :: ts => by simp only [encTys, List.map_cons, encTys_map N ts]

theorem noBags_of_forall {N : Names} : ∀ {ts : List Ty}, (∀ t ∈ ts, noBag N t = true) → noBags N ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noBags, Bool.and_eq_true]
    exact ⟨h t List.mem_cons_self, noBags_of_forall fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem map_elemsAt_lt {C : Coverage} : ∀ {is : List Nat}, (is.all fun i => decide (i < top C)) = true →
    is.map (elemsAt C) = is.map (elemTy C.elems)
  | [], _ => rfl
  | i :: is, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, elemsAt, h.1, ↓reduceIte, map_elemsAt_lt h.2]

section
variable {O : Oracle} {C : Coverage} {R0 : InputRead}

/-- **What `Funs` assumes of the uninterpreted functions at `sigOf C`, with type parameters**, where
the checks hold, the interpretations of the input at the types of the elements are pure and typed
(`InterpsEncodableP`), and the encoded program `P` interprets the functions as `encInterpAt`. -/
theorem unints_sigOf_poly (hFA : FitAll C R0) (hc : unintsAtCheckP C R0 = true)
    (hE : InterpsEncodableP C R0) {P : Program}
    (hP : ∀ f is ps pts r b', (∃ u ∈ C.sig.unint, u.1 = f ∧ u.2.1 = is) →
      encInterpAt C R0 f is = some (.Interpretation f (is.map fun i => encTy C.names (elemsAt C i)) ps pts r b') →
      InterpIn f (is.map fun i => encTy C.names (elemsAt C i)) ps b' P)
    (hnp : ∀ f, unintTParams C f = none) :
    UnintsAt C R0.program P (elemsAt C) := by
  intro f is ks k hu
  rw [sigOf_unint_plain (hnp f)] at hu
  have hm : (f, is, ks, k) ∈ C.sig.unint := entryAt_mem hu
  have hck := List.all_eq_true.1 hc _ hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hck
  obtain ⟨⟨his, hfl⟩, hck⟩ := hck
  split at hck
  · next xs T hT =>
    rw [← map_elemsAt_lt his] at hck
    split at hck
    · next ks' k' hks hk =>
      simp only [Bool.and_eq_true] at hck
      obtain ⟨hks', hk'⟩ := hck
      cases kindsEq_eq hks'
      cases kindEq_eq hk'
      obtain ⟨ps, pts, r, b, gt, hl, hE⟩ := hE f is ks k hm xs T hT
      obtain ⟨hgt, -, hty, hg, hbo⟩ := interpInsts_spec hE
      have hF := hFA _ hgt
      have he := enc_encodes_ctx hF hty hg hbo
      unfold tyAtElems at he
      rw [pkind_kind C _ _ hk] at he
      have hΓ : ctxKinds (K_of C) (interpCtx (tyAtElems C xs T is) ps) = fun x => (ps.zip ks).lookup x := by
        funext x
        rw [interpCtx, ctxKinds_zip, tyAtElems, pkinds_kind C _ _ hks]
      unfold tyAtElems at hΓ
      rw [hΓ] at he
      refine .inl ⟨teOf C, ps, b,
        enc C.names (K_of C) R0.program (interpInsts C R0 (tyAtElems C xs T is) ps b) []
          (interpCtx (tyAtElems C xs T is) ps) b, ⟨_, _, hl⟩,
        hP f is ps (encTys C.names (erase_all (paramTysOf (tyAtElems C xs T is))))
          (encTy C.names (erase (resTyOf (tyAtElems C xs T is)))) _ ⟨_, hm, rfl, rfl⟩ (by simp only [encInterpAt, hl, hT]), ?_, ?_⟩
      · have hfl' : (sigOf C).flat f is = false := by
          simpa [sigOf, CSig.sig] using hfl
        rw [hfl']
        exact he.mono_cl fun _ => rfl
      · intro O hO i T' h
        have := Inox.Bridge.resolve_empty hO T'
        rw [this]
        exact h.symm
    · cases hck
  · cases hck

end

section
variable {C : Coverage} {R0 : InputRead}

/-- **What `Funs` assumes of an uninterpreted function with type parameters at `sigOf C`**, at any of
its entries: where the input interprets it at the types of the elements, the encoded program
interprets it at their encodings as `genInterps` does, and the encoded body encodes the body, at the
kinds that `instSub` makes of those of its entry at the elements of its type parameters; where the
input doesn't interpret it, neither does the encoded program. -/
theorem unints_sigOf_gen (hFA : FitAll C R0) (hc : unintsAtCheck C R0 = true)
    (hEG : InterpsEncodableG C R0) {P : Program}
    (hPG : ∀ f tps, genKeep C R0 f tps = true → lookup_interpretation (progInterps P) f (encTys C.names tps) =
      lookup_interpretation (genInterps C R0) f (encTys C.names tps))
    {f : Id} {xs : List Id} {is : List Nat} {ks : List Kind} {k : Kind} (hx : unintTParams C f = some xs)
    (hu : (sigOf C).unint f is = some (ks, k)) : UnintAt C R0.program P (elemsAt C) f is ks k := by
  have hpo : polyOk C = true := by
    obtain ⟨e, he, rfl⟩ := unintTParams_mem hx
    have hck := List.all_eq_true.1 hc _ he
    simp only [Bool.and_eq_true, hx] at hck
    simp only [unintGenCheck, Bool.and_eq_true] at hck
    exact hck.2.1.1.1.1
  have hel := polyOk_elems hpo
  obtain ⟨js, ks0, k0, hG⟩ := polyOk_unintGen hpo hel hx
  obtain ⟨hlen, rfl, rfl⟩ := sigOf_unint_gen hG hx hu
  -- What the checks say of the entry at the elements of the type parameters.
  have hck := List.all_eq_true.1 hc _ (entryAt_mem hG.unint)
  simp only [Bool.and_eq_true, Bool.not_eq_true', hx] at hck
  obtain ⟨-, hgc, -⟩ := hck
  simp only [unintGenCheck, Bool.and_eq_true] at hgc
  obtain ⟨-, hgc⟩ := hgc
  split at hgc
  on_goal 2 => cases hgc
  next xs' T hT =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, hG.elems] at hgc
  obtain ⟨⟨⟨⟨⟨hxx, hA⟩, -⟩, hbp⟩, hbr⟩, hgc⟩ := hgc
  subst xs'
  rw [show C.sig.sig.unint f js = some (ks0, k0) from hG.unint] at hgc
  split at hgc
  on_goal 2 => cases hgc
  next a b ks' k' hab hks hkk =>
  simp only [Option.some.injEq, Prod.mk.injEq] at hab
  obtain ⟨rfl, rfl⟩ := hab
  simp only [Bool.and_eq_true] at hgc
  have e1 := kindsEq_eq hgc.1
  have e2 := kindEq_eq hgc.2
  -- The types of the elements.
  set us := is.map (elemsAt C) with hus
  have herase : ∀ u ∈ us, erase u = u := fun u hu' => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu'
    exact elemsAt_erase hel i
  have hnb : noBags C.names us = true := by
    cases hc' : C.sig.sig.unint f is with
    | some x =>
      have hck := List.all_eq_true.1 hc _ (entryAt_mem hc')
      simp only [Bool.and_eq_true, Bool.not_eq_true', hx] at hck
      obtain ⟨-, -, hn⟩ := hck
      obtain ⟨-, hlt, -⟩ := hG.others is x.1 x.2 hc'
      rwa [hus, List.map_congr_left fun i hi => elemsAt_lt (hlt i hi)]
    | none =>
      rw [sigOf_unint, hc', Option.none_or] at hu
      unfold polyUnint at hu
      split at hu
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        refine noBags_of_forall fun t ht => ?_
        have := List.all_eq_true.1 hcond.1.1.2 t ht
        simp only [okTy, Bool.and_eq_true] at this
        exact this.1.1.1
      · cases hu
  have hlen' : xs.length = us.length := by rw [hus, List.length_map, hlen]
  have hk : genKeep C R0 f us = true := by
    simp only [genKeep, hx, Option.isSome_some, Bool.true_and, hT, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, beq_iff_eq]
    exact ⟨⟨unintTParams_ne_nil hx, hlen'⟩, hnb⟩
  have hσ := zip_lookup_erase (xs := xs) herase
  have hflat : (sigOf C).flat f is = false := by
    show C.sig.sig.flat f is = false
    cases hc' : C.sig.sig.unint f is with
    | some x =>
      have hck := List.all_eq_true.1 hc _ (entryAt_mem hc')
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hck
      simpa [CSig.sig] using hck.1
    | none =>
      cases hfl : C.sig.sig.flat f is
      · rfl
      · rcases polyOk_flat hpo hfl with h' | h'
        · rw [hG.noFun is] at h'; cases h'
        · rw [hc'] at h'; cases h'
  have hPG' := hPG f us hk
  have hmap : (is.map fun i => encTy C.names (elemsAt C i)) = encTys C.names us := by
    rw [encTys_map, hus, List.map_map]; rfl
  rcases lookup_interpretation_cases R0.interps f us with ⟨i, hl⟩ | hl
  · obtain ⟨-, ps, pts, r, b, rfl⟩ := Inox.Joined.lookup_interpretation_mem hl
    obtain ⟨-, -, gt, hEn⟩ := hEG f xs T us ps pts r b hx hT hk (Inox.Joined.lookup_interpretation_mem hl).1
    obtain ⟨j, hj, hlj⟩ := (lookup_genInterps hk R0.interps).1 _ _ _ _ _ _ hl
    simp only [encGen, hT, Option.some.injEq] at hj
    subst hj
    obtain ⟨hgt, -, hty, hg, hbo⟩ := interpInsts_spec hEn
    have hF := hFA _ hgt
    have he := enc_encodes_ctx hF hty hg hbo
    replace he := encLamBody_encodes hF hty hg he
    have hkr : Encoded.kindOf (K_of C) (erase (resTyOf (tyAt (xs.zip us) T))) = (instSub C xs us).kind k0 := by
      rw [resTy_tyAt hσ hA, ← Inox.QEquiv.subst_erase, kindOf_subst hel _ _ _ (bagsIn_sound hel _ _ hbr), pkind_kind C _ _ hkk, ← e2]
    have hkp : Encoded.kindsOf (K_of C) (erase_all (paramTysOf (tyAt (xs.zip us) T))) = ks0.map (instSub C xs us).kind := by
      rw [paramTys_tyAt hσ hA, ← Inox.QEquiv.subst_erase_all, kindsOf_subst hel _ _ _ (bagsInL_sound hel _ _ hbp),
        pkinds_kind C _ _ hks, ← e1]
    rw [hkr] at he
    have hΓ : ctxKinds (K_of C) (interpCtx (tyAt (xs.zip us) T) ps) =
        fun x => (ps.zip (ks0.map (instSub C xs us).kind)).lookup x := by
      funext x
      rw [interpCtx, ctxKinds_zip, hkp]
    rw [hΓ] at he
    refine .inl ⟨teOf C, ps, b, encLamBody C.names (K_of C) R0.program
      (interpInsts C R0 (tyAt (xs.zip us) T) ps b) [] (interpCtx (tyAt (xs.zip us) T) ps) b, ⟨pts, r, hl⟩, ?_, ?_, ?_⟩
    · cases P with
      | Program _ _ _ pis _ _ =>
        show ∃ pts r, lookup_interpretation pis f _ = _
        rw [hmap]
        exact ⟨_, _, hPG'.trans hlj⟩
    · rw [hflat]
      exact he.mono_cl fun _ => rfl
    · intro O hO i T' h
      rw [Inox.Bridge.resolve_empty hO T']
      exact h.symm
  · refine .inr ⟨hl, ?_⟩
    cases P with
    | Program _ _ _ pis _ _ =>
      show lookup_interpretation pis f _ = .Stuck
      rw [hmap]
      exact hPG'.trans ((lookup_genInterps hk R0.interps).2 hl)

end

/-- **What `Funs` assumes of the uninterpreted functions at `sigOf C`**, with or without type
parameters (`unints_sigOf_plain`, `unints_sigOf_gen`). -/
theorem unints_sigOf (hFA : FitAll C R0) (hc : unintsAtCheck C R0 = true) (hE : InterpsEncodable C R0)
    (hEG : InterpsEncodableG C R0) {P : Program}
    (hP : ∀ f ps pts r b', (∃ u ∈ C.sig.unint, u.1 = f) →
      encInterp C R0 f = some (.Interpretation f [] ps pts r b') → InterpIn f [] ps b' P)
    (hPG : ∀ f tps, genKeep C R0 f tps = true → lookup_interpretation (progInterps P) f (encTys C.names tps) =
      lookup_interpretation (genInterps C R0) f (encTys C.names tps)) :
    UnintsAt C R0.program P (elemsAt C) := by
  intro f is ks k hu
  cases hx : unintTParams C f with
  | none => exact unints_sigOf_plain hFA hc hE hP hx hu
  | some xs => exact unints_sigOf_gen hFA hc hEG hPG hx hu

end Inox.BagInput
