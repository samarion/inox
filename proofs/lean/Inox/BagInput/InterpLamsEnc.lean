/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Linked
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
# The encodings of the lambdas of quantified interpretations

The oracle lists the lambdas of the interpretations whose bodies aren't pure (`interpEntries`): for a body
without lambdas, only the interpretation itself, as a lambda of its parameters without a context. Its closures, at
any type bindings, encode to the closure of the encoded interpretation (`interpLamsEnc_of`, which gives
`InterpLamsEnc`), where:

- the body has no type parameters, so the type bindings of a closure don't matter to its types (`lamBody_closed`),
  and the encoding needs types of elements without type parameters (`ClosedLamEnc`), which relate every type bindings
  to their encodings (`tysAt_free`);
- the encoded input lists the encoded lambda, closed, and types its body (`InterpLamListed`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-! ## Expressions without lambdas come to none -/

theorem anyL_mem_of {p : Expr → Bool} {q : Ty → Bool} : ∀ {es : List Expr} {a : Expr}, a ∈ es →
    anyE p q a = true → anyL p q es = true
  | e :: es, a, ha, h => by
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [anyL, h]
    · simp [anyL, anyL_mem_of ha h]

theorem anyPairs_mem_of {p : Expr → Bool} {q : Ty → Bool} : ∀ {es : List ExprPair} {a : Expr},
    a ∈ es.flatMap (fun | .ExprPair a b => [a, b]) → anyE p q a = true → anyPairs p q es = true
  | .ExprPair c d :: es, a, ha, h => by
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl) | ha
    · simp [anyPairs, h]
    · simp [anyPairs, h]
    · simp [anyPairs, anyPairs_mem_of ha h]

set_option linter.unusedTactic false in
/-- What `anyE` finds in an expression that evaluation comes to, it finds in the expression. -/
theorem anyE_of_kid {p : Expr → Bool} {q : Ty → Bool} {e a : Expr} (ha : a ∈ valKids e)
    (h : anyE p q a = true) : anyE p q e = true := by
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    simp only [anyE, Bool.or_eq_true] <;>
    first
    | exact .inr (anyL_mem_of ha h)
    | exact .inr (.inl (anyL_mem_of ha h))
    | simp [anyL_mem_of ha h]
    | simp [anyPairs_mem_of ha h]
    | exact .inr (.inr (anyL_mem_of ha h))
    | exact .inr (.inl (anyPairs_mem_of ha h))
    | exact .inr (.inl (.inl (anyPairs_mem_of ha h)))
    | exact .inr (anyPairs_mem_of ha h)
    | (rcases ha with rfl | ha
       · simp [h]
       · first
         | simp [anyL_mem_of ha h]
         | simp [anyPairs_mem_of ha h])
    | (rcases ha with rfl | rfl | rfl | rfl <;> simp [h])

/-- The evaluation of an expression without lambdas comes to none. -/
theorem lamsOf_noLam {P : Program} {S : USig} {q : Ty → Bool} : ∀ (m : Nat) {Γ : List (Id × Ty)} {e : Expr},
    anyE isLam q e = false → lamsOf P S m Γ e = []
  | 0, _, _, _ => by simp [lamsOf]
  | m + 1, Γ, e, h => by
    have hk : ∀ a ∈ valKids e, anyE isLam q a = false := fun a ha => by
      cases h' : anyE isLam q a
      · rfl
      · rw [anyE_of_kid ha h'] at h; cases h
    cases e
    case Lambda ps b => simp [anyE, isLam] at h
    case Let y a c =>
      simp only [anyE, Bool.or_eq_false_iff] at h
      simp only [lamsOf, lamsOf_noLam m h.2.1, lamsOf_noLam m h.2.2, List.append_nil]
    all_goals
      simp only [lamsOf]
      exact List.flatMap_eq_nil_iff.2 fun a ha => lamsOf_noLam m (hk a ha)

/-! ## The entries of the interpretations -/

/-- The entries of the lambdas of the interpretations whose bodies aren't pure, where these bodies have no lambdas: the
interpretations as lambdas of their parameters, without a context. -/
theorem mem_interpEntries {R : InputRead}
    (hnl : ∀ f us qs pts r b, Interpretation.Interpretation f us qs pts r b ∈ R.interps → pure_expr R.sorts b = false →
      anyE isLam (fun _ => false) b = false)
    {ps : List Param} {b : Expr} {ctx : List Param} (h : mem_lambda ps b ctx (interpEntries R) = true) :
    ∃ f us qs pts r, Interpretation.Interpretation f us qs pts r b ∈ R.interps ∧ pure_expr R.sorts b = false ∧
      ps = zip_params qs (erase_all pts) ∧ ctx = [] := by
  obtain ⟨x, hx, hxe⟩ := List.mem_map.1 (mem_lambda_iff.1 h)
  obtain ⟨d, hd, hm⟩ := List.mem_flatMap.1 hx
  obtain ⟨f, us, qs, pts, r, body⟩ := d
  dsimp only at hm
  split at hm
  · cases hm
  · next hp =>
    have hp' : pure_expr R.sorts body = false := Bool.eq_false_iff.2 hp
    have hl := (mem_genLams.1 hm).2
    rw [lamsAll, lamsOf, lamsOf_noLam _ (hnl _ _ _ _ _ _ hd hp')] at hl
    rw [List.mem_singleton] at hl
    subst hl
    simp only [lamEntry, LambdaEntry.LambdaEntry.injEq] at hxe
    obtain ⟨rfl, rfl, rfl⟩ := hxe
    exact ⟨f, us, qs, pts, r, hd, hp', rfl, by simp [lamFrees, freeCtx, eCtx]⟩

/-! ## Types without type parameters -/

mutual
theorem freeTP_of_noTP : ∀ {t : Ty}, noTP t = true → freeTP t = false
  | .TypeParameter _, h => by simp [noTP] at h
  | .TupleType ts, h | .ADTType _ ts, h => by simp only [noTP] at h; simp only [freeTP]; exact freeTPs_of_noTPs h
  | .SetType t, h | .BagType t, h | .RefinementType _ t _, h => by
    simp only [noTP] at h; simp only [freeTP]; exact freeTP_of_noTP h
  | .MapType k v, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [freeTP, freeTP_of_noTP h.1, freeTP_of_noTP h.2, Bool.or_self]
  | .FunctionType ts t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [freeTP, freeTPs_of_noTPs h.1, freeTP_of_noTP h.2, Bool.or_self]
  | .PiType ps t, h | .SigmaType ps t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [freeTP, freeTPP_of_noTPPs h.1, freeTP_of_noTP h.2, Bool.or_self]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
theorem freeTPs_of_noTPs : ∀ {ts : List Ty}, noTPs ts = true → freeTPs ts = false
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true] at h
    simp only [freeTPs, freeTP_of_noTP h.1, freeTPs_of_noTPs h.2, Bool.or_self]
theorem freeTPP_of_noTPPs : ∀ {ps : List Param}, noTPPs ps = true → freeTPP ps = false
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [noTPPs, Bool.and_eq_true] at h
    simp only [freeTPP, freeTP_of_noTP h.1, freeTPP_of_noTPPs h.2, Bool.or_self]
end

/-- Types of elements without type parameters, of those of `teOf C`, relate every type bindings that `TysRel` takes
to their encodings. -/
theorem tysAt_free {O : Oracle} (hO : O.Sound) {C : Coverage} {Te : Nat → Ty → Prop}
    (hTe : ∀ i T, Te i T → teOf C i T ∧ freeTP T = false) {tys : List TypeBinding}
    (hn : TysRel C.names tys (encTBs C.names tys)) :
    TysAt O C.names (sigOf C).quant Te (elemsAt C) tys (encTBs C.names tys) :=
  TysAt.of hO (fun i T h => by rw [resolve_noTP hO tys T (hTe i T h).2]; exact (hTe i T h).1.1)
    (fun i T h hq => by rw [resolve_noTP hO tys T (hTe i T h).2]; exact (hTe i T h).1.2 hq) hn

/-! ## The premises -/

/-- **The encoder encodes a lambda without type parameters with types of elements without type parameters**: a
lambda whose parameters and body have no type parameters, whose body type checks without type bindings and which the
encoder covers (`gapFree`, `bagsOk`) encodes to what the encoder makes of it at some types of elements of `teOf C`
without type parameters. `lambda_encodes` gives the encoding at `teOf C`, whose elements may be type parameters; the
encoding of such a lambda only reads the types of its annotations and of their parts. -/
def ClosedLamEnc (C : Coverage) (R : InputRead) : Prop :=
  ∀ gi, instances_ok R.program gi gi = true → ∀ (ps : List Param) (b : Expr) (u : Ty),
    noTPPs ps = true → noTPE b = true → type_of R.program gi [] (lamBodyCtx [] ps []) b = some u →
    gapFree C.names (K_of C) (.Lambda ps b) = true → bagsOk (K_of C) R.program gi [] [] (.Lambda ps b) = true →
    ∃ Te : Nat → Ty → Prop, (∀ i T, Te i T → teOf C i T ∧ freeTP T = false) ∧
      Encodes C.names (sigOf C) Te true (ctxKinds (K_of C) []) (.Lambda ps b)
        (.Lambda (encParams C.names ps) (encLamBody C.names (K_of C) R.program gi [] (lamBodyCtx [] ps []) b))
        (kindOf (K_of C) (.FunctionType (erase_all (subst_types [] (param_types ps))) u)) false

/-- The shape of the interpretations whose bodies aren't pure: they have as many parameters as types of
parameters, of declared types. -/
def InterpsClosedQ (R : InputRead) : Prop :=
  ∀ f us qs pts r b, Interpretation.Interpretation f us qs pts r b ∈ R.interps → pure_expr R.sorts b = false →
    qs.length = pts.length ∧ declared_types R.sorts (erase_all pts) = true

/-- The interpretations whose bodies aren't pure are those that the input looks up for uninterpreted functions of the
coverage, without type arguments, of the types that it declares: the encoded input has encodings of these alone. -/
def InterpsCovered (C : Coverage) (R : InputRead) : Prop :=
  ∀ f us qs pts r b, Interpretation.Interpretation f us qs pts r b ∈ R.interps → pure_expr R.sorts b = false →
    lookup_interpretation R.interps f [] = .Ok (.Interpretation f us qs pts r b) ∧ (∃ T, unintTyOf R f = some T) ∧
      ∃ e ∈ C.sig.unint, e.1 = f

/-- **What the encoded input gives of the encoded interpretations whose bodies aren't pure**: for each that the input
looks up, of a function of the coverage, under some instances `gi` at which its body type checks, the encoded lambda at
these instances is closed, has no type parameters, is among the entries `Le` of the encoded program `Pe`, and its body
has the encoding of the type of the body, under some instances of `Pe`. -/
def InterpLamListed (C : Coverage) (R : InputRead) (Pe : Program) (Le : List LambdaEntry) : Prop :=
  ∀ f us qs pts r b, Interpretation.Interpretation f us qs pts r b ∈ R.interps → pure_expr R.sorts b = false →
    lookup_interpretation R.interps f [] = .Ok (.Interpretation f us qs pts r b) → (∃ T, unintTyOf R f = some T) →
    (∃ e ∈ C.sig.unint, e.1 = f) →
    ∃ gi, instances_ok R.program gi gi = true ∧
      (∃ U, type_of R.program gi [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b = some U) ∧
      let b' := encLamBody C.names (K_of C) R.program gi [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b
      let ps' := encParams C.names (zip_params qs (erase_all pts))
      mem_lambda ps' b' [] Le = true ∧ (∀ x, occurs_free x (.Lambda ps' b') = false) ∧ entryClosed ps' b' [] = true ∧
      ∀ U, type_of R.program gi [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b = some U →
        ∃ ge, instances_ok Pe ge ge = true ∧ type_of Pe ge [] (lamBodyCtx [] ps' []) b' = some (encTy C.names U)

/-! ## Erasures without type parameters -/

theorem noTPs_append : ∀ {ts us : List Ty}, noTPs ts = true → noTPs us = true → noTPs (append_types ts us) = true
  | [], _, _, h => h
  | t :: ts, us, h1, h2 => by
    simp only [noTPs, Bool.and_eq_true] at h1
    simp only [append_types, noTPs, Bool.and_eq_true]
    exact ⟨h1.1, noTPs_append h1.2 h2⟩

mutual
theorem noTP_erase : ∀ {t : Ty}, noTP t = true → noTP (erase t) = true
  | .TupleType ts, h | .ADTType _ ts, h => by simp only [noTP] at h; simp only [erase, noTP]; exact noTPs_erase h
  | .SetType t, h | .BagType t, h => by simp only [noTP] at h; simp only [erase, noTP]; exact noTP_erase h
  | .RefinementType _ t _, h => by simp only [noTP] at h; simp only [erase]; exact noTP_erase h
  | .MapType k v, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [erase, noTP, noTP_erase h.1, noTP_erase h.2, Bool.and_self]
  | .FunctionType ts t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [erase, noTP, noTPs_erase h.1, noTP_erase h.2, Bool.and_self]
  | .PiType ps t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [erase, noTP, noTPs_eraseP h.1, noTP_erase h.2, Bool.and_self]
  | .SigmaType ps t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [erase, noTP]
    exact noTPs_append (noTPs_eraseP h.1) (by simp [noTPs, noTP_erase h.2])
  | .TypeParameter _, h => by simp [noTP] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
theorem noTPs_erase : ∀ {ts : List Ty}, noTPs ts = true → noTPs (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true] at h
    simp only [erase_all, noTPs, noTP_erase h.1, noTPs_erase h.2, Bool.and_self]
theorem noTPs_eraseP : ∀ {ps : List Param}, noTPPs ps = true → noTPs (erase_params ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [noTPPs, Bool.and_eq_true] at h
    simp only [erase_params, noTPs, noTP_erase h.1, noTPs_eraseP h.2, Bool.and_self]
end

theorem noTPPs_zip : ∀ {ids : List Id} {ts : List Ty}, noTPs ts = true → noTPPs (zip_params ids ts) = true
  | [], _, _ => by simp [zip_params, noTPPs]
  | _ :: _, [], _ => by simp [zip_params, noTPPs]
  | _ :: ids, t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true] at h
    simp only [zip_params, noTPPs, Bool.and_eq_true]
    exact ⟨h.1, noTPPs_zip h.2⟩

/-! ## The theorem -/

section
variable {O : Oracle} {C : Coverage} {R : InputRead}

/-- **The closures of the lambdas of the interpretations whose bodies aren't pure have encodings**, the closures of
the encoded interpretations, which the encoded program `Pe` admits with its lambdas `Le` (`QLDS`). -/
theorem interpLamsEnc_of (hO : O.Sound) (hel : elemsOk C.plain = true) (hFA : FitAll C R)
    (har : sortArityCheck C R = true) (hW : ∀ a, lookup_sort R.sorts C.names.wbag ≠ .Ok a)
    (hQ : InterpsQuantOk C R) (hCQ : InterpsClosedQ R) (hIC : InterpsCovered C R) (hCE : ClosedLamEnc C R)
    {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort} {is2 : List Interpretation}
    {eqv2 : FunctionEquality} {ft2 : FunctionTypes}
    (hDe : ∀ t, declared_type R.sorts t = true → declared_type ss' (encTy C.names t) = true)
    {Le : List LambdaEntry} (hLe : InterpLamListed C R (.Program fs' cs' ss' is2 eqv2 ft2) Le) :
    InterpLamsEnc O C R (.Program fs' cs' ss' is2 eqv2 ft2) Le := by
  intro gt hgt ps b tys hd ctx ts u hm _ hpts hty
  obtain ⟨f, us, qs, pts, r, hmem, hpure, rfl, rfl⟩ :=
    mem_interpEntries (fun _ _ _ _ _ _ hm hp => (hQ _ _ _ _ _ _ hm hp).1) hm
  obtain ⟨-, hgap, hboQ, hntp, hnte, -⟩ := hQ _ _ _ _ _ _ hmem hpure
  obtain ⟨hlen, hdp⟩ := hCQ _ _ _ _ _ _ hmem hpure
  obtain ⟨hlk, hT, hcov⟩ := hIC _ _ _ _ _ _ hmem hpure
  obtain ⟨gi, hgi, ⟨U0, hU0⟩, hLm, hfree, hcl', hTy⟩ := hLe _ _ _ _ _ _ hmem hpure hlk hT hcov
  have hzt := param_types_zip (ids := qs) (ts := erase_all pts) (by rw [erase_all_length]; exact hlen)
  have hnz : noTPPs (zip_params qs (erase_all pts)) = true := noTPPs_zip (noTPs_erase hntp)
  have hcl : entryClosed (zip_params qs (erase_all pts)) b [] = true := by
    simp [entryClosed, hnz, hnte, noTPPs]
  -- the body, without type bindings
  have hty0 : type_of R.program gt [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b = some (erase u) := by
    rw [← lamBody_closed (env_subst O tys) [] hcl]; exact hty
  have e0 : U0 = erase u := type_of_unique (.of_ok hgi) (.of_ok hgt) hU0 hty0
  subst e0
  -- the types of the parameters
  have hpz : param_types (zip_params qs (erase_all pts)) = erase_all pts := hzt.1
  have hdp' : declared_types R.sorts (param_types (zip_params qs (erase_all pts))) = true := by rw [hpz]; exact hdp
  have hpk : ∀ t ∈ param_types (zip_params qs (erase_all pts)), (K_of C).paramOk t = true := fun t ht =>
    Bool.and_eq_true_iff.2 ⟨paramTyOk_declared har t (declared_types_mem _ hdp' t ht),
      keyOk_declared har t (declared_types_mem _ hdp' t ht)⟩
  have hpn : noBags C.names (param_types (zip_params qs (erase_all pts))) = true := declared_noBags hW _ hdp'
  have hgL : gapFree C.names (K_of C) (.Lambda (zip_params qs (erase_all pts)) b) = true := by
    simp only [gapFree, Bool.not_eq_true'] at hgap
    simp [gapFree, anyE, gapE, hgap]
    exact ⟨hpk, fun t ht => noBags_mem hpn t ht⟩
  have hctx : lamBodyCtx [] (zip_params qs (erase_all pts)) [] =
      interpCtx (.FunctionType (erase_all pts) (erase u)) qs := by
    simp only [lamBodyCtx, interpCtx, paramTysOf, hzt.2, hpz, subst_nils, erase_all_erase_all]
    exact QEquiv.append_params_nil' _
  have hbo := hboQ gi (.FunctionType (erase_all pts) (erase u)) hgi
    (by rw [← hctx]; simpa [resTyOf, erase_erase] using hU0)
  have hboL : bagsOk (K_of C) R.program gi [] [] (.Lambda (zip_params qs (erase_all pts)) b) = true := by
    simp only [bagsOk]
    rw [← hctx] at hbo
    exact hbo
  obtain ⟨Te, hTe, hEnc⟩ := hCE gi hgi _ b _ hnz hnte hU0 hgL hboL
  have hpnt : noTPs (param_types (zip_params qs (erase_all pts))) = true := noTPPs_types hnz
  have hk : Encoded.kindOf (K_of C) (.FunctionType (erase_all (subst_types [] (param_types (zip_params qs (erase_all pts)))))
      (erase u)) = Encoded.kindOf (K_of C) (.FunctionType ts u) := by
    rw [← subst_types_noTP (env_subst O tys) [] _ hpnt, hpts]
    simp only [Encoded.kindOf, kindsOf_erase, kindOf_erase]
  rw [hk] at hEnc
  -- the type of the body, under any instances
  have hU : ∀ gt0 U, instances_ok R.program gt0 gt0 = true →
      type_of R.program gt0 (env_subst O tys) (lamBodyCtx (env_subst O tys) (zip_params qs (erase_all pts)) []) b =
        some U → U = erase u := fun gt0 U hok0 h => by
    rw [lamBody_closed (env_subst O tys) [] hcl] at h
    exact type_of_unique (.of_ok hok0) (.of_ok hgi) h hU0
  have hq : QLt O C.names (sigOf C) R.program (.Program fs' cs' ss' is2 eqv2 ft2) Le (zip_params qs (erase_all pts)) b []
      tys (encParams C.names (zip_params qs (erase_all pts)))
      (encLamBody C.names (K_of C) R.program gi [] (lamBodyCtx [] (zip_params qs (erase_all pts)) []) b)
      (encTBs C.names tys) := by
    refine ⟨⟨rfl, hLm⟩, rfl, fun x hx => (by rw [hfree x] at hx; cases hx), ?_, ?_⟩
    · intro gt0 U _ hok0 h
      obtain rfl := hU gt0 U hok0 h
      obtain ⟨ge, hge, hte⟩ := hTy (erase u) hU0
      exact ⟨ge, hge, (lamBody_closed _ [] hcl').trans hte⟩
    · intro gt0 U hok0 h
      obtain rfl := hU gt0 U hok0 h
      unfold dropBodyOk
      cases hda : dropsAt C.names (sigOf C) (.FunctionType [] (erase u))
      · simp
      · obtain ⟨A, d, hu, hdd, hdt⟩ := dropsAt_fn hda
        have hA' : erase A = A := by
          have := erase_erase u
          rw [hu] at this
          simpa only [erase, Ty.BagType.injEq] using this
        rw [hu] at hU0
        obtain ⟨args, he⟩ := encLamBody_drop (N := C.names) (K := K_of C) hU0 hdd
          (by change (sigOf C).dropTys (encTy C.names (erase A)) = true; rw [hA']; exact hdt)
          (by change noBag C.names (erase A) = true; rw [hA']; exact dropsAt_noBag (hu ▸ hda))
        have hKe : (K_of C).elemTy A = A := hA'
        rw [hKe] at he
        rw [hu, he]
        simp [isDropCallAt, hdd, Inox.Input.tyEq, tyBeq_refl]
  refine ⟨Te, true, false, ctxKinds (K_of C) [], _, _, encTBs C.names tys, hEnc,
    tysAt_free hO hTe (tysRel_of_declared hO hW hd), fun hcmp => ?_, fun x kx hx _ => by simp [ctxKinds, ctx_type] at hx,
    qLt_qLD hO hDe hq, qLt_qLS hq⟩
  -- the arguments of compared functions
  obtain ⟨-, -, -, hA⟩ := closureFit_nil_of hel (hFA gi hgi) hO
  have hkk : kindsOf (K_of C) ts =
      kindsOf (K_of C) (erase_all (subst_types (env_subst O []) (param_types (zip_params qs (erase_all pts))))) := by
    rw [← kindsOf_erase (ts := ts), ← hpts, subst_types_noTP (env_subst O tys) (env_subst O []) _ hpnt]
  have hft : freeTP (.TupleType (param_types (zip_params qs (erase_all pts)))) = false := by
    simp only [freeTP]; exact freeTPs_of_noTPs hpnt
  rw [hkk] at hcmp ⊢
  have := hA _ (List.all_eq_true.2 hpk) hcmp
  rwa [resolve_noTP hO [] _ hft, ← resolve_noTP hO tys _ hft] at this

end

end Inox.BagInput
