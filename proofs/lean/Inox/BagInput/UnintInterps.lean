/- Copyright 2009-2026 EPFL, Lausanne -/
-- SPDX-License-Identifier: Apache-2.0
import Inox.BagInput.ContractsKeeps
import Inox.BagInput.UnintTypes

/-!
# The interpretations of the uninterpreted functions that definitions call

A solution of an input interprets its uninterpreted functions, and the interpretations are of their
types (`InputRead.InterpsTyped`). Here, the encoded input interprets them as what the encoder makes of
these interpretations (`encInterps`):

* `interpsEncodable_of`: an interpretation of the input is pure and type checks (`closed_checks`), so
  the encoder covers it (`InterpsEncodable`);
* `interp_rel`: the closure of an interpretation relates to the closure of its encoding, which is
  admissible in the encoded program;
* `encInterps_typed`: the encoded interpretations are of the types of the functions in the encoded
  input, as `InterpsTyped` asks.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

/-! ## The closures of interpretations -/

theorem encParams_interpParams (N : Names) : ∀ (ps : List Id) (ts : List Ty),
    encParams N (interpParams ps ts) = interpParams ps (encTys N ts)
  | [], _ => by simp [interpParams, encParams]
  | x :: ps, [] => by simp [interpParams, encParams, encTys, encTy, encParams_interpParams N ps []]
  | x :: ps, t :: ts => by simp [interpParams, encParams, encTys, encParams_interpParams N ps ts]

theorem ids_fit_interpParams : ∀ {ps : List Id} {ts : List Ty},
    erase_all (param_types (interpParams ps ts)) = ts → ids_fit_exactly ps ts = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [interpParams, param_types] at h
  | _ :: _, [], h => by simp [interpParams, param_types] at h
  | _ :: ps, _ :: ts, h => by
    simp only [interpParams, param_types, erase_all, List.cons.injEq] at h
    simp only [ids_fit_exactly]
    exact ids_fit_interpParams h.2

theorem interpClosure_fn {ts : List Ty} {u : Ty} {ps : List Id} {b : Expr} :
    interpClosure (.FunctionType ts u) ps b = .ClosureV (interpParams ps ts) b (.Env [] []) := rfl

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- The closure of an interpretation of the input that type checks is one that the encoder covers. -/
theorem interp_enc (hO : O.Sound) (h : coverCheck L C R0 Re = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0) (hco : ∀ g ts, (K_of C).callOk g ts = true)
    {gt : List Inst} (hgt : instances_ok R0.program gt gt = true)
    {ts : List Ty} {u : Ty} (hd : declared_type R0.sorts (.FunctionType ts u) = true)
    (hts : erase_all ts = ts) (hu : erase u = u) {qs : List Param} {b : Expr}
    (hq : erase_all (param_types qs) = ts) (hp : pure_expr R0.sorts b = true)
    (hT : type_of R0.program gt [] (zip_params (param_ids qs) ts) b = some u) :
    PureEnc O C.names (sigOf C) (elemsAt C) (K_of C) R0.ctors R0.sorts R0.program gt (O.lambdas R0.program) u qs b [] [] := by
  have hel : elemsOk C.plain = true := by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.2
  have hW := plainCheck_sort hpl
  have hck : value_checks O R0.program gt (O.lambdas R0.program) (.FunctionType ts u) (.ClosureV qs b (.Env [] [])) = true :=
    value_checks_closed hts hu hq hp hT
  have hbody : bodyCtx [] [] qs = zip_params (param_ids qs) ts := by
    simp only [bodyCtx, subst_nils, hq, hts, QEquiv.append_params_nil']
  exact pureEnc_of_fit hel hfit.1 hO hgt har (fitBase_eqSorts hfit.2) hW
    (fun c s fl hm => ⟨(plainCheck_mem hpl c s fl hm).1, declared_noBagPs hW fl (plainCheck_mem hpl c s fl hm).2⟩)
    ((instances_declared hUD (declCheck_funs hdc) hgt).mono fun u h =>
      declared_noBag hW u h) hco hd hck

/-- The context without variables of an interpretation. -/
theorem interp_ctx {gt : List Inst} {ts : List Ty} {u : Ty} {qs : List Param} {b : Expr}
    (hts : erase_all ts = ts) (hu : erase u = u) (hq : erase_all (param_types qs) = ts)
    (hp : pure_expr R0.sorts b = true)
    (hT : type_of R0.program gt [] (zip_params (param_ids qs) ts) b = some u) :
    PureCtx O R0.program gt (O.lambdas R0.program) u qs b [] [] [] := by
  have hbody : bodyCtx [] [] qs = zip_params (param_ids qs) ts := by
    simp only [bodyCtx, subst_nils, hq, hts, QEquiv.append_params_nil']
  exact ⟨hp, rfl, rfl, by simp [ctx_bound], by simp [captured_typed], by
      simp only [bodyTy, env_subst]; exact (congrArg (type_of _ _ _ · _) hbody).trans (hT.trans (by rw [hu]))⟩

/-- The body of an interpretation of the input that type checks is one that the encoder covers. -/
theorem interp_enc_body (hO : O.Sound) (h : coverCheck L C R0 Re = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0) (hco : ∀ g ts, (K_of C).callOk g ts = true)
    {gt : List Inst} (hgt : instances_ok R0.program gt gt = true)
    {ts : List Ty} {u : Ty} (hd : declared_type R0.sorts (.FunctionType ts u) = true)
    (hts : erase_all ts = ts) (hu : erase u = u) {qs : List Param} {b : Expr}
    (hq : erase_all (param_types qs) = ts) (hp : pure_expr R0.sorts b = true)
    (hT : type_of R0.program gt [] (zip_params (param_ids qs) ts) b = some u) :
    gapFree C.names (K_of C) b = true ∧
      bagsOk (K_of C) R0.program gt [] (zip_params (param_ids qs) ts) b = true := by
  have hbody : bodyCtx [] [] qs = zip_params (param_ids qs) ts := by
    simp only [bodyCtx, subst_nils, hq, hts, QEquiv.append_params_nil']
  obtain ⟨hg, hbo, -⟩ := interp_enc hO h hfit hpl har hdc hUD hco hgt hd hts hu hq hp hT []
    (interp_ctx hts hu hq hp hT)
  simp only [env_subst, bagsOk] at hbo
  exact ⟨gapFree_body hg, by rwa [show append_params _ [] = _ from hbody] at hbo⟩

/-- The closure of an interpretation of the input that type checks is one that the encoder covers. It
relates to the closure of its encoding, and that one checks in the encoded program. -/
theorem interp_rel (hO : O.Sound) (hTW : O.Answered) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0) (hco : ∀ g ts, (K_of C).callOk g ts = true)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true) (Ls : List LambdaEntry)
    {gt : List Inst} (hgt : instances_ok R0.program gt gt = true)
    {ts : List Ty} {u : Ty} (hd : declared_type R0.sorts (.FunctionType ts u) = true)
    (hts : erase_all ts = ts) (hu : erase u = u) {qs : List Param} {b : Expr}
    (hq : erase_all (param_types qs) = ts) (hp : pure_expr R0.sorts b = true)
    (hT : type_of R0.program gt [] (zip_params (param_ids qs) ts) b = some u) :
    let b' := enc C.names (K_of C) R0.program gt [] (zip_params (param_ids qs) ts) b
    Rel O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
        (kindOf (K_of C) (.FunctionType ts u)) (.ClosureV qs b (.Env [] []))
        (.ClosureV (encParams C.names qs) b' (.Env [] [])) ∧
      admissible O Re.program Ls (encTy C.names (.FunctionType ts u))
        (.ClosureV (encParams C.names qs) b' (.Env [] [])) = true := by
  intro b'
  have hck : value_checks O R0.program gt (O.lambdas R0.program) (.FunctionType ts u) (.ClosureV qs b (.Env [] [])) = true :=
    value_checks_closed hts hu hq hp hT
  have hbody : bodyCtx [] [] qs = zip_params (param_ids qs) ts := by
    simp only [bodyCtx, subst_nils, hq, hts, QEquiv.append_params_nil']
  obtain ⟨hg, hbo, Te, hTe, hF, hA⟩ := interp_enc hO h hfit hpl har hdc hUD hco hgt hd hts hu hq hp hT []
    (interp_ctx hts hu hq hp hT)
  simp only [env_subst] at hbo hF hA
  have hTl : type_of R0.program gt [] [] (.Lambda qs b) = some (.FunctionType ts u) := by
    have : type_of R0.program gt [] (bodyCtx [] [] qs) b = some u := by rw [hbody]; exact hT
    show type_of (Pin R0.funs R0.ctors R0.sorts R0.interps _ _) gt [] [] (.Lambda qs b) = _
    simp only [type_of]
    rw [show type_of (Pin R0.funs R0.ctors R0.sorts R0.interps _ _) gt [] (append_params _ []) b = some u from this]
    simp only [subst_nils, hq, hts]
  have hr := closure_rel (O := O) (P := Re.program) (R := relAt O C R0 Re) (E := fun _ => veq O R0.program)
    hF hTl hg hbo (vars := []) (vars' := []) hTe hA (fun x t _ hx => by simp [ctx_type] at hx)
  simp only [encTBs] at hr
  rw [encLamBody_of_none (hK := by simp [K_of, K0]), hbody] at hr
  refine ⟨hr, ?_⟩
  · have := (admHooksD_of hO hTW hok h hi hc hb hpf hef hdc hUD hIF (Ls := Ls) gt hgt).closure ts u qs b [] [] []
      _ _ [] [] hck (by simp [ctx_bound]) (by simp [captured_typed]) (by
        simp only [env_subst]
        rw [show append_params _ [] = _ from hbody]
        exact (congrArg (is_type (erase u)) hT).trans (by simp [is_type, hu])) hr (fun x v t h => by simp [lookup_var] at h)
      (fun x v h => by simp [lookup_var] at h)
      (.inl ⟨hp, rfl, rfl, hg, hbo, rfl, rfl, by
        simp only [env_subst]; rw [hbody, encLamBody_of_none (hK := by simp [K_of, K0])]⟩)
    have he : erase (.FunctionType ts u) = .FunctionType ts u := by simp [erase, hts, hu]
    have := admissible_of_encChk (O := O) (R0 := R0) (Re := Re) (N := C.names) (L := Ls)
      (T := .FunctionType ts u) (by rw [he]; exact hd) this
    rwa [he] at this

end

/-! ## The interpretations of the encoded input -/

/-- The oracle's lambdas of the input `R0` have pure bodies. -/
def _root_.Inox.Semantics.Oracle.LamsPure (O : Oracle) (R0 : InputRead) : Prop :=
  ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas R0.program) = true → pure_expr R0.sorts b = true

/-- Whether the uninterpreted function `f` of the input, of the type `T'` in the encoded input `Re`, has
a type of functions without refinements, of the sorts of the input, whose values have encodings
(`foPosTyCheck`, with the sorts `F`), and whose encoded type is `T'`. Under total functions, `ResultsRefined` asks for typed
results also where the arguments break the invariants of their types; the results or all arguments
are of types without these. -/
def unintCallOk (C : Coverage) (F : List (Id × List Ty × Kind)) (R0 Re : InputRead) (f : Id) (T' : Ty) : Bool :=
  match unintTyOf R0 f with
  | some (.FunctionType ts u) =>
    tyEq (encTy C.names (.FunctionType ts u)) T' && tysEq (erase_all ts) ts && tyEq (erase u) u &&
      declared_type R0.sorts (.FunctionType ts u) &&
      (match pkind C [] (.FunctionType ts u) with
        | some k => foPosTyCheck C F C.elems (.FunctionType ts u) k
        | none => false) &&
      (!Re.total || argTyOk Re.ctors Re.sorts (encTy C.names u) ||
        (encTys C.names ts).all (argTyOk Re.ctors Re.sorts))
  | _ => false

/-- The bases of the types of results of contracts next to uninterpreted functions: those of
`bagBaseCheck`, and types without refinements of `foPosTyCheck`, with the sorts `F`, and their
encodings. -/
def resultBaseCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (T T' : Ty) (k : Kind) : Bool :=
  bagBaseCheck C T T' k || tyEq (erase T) T && tyEq T' (encTy C.names T) && foPosTyCheck C F C.elems T k

/-- The encoded input doesn't declare the functions that drop the keys of multiplicity 0 from the encodings of bags
as uninterpreted functions: the checker interprets them, and their typing is not asked of the interpretations. -/
def dropUndeclared (C : Coverage) (Re : InputRead) : Bool :=
  match C.plain.sig.drop with
  | some (w, d) => Re.unintTys.all fun p => p.1 != w && p.1 != d
  | none => true

theorem dropUndeclared_spec {C : Coverage} {Re : InputRead} (h : dropUndeclared C Re = true) {f : Id}
    {tparams : List Id} {T : Ty} (hm : (f, tparams, T) ∈ Re.unintTys) {us : List Ty} {ps : List Id}
    {pts : List Ty} {r : Ty} {b : Expr}
    (hd : Interpretation.Interpretation f us ps pts r b ∈ dropInterpsOf C.names C.plain.sig) : False := by
  unfold dropInterpsOf at hd
  unfold dropUndeclared at h
  split at hd
  · next w d hS =>
    rw [hS] at h
    have h := List.all_eq_true.1 h _ hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [Inox.Bags.dropInterps, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hd
    obtain ⟨T, -, e | e⟩ := hd <;>
      simp only [Inox.Bags.walkInterp, Inox.Bags.dropInterp, Interpretation.Interpretation.injEq] at e
    · exact h.1 e.1
    · exact h.2 e.1
  · cases hd

/-- Whether the uninterpreted functions of the encoded input are those of merges of maps, whose
interpretations are typed, and the ones of the coverage, whose encodings are (`unintCallOk`), and the functions
that drop the keys of multiplicity 0 aren't among them. -/
def unintInterpsCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (R0 Re : InputRead) : Bool :=
  Re.contracts.all (keepContract C R0 Re (some (resultBaseCheck C F))) && typesBelow C C.elems && unintsAtCheck C R0 &&
    C.sig.unint.all (fun u => Re.unintTys.any fun p => p.1 == u.1 && p.2.1.isEmpty) &&
    Re.unintTys.all (fun p => !p.2.1.isEmpty ||
      C.sig.unint.any (fun u => u.1 == p.1) && unintCallOk C F R0 Re p.1 p.2.2) &&
    ((mergeInterps C.plain.sig Re).all (fun | .Interpretation _ tps _ _ _ _ => !tps.isEmpty) &&
      dropUndeclared C Re) &&
    mergesTypedCheck (mergeWideOf C R0) Re (mergeInterps C.plain.sig Re)

/-- What `unintCallOk` says of the type of an uninterpreted function. -/
theorem unintCallOk_spec {C : Coverage} {F : List (Id × List Ty × Kind)} {R0 Re : InputRead} {f : Id} {T' : Ty}
    (h : unintCallOk C F R0 Re f T' = true) : ∃ ts u, unintTyOf R0 f = some (.FunctionType ts u) ∧
      T' = encTy C.names (.FunctionType ts u) ∧ erase_all ts = ts ∧ erase u = u ∧
      declared_type R0.sorts (.FunctionType ts u) = true ∧
      foPosTyCheck C F C.elems (.FunctionType ts u) (Encoded.kindOf (K_of C) (.FunctionType ts u)) = true ∧
      (Re.total = true → argTyOk Re.ctors Re.sorts (encTy C.names u) = true ∨
        ∀ t ∈ encTys C.names ts, argTyOk Re.ctors Re.sorts t = true) := by
  unfold unintCallOk at h
  split at h
  · next ts u hT =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    split at h5
    on_goal 2 => cases h5
    next k hk =>
    rw [← pkind_kind C _ _ hk] at h5
    exact ⟨ts, u, hT, (tyEq_eq h1).symm, tysEq_eq h2, tyEq_eq h3, h4, h5, fun ht => by
      rcases h6 with (h6 | h6) | h6
      · rw [ht] at h6; cases h6
      · exact .inl h6
      · exact .inr h6⟩
  · cases h

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead} {F : List (Id × List Ty × Kind)}

/-- An uninterpreted function of the coverage has an interpretation in the input, whose closure has
parameters of the types of the function, and whose body the encoder covers. -/
theorem interp_of (hO : O.Sound) (h : coverCheck L C R0 Re = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0) (hco : ∀ g ts, (K_of C).callOk g ts = true)
    (hit : InputRead.InterpsTyped O R0) (hL : O.LamsPure R0) {f : Id} {ts : List Ty} {u : Ty}
    (hT : unintTyOf R0 f = some (.FunctionType ts u)) (hts : erase_all ts = ts) (hu : erase u = u)
    (hd : declared_type R0.sorts (.FunctionType ts u) = true) :
    ∃ ps pts r b, lookup_interpretation R0.interps f [] = .Ok (.Interpretation f [] ps pts r b) ∧
      erase_all (param_types (interpParams ps ts)) = ts ∧
      InterpEncodable C R0 (.FunctionType ts u) ps b (interpInsts C R0 (.FunctionType ts u) ps b) ∧
      O.has_type R0.program (.Env [] []) (interpClosure (.FunctionType ts u) ps b) (.FunctionType ts u) =
        true := by
  have hm := unintTyOf_mem hT
  obtain ⟨ps0, _, _, b0, hm0⟩ := hit.2.1 f _ hm
  obtain ⟨ps, pts, r, b, hl⟩ := lookup_interpretation_of_mem hm0
  have ht := hit.2.2 f [] _ hm [] ps _ _ b (lookup_interpretation_mem hl).1 rfl
  simp only [List.zip_nil_right, Inox.Joined.tyAt_nil] at ht
  have he : erase (.FunctionType ts u) = .FunctionType ts u := by simp only [erase, hts, hu]
  obtain ⟨gt, hgt, hq, hp, hty⟩ := QEquiv.closed_checks (P := R0.program) hO.toSoundRest hL he ht.1.1
  rw [param_ids_interpParams] at hty
  obtain ⟨hg, hbo⟩ := interp_enc_body hO h hfit hpl har hdc hUD hco hgt hd hts hu hq hp
    (by rw [param_ids_interpParams]; exact hty)
  rw [param_ids_interpParams] at hbo
  refine ⟨ps, pts, r, b, hl, hq, interpInsts_spec (gt := gt) ⟨hgt, hp, ?_, hg, ?_⟩, ht.2.1⟩
  · simp only [interpCtx, paramTysOf, resTyOf, hts, hu]; exact hty
  · simp only [interpCtx, paramTysOf, hts]; exact hbo

/-- What `unintInterpsCheck` says of each uninterpreted function of the coverage. -/
theorem unintInterpsCheck_unint (hck : unintInterpsCheck C F R0 Re = true) {f : Id} {is : List Nat}
    {ks : List Kind} {k : Kind} (hm : (f, is, ks, k) ∈ C.sig.unint) :
    is = [] ∧ ∃ T', (f, [], T') ∈ Re.unintTys ∧ unintCallOk C F R0 Re f T' = true := by
  simp only [unintInterpsCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hck
  obtain ⟨⟨⟨⟨⟨-, ha⟩, hu⟩, hp⟩, -⟩, -⟩ := hck
  have h1 := List.all_eq_true.1 ha _ hm
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h1
  obtain ⟨⟨g, tp, T'⟩, hg, rfl, rfl⟩ := hu _ hm
  refine ⟨h1.1.1, T', hg, ?_⟩
  rcases hp _ hg with h2 | h2
  · simp at h2
  · exact h2.2

/-- The interpretations of the input that are typed are those that the encoder covers. -/
theorem interpsEncodable_of (hO : O.Sound) (h : coverCheck L C R0 Re = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0)
    (hck : unintInterpsCheck C F R0 Re = true) (hit : InputRead.InterpsTyped O R0) (hL : C.sig.unint ≠ [] → O.LamsPure R0)
    (hco : C.sig.unint ≠ [] → ∀ g ts, (K_of C).callOk g ts = true) :
    InterpsEncodable C R0 := by
  intro f is ks k hm T hT
  obtain ⟨-, T', -, hT'⟩ := unintInterpsCheck_unint hck hm
  obtain ⟨ts, u, hT1, -, hts, hu, hd, -⟩ := unintCallOk_spec hT'
  rw [hT] at hT1
  cases hT1
  obtain ⟨ps, pts, r, b, hl, hq, he, -⟩ := interp_of hO h hfit hpl har hdc hUD (hco (List.ne_nil_of_mem hm)) hit (hL (List.ne_nil_of_mem hm)) hT hts hu hd
  exact ⟨ps, pts, r, b, _, hl, ids_fit_interpParams hq, he⟩

/-- What `Funs` assumes of the uninterpreted functions of the coverage, with the encoded
interpretations. -/
theorem unintsAt_of (hO : O.Sound) (h : coverCheck L C R0 Re = true)
    (hi : Re.interps = allInterps C R0 Re)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0)
    (hck : unintInterpsCheck C F R0 Re = true) (hit : InputRead.InterpsTyped O R0) (hL : C.sig.unint ≠ [] → O.LamsPure R0)
    (hco : C.sig.unint ≠ [] → ∀ g ts, (K_of C).callOk g ts = true) :
    UnintsAt C R0.program Re.program (elemsAt C) := by
  have hel : elemsOk C.plain = true := by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.2
  have hE := interpsEncodable_of hO h hfit hpl har hdc hUD hck hit hL hco
  have hck' := hck
  simp only [unintInterpsCheck, Bool.and_eq_true, List.all_eq_true (l := mergeInterps _ _)] at hck
  refine fun f is ks k hu => unints_sigOf_fit hfit.1 hck.1.1.1.1.2 hE (fun g ps pts r b' hm hg => ?_) f is ks k hu
  obtain ⟨-, -, T, k', us, _, _, b, hT, hl, rfl, rfl, rfl⟩ := encInterp_spec hg
  refine ⟨encTys C.names (erase_all (paramTysOf T)), encTy C.names (erase (resTyOf T)), ?_⟩
  show lookup_interpretation Re.interps g [] = _
  rw [hi, allInterps, lookup_interpretation_append]
  · exact lookup_encInterps hg hm
  · rintro g' us' ps' _ _ b' hm rfl
    rcases List.mem_append.1 hm with hm | hm
    · simpa using hck.1.2.1 _ hm
    · obtain ⟨T, e⟩ := dropInterpsOf_tps hm
      cases e

/-- The results of a function value of its type are of the type of its result at all arguments, where the
results or the arguments are of types without refinements or invariants (`argTyOk`). -/
theorem resultsRefined_of (hO : O.Sound) (hTW : O.Answered) {R : InputRead} {ts : List Ty} {u : Ty} {v : Value}
    (hv : FunTyped O R (.FunctionType ts u) v)
    (h : argTyOk R.ctors R.sorts u = true ∨ ∀ t ∈ ts, argTyOk R.ctors R.sorts t = true) :
    ResultsRefined O R (.FunctionType ts u) v := by
  intro xs hxs n r hr
  obtain ⟨h1, h2⟩ := (hv.2.2 xs hxs).answer hTW n r hr
  rcases h with h | h
  · exact has_type_arg hO hTW (ofTy_of_base u h1) h
  · exact h2 (have_types_arg hO hTW (args_ofTy hxs) h)

/-- **The interpretations of the encoded input are of the types of its uninterpreted functions**, under
the oracle `varOracle`, where those of the input are and evaluation of the encoded program keeps the values
that the semantics admits (`KeepsAdmitted`). -/
theorem allInterps_typed (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.TypingWF Q) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Re.interps = allInterps C R0 Re) (hc : sigOfCheck C = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    (hfc : fnsForwardCheck C = true) {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain)
    (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F)
    [KeepsAdmitted (varOracle O C R0 Re Ls) Re.program]
    (hck : unintInterpsCheck C F R0 Re = true) (hit : InputRead.InterpsTyped O R0) (hL : C.sig.unint ≠ [] → O.LamsPure R0)
    (hco : C.sig.unint ≠ [] → ∀ g ts, (K_of C).callOk g ts = true) :
    InputRead.InterpsTyped (varOracle O C R0 Re Ls) Re := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hU := unintsAt_of hO h hi hfit hpl har hdc hUD hck hit hL hco
  have hi' := allInterps_merges hi
  have hcov := tysAt_cover hO1 hT1 hok h hi' hc (Q := (sigOf C).quant)
  have hty1 : ∀ env v t, (varOracle O C R0 Re Ls).has_type R0.program env v t = O.has_type R0.program env v t :=
    encOracle_has_type
  have hck' := hck
  simp only [unintInterpsCheck, Bool.and_eq_true, List.all_eq_true (l := Re.unintTys)] at hck'
  obtain ⟨⟨⟨⟨⟨⟨hcon, htb⟩, -⟩, -⟩, hun⟩, hne'⟩, hmt⟩ := hck'
  refine ⟨?_, fun f T hm => ?_, fun f tparams T hm tps ps pts r b hmi hl => ?_⟩
  · obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
    obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi' hc
    have r0 := Inox.Bridge.resolve_empty hO1
    exact contractsHold_of_keep (sigOf_extends hfa) hB (sigOk_sound hok.1)
      (funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU) (encOracle_respects hO hTW hR hne) hT1 hcov
      (fun b hb => by
        cases hb
        have hown := own_of_check hbl hB hfx how
        refine ⟨plain, ⟨hk.keeps, fun t k ha hb he => by
          have := hk.plain C.elems [] [] hcov t k (.base (.base ha hb) trivial) he
          rwa [r0] at this, hown, elems_of_check hO1 hT1 hok h hi' hc hbl hel⟩, fun T T' k hr => ?_⟩
        simp only [resultBaseCheck, Bool.or_eq_true, Bool.and_eq_true] at hr
        rcases hr with hr | ⟨⟨h1, h2⟩, h3⟩
        · exact bagBaseCheck_sound (sigOf_extends hfa) hown T T' k hr
        · have he := tyEq_eq h1
          obtain ⟨-, hp, -⟩ := foPos_enc hO hTW hR (hTWF _) hok h hi' hc hU hne htot hsc hbl how hel hf hEx hk
            htb hcov hD h3 he
          rw [r0] at hp
          exact .inr (.inr ⟨he, tyEq_eq h2, hp⟩))
      (contractsHold_congr (encOracle_sameAt hO hTW hR hne) hty1 hit.1) hcon
  · have h1 := hun _ hm
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.any_eq_true,
      beq_iff_eq] at h1
    obtain ⟨⟨u, hu, rfl⟩, h1⟩ := h1
    obtain ⟨ts, w, hT, -, hts, hw, hd, -⟩ := unintCallOk_spec h1
    obtain ⟨ps, _, _, b, hl, -⟩ := interp_of hO h hfit hpl har hdc hUD (hco (List.ne_nil_of_mem hu)) hit (hL (List.ne_nil_of_mem hu)) hT hts hw hd
    obtain ⟨pts, r, b', he⟩ : ∃ pts r b', encInterp C R0 u.1 = some (.Interpretation u.1 [] ps pts r b') :=
      ⟨_, _, _, by simp only [encInterp, hl, hT]; rfl⟩
    exact ⟨ps, _, _, b', by
      rw [hi]
      exact List.mem_append_right _ (List.mem_filterMap.2 ⟨u, hu, he⟩)⟩
  · rw [hi] at hmi
    rcases List.mem_append.1 hmi with hmi | hmi
    on_goal 1 => rcases List.mem_append.1 hmi with hmi | hmi
    on_goal 2 => exact (dropUndeclared_spec hne'.2 hm hmi).elim
    · refine mergesTyped_of_check hO1 (fun K V hK hV => ?_) hmt hm hmi hl
      by_cases hx : exactFns C = []
      · exact fun _ _ _ _ _ _ => (varOracle_typingWF hO hTW hR hne hx (hTWF _)).admits _ _
      · have hw : mergeWideOf C R0 = mergeWide C R0 := by
          funext t; simp [mergeWideOf, List.isEmpty_iff, hx]
        rw [hw] at hK hV
        have hel : elemsOk C.plain = true := by
          simp only [coverCheck, Bool.and_eq_true] at h
          exact h.1.1.1.1.1.1.1.2
        exact mergeAdm_encoded hO (hTWF _) (hTWF _) hok hel hfit.1 hfc (mergeFit_of hO hK) (mergeFit_of hO hV)
    · obtain ⟨u, hu, he⟩ := List.mem_filterMap.1 hmi
      obtain ⟨rfl, rfl, -⟩ := encInterp_spec he
      cases List.length_eq_zero_iff.1 hl
      have h1 := hun _ hm
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
      obtain ⟨ts, w, hT, rfl, hts, hw, hd, hfo, har'⟩ := unintCallOk_spec h1.2
      obtain ⟨qs, _, _, c, hl0, hq, ⟨hgt, hp, hty, -, -⟩, hht⟩ :=
        interp_of hO h hfit hpl har hdc hUD (hco (List.ne_nil_of_mem hu)) hit (hL (List.ne_nil_of_mem hu)) hT hts hw hd
      simp only [encInterp, hl0, hT, Option.some.injEq, Interpretation.Interpretation.injEq, true_and] at he
      obtain ⟨rfl, -, -, rfl⟩ := he
      simp only [interpCtx, paramTysOf, resTyOf, hts, hw] at hty ⊢
      obtain ⟨hr, ha⟩ := interp_rel hO1 hT1 hok h hi' hc hfit hpl har hdc hUD (hco (List.ne_nil_of_mem hu)) hIF hb hpf hef
        ((varOracle O C R0 Re Ls).lambdas Re.program) hgt hd hts hw hq hp
        (by rw [param_ids_interpParams]; exact hty)
      rw [param_ids_interpParams, encParams_interpParams] at hr ha
      have hpos := (foPos_enc hO hTW hR (hTWF _) hok h hi' hc hU hne htot hsc hbl how hel hf hEx hk htb hcov
        hD hfo (by simp only [erase, hts, hw])).2.1
      rw [Inox.Bridge.resolve_empty hO1] at hpos
      have hht' := hpos.pair [] [] _ _ ⟨hr.toE, ha⟩ (by rw [hty1]; exact hht)
      simp only [List.zip_nil_right, Inox.Joined.tyAt_nil]
      have hft := funTyped_of_has_type (T := encTy C.names (.FunctionType ts w)) hO1 hT1
        (by simp [encTy, isArrow]) hht'
      refine ⟨hft, hht', fun ht => ?_⟩
      exact resultsRefined_of hO1 hT1 hft (har' ht)

end

end Inox.BagInput
