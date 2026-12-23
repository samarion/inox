/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Assembled
public import Inox.BagInput.MergeFn
public import Inox.BagInput.Owned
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
# An input with bags has no solution where its encoding has none

`no_solution_fns`: where the checks of the coverage hold, the input `R0`, whose quantifiers may range
over functions next to bags, has no solution, if the encoded input `Re` has none under any oracle that
answers as determined and admits the lambdas `es` of `Re`. This is what `linkedWhy_sound` shows of `Re`,
with `es` those of `InputRead.lams`. The interpretations of the uninterpreted functions of `Re` that are
merges of maps are typed under the oracle of the encoded input, which admits them
(`mergeAdm_encoded`): merges are functions of the input that encode to themselves.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

theorem paramTyOk_key {S : CSig} {t : Ty} (ht : MergeTyped.keyTy t = true) : paramTyOk S t = true := by
  cases t <;> simp_all [MergeTyped.keyTy, paramTyOk]

/-- The types of keys and values of merges, other than primitive types and type parameters, that the
check of functions of the input takes: plain first-order types of the input (`PlainTy.plainTy`,
`FoTy`) that are their own encodings, mention no bag and whose sorts have the arities of the
signature. -/
def mergeWide (C : Coverage) (R0 : InputRead) (t : Ty) : Bool :=
  tyBeq (encTy C.names t) t && noBag C.names t && paramTyOk C.sig t &&
    PlainTy.plainTy R0.sorts (PlainTy.plainSorts R0.ctors R0.sorts) (fun _ => true) t &&
    foTy R0.sorts (foSorts R0.ctors R0.sorts) t

/-- What the merges at keys or values of a type of `mergeKeyTy (mergeWide C R0)` ask of the type. -/
structure MergeFit (O : Oracle) (C : Coverage) (R0 : InputRead) (t : Ty) : Prop where
  enc : encTy C.names t = t
  noBag : noBag C.names t = true
  param : paramTyOk C.sig t = true
  erase : erase t = t
  subst : subst_type [] t = t
  key : ∃ ok D E, KeyEq O R0.program R0.ctors R0.sorts t ok D E
  val : ∃ ok, ValEq O R0.program t ok

theorem mergeFit_of (hO : O.Sound) {C : Coverage} {R0 : InputRead} {cs : List Constructor}
    {ss : List ADTSort} {t : Ty} (h : mergeKeyTy (mergeWide C R0) cs ss t = true) :
    MergeFit O C R0 t := by
  simp only [mergeKeyTy, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨h, -⟩, -⟩
  · exact ⟨encTy_key h, noBag_key h, paramTyOk_key h, erase_key h, subst_type_key h,
      ⟨_, _, _, keyEq_key hO h⟩, ⟨_, valEq_key hO h⟩⟩
  · simp only [mergeWide, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨he, hn⟩, hp⟩, hpl⟩, hfo⟩ := h
    exact ⟨tyBeq_eq _ _ he, hn, hp, PlainTy.erase_plain hpl, subst_plain hpl,
      ⟨_, _, _, keyEq_plain hO (fs := R0.funs) (is := R0.interps) hpl hfo⟩,
      ⟨_, valEq_plain hO (fs := R0.funs) (is := R0.interps) hpl hfo⟩⟩

open Classical in
/-- The oracle of the encoded input admits the merges of maps, which are functions of the input that
encode to themselves. -/
theorem mergeAdm_encoded (hO : O.Sound) (hTW0 : O.TypingWF R0.program) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (hel : elemsOk C.plain = true) (hfit : FitAll C R0)
    (hfc : fnsForwardCheck C = true) {O1 : Oracle}
    (ha : O1.admits Re.program = encAdmits O R0.program Re.program C.names (relAt O C R0 Re)
      (fun _ => veq O R0.program) (elemsAt C) (sigOf C) C.fnKinds Re.program)
    {K V : Ty} (hK : MergeFit O C R0 K) (hV : MergeFit O C R0 V) : MergeAdm O1 Re.program K V := by
  intro m a b hma hmb hab
  rw [ha]
  unfold encAdmits
  split
  · next h =>
    obtain ⟨-, T, k, hm, e⟩ := h
    have hee : encTy C.names (mergeFnTy K V) = mergeFnTy K V := by
      simp [mergeFnTy, encTy, encTys, hK.enc, hV.enc]
    have hnb : noBag C.names (mergeFnTy K V) = true := by
      simp [mergeFnTy, noBag, noBags, hK.noBag, hV.noBag]
    have hG := hok.2.2.2.2.2
    simp only [Inox.Input.fnsCheck, Bool.and_eq_true, List.all_eq_true] at hG
    have hT : T = mergeFnTy K V := encTy_inj (N := C.names) (hG.2 _ hm).1.1 hnb (by rw [hee, e])
    subst hT
    obtain ⟨_, _, _, hK'⟩ := hK.key
    obtain ⟨_, hV'⟩ := hV.val
    refine decide_eq_true ⟨_, k, _, hm, e, hO.det (det_has_type_mergeFn hO hK' hV' hma hmb hab
      fun _ _ _ _ _ _ => hTW0.admits _ _), ?_⟩
    have hk : kindOf (K_of C) (mergeFnTy K V) = k := by
      have hki := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hfc).1 _ hm
      simp only [Bool.and_eq_true, fnKindIn] at hki
      obtain ⟨-, hki⟩ := hki
      split at hki
      · rename_i k' hk'
        rw [← kindEq_eq hki]
        exact pkind_kind C _ _ hk'
      · cases hki
    have hgt : instances_ok R0.program [] [] = true := by simp [instances_ok]
    obtain ⟨Te, hTe, -, harg⟩ := closureFit_nil_of hel (hfit _ hgt) hO
    have hkp : kindsOf (K_of C) (erase_all (subst_types (env_subst O [])
        (param_types (mergeParams K V m a b)))) =
        [.set (kindOf (K_of C) K), .map (kindOf (K_of C) K) (kindOf (K_of C) V),
          .map (kindOf (K_of C) K) (kindOf (K_of C) V)] := by
      simp [mergeParams, param_types, env_subst, subst_types, subst_type, hK.subst,
        hV.subst, erase_all, erase, hK.erase, hV.erase, kindsOf, Encoded.kindOf]
    have harg := harg (mergeParams K V m a b) (by
      simp [mergeParams, param_types, paramTyOk, hK.param, hV.param])
    rw [hkp] at harg
    rw [← hk]
    exact (rel_mergeFn hTe hK.enc hV.enc hK.noBag hV.noBag hma hmb hab rfl harg).toE
  · exact hTWF.admits _ _

end

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- What `FnsEncoded` asks of the elements of bags holds where the checks of `Owned.lean` do: what
remains is that evaluation keeps closures admissible in the encoded program (`Keeps`), at the encodings of
the types that quantifiers range over. -/
theorem fnsEncoded_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hne : R0.program ≠ Re.program) {Ls : List LambdaEntry} {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {plain : Ty → Prop} (hk : Keeps (fnOracle O C R0 Re Ls) Re.program plain)
    (hp : ∀ Te tys tys', TysAt (fnOracle O C R0 Re Ls) C.names (TeOf Te) (elemsAt C) tys tys' → ∀ t k,
      FnsTy (sigOf C) C.names (TeOf Te) (fun A => ∀ i, TeOf Te i A →
        OwnedC (fnOracle O C R0 Re Ls) Re.program C.names (relAt (fnOracle O C R0 Re Ls) C R0 Re)
          (elemsAt C) i)
        (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) t k → erase t = t →
          plain (encTy C.names ((fnOracle O C R0 Re Ls).resolve tys t))) :
    FnsEncoded (fnOracle O C R0 Re Ls) C R0 Re plain := by
  obtain ⟨-, hB, hfx⟩ := coverCheck_sigOf_fixed (encOracle_sound hO hTW hR hne : (fnOracle O C R0 Re Ls).Sound)
    (encOracle_answered hO hTW hR hne) hok h hi hc
  exact ⟨hk, hp, elems_of_check (encOracle_sound hO hTW hR hne)
    (encOracle_answered hO hTW hR hne) hok h hi hc hbl hel, own_of_check (sigOfCheck_sound hc).1 hbl hB hfx how⟩

/-- **The input has no solution where the encoded input has none** under the oracles that answer as
determined and admit its lambdas. -/
theorem no_solution_fns (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hE : O.ExtCoherent) (hTW0 : O.TypingWF R0.program) (hTWF : O.TypingWF Re.program) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hit : interpsTypedCheck (mergeWide C R0) Re Re.interps = true) (hfit : FitAll C R0)
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {plain : Ty → Prop} (hk : Keeps (fnOracle O C R0 Re Ls) Re.program plain)
    (hp : ∀ Te tys tys', TysAt (fnOracle O C R0 Re Ls) C.names (TeOf Te) (elemsAt C) tys tys' → ∀ t k,
      FnsTy (sigOf C) C.names (TeOf Te) (fun A => ∀ i, TeOf Te i A →
        OwnedC (fnOracle O C R0 Re Ls) Re.program C.names (relAt (fnOracle O C R0 Re Ls) C R0 Re)
          (elemsAt C) i)
        (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) t k → erase t = t →
          plain (encTy C.names ((fnOracle O C R0 Re Ls).resolve tys t)))
    {g : List (Id × Kind) → Expr → Kind}
    {lams : List (List Param × Expr)} {es : List LamEntry}
    (hfc : fnsCheck R0.program C g lams es = true) (hfs : fnSortsOk C R0 Re = true) (hvf : C.varFns = [])
    (hin : ∀ ps b ctx ps' b', (ps', b', ctx) ∈ es → (ps, b) ∈ lams → ∀ u, intOrBool u = true →
      (.FunctionType (param_types ps) u, .fn ((param_types ps).map ibKind) (ibKind u)) ∈ C.fnKinds →
      lamBodyTy R0.program ps b (capCtx C.names C.fnKinds (.Lambda ps b) ctx) = some (erase u) →
      capsWf ps b (capCtx C.names C.fnKinds (.Lambda ps b) ctx) = true → ∀ vars,
      (∀ x kx, (capKinds C.names C.fnKinds ctx).lookup x = some kx → occurs_free x (.Lambda ps b) = true →
        ∃ v, lookup_var vars x = .Ok v ∧ CapQ O R0.program C.names C.fnKinds ctx x v) →
      admitted O R0.program (.FunctionType (param_types ps) u) (.ClosureV ps b (.Env [] vars)) = true)
    (hno : ∀ O1 : Oracle, O1.Sound → O1.Answered → O1.Respects → O1.ExtCoherent →
      O1.AdmitsLams Re.program es → InputRead.InterpsTyped O1 Re → ∀ vs, ¬ InputSolution O1 Re vs) :
    ∀ vs, ¬ InputSolution O R0 vs := by
  intro vs hs
  have hs' : Solves O R0 vs := by
    simp only [coverCheck, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨hty, hq⟩ := hs
    have e : R0.vars.map (fun p => R0.tyOf p.1 p.2) = R0.vars.map Prod.snd := by
      simp [InputRead.tyOf, h.1.1.1.1.2]
    rw [e] at hty
    exact ⟨hty.imp fun _ _ h => h.elim (·.2.1) (·.1), hq⟩
  have hel0 : elemsOk C.plain = true := by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.2
  obtain ⟨O1, h1, h2, h3, h4, h5, ha, vs', hs1⟩ :=
    solution_admitsLams hO hTW hR hE hTWF hok h hi hc hU hne htot hf
      (fnsEncoded_of hO hTW hR hok h hi hc hne hbl how hel hk hp) hfs hvf hfc hin hs'
  exact hno O1 h1 h2 h3 h4 h5
    (interpsTyped_of_check (R := Re) (is := Re.interps) h1
      (fun K V hK hV => mergeAdm_encoded hO hTW0 hTWF hok hel0 hfit (fnsCheck_sound hfc).2.2.2.1 ha
        (mergeFit_of hO hK) (mergeFit_of hO hV)) hit) vs' hs1

end

end Inox.BagInput
