/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypeOfFilter
import Inox.BagInput.PolyFns

/-!
# The calls of functions with type parameters

`callsOk C P xs e` checks that `e`, in the scope of the type parameters `xs`, calls the functions
with type parameters of the coverage (and builds datatypes whose invariant or equality is one)
only at as many type arguments as they have, each of `argOkC`: its type parameters are of `xs`,
its bags whose elements mention them are of elements of their own type, and it is of `okTy`. Then
at types `us` for `xs` whose erasures are of `okTy` and without type parameters, every lookup of
typing `e` is a key of `polyKey C` (`lookupsIn_callsOk`), so typing keeps its type when only the
instances of `instOk C` are kept (`type_of_poly`), and those instances are well typed among
themselves when the bodies of the program pass the check (`instances_ok_poly`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input

variable {C : Coverage}

/-! ## Monotonicity of `anyE` -/

section
variable {p p' : Expr → Bool} {q : Ty → Bool}

set_option linter.unusedSimpArgs false in
theorem anyE_mono_lt (hp : ∀ e, p' e = false → p e = false) : ∀ n : Nat,
    (∀ e : Expr, sizeOf e < n → anyE p' q e = false → anyE p q e = false) ∧
      (∀ es : List Expr, sizeOf es < n → anyL p' q es = false → anyL p q es = false) ∧
      ∀ es : List ExprPair, sizeOf es < n → anyPairs p' q es = false → anyPairs p q es = false
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hpp⟩ := anyE_mono_lt hp n
    refine ⟨fun e h ha => ?_, fun es h ha => ?_, fun es h ha => ?_⟩
    · have hpe : p e = false := hp e (by unfold anyE at ha; simp only [Bool.or_eq_false_iff] at ha; exact ha.1)
      cases e
      all_goals
        simp at h
        unfold anyE at ha ⊢
        simp only [Bool.or_eq_false_iff] at ha ⊢
        casesm* _ ∧ _
        simp (disch := first | omega | assumption) only [he, hl, hpp, hpe, and_self, true_and, and_true, *]
    · cases es with
      | nil => rfl
      | cons e es =>
        simp at h
        simp only [anyL, Bool.or_eq_false_iff] at ha ⊢
        exact ⟨he e (by omega) ha.1, hl es (by omega) ha.2⟩
    · cases es with
      | nil => rfl
      | cons pr es =>
        obtain ⟨a, b⟩ := pr
        simp at h
        simp only [anyPairs, Bool.or_eq_false_iff] at ha ⊢
        exact ⟨⟨he a (by omega) ha.1.1, he b (by omega) ha.1.2⟩, hpp es (by omega) ha.2⟩

theorem anyE_mono (hp : ∀ e, p' e = false → p e = false) {e : Expr} (h : anyE p' q e = false) :
    anyE p q e = false :=
  (anyE_mono_lt hp (sizeOf e + 1)).1 e (by omega) h

theorem anyL_mono (hp : ∀ e, p' e = false → p e = false) {es : List Expr} (h : anyL p' q es = false) :
    anyL p q es = false :=
  (anyE_mono_lt hp (sizeOf es + 1)).2.1 es (by omega) h

theorem anyPairs_mono (hp : ∀ e, p' e = false → p e = false) {es : List ExprPair}
    (h : anyPairs p' q es = false) : anyPairs p q es = false :=
  (anyE_mono_lt hp (sizeOf es + 1)).2.2 es (by omega) h

end

/-! ## Type parameters of instances -/

theorem freeTPs_append : ∀ ts us : List Ty, freeTPs (append_types ts us) = (freeTPs ts || freeTPs us)
  | [], _ => by simp [append_types, freeTPs]
  | t :: ts, us => by simp only [append_types, freeTPs, freeTPs_append ts us, Bool.or_assoc]

section
variable {xs : List Id} {s : List Param}
  (hs : ∀ a, xs.contains a = true → ∃ u, ctx_type s a = some u ∧ freeTP (erase u) = false)
include hs

set_option linter.unusedSectionVars false in
mutual
/-- A type whose type parameters are among `xs`, where types without type parameters stand for
them, has none. -/
theorem freeTP_subst : ∀ t : Ty, tpsIn xs t = true → freeTP (erase (subst_type s t)) = false
  | .TypeParameter a, h => by
    simp only [tpsIn] at h
    obtain ⟨u, hu, hf⟩ := hs a h
    simp only [subst_type, hu, hf]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [tpsIn] at h; simp only [subst_type, erase, freeTP, freeTPs_subst ts h]
  | .SetType t, h | .BagType t, h => by
    simp only [tpsIn] at h; simp only [subst_type, erase, freeTP, freeTP_subst t h]
  | .RefinementType _ t _, h => by
    simp only [tpsIn] at h; simp only [subst_type, freeTP_subst t h]
  | .MapType k v, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, erase, freeTP, freeTP_subst k h.1, freeTP_subst v h.2, Bool.or_self]
  | .FunctionType ts t, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, erase, freeTP, freeTPs_subst ts h.1, freeTP_subst t h.2, Bool.or_self]
  | .PiType ps t, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, erase, freeTP, freeTPP_subst ps h.1, freeTP_subst t h.2, Bool.or_self]
  | .SigmaType ps t, h => by
    simp only [tpsIn, Bool.and_eq_true] at h
    simp only [subst_type, erase, freeTP, Inox.QEquiv.erase_all_append', freeTPs_append, erase_all,
      freeTPs, freeTPP_subst ps h.1, freeTP_subst t h.2, Bool.or_self]
theorem freeTPs_subst : ∀ ts : List Ty, tpsInL xs ts = true → freeTPs (erase_all (subst_types s ts)) = false
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tpsInL, Bool.and_eq_true] at h
    simp only [subst_types, erase_all, freeTPs, freeTP_subst t h.1, freeTPs_subst ts h.2, Bool.or_self]
theorem freeTPP_subst : ∀ ps : List Param, tpsInP xs ps = true →
    freeTPs (erase_all (subst_params s ps)) = false
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [tpsInP, Bool.and_eq_true] at h
    simp only [subst_params, erase_all, freeTPs, freeTP_subst t h.1, freeTPP_subst ps h.2, Bool.or_self]
end

end

/-! ## The check -/

/-- A type argument that the check takes: its type parameters are of `xs`, its bags whose elements
mention them are of elements of their own type (`bagsIn`), and it is of `okTy` (`okTyC`). -/
def argOkC (C : Coverage) (xs : List Id) (t : Ty) : Bool := tpsIn xs t && bagsIn C xs t && okTyC C t

/-- Whether a call of `g` at `tps`, in the scope of `xs`, is one that the check rejects: `g` has type
parameters in the coverage, and `tps` are not as many, or not all of `argOkC`. -/
def callBad (C : Coverage) (xs : List Id) (g : Id) (tps : List Ty) : Bool :=
  match polyOf C g with
  | some ys => !(tps.length == ys.length && tps.all (argOkC C xs))
  | none => false

/-- The lookups of typing an expression itself that the check rejects, as `lookupMiss` reads them:
calls, and the invariants and equalities of the sorts of the datatypes that it builds. -/
def callMissC (C : Coverage) (P : Program) (xs : List Id) : Expr → Bool
  | .FunctionInvocation g tps _ => callBad C xs g tps
  | .ADT c tps _ =>
    match P with
    | .Program _ cs ss _ _ _ =>
      match ctor_sort cs c with
      | some s =>
        match lookup_sort ss s with
        | .Ok (.Sort _ _ inv eq) => inv.any (callBad C xs · tps) || eq.any (callBad C xs · tps)
        | _ => false
      | none => false
  | _ => false

/-- **The check of the calls** of an expression in the scope of the type parameters `xs`. -/
def callsOk (C : Coverage) (P : Program) (xs : List Id) (e : Expr) : Bool :=
  !anyE (callMissC C P xs) (fun _ => false) e

def callsOkL (C : Coverage) (P : Program) (xs : List Id) (es : List Expr) : Bool :=
  !anyL (callMissC C P xs) (fun _ => false) es

def callsOkPairs (C : Coverage) (P : Program) (xs : List Id) (es : List ExprPair) : Bool :=
  !anyPairs (callMissC C P xs) (fun _ => false) es

/-- The check of the bodies of the functions of a program: those with type parameters have them in
the coverage, and the calls of each body pass the check in the scope of its type parameters. -/
def progCallsOk (C : Coverage) (P : Program) : Bool :=
  match P with
  | .Program fs _ _ _ _ _ =>
    fs.all fun
      | .FunDef g tparams _ _ _ body =>
        (tparams.isEmpty || polyOf C g == some tparams) && callsOk C P tparams body

/-! ## The keys of the checked calls -/

theorem length_subst_types' (s : List Param) : ∀ ts : List Ty, (subst_types s ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [subst_types, length_subst_types' s ts]

section
variable (hel : elemsOk C.plain = true) {xs : List Id} {us : List Ty} (hl : xs.length = us.length)
  (hok : okArgs C (erase_all us) = true) (hfr : freeTPs (erase_all us) = false)
include hel hl hok hfr

omit hl hfr in
theorem okArgs_subst : ∀ ts : List Ty, ts.all (argOkC C xs) = true →
    okArgs C (erase_all (subst_types (zip_params xs (erase_all us)) ts)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true, argOkC] at h
    obtain ⟨⟨⟨-, hb⟩, ho⟩, h⟩ := h
    have hu : ∀ u ∈ erase_all us, okTy C u = true := List.all_eq_true.1 hok
    have := okTy_subst hel (bagsIn_sound hel xs t hb) (by rw [← okTyC_eq]; exact ho) hu
    have ih := okArgs_subst ts h
    simp only [okArgs, subst_types, erase_all, List.all_cons, Bool.and_eq_true] at ih ⊢
    exact ⟨this, ih⟩

/-- **The keys of the checked calls are those of `polyKey`.** -/
theorem polyKey_of_callBad {g : Id} {tps : List Ty} (h : callBad C xs g tps = false) :
    polyKey C g (erase_all (subst_types (zip_params xs us) tps)) = true := by
  unfold callBad at h
  unfold polyKey
  cases hp : polyOf C g with
  | none => rfl
  | some ys =>
    rw [hp] at h
    simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ha⟩ := h
    rw [← erase_subst_erase_all]
    have hl' : xs.length = (erase_all us).length := by rw [length_erase_all]; exact hl
    have hs : ∀ a, xs.contains a = true →
        ∃ u, ctx_type (zip_params xs (erase_all us)) a = some u ∧ freeTP (erase u) = false := by
      intro a ha'
      obtain ⟨u, hu⟩ := ctx_type_zip_some_of hl' ha'
      have hm := ctx_type_zip_mem_of hu
      refine ⟨u, hu, ?_⟩
      rw [mem_erase_all_erase us u hm]
      exact freeTPs_mem hfr u hm
    have htp : tpsInL xs tps = true := by
      clear hlen hs
      induction tps with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.all_cons, Bool.and_eq_true, argOkC] at ha
        simp only [tpsInL, ha.1.1.1, ih ha.2, Bool.and_self]
    simp only [length_erase_all, length_subst_types', hlen, beq_self_eq_true, Bool.true_and,
      okArgs_subst hel hok tps ha, freeTPs_subst hs tps htp, Bool.not_false]

/-- The lookups of an expression itself that the check takes are keys of any `q` that takes those of
`polyKey`. -/
theorem lookupMiss_of_callMiss {q : Id → List Ty → Bool} (hq : ∀ g tps, polyKey C g tps = true → q g tps = true)
    {P : Program} (e : Expr) (h : callMissC C P xs e = false) : lookupMiss q P (zip_params xs us) e = false := by
  cases e
  case FunctionInvocation g tps _ =>
    simp only [callMissC] at h
    simp only [lookupMiss, hq _ _ (polyKey_of_callBad hel hl hok hfr h), Bool.not_true]
  case ADT c tps _ =>
    obtain ⟨fs, cs, ss, is', eqv, ft⟩ := P
    simp only [callMissC] at h
    simp only [lookupMiss]
    split
    · rename_i s' hs'
      rw [hs'] at h
      simp only at h
      unfold sort_lookups
      split
      · rename_i inv eq hl'
        rw [hl'] at h
        simp only [Bool.or_eq_false_iff] at h
        have key : ∀ o : Option Id, o.any (callBad C xs · tps) = false →
            o.all (q · (erase_all (subst_types (zip_params xs us) tps))) = true := by
          intro o ho
          cases o with
          | none => rfl
          | some g =>
            simp only [Option.any_some] at ho
            simp only [Option.all_some]
            exact hq _ _ (polyKey_of_callBad hel hl hok hfr ho)
        simp only [key inv h.1, key eq h.2, Bool.and_self, Bool.not_true]
      · rfl
    · rfl
  all_goals rfl

/-- **The lookups of a checked expression** are keys of any `q` that takes those of `polyKey`, at
types for its type parameters whose erasures are of `okTy` and without type parameters. -/
theorem lookupsIn_callsOk {q : Id → List Ty → Bool} (hq : ∀ g tps, polyKey C g tps = true → q g tps = true)
    {P : Program} {e : Expr} (h : callsOk C P xs e = true) : lookupsIn q P (zip_params xs us) e = true := by
  simp only [callsOk, lookupsIn, Bool.not_eq_eq_eq_not, Bool.not_true] at h ⊢
  exact anyE_mono (lookupMiss_of_callMiss hel hl hok hfr hq) h

theorem lookupsInL_callsOk {q : Id → List Ty → Bool} (hq : ∀ g tps, polyKey C g tps = true → q g tps = true)
    {P : Program} {es : List Expr} (h : callsOkL C P xs es = true) :
    lookupsInL q P (zip_params xs us) es = true := by
  simp only [callsOkL, lookupsInL, Bool.not_eq_eq_eq_not, Bool.not_true] at h ⊢
  exact anyL_mono (lookupMiss_of_callMiss hel hl hok hfr hq) h

theorem lookupsInPairs_callsOk {q : Id → List Ty → Bool}
    (hq : ∀ g tps, polyKey C g tps = true → q g tps = true) {P : Program} {es : List ExprPair}
    (h : callsOkPairs C P xs es = true) : lookupsInPairs q P (zip_params xs us) es = true := by
  simp only [callsOkPairs, lookupsInPairs, Bool.not_eq_eq_eq_not, Bool.not_true] at h ⊢
  exact anyPairs_mono (lookupMiss_of_callMiss hel hl hok hfr hq) h

end

/-! ## Keeping the instances of `instOk` -/

theorem find_instance_key : ∀ {gt : List Instance} {g : Id} {tps : List Ty} {g' : Id} {us ts : List Ty} {u : Ty},
    find_instance gt g tps = some (.Instance g' us ts u) → g' = g ∧ erase_all us = tps
  | [], _, _, _, _, _, _, h => by simp [find_instance] at h
  | .Instance h vs ws w :: gt, g, tps, g', us, ts, u, hf => by
    by_cases hm : h = g ∧ erase_all vs = tps
    · simp only [find_instance, hm, and_self, ↓reduceDIte, Option.some.injEq, Instance.Instance.injEq] at hf
      obtain ⟨rfl, rfl, -, -⟩ := hf
      exact ⟨rfl, hm.2⟩
    · simp only [find_instance, hm, ↓reduceDIte] at hf
      exact find_instance_key hf

/-- At the keys of `polyKey`, the instance that `gt` finds, if any, is one of `instOk`. -/
theorem keeps_of_polyKey (gt : List Instance) {g : Id} {tps : List Ty} (h : polyKey C g tps = true) :
    keeps gt (instOk C) g tps = true := by
  unfold keeps
  cases hf : find_instance gt g tps with
  | none => rfl
  | some i =>
    obtain ⟨-, us, ts, u, rfl⟩ := find_instance_some hf
    obtain ⟨-, hk⟩ := find_instance_key hf
    simp only [Option.all_some, instOk]
    unfold polyKey at h
    cases hp : polyOf C g with
    | none => rfl
    | some xs =>
      rw [hp] at h
      rw [hk, ← length_erase_all, hk]
      exact h

/-- **The kept instances are well typed among themselves**: those of `instOk C`, when the bodies of
the program pass the check. -/
theorem instances_ok_poly (hel : elemsOk C.plain = true) {P : Program} {gt : List Instance}
    (h : instances_ok P gt gt = true) (hp : progCallsOk C P = true) :
    instances_ok P (gt.filter (instOk C)) (gt.filter (instOk C)) = true := by
  refine instances_ok_filter h fun i _ hi => ?_
  obtain ⟨g, us, ts, u⟩ := i
  obtain ⟨fs, cs, ss, is', eqv, ft⟩ := P
  simp only [body_lookups]
  split
  · rename_i name tparams ids pts r body hlf
    obtain ⟨hm, a0, b0, c0, d0, e0, hfd⟩ := lookup_fun_some hlf
    cases hfd
    have hc := List.all_eq_true.1 (by simpa only [progCallsOk] using hp) _ hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
    obtain ⟨htp | htp, hc⟩ := hc
    · subst htp
      exact lookupsIn_callsOk (us := []) hel rfl rfl rfl (fun _ _ h => keeps_of_polyKey gt h) hc
    · simp only [instOk, htp, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hi
      obtain ⟨⟨hl, hok⟩, hfr⟩ := hi
      exact lookupsIn_callsOk hel hl.symm hok hfr (fun _ _ h => keeps_of_polyKey gt h) hc
  · rfl

/-- **Typing a checked expression** without type parameters keeps its type when only the instances
of `instOk C` are kept. -/
theorem type_of_poly (hel : elemsOk C.plain = true) {P : Program} {gt : List Instance} {ctx : List Param}
    {e : Expr} (h : callsOk C P [] e = true) :
    type_of P (gt.filter (instOk C)) [] ctx e = type_of P gt [] ctx e :=
  type_of_filter (lookupsIn_callsOk (us := []) hel rfl rfl rfl (fun _ _ h => keeps_of_polyKey gt h) h)

theorem type_of_list_poly (hel : elemsOk C.plain = true) {P : Program} {gt : List Instance}
    {ctx : List Param} {es : List Expr} (h : callsOkL C P [] es = true) :
    type_of_list P (gt.filter (instOk C)) [] ctx es = type_of_list P gt [] ctx es :=
  type_of_list_filter (lookupsInL_callsOk (us := []) hel rfl rfl rfl (fun _ _ h => keeps_of_polyKey gt h) h)

end Inox.BagInput
