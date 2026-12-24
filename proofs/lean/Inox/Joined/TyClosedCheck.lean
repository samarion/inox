/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TcvClosed
public import Inox.ExprEq
public import Inox.Joined.InstComplete
public import Inox.Joined.TcvEquiv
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
# A check of types closed under the unfolding of the semantics

`tyOkB ss Ad` is a predicate on erased types that goes by their structure and takes the datatypes
to be at the instances `Ad` of sorts, and `adtsOkB` checks that these instances are of the arity
of their sorts and that the fields of their constructors are of `tyOkB`. Where the instances of
`Ad` of sorts with an equality of their own have one that evaluates, `tyOkB` is closed under
the unfolding of the semantics (`tyClosed_of_check`), so `keeps_of_admitted_cl` applies to it.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- Erased types without propositions, bit-vectors of no width or floating-point numbers of an
invalid format, with elements of bags of `bagTy`, and datatypes at the instances `Ad`. -/
def tyOkB (ss : List ADTSort) (Ad : List (Id × List Ty)) : Ty → Bool
  | .PropType => false
  | .BVType a w => HasTyOk ss (.BVType a w)
  | .FPType e s => HasTyOk ss (.FPType e s)
  | .TupleType ts => tysOkB ss Ad ts
  | .SetType u => tyOkB ss Ad u
  | .BagType u => tyOkB ss Ad u && bagTy ss u
  | .MapType u w => tyOkB ss Ad u && tyOkB ss Ad w
  | .ADTType s ts => Ad.any fun a => a.1 == s && tysBeq a.2 ts
  | _ => true
/-- `tyOkB` of each type. -/
def tysOkB (ss : List ADTSort) (Ad : List (Id × List Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => tyOkB ss Ad t && tysOkB ss Ad ts
end

theorem tysOkB_mem {ss : List ADTSort} {Ad : List (Id × List Ty)} :
    ∀ {ts : List Ty}, tysOkB ss Ad ts = true → ∀ t ∈ ts, tyOkB ss Ad t = true
  | [], _, _, ht => by cases ht
  | t :: ts, h, u, hu => by
    simp only [tysOkB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact tysOkB_mem h.2 u hu

/-- Whether the fields of the constructors of the sort `s` at `ts` are of `tyOkB`. -/
def ctorOkB (ss : List ADTSort) (Ad : List (Id × List Ty)) (s : Id) (ts : List Ty) :
    Constructor → Bool
  | .Constructor _ s' fs => s' != s || match lookup_sort ss s with
    | .Ok (.Sort _ tparams _ _) =>
      (param_types fs).all fun F => tyOkB ss Ad (erase (esubst (fun x => (tparams.zip ts).lookup x) F))
    | _ => true

/-- Whether the instances `Ad` of sorts are of the arity of their sorts, and the fields of the
constructors of these sorts at these instances are of `tyOkB`. -/
def adtsOkB (P : Program) (Ad : List (Id × List Ty)) : Bool :=
  Ad.all fun a => sortArityEq (pSs P) a.1 a.2 && (pCs P).all (ctorOkB (pSs P) Ad a.1 a.2)

theorem lookupCtor_mem : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor c' _ _ :: cs, c, k, h => by
    simp only [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupCtor_mem h)

/-- **`tyOkB` is closed under the unfolding of the semantics** where `adtsOkB` accepts the
instances `Ad`, and those of sorts with an equality of their own have one that evaluates. -/
theorem tyClosed_of_check {P : Program} {Ad : List (Id × List Ty)} (h : adtsOkB P Ad = true)
    (heq : ∀ s ts, (s, ts) ∈ Ad → sortEq (pSs P) s = true → ∀ c Fs,
      ctorTys (pCs P) (pSs P) s ts c = some Fs → EqEv P s ts Fs) :
    TyClosed P (fun T => tyOkB (pSs P) Ad T = true) where
  prop h := by simp [tyOkB] at h
  bv a w h := by simpa [tyOkB] using h
  fp e s h := by simpa [tyOkB] using h
  tuple ts h := by simp only [tyOkB] at h; exact tysOkB_mem h
  set u h := by simpa [tyOkB] using h
  bag u h := by simpa [tyOkB, Bool.and_eq_true] using h
  map u w h := by simpa [tyOkB, Bool.and_eq_true] using h
  adt s ts h' := by
    simp only [tyOkB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨⟨s', ts'⟩, hm, rfl, he⟩ := h'
    cases tysBeq_eq _ _ he
    simp only [adtsOkB, List.all_eq_true, Bool.and_eq_true] at h
    obtain ⟨har, hcs⟩ := h _ hm
    refine ⟨har, fun c Fs hc => ⟨?_, fun hse => heq _ _ hm hse c Fs hc⟩⟩
    unfold ctorTys at hc
    split at hc
    · next fs0 c0 s0 tparams inv eq0 hl hs =>
      split at hc
      · next hst =>
        cases hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hst
        have := hcs _ (lookupCtor_mem hl)
        simp only [ctorOkB, hst.1, bne_self_eq_false, Bool.false_or, hs, List.all_eq_true] at this
        intro F hF
        obtain ⟨F0, hF0, rfl⟩ := List.mem_map.1 hF
        exact this F0 hF0
      · cases hc
    · cases hc

/-- Whether the custom equality of the sort `s`, at `ts`, evaluates on the fields of the types
`Fs` (`EqEv`), with an instance of the instances `G`. -/
def eqEvB (P : Program) (G : List Inst) (s : Id) (ts Fs : List Ty) : Bool :=
  eqTys (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase_all Fs) && eqOk (pSs P) (instL G) s ts Fs

theorem eqEv_of_eqEvB {P : Program} {G : List Inst} (hG : InstsHold P G) {s : Id} {ts Fs : List Ty}
    (h : eqEvB P G s ts Fs = true) : EqEv P s ts Fs := by
  simp only [eqEvB, Bool.and_eq_true] at h
  obtain ⟨gt, hok, hA⟩ := hG
  exact ⟨h.1, instL gt, gtOk_of_instances_ok hok, eqOk_mono hA h.2⟩

/-- Whether the instances `Ad` of sorts with an equality of their own have one that evaluates on
the fields of each of their constructors, with an instance of `G`. -/
def adtsEqB (P : Program) (G : List Inst) (Ad : List (Id × List Ty)) : Bool :=
  Ad.all fun a => !sortEq (pSs P) a.1 || (pCs P).all fun
    | .Constructor _ s' fs => s' != a.1 || match lookup_sort (pSs P) a.1 with
      | .Ok (.Sort _ tparams _ _) =>
        eqEvB P G a.1 a.2 ((param_types fs).map (esubst fun x => (tparams.zip a.2).lookup x))
      | _ => true

theorem eqEv_of_check {P : Program} {G : List Inst} (hG : InstsHold P G)
    {Ad : List (Id × List Ty)} (h : adtsEqB P G Ad = true) :
    ∀ s ts, (s, ts) ∈ Ad → sortEq (pSs P) s = true → ∀ c Fs,
      ctorTys (pCs P) (pSs P) s ts c = some Fs → EqEv P s ts Fs := by
  intro s ts hm hse c Fs hc
  simp only [adtsEqB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have h1 := (h _ hm).resolve_left (by simp [hse])
  unfold ctorTys at hc
  split at hc
  · next fs0 c0 s0 tparams inv eq0 hl hs =>
    split at hc
    · next hst =>
      cases hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hst
      have := h1 _ (lookupCtor_mem hl)
      simp only [hst.1, bne_self_eq_false, hs, false_or, Bool.false_eq_true] at this
      exact eqEv_of_eqEvB hG this
    · cases hc
  · cases hc

/-- `tyClosed_of_check`, where the equalities of the sorts of `Ad` with an equality of their own
evaluate as `adtsEqB` checks, with instances of `G`. -/
theorem tyClosed_of_checks {P : Program} {G : List Inst} (hG : InstsHold P G)
    {Ad : List (Id × List Ty)} (h : adtsOkB P Ad = true) (he : adtsEqB P G Ad = true) :
    TyClosed P (fun T => tyOkB (pSs P) Ad T = true) :=
  tyClosed_of_check h (eqEv_of_check hG he)

end Inox.Joined
