/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.CallArgs
import Inox.Joined.Applications

/-!
# Selections from constant maps

Logos doesn't read the constant arrays of SMT-LIB: the checker makes them calls of a function that it
declares (`Inox.Opaque`), and the steps of a proof that select from one steps that it trusts. The
graph answers these calls with the constant maps (`Inox.Lowered.ConstOk`), so that the selections
from them give their values.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- The equations of the selections among the subterms of `ts` from the constant maps of the query with
the values of these maps. -/
def constSelects (R : InputRead) (r : TermSteps) (L : Link) (ts : List SmtTerm) : List SmtTerm :=
  if realFreeB (dataOf r) then
    ((ts.flatMap subterms).filterMap fun
      | .select (.Apply (.UConst g T) a) i =>
        if (sigsR r).any fun s => (L.mapConsts R s.name).isSome && !s.prop && decide (nm s.name = g) &&
            decide ((s.toDef (dataOf r)).ty = T) && decide (s.params.length = 1) &&
            argsTyped (dataOf r) [a] (s.params.map Prod.snd) then
          some (.eq (.select (.Apply (.UConst g T) a) i) a)
        else none
      | _ => none).eraseDups
  else []

theorem constSelects_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (ts : List SmtTerm) :
    constSelects { R with interps := is } r L ts = constSelects R r L ts := rfl

/-- The equations of `constSelects` hold in the models that agree with a graph that answers the
functions of the constant maps with these. -/
theorem constSelects_hold [FunTyping] {G : Graph} {O : Oracle} {P : Program} {R : InputRead}
    {r : TermSteps} {L : Link} (hty : LogosTyping) (hsrc : sourceCheck r = true) {M : SmtModel}
    (hw : model_wf M) (hcalls : CallsOk G O P (dataOf r) (sigsR r) 2 M)
    (hcs : ∀ g K V, L.mapConsts R g = some (K, V) → G g = some (constG K V)) (ts : List SmtTerm) :
    ∀ c ∈ constSelects R r L ts, __smtx_model_eval M c = SmtValue.Boolean true := by
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  intro c hc
  unfold constSelects at hc
  split at hc
  swap
  · cases hc
  next hrf =>
  obtain ⟨t, -, hc⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hc)
  split at hc
  swap
  · cases hc
  next g T a i =>
  split at hc
  swap
  · cases hc
  next hs =>
  obtain rfl := Option.some.inj hc
  obtain ⟨s, hsm, hs⟩ := List.any_eq_true.mp hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hsc, hsp⟩, rfl⟩, rfl⟩, -⟩, hat⟩ := hs
  obtain ⟨vs, hvs, hvt⟩ := argsTyped_ok hty hD hrf hw hat (hS.params s hsm)
  match vs, hvs with
  | [x], hvs =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, _root_.and_true] at hvs
    obtain ⟨⟨K0, V0⟩, hKV⟩ := Option.isSome_iff_exists.mp hsc
    obtain ⟨K, V, hfc⟩ := constOk_graph (hcs _ _ _ hKV) x [] []
    have happ := hcalls.1 s hsm hsp [] [x] _ hvt (hfc 2 (by decide))
    have hz : __smtx_model_eval M (.Apply (.UConst (nm s.name) (s.toDef (dataOf r)).ty) a) =
        trV (dataOf r) (.MapV K V [] x) := by
      rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef (dataOf r)).ty) a)
        = spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) [a] from rfl, eval_spine M _ _ rfl]
      simp only [List.map_cons, List.map_nil, hvs]
      simp only [List.map_cons, List.map_nil] at happ
      exact happ
    have he : __smtx_model_eval M (.select (.Apply (.UConst (nm s.name) (s.toDef (dataOf r)).ty) a) i) =
        __smtx_model_eval M a := by
      rw [__smtx_model_eval.eq_def]
      simp only
      rw [hz, hvs]
      simp only [trV, __smtx_model_eval_select, __smtx_map_select]
      rfl
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [he]
    exact eval_eq_self _
  | [], hvs => cases hvs
  | _ :: _ :: _, hvs => simp at hvs

end Inox.Joined
