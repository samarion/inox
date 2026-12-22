/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.CollGuard

/-!
# Sets of the query as the terms of their elements

A term of a set of the query that is made of the empty set, of singletons and of unions holds the
set of the values of the terms of its elements (`setTerms`). Where each of these is a value of a
type `T` of refined primitive values, the set is one of the type of the sets of `T` (`set_got`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined
open Inox.Encoded (IsPrim)

set_option linter.unusedSectionVars false

/-- The terms of the elements of a set of elements of the sort `S` that is the empty set, a
singleton, or a union of such sets. -/
def setTerms (S : SmtType) : SmtTerm → Option (List SmtTerm)
  | .set_empty S' => if S' = S then some [] else none
  | .set_singleton t => some [t]
  | .set_union a b => match setTerms S a, setTerms S b with
    | some as, some bs => some (as ++ bs)
    | _, _ => none
  | _ => none

/-- The values of the terms `ts` of the sort `S` are canonical values of it. -/
theorem vals_ok (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {S : SmtType}
    (hS : S ≠ .None) {ts : List SmtTerm} (h : ∀ t ∈ ts, __smtx_typeof t = S) :
    ∀ w ∈ ts.map (__smtx_model_eval M), __smtx_value_canonical M.usortDom w = true ∧
      __smtx_typeof_value w = S := by
  intro w hw
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
  obtain ⟨h1, h2⟩ := hty.1 M t hwf (by rw [h t ht]; exact hS)
  exact ⟨h2, h1.trans (h t ht)⟩

/-- The value of a set of `setTerms` is the set of the values of the terms. -/
theorem setTerms_eval (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {S : SmtType}
    (hS : S ≠ .None) (z : SmtTerm) {ts : List SmtTerm} (h : setTerms S z = some ts)
    (ht : ∀ t ∈ ts, __smtx_typeof t = S) :
    __smtx_model_eval M z = .Set (setOf S (ts.map (__smtx_model_eval M))) := by
  fun_induction setTerms S z generalizing ts with
  | case1 => cases h; rfl
  | case2 => cases h
  | case3 t =>
    cases h
    simp only [__smtx_model_eval, singleton_eq, List.map_cons, List.map_nil,
      (vals_ok hty hwf hS ht _ (List.mem_map_of_mem (List.mem_singleton_self t))).2]
  | case4 a b as bs hb ha iha ihb =>
    cases h
    have hta := fun t h => ht t (List.mem_append_left _ h)
    have htb := fun t h => ht t (List.mem_append_right _ h)
    simp only [__smtx_model_eval, iha ha hta, ihb hb htb, List.map_append]
    exact union_eq M.usortDom S (vals_ok hty hwf hS hta) (vals_ok hty hwf hS htb)
  | case5 => cases h
  | case6 => cases h

/-- The conditions of `rec` at each of the terms `ts`, in at most `cap` ways. -/
def allAlts (cap : Nat) (rec : SmtTerm → List (List SmtTerm)) : List SmtTerm → List (List SmtTerm)
  | [] => [[]]
  | t :: ts =>
    let rest := allAlts cap rec ts
    ((rec t).flatMap fun G => rest.map (G ++ ·)).take cap

theorem allAlts_spec {cap : Nat} {rec : SmtTerm → List (List SmtTerm)} :
    ∀ {ts : List SmtTerm} {G : List SmtTerm}, G ∈ allAlts cap rec ts →
      ∀ t ∈ ts, ∃ G' ∈ rec t, G' ⊆ G
  | [], _, _, _, ht => by cases ht
  | t :: ts, G, hG, t', ht => by
    simp only [allAlts] at hG
    obtain ⟨G1, hG1, hG⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hG)
    obtain ⟨G2, hG2, rfl⟩ := List.mem_map.mp hG
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨G1, hG1, List.subset_append_left _ _⟩
    · obtain ⟨G', h1, h2⟩ := allAlts_spec hG2 t' ht
      exact ⟨G', h1, fun _ h => List.mem_append_right _ (h2 h)⟩

/-- Distinct primitive values of one kind are those that the semantics finds distinct. -/
theorem distinct_of_nodup_pk {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {p : PK} :
    ∀ {xs : List Value}, (∀ x ∈ xs, p.ofV x) → xs.Nodup →
      distinct_values O P fuel xs = .Ok true
  | [], _, _ => by simp [distinct_values]
  | x :: xs, hx, h => by
    obtain ⟨hm, hn⟩ := List.nodup_cons.mp h
    unfold distinct_values
    rw [dite_eq_right (by simp [pk_noClo (hx x List.mem_cons_self)]),
      set_contains_pk hO (hx x List.mem_cons_self)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
    simp only [hm, decide_false, Bool.false_eq_true, ↓reduceDIte]
    exact distinct_of_nodup_pk hO (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hn

theorem resolve_stripRefs {O : Oracle} (hO : O.Sound) {tenv : List TypeBinding} {p : PK} :
    ∀ {T : Ty}, collPrim (stripRefs T) = some p → erase (O.resolve tenv T) = stripRefs T
  | .RefinementType x U q, h => by
    rw [hO.resolve]
    simp only [erase, stripRefs] at h ⊢
    exact resolve_stripRefs hO h
  | .IntegerType, h | .BooleanType, h | .StringType, h | .BVType _ _, h => by
    simp only [stripRefs] at h ⊢
    rw [resolve_frag (D := []) hO tenv _ (collPrim_frag h).1]
    exact erase_frag (D := []) (collPrim_frag h).1
  | .TupleType _, h | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h | .UnitType, h
  | .CharType, h | .RealType, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h | .PropType, h => by
    simp [stripRefs, collPrim] at h

variable [FunTyping] [FunCodes]

/-- A value of a type of refined primitive values is lowered to itself. -/
theorem vr_refPrim {O : Oracle} (hO : O.Sound) {Pw P : Program} (hTW : O.TypingWF Pw) {E : Env}
    {K : Id → List Ty → Option Id} {C : Codes} {T : Ty} {p : PK} (hT : collPrim (stripRefs T) = some p)
    {v w : Value} (hv : O.has_type P E v T = true) (hr : VR K C v w) : w = v := by
  have h := (collPrim_has (T := fun _ _ => none) (Cd := { code := fun _ _ => False }) hT
    (collPrim_hasV (D := []) hO hT (has_type_stripRefs hO hTW hv))).2
  cases p with
  | real => obtain ⟨_, _, rfl⟩ := h; cases hr; rfl
  | _ => obtain ⟨_, rfl⟩ := h; cases hr; rfl

/-- The set of the SMT values of values of the type `T` of refined primitive values is that of a set
of the type of the sets of `T`, which is lowered to itself. -/
theorem set_got {O : Oracle} (hO : O.Sound) {Pw P : Program} (hTW : O.TypingWF Pw) {D : List Data}
    (hD : DataOk D) {tenv : List TypeBinding} {bs : List Binding} {K : Id → List Ty → Option Id} {C : Codes}
    {T : Ty} {p : PK} (hT : collPrim (stripRefs T) = some p) {us : List SmtValue}
    (hSE : SetEl D (stripRefs T))
    (hu : ∀ u ∈ us, ∃ v, (HasV D v (stripRefs T) ∧ O.has_type P (.Env tenv bs) v T = true) ∧
      u = trV D v) :
    ∃ w, .Set (setOf (trT D (stripRefs T)) us) = trV D w ∧ HasV D w (.SetType (stripRefs T)) ∧
      O.has_type P (.Env tenv bs) w (.SetType T) = true ∧ VR K C w w := by
  classical
  obtain ⟨hF, -, -⟩ := collPrim_frag (D := D) hT
  obtain ⟨vs, hvs, rfl⟩ := exists_allP hu
  let xs := dedupTr (trV D) vs
  have hxs : ∀ x ∈ xs, HasV D x (stripRefs T) := fun x hx => (hvs x (dedupTr_sub _ hx)).1
  have hof : ∀ x ∈ xs, IsPrim x = true ∧ p.ofV x := fun x hx => by
    have := (collPrim_has (T := fun _ _ => none) (Cd := { code := fun _ _ => False }) hT (hxs x hx)).2
    refine ⟨?_, this⟩
    cases p with
    | real => obtain ⟨_, _, rfl⟩ := this; rfl
    | _ => obtain ⟨_, rfl⟩ := this; rfl
  refine ⟨.SetV (stripRefs T) xs, ?_, hasV_set_of hF hSE hxs, ?_, .set rfl fun x hx => (hof x hx).1⟩
  · rw [(trV_set_eq hD hF hxs fun v hv => (hvs v hv).1).mpr fun s => ?_]
    · simp only [trV, trVl_eq, erase_frag hF]
    · simp only [List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, dedupTr_sub _ hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy, he⟩ := dedupTr_cover (trV D) hx
        exact ⟨y, hy, he⟩
  · refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨_, xs, rfl, ?_, fun x hx =>
      (hvs x (dedupTr_sub _ hx)).2, 0, distinct_of_nodup_pk hO (fun x hx => (hof x hx).2)
        (List.Nodup.of_map _ (dedupTr_nodup (trV D) vs))⟩
    simp only [env_types]
    rw [resolve_stripRefs hO hT, erase_frag hF]

end Inox.TypedTerms
