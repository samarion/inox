/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedEncoder

/-!
# Typing reads only the instances that it looks up

`type_of` reads the instances only through `find_instance`: at the calls (`FunctionInvocation`),
and at the invariants and equalities of the sorts of the datatypes that it builds (`ADT`, through
`invariant_ok` and `equality_ok`). The keys of those lookups are syntactic: a call of `g` at `tps`
looks up `g` at `erase_all (subst_types sub tps)`, and a constructor of the sort `s` at `tps` looks
up the invariant and the equality of `s` at `erase_all (subst_types sub tps)`.

`lookupsIn q P sub e` checks that every key that typing `e` can look up satisfies `q`
(`lookupMiss` flags the subexpressions that look up a key outside of `q`). Two lists of instances
that agree on the keys of `q` (`InstAgreeOn`) give the same types (`type_of_agree`, and
`type_of_list_agree`, `type_of_pairs_agree`), and the same `instances_ok` of the instances whose
bodies look up keys of `q` only (`instances_ok_agree`).

Keeping the instances that satisfy `p` (`gt.filter p`) agrees with `gt` on the keys where the
instance that `gt` finds satisfies `p` (`keeps gt p`), since `find_instance` returns the first
match (`find_instance_filter`). Hence `type_of_filter` (and `type_of_list_filter`,
`type_of_pairs_filter`), and `instances_ok_filter`: the kept instances are well typed among
themselves when the lookups of their bodies are kept.
-/

namespace Inox.Encoded

open Inox.Semantics

/-! ## The lookups of typing -/

/-- Whether the invariant and the equality of the sort `s`, which `invariant_ok` and `equality_ok`
look up at `tps`, are keys of `q`. -/
def sort_lookups (q : Id → List Ty → Bool) (ss : List ADTSort) (s : Id) (tps : List Ty) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ _ inv eq) => inv.all (q · tps) && eq.all (q · tps)
  | _ => true

/-- Whether typing the expression itself (not its subexpressions) under the substitution `sub`
looks up an instance at a key outside of `q`. -/
def lookupMiss (q : Id → List Ty → Bool) (P : Program) (sub : List Param) : Expr → Bool
  | .FunctionInvocation g tps _ => !q g (erase_all (subst_types sub tps))
  | .ADT c tps _ =>
    match P with
    | .Program _ cs ss _ _ _ =>
      match ctor_sort cs c with
      | some s => !sort_lookups q ss s (erase_all (subst_types sub tps))
      | none => false
  | _ => false

/-- Whether every instance that typing `e` under `sub` looks up is at a key of `q`. -/
def lookupsIn (q : Id → List Ty → Bool) (P : Program) (sub : List Param) (e : Expr) : Bool :=
  !anyE (lookupMiss q P sub) (fun _ => false) e

/-- `lookupsIn` of each expression of a list. -/
def lookupsInL (q : Id → List Ty → Bool) (P : Program) (sub : List Param) (es : List Expr) : Bool :=
  !anyL (lookupMiss q P sub) (fun _ => false) es

/-- `lookupsIn` of each expression of a list of pairs. -/
def lookupsInPairs (q : Id → List Ty → Bool) (P : Program) (sub : List Param)
    (es : List ExprPair) : Bool :=
  !anyPairs (lookupMiss q P sub) (fun _ => false) es

/-- Two lists of instances find the same instance at every key of `q`. -/
def InstAgreeOn (q : Id → List Ty → Bool) (gt gt' : List Instance) : Prop :=
  ∀ g tps, q g tps = true → find_instance gt' g tps = find_instance gt g tps

/-! ## Typing under instances that agree on its lookups -/

section
variable {q : Id → List Ty → Bool} {gt gt' : List Instance}

theorem invariant_ok_agree (hA : InstAgreeOn q gt gt') {ss : List ADTSort} {s : Id}
    {tps : List Ty} (h : sort_lookups q ss s tps = true) :
    invariant_ok ss gt' s tps = invariant_ok ss gt s tps := by
  unfold sort_lookups at h
  unfold invariant_ok
  split
  · rename_i inv eq hs
    rw [hs] at h
    cases inv with
    | none => rfl
    | some f =>
      simp only [Option.all_some, Bool.and_eq_true] at h
      simp only [hA f tps h.1]
  · rfl

theorem equality_ok_agree (hA : InstAgreeOn q gt gt') {ss : List ADTSort} {s : Id}
    {tps fs : List Ty} (h : sort_lookups q ss s tps = true) :
    equality_ok ss gt' s tps fs = equality_ok ss gt s tps fs := by
  unfold sort_lookups at h
  unfold equality_ok
  split
  · rename_i inv eq hs
    rw [hs] at h
    cases eq with
    | none => rfl
    | some f =>
      simp only [Option.all_some, Bool.and_eq_true] at h
      simp only [hA f tps h.2]
  · rfl

theorem any_const_false {α : Type} : ∀ l : List α, l.any (fun _ => false) = false
  | [] => rfl
  | _ :: l => any_const_false l

set_option linter.unusedSimpArgs false in
/-- The types under two lists of instances that agree on the lookups, below a size. -/
theorem type_of_agree_lt (P : Program) (sub : List Param) (hA : InstAgreeOn q gt gt') :
    ∀ n : Nat,
    (∀ e ctx, sizeOf e < n → anyE (lookupMiss q P sub) (fun _ => false) e = false →
        type_of P gt' sub ctx e = type_of P gt sub ctx e) ∧
      (∀ es ctx, sizeOf es < n → anyL (lookupMiss q P sub) (fun _ => false) es = false →
        type_of_list P gt' sub ctx es = type_of_list P gt sub ctx es) ∧
      ∀ es ctx k v, sizeOf es < n → anyPairs (lookupMiss q P sub) (fun _ => false) es = false →
        type_of_pairs P gt' sub ctx k v es = type_of_pairs P gt sub ctx k v es
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := type_of_agree_lt P sub hA n
    refine ⟨fun e ctx h ha => ?_, fun es ctx h ha => ?_, fun es ctx k v h ha => ?_⟩
    · obtain ⟨fs, cs, ss, is', eqv, ft⟩ := P
      cases e
      case FunctionInvocation g tps args =>
        simp at h
        simp only [anyE, lookupMiss, Bool.or_eq_false_iff, any_const_false, Bool.or_false, Bool.not_eq_false',
          Bool.false_or] at ha
        simp only [type_of]
        rw [hA _ _ ha.1, hl args ctx (by omega) ha.2]
      case ADT c tps args =>
        simp at h
        simp only [anyE, lookupMiss, Bool.or_eq_false_iff, any_const_false, Bool.or_false,
          Bool.false_or] at ha
        simp only [type_of]
        rw [hl args ctx (by omega) ha.2]
        split
        · rename_i s hs
          rw [hs] at ha
          simp only [Bool.not_eq_false'] at ha
          have hi := invariant_ok_agree (gt := gt) (gt' := gt') (ss := ss) hA ha.1
          have he' := fun fs => equality_ok_agree (gt := gt) (gt' := gt') (ss := ss) (fs := fs) hA ha.1
          rw [hi]
          split
          · split
            · rw [he']
            · rfl
          · rfl
        · rfl
      case FiniteMap es d kt vt =>
        simp at h
        simp only [anyE, lookupMiss, Bool.or_eq_false_iff, Bool.or_false] at ha
        simp only [type_of]
        rw [he d ctx (by omega) ha.2.2, hp es ctx _ _ (by omega) ha.2.1]
      all_goals
        simp at h
        simp only [anyE, lookupMiss, Bool.or_eq_false_iff, any_const_false, Bool.or_false, Bool.not_eq_true',
          Bool.not_eq_false, Bool.false_or, Bool.not_eq_false'] at ha
        try casesm* _ ∧ _
        first
          | (simp (disch := first | omega | assumption) only [type_of, he, hl, hp])
          | (unfold type_of; rfl)
    · cases es <;> simp at h <;>
        simp only [anyL, Bool.or_eq_false_iff] at ha <;>
        simp (disch := first | omega | simp [ha]) only [type_of_list, he, hl]
    · cases es with
      | nil => simp only [type_of_pairs]
      | cons p es =>
        obtain ⟨a, b⟩ := p
        simp at h
        simp only [anyPairs, Bool.or_eq_false_iff] at ha
        simp (disch := first | omega | simp [ha]) only [type_of_pairs, he, hp]

/-- **Typing reads the instances only at its lookups**: two lists of instances that agree on the
keys of `q` give the same type to an expression whose lookups are keys of `q`. -/
theorem type_of_agree {P : Program} {sub ctx : List Param} {e : Expr} (hA : InstAgreeOn q gt gt')
    (h : lookupsIn q P sub e = true) : type_of P gt' sub ctx e = type_of P gt sub ctx e :=
  (type_of_agree_lt P sub hA (sizeOf e + 1)).1 e ctx (Nat.lt_succ_self _)
    (by simpa only [lookupsIn, Bool.not_eq_true'] using h)

theorem type_of_list_agree {P : Program} {sub ctx : List Param} {es : List Expr}
    (hA : InstAgreeOn q gt gt') (h : lookupsInL q P sub es = true) :
    type_of_list P gt' sub ctx es = type_of_list P gt sub ctx es :=
  (type_of_agree_lt P sub hA (sizeOf es + 1)).2.1 es ctx (Nat.lt_succ_self _)
    (by simpa only [lookupsInL, Bool.not_eq_true'] using h)

theorem type_of_pairs_agree {P : Program} {sub ctx : List Param} {k v : Ty} {es : List ExprPair}
    (hA : InstAgreeOn q gt gt') (h : lookupsInPairs q P sub es = true) :
    type_of_pairs P gt' sub ctx k v es = type_of_pairs P gt sub ctx k v es :=
  (type_of_agree_lt P sub hA (sizeOf es + 1)).2.2 es ctx k v (Nat.lt_succ_self _)
    (by simpa only [lookupsInPairs, Bool.not_eq_true'] using h)

/-- Whether the body of the function of an instance, at the instance's substitution of its type
parameters, looks up keys of `q` only: what `instances_ok` types of the instance. -/
def body_lookups (q : Id → List Ty → Bool) (P : Program) : Instance → Bool
  | .Instance g tps _ _ =>
    match P with
    | .Program fs _ _ _ _ _ =>
      match lookup_fun fs g with
      | .Ok (.FunDef _ tparams _ _ _ body) => lookupsIn q P (zip_params tparams tps) body
      | _ => true

/-- `instances_ok` reads the instances only at the lookups of the bodies that it types. -/
theorem instances_ok_agree {P : Program} (hA : InstAgreeOn q gt gt') :
    ∀ {insts : List Instance}, (∀ i ∈ insts, body_lookups q P i = true) →
      instances_ok P gt' insts = instances_ok P gt insts
  | [], _ => rfl
  | .Instance g tps ts u :: rest, hb => by
    have hr := instances_ok_agree hA (insts := rest) fun i hi => hb i (List.mem_cons_of_mem _ hi)
    have hi := hb _ List.mem_cons_self
    obtain ⟨fs, cs, ss, is', eqv, ft⟩ := P
    simp only [body_lookups] at hi
    simp only [instances_ok, hr]
    split
    · rename_i body hf
      rw [hf] at hi
      rw [type_of_agree hA hi]
    · rfl

end

/-! ## Keeping some of the instances -/

/-- The keys at which the instance that `gt` finds, if any, satisfies `p`. -/
noncomputable def keeps (gt : List Instance) (p : Instance → Bool) (g : Id) (tps : List Ty) : Bool :=
  (find_instance gt g tps).all p

/-- `find_instance` returns the first match, so keeping the instances that satisfy `p` finds the
same instance when the one found satisfies `p`. -/
theorem find_instance_filter (p : Instance → Bool) (g : Id) (tps : List Ty) :
    ∀ {gt : List Instance}, keeps gt p g tps = true →
      find_instance (gt.filter p) g tps = find_instance gt g tps
  | [], _ => rfl
  | .Instance h us ts u :: rest, hk => by
    unfold keeps at hk
    by_cases hm : h = g ∧ erase_all us = tps
    · have hfind : find_instance (.Instance h us ts u :: rest) g tps = some (.Instance h us ts u) := by
        simp [find_instance, hm]
      rw [hfind] at hk ⊢
      simp only [Option.all_some] at hk
      rw [List.filter_cons_of_pos hk]
      simp [find_instance, hm]
    · have hfind : find_instance (.Instance h us ts u :: rest) g tps = find_instance rest g tps := by
        simp [find_instance, hm]
      rw [hfind] at hk ⊢
      have ih := find_instance_filter p g tps hk
      by_cases hp : p (.Instance h us ts u) = true
      · rw [List.filter_cons_of_pos hp]
        simp [find_instance, hm, ih]
      · rw [List.filter_cons_of_neg hp, ih]

theorem instAgreeOn_filter (gt : List Instance) (p : Instance → Bool) :
    InstAgreeOn (keeps gt p) gt (gt.filter p) :=
  fun g tps hk => find_instance_filter p g tps hk

/-- Keeping the instances that satisfy `p` agrees with `gt` on every key `q` whose found instance
satisfies `p`. -/
theorem instAgreeOn_filter_of {q : Id → List Ty → Bool} {gt : List Instance} {p : Instance → Bool}
    (hq : ∀ g tps, q g tps = true → keeps gt p g tps = true) : InstAgreeOn q gt (gt.filter p) :=
  fun g tps h => find_instance_filter p g tps (hq g tps h)

/-- **Typing keeps the type of an expression when only the instances that it looks up are kept.** -/
theorem type_of_filter {P : Program} {gt : List Instance} {p : Instance → Bool}
    {sub ctx : List Param} {e : Expr} (h : lookupsIn (keeps gt p) P sub e = true) :
    type_of P (gt.filter p) sub ctx e = type_of P gt sub ctx e :=
  type_of_agree (instAgreeOn_filter gt p) h

theorem type_of_list_filter {P : Program} {gt : List Instance} {p : Instance → Bool}
    {sub ctx : List Param} {es : List Expr} (h : lookupsInL (keeps gt p) P sub es = true) :
    type_of_list P (gt.filter p) sub ctx es = type_of_list P gt sub ctx es :=
  type_of_list_agree (instAgreeOn_filter gt p) h

theorem type_of_pairs_filter {P : Program} {gt : List Instance} {p : Instance → Bool}
    {sub ctx : List Param} {k v : Ty} {es : List ExprPair}
    (h : lookupsInPairs (keeps gt p) P sub es = true) :
    type_of_pairs P (gt.filter p) sub ctx k v es = type_of_pairs P gt sub ctx k v es :=
  type_of_pairs_agree (instAgreeOn_filter gt p) h

/-- `instances_ok` checks each instance on its own, so it holds of the instances that satisfy `p`
when it holds of all of them. -/
theorem instances_ok_filter_insts {P : Program} {gt : List Instance} (p : Instance → Bool) :
    ∀ {insts : List Instance}, instances_ok P gt insts = true →
      instances_ok P gt (insts.filter p) = true
  | [], _ => rfl
  | .Instance g tps ts u :: rest, h => by
    have h' := h
    simp only [instances_ok, Bool.and_eq_true] at h'
    have ih := instances_ok_filter_insts p h'.2
    by_cases hp : p (.Instance g tps ts u) = true
    · rw [List.filter_cons_of_pos hp]
      simp only [instances_ok, Bool.and_eq_true]
      exact ⟨h'.1, ih⟩
    · rw [List.filter_cons_of_neg hp]
      exact ih

/-- **The instances that satisfy `p` are well typed among themselves** when all of them are, and
the bodies of the kept instances look up kept instances only. -/
theorem instances_ok_filter {P : Program} {gt : List Instance} {p : Instance → Bool}
    (h : instances_ok P gt gt = true)
    (hb : ∀ i ∈ gt, p i = true → body_lookups (keeps gt p) P i = true) :
    instances_ok P (gt.filter p) (gt.filter p) = true := by
  rw [instances_ok_agree (instAgreeOn_filter gt p) fun i hi => by
    rw [List.mem_filter] at hi
    exact hb i hi.1 hi.2]
  exact instances_ok_filter_insts p h

end Inox.Encoded
