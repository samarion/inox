/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorFreshenCost
public import Inox.Rules.Coverage.GeneratorShaped

@[expose] public section

/-!
# The renaming of binders keeps the shapes of terms

`freshenL` (Inox's `freshenLocals`) keeps every node of a term and renames only variables and binders. So it keeps
the depth of conditions (`Sites.Deep`, `deep_freshenL`), and any property `Free P` for a `P` that doesn't see those
names (`free_freshenL_iff`), such as the absence of calls of Inox's operations and of calls in quantifiers
(`QFree`, `inoxOps_qFree_freshenL`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh InoxOps Sites

variable {ρ : native_String → native_String}

theorem freshenL_eq_bool {env : List ((native_String × SmtType) × native_String)} {t : SmtTerm} {b : Bool} :
    freshenL ρ env t = .Boolean b ↔ t = .Boolean b := by
  cases t <;> simp [freshenL]

theorem freshenL_beq_bool {env : List ((native_String × SmtType) × native_String)} {t : SmtTerm} {b : Bool} :
    (freshenL ρ env t == .Boolean b) = (t == .Boolean b) := by
  by_cases h : t = .Boolean b
  · subst h; simp [freshenL]
  · have : freshenL ρ env t ≠ .Boolean b := fun h' => h (freshenL_eq_bool.mp h')
    simp [h, this]

theorem condDepth_freshenL (env : List ((native_String × SmtType) × native_String)) (t : SmtTerm) :
    condDepth (freshenL ρ env t) = condDepth t := by
  fun_induction condDepth t <;> simp_all [freshenL, condDepth, freshenL_beq_bool]
  next t h1 h2 h3 h4 => cases t <;> simp_all [freshenL, condDepth]

theorem subIn_freshenL {env : List ((native_String × SmtType) × native_String)} {t s' : SmtTerm}
    (h : SubIn (freshenL ρ env t) s') : ∃ s, SubIn t s ∧ s' = freshenL ρ env s := by
  generalize ht : freshenL ρ env t = t' at h
  induction h generalizing t with
  | refl => exact ⟨t, .refl, ht.symm⟩
  | arg ha _ ih =>
    subst ht
    rw [argsOf_freshenL] at ha
    obtain ⟨a, ha2, rfl⟩ := List.mem_map.mp ha
    obtain ⟨s, hs, rfl⟩ := ih rfl
    exact ⟨s, .arg ha2 hs, rfl⟩

/-- **The renaming keeps the depth of conditions.** -/
theorem deep_freshenL {env : List ((native_String × SmtType) × native_String)} {t : SmtTerm} (h : Deep t) :
    Deep (freshenL ρ env t) := fun s' hs' => by
  obtain ⟨s, hs, rfl⟩ := subIn_freshenL hs'
  rw [condDepth_freshenL]; exact h s hs

/-- **The renaming keeps `Free P`** for a property `P` of terms that doesn't see the names of variables and binders. -/
theorem free_freshenL_iff {P : SmtTerm → Prop}
    (hP : ∀ env s, P (freshenL ρ env s) ↔ P s) :
    ∀ env t, Free P (freshenL ρ env t) ↔ Free P t
  | env, t => by
    obtain ⟨env', hb⟩ := bodiesOf_freshenL_eq ρ env t
    constructor
    · intro h
      refine .mk (fun hp => h.not ((hP env t).mpr hp)) (fun a ha => ?_) (fun b hb' => ?_)
      · have := argsOf_lt ha
        exact (free_freshenL_iff hP env a).mp (h.args _ (by rw [argsOf_freshenL]; exact List.mem_map_of_mem ha))
      · have := bodiesOf_lt_oc hb'
        exact (free_freshenL_iff hP env' b).mp (h.bodies _ (by rw [hb]; exact List.mem_map_of_mem hb'))
    · intro h
      refine .mk (fun hp => h.not ((hP env t).mp hp)) (fun a' ha' => ?_) (fun b' hb' => ?_)
      · rw [argsOf_freshenL] at ha'
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
        have := argsOf_lt ha
        exact (free_freshenL_iff hP env a).mpr (h.args a ha)
      · rw [hb] at hb'
        obtain ⟨b, hb'', rfl⟩ := List.mem_map.mp hb'
        have := bodiesOf_lt_oc hb''
        exact (free_freshenL_iff hP env' b).mpr (h.bodies b hb'')
termination_by _ t => sizeOf t

theorem existsVars_not_freshenL :
    ∀ (env : List ((native_String × SmtType) × native_String)) (b : SmtTerm),
      (∃ P, (existsVars (freshenL ρ env b)).2 = .not P) ↔ ∃ P, (existsVars b).2 = .not P
  | env, b => by
    by_cases hE : ∃ x T c, b = .exists x T c
    · obtain ⟨x, T, c, rfl⟩ := hE
      have : sizeOf c < sizeOf (SmtTerm.exists x T c) := by simp
      simp only [freshenL, existsVars]
      exact existsVars_not_freshenL _ c
    · have hE' : ∀ x T c, freshenL ρ env b ≠ .exists x T c := fun x T c h => by
        cases b <;> simp [freshenL] at h
        exact hE ⟨_, _, _, rfl⟩
      have h1 : existsVars b = ([], b) := by
        cases b <;> first | rfl | exact (hE ⟨_, _, _, rfl⟩).elim
      have h2 : existsVars (freshenL ρ env b) = ([], freshenL ρ env b) := by
        generalize hf : freshenL ρ env b = f at hE'
        cases f <;> first | rfl | exact (hE' _ _ _ rfl).elim
      rw [h1, h2]
      constructor
      · rintro ⟨P, hP⟩
        cases b <;> simp [freshenL] at hP
        exact ⟨_, rfl⟩
      · rintro ⟨P, hP⟩
        simp only at hP; subst hP
        exact ⟨_, rfl⟩
termination_by _ b => sizeOf b

theorem isForall_freshenL (env : List ((native_String × SmtType) × native_String)) (t : SmtTerm) :
    isForall (freshenL ρ env t) = isForall t := by
  have key : ∀ t : SmtTerm, isForall t = true ↔ ∃ x T b, t = .not (.exists x T b) ∧ ∃ P, (existsVars b).2 = .not P := by
    intro t
    unfold isForall asForall
    constructor
    · intro h
      split at h
      · next x T b =>
        refine ⟨x, T, b, rfl, ?_⟩
        revert h
        split
        · next vs P hv => intro _; exact ⟨P, by rw [hv]⟩
        · intro h; simp at h
      · simp at h
    · rintro ⟨x, T, b, rfl, P, hP⟩
      simp only
      generalize hev : existsVars b = ev at hP
      obtain ⟨vs, b'⟩ := ev
      simp only at hP; subst hP; rfl
  apply Bool.eq_iff_iff.mpr
  rw [key, key]
  constructor
  · rintro ⟨x, T, b, h, hb⟩
    cases t <;> simp [freshenL] at h
    next a =>
    cases a <;> simp [freshenL] at h
    next y U c =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨y, U, c, rfl, (existsVars_not_freshenL _ c).mp hb⟩
  · rintro ⟨x, T, b, rfl, hb⟩
    exact ⟨ρ x, T, _, rfl, (existsVars_not_freshenL _ b).mpr hb⟩

theorem inoxOps_call_freshenL {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}
    (env : List ((native_String × SmtType) × native_String)) (t : SmtTerm) :
    (inoxOps heads refs bnd).call (freshenL ρ env t) = (inoxOps heads refs bnd).call t := by
  rw [inoxOps_call_eq, inoxOps_call_eq]
  cases t <;> first | rfl | (simp only [freshenL]; rw [spine_freshenL, inoxHeadCall_freshenL])

/-- **The renaming keeps the calls in quantifiers away**, for Inox's operations. -/
theorem inoxOps_qFree_freshenL {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}
    (env : List ((native_String × SmtType) × native_String)) {t : SmtTerm} :
    QFree (inoxOps heads refs bnd) (freshenL ρ env t) ↔ QFree (inoxOps heads refs bnd) t := by
  have hc : ∀ env s, ((inoxOps heads refs bnd).call (freshenL ρ env s) = true) ↔
      (inoxOps heads refs bnd).call s = true := fun env s => by rw [inoxOps_call_freshenL]
  exact free_freshenL_iff (fun env s => by
    rw [isForall_freshenL, free_freshenL_iff hc]) env t

/-- **The renaming keeps `QFree`** for operations whose calls don't see the names of variables and binders. -/
theorem qFree_freshenL {o : Ops} (hcall : ∀ env s, o.call (freshenL ρ env s) = o.call s)
    (env : List ((native_String × SmtType) × native_String)) {t : SmtTerm} :
    QFree o (freshenL ρ env t) ↔ QFree o t := by
  have hc : ∀ env s, (o.call (freshenL ρ env s) = true) ↔ o.call s = true := fun env s => by rw [hcall]
  exact free_freshenL_iff (fun env s => by rw [isForall_freshenL, free_freshenL_iff hc]) env t

/-! ## The parts of terms that `TameAt` reads -/

section parts

variable {env : List ((native_String × SmtType) × native_String)}

theorem fr_inv_ite {t x' y' z' : SmtTerm} (h : freshenL ρ env t = .ite x' y' z') :
    ∃ x y z, t = .ite x y z ∧ freshenL ρ env x = x' ∧ freshenL ρ env y = y' ∧ freshenL ρ env z = z' := by
  cases t <;> simp only [freshenL, reduceCtorEq] at h
  obtain ⟨⟩ := h; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem fr_inv_xor {t x' y' : SmtTerm} (h : freshenL ρ env t = .xor x' y') :
    ∃ x y, t = .xor x y ∧ freshenL ρ env x = x' ∧ freshenL ρ env y = y' := by
  cases t <;> simp only [freshenL, reduceCtorEq] at h
  obtain ⟨⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩

theorem fr_inv_eq {t x' y' : SmtTerm} (h : freshenL ρ env t = .eq x' y') :
    ∃ x y, t = .eq x y ∧ freshenL ρ env x = x' ∧ freshenL ρ env y = y' := by
  cases t <;> simp only [freshenL, reduceCtorEq] at h
  obtain ⟨⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩

theorem fr_inv_and {t x' y' : SmtTerm} (h : freshenL ρ env t = .and x' y') :
    ∃ x y, t = .and x y ∧ freshenL ρ env x = x' ∧ freshenL ρ env y = y' := by
  cases t <;> simp only [freshenL, reduceCtorEq] at h
  obtain ⟨⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩

theorem fr_inv_or {t x' y' : SmtTerm} (h : freshenL ρ env t = .or x' y') :
    ∃ x y, t = .or x y ∧ freshenL ρ env x = x' ∧ freshenL ρ env y = y' := by
  cases t <;> simp only [freshenL, reduceCtorEq] at h
  obtain ⟨⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩

theorem fr_inv_imp {t x' y' : SmtTerm} (h : freshenL ρ env t = .imp x' y') :
    ∃ x y, t = .imp x y ∧ freshenL ρ env x = x' ∧ freshenL ρ env y = y' := by
  cases t <;> simp only [freshenL, reduceCtorEq] at h
  obtain ⟨⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩

theorem fr_inv_apply {t x' y' : SmtTerm} (h : freshenL ρ env t = .Apply x' y') :
    ∃ x y, t = .Apply x y ∧ freshenL ρ env x = x' ∧ freshenL ρ env y = y' := by
  cases t <;> simp only [freshenL, reduceCtorEq] at h
  obtain ⟨⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩

theorem freshenL_eq_string {t : SmtTerm} {s : native_String} : freshenL ρ env t = .String s ↔ t = .String s := by
  cases t <;> simp [freshenL]

theorem assumeOf_freshenL (t : SmtTerm) :
    assumeOf (freshenL ρ env t) = (assumeOf t).map fun p => (freshenL ρ env p.1, freshenL ρ env p.2) := by
  cases h : assumeOf t with
  | some p =>
    obtain ⟨z, rfl⟩ := LetsTame.assumeOf_some h
    simp [freshenL, assumeOf]
  | none =>
    cases h' : assumeOf (freshenL ρ env t) with
    | none => rfl
    | some p =>
      obtain ⟨z', hz⟩ := LetsTame.assumeOf_some h'
      obtain ⟨x, y, z, rfl, hx, -, -⟩ := fr_inv_ite hz
      obtain ⟨c, d, rfl, -, hd⟩ := fr_inv_xor hx
      rw [freshenL_eq_bool.mp hd] at h
      simp [assumeOf] at h

theorem letVarOf_freshenL (t : SmtTerm) :
    letVarOf (freshenL ρ env t) = (letVarOf t).map fun p => (p.1, freshenL ρ env p.2) := by
  cases h : letVarOf t with
  | some p =>
    obtain ⟨y, z, rfl⟩ := LetsTame.letVarOf_some h
    simp [freshenL, letVarOf]
  | none =>
    cases h' : letVarOf (freshenL ρ env t) with
    | none => rfl
    | some p =>
      obtain ⟨y', z', hz⟩ := LetsTame.letVarOf_some h'
      obtain ⟨x, y, z, rfl, hx, -, -⟩ := fr_inv_ite hz
      obtain ⟨c, d, rfl, hc, hd⟩ := fr_inv_xor hx
      obtain ⟨a, b, rfl, ha, hb⟩ := fr_inv_eq hc
      rw [freshenL_eq_bool.mp hd, freshenL_eq_string.mp ha, freshenL_eq_string.mp hb] at h
      simp [letVarOf] at h

theorem andParts_freshenL (t : SmtTerm) : andParts (freshenL ρ env t) = (andParts t).map (freshenL ρ env) := by
  fun_induction andParts t <;> simp_all [freshenL, andParts]
  next t h1 h2 =>
  cases t <;> simp_all [freshenL, andParts]

theorem orParts_freshenL (t : SmtTerm) : orParts (freshenL ρ env t) = (orParts t).map (freshenL ρ env) := by
  fun_induction orParts t <;> simp_all [freshenL, orParts]
  next t h1 h2 =>
  cases t <;> simp_all [freshenL, orParts]

theorem letMarks_freshenL (c : SmtTerm) : letMarks (freshenL ρ env c) = (letMarks c).map (freshenL ρ env) := by
  by_cases hE : ∃ m n, c = .eq m n
  · obtain ⟨m, n, rfl⟩ := hE; simp [freshenL, letMarks]
  · have hE' : ∀ m n, freshenL ρ env c ≠ .eq m n := fun m n h => by
      obtain ⟨a, b, rfl, -, -⟩ := fr_inv_eq h; exact hE ⟨a, b, rfl⟩
    have l1 : ∀ d, (∀ m n, d ≠ .eq m n) → letMarks d = (andParts d).filterMap (fun e => match e with
        | .eq m _ => some m
        | _ => none) := by
      intro d hd; unfold letMarks; split
      · exact absurd rfl (hd _ _)
      · rfl
    rw [l1 _ hE', l1 _ (fun m n h => hE ⟨m, n, h⟩), andParts_freshenL, List.filterMap_map, List.map_filterMap]
    congr 1; funext e
    cases e <;> simp [freshenL]

theorem letOf_none_of {d : SmtTerm} (h : ∀ c b z, d ≠ .ite (.xor c (.Boolean true)) b z) : letOf d = none := by
  unfold letOf; split
  · exact absurd rfl (h _ _ _)
  · rfl

theorem letOf_freshenL (t : SmtTerm) :
    letOf (freshenL ρ env t) = (letOf t).map fun p => (p.1.map (freshenL ρ env), freshenL ρ env p.2) := by
  by_cases hE : ∃ c b z, t = .ite (.xor c (.Boolean true)) b z
  · obtain ⟨c, b, z, rfl⟩ := hE
    simp only [freshenL, letOf, letVarOf_freshenL, letMarks_freshenL, Option.isSome_map, List.isEmpty_map,
      List.all_map, Function.comp_def]
    split <;> [rfl; (split <;> rfl)]
  · rw [letOf_none_of (fun c b z h => hE ⟨c, b, z, h⟩), letOf_none_of]
    · rfl
    intro c' b' z' h
    obtain ⟨x, y, z, rfl, hx, -, -⟩ := fr_inv_ite h
    obtain ⟨c, d, rfl, -, hd⟩ := fr_inv_xor hx
    exact hE ⟨c, y, z, by rw [freshenL_eq_bool.mp hd]⟩

theorem markOf_none_parts {t : SmtTerm} (h : markOf t = none) :
    assumeOf t = none ∧ letOf t = none ∧ letVarOf t = none := by
  refine ⟨?_, ?_, ?_⟩
  · cases ha : assumeOf t with
    | none => rfl
    | some p => rw [markOf_of_assumeOf (c := p.1) (b := p.2) ha] at h; cases h
  · cases hl : letOf t with
    | none => rfl
    | some p =>
      obtain ⟨c, z, rfl, -⟩ := LetsTame.letOf_some (ms := p.1) (b := p.2) hl
      simp [markOf, hl] at h
  · cases hl : letVarOf t with
    | none => rfl
    | some p =>
      obtain ⟨y, z, rfl⟩ := LetsTame.letVarOf_some (x := p.1) (v := p.2) hl
      simp [markOf, letVarOf] at h

theorem markOf_freshenL {t : SmtTerm} (h : markOf t = none) : markOf (freshenL ρ env t) = none := by
  obtain ⟨ha, hl, hv⟩ := markOf_none_parts h
  exact markOf_none (by rw [assumeOf_freshenL, ha]; rfl) (by rw [letOf_freshenL, hl]; rfl)
    (by rw [letVarOf_freshenL, hv]; rfl)

theorem isAndB_freshenL (t : SmtTerm) : isAndB (freshenL ρ env t) = isAndB t := by
  cases t <;> simp [freshenL, isAndB]

theorem isOrB_freshenL (t : SmtTerm) : isOrB (freshenL ρ env t) = isOrB t := by
  cases t <;> simp [freshenL, isOrB]

theorem visited_freshenL (t : SmtTerm) : visited (freshenL ρ env t) = (visited t).map (freshenL ρ env) := by
  by_cases hA : ∃ x y, t = .and x y
  · obtain ⟨x, y, rfl⟩ := hA
    simp only [freshenL, visited, isAndB_freshenL]
    split <;> rfl
  by_cases hO : ∃ x y, t = .or x y
  · obtain ⟨x, y, rfl⟩ := hO
    simp only [freshenL, visited, isOrB_freshenL]
    split <;> rfl
  have ha : isAndB t = false := by cases t <;> simp_all [isAndB]
  have ho : isOrB t = false := by cases t <;> simp_all [isOrB]
  rw [visited_eq ha ho, visited_eq (by rw [isAndB_freshenL, ha]) (by rw [isOrB_freshenL, ho]), argsOf_freshenL]

theorem foldr_and_freshenL (l : List SmtTerm) :
    (l.map (freshenL ρ env)).foldr SmtTerm.and (.Boolean true) = freshenL ρ env (l.foldr SmtTerm.and (.Boolean true)) := by
  induction l <;> simp_all [freshenL]

theorem foldr_or_freshenL (l : List SmtTerm) :
    (l.map (freshenL ρ env)).foldr SmtTerm.or (.Boolean false) = freshenL ρ env (l.foldr SmtTerm.or (.Boolean false)) := by
  induction l <;> simp_all [freshenL]

theorem AndKept.freshenL {q : SmtTerm} (h : AndKept q) : AndKept (Gen.freshenL ρ env q) := by
  intro ha
  rw [isAndB_freshenL] at ha
  obtain ⟨h1, h2⟩ := h ha
  rw [andParts_freshenL, foldr_and_freshenL, h1]
  refine ⟨rfl, fun hm => ?_⟩
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
  exact h2 (freshenL_eq_bool.mp he ▸ hp)

theorem OrKept.freshenL {q : SmtTerm} (h : OrKept q) : OrKept (Gen.freshenL ρ env q) := by
  intro ha
  rw [isOrB_freshenL] at ha
  obtain ⟨h1, h2⟩ := h ha
  rw [orParts_freshenL, foldr_or_freshenL, h1]
  refine ⟨rfl, fun hm => ?_⟩
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
  exact h2 (freshenL_eq_bool.mp he ▸ hp)

theorem noShadow_freshenL {x : native_String} {b : SmtTerm} (h : NoShadow x b) : NoShadow x (freshenL ρ env b) := by
  intro u' hu' ms' b' hl m' hm' v' hv'
  obtain ⟨u, hu, rfl⟩ := subIn_freshenL hu'
  rw [letOf_freshenL] at hl
  cases hlu : letOf u with
  | none => rw [hlu] at hl; cases hl
  | some p =>
    rw [hlu] at hl
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
    rw [letVarOf_freshenL] at hv'
    cases hlv : letVarOf m with
    | none => rw [hlv] at hv'; cases hv'
    | some q =>
      rw [hlv] at hv'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv'
      obtain ⟨rfl, -⟩ := hv'
      exact h u hu p.1 p.2 hlu m hm q.2 hlv

end parts

theorem mentions_freshenL {q : SmtTerm → Bool} (hq : ∀ env t, q (freshenL ρ env t) = q t) :
    ∀ n (env : List ((native_String × SmtType) × native_String)) t, mentions q n (freshenL ρ env t) = mentions q n t
  | 0, _, _ => rfl
  | n + 1, env, t => by
    apply Bool.eq_iff_iff.mpr
    simp only [mentions, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, hq, isForall_freshenL]
    refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun ⟨⟨a', ha'⟩, _, hm⟩ => ?_, fun ⟨⟨a, ha⟩, _, hm⟩ => ?_⟩)
    · have ha'' := ha'
      rw [argsOf_freshenL] at ha''
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha''
      exact ⟨⟨a, ha⟩, List.mem_attach _ _, by rw [← mentions_freshenL hq n env a]; exact hm⟩
    · exact ⟨⟨freshenL ρ env a, by rw [argsOf_freshenL]; exact List.mem_map_of_mem ha⟩, List.mem_attach _ _,
        by rw [mentions_freshenL hq n env a]; exact hm⟩

/-! ## Tame terms stay tame -/

/-- **What the operations need to keep tame terms tame under the renaming**: what they say of a term doesn't
depend on the names of its variables and binders. -/
structure OpsFreshen (o : Ops) (ρ : native_String → native_String) : Prop where
  special : ∀ env t, o.special (freshenL ρ env t) = o.special t
  call : ∀ env t, o.call (freshenL ρ env t) = o.call t
  quotEq : ∀ env t, o.quotEq (freshenL ρ env t) = o.quotEq t
  truthOf : ∀ env t, (o.truthOf (freshenL ρ env t)).isSome = (o.truthOf t).isSome
  headless : ∀ env t, Headless o (freshenL ρ env t) ↔ Headless o t

/-- **What a quantifier with calls needs**: the assumptions that it lifts and its conjuncts without variables
keep having no calls when its binders are renamed, in the environments and at the terms that `S` says. -/
def QuantFresh (o : Ops) (ρ : native_String → native_String)
    (S : List ((native_String × SmtType) × native_String) → SmtTerm → Prop) : Prop :=
  ∀ env e, S env e → isForall e = true → ¬ Free (fun t => o.call t = true) e →
    (∀ a ∈ (o.liftAsm e).1, Free (fun t => o.call t = true) a) →
    (∀ x ∈ quantConjs o e, x.2 = [] → Free (fun t => o.call t = true) x.1) →
    (∀ a ∈ (o.liftAsm (freshenL ρ env e)).1, Free (fun t => o.call t = true) a) ∧
    (∀ x ∈ quantConjs o (freshenL ρ env e), x.2 = [] → Free (fun t => o.call t = true) x.1)

section tame

variable {o : Ops} (hO : OpsFreshen o ρ)
include hO

theorem OpsFreshen.freeCall (env : List ((native_String × SmtType) × native_String)) (t : SmtTerm) :
    Free (fun t => o.call t = true) (freshenL ρ env t) ↔ Free (fun t => o.call t = true) t :=
  free_freshenL_iff (fun env s => by rw [hO.call]) env t

theorem OpsFreshen.freeHead (env : List ((native_String × SmtType) × native_String)) (t : SmtTerm) :
    Free (fun t => ¬ Headless o t) (freshenL ρ env t) ↔ Free (fun t => ¬ Headless o t) t :=
  free_freshenL_iff (fun env s => by rw [hO.headless]) env t

theorem OpsFreshen.args {env : List ((native_String × SmtType) × native_String)} {e : SmtTerm}
    (h : ∀ a ∈ argsOf e, ¬ Headless o (spine a).1 → o.call a = false → ∃ y, e = .Apply a y) :
    ∀ a ∈ argsOf (freshenL ρ env e), ¬ Headless o (spine a).1 → o.call a = false →
      ∃ y, freshenL ρ env e = .Apply a y := by
  intro a' ha' hnh hnc
  rw [argsOf_freshenL] at ha'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
  rw [spine_freshenL, hO.headless] at hnh
  rw [hO.call] at hnc
  obtain ⟨y, rfl⟩ := h a ha hnh hnc
  exact ⟨freshenL ρ env y, rfl⟩

theorem OpsFreshen.polarized (env : List ((native_String × SmtType) × native_String)) (c : SmtTerm) :
    polarized o (freshenL ρ env c) = polarized o c :=
  mentions_freshenL (fun env t => by rw [isForall_freshenL, hO.quotEq, hO.truthOf]) 1000 env c

/-- **A tame term stays tame when its binders are renamed**, for operations that don't see the names of
variables and binders, where the quantifiers with calls keep the conditions of their conjuncts (`QuantFresh`), at
the terms that `S` says, which are closed under operands. -/
theorem tameAt_freshenL {S : List ((native_String × SmtType) × native_String) → SmtTerm → Prop}
    (hQ : QuantFresh o ρ S) (hS : ∀ env t a, a ∈ argsOf t → S env t → S env a) {st : Bool}
    (env : List ((native_String × SmtType) × native_String)) :
    ∀ {v : Bool} {t : SmtTerm}, TameAt o st v t → S env t → TameAt o st v (freshenL ρ env t) := by
  intro v t ht
  induction ht with
  | closedQ hf h1 h2 h3 h4 =>
    intro _
    exact .closedQ (by rw [isForall_freshenL]; exact hf) (by rw [hO.special]; exact h1) (hO.args h2)
      ((hO.freeCall env _).mpr h3) ((hO.freeHead env _).mpr h4)
  | @quant v e hf h1 h2 h3 h4 h5 h6 =>
    intro hs
    obtain ⟨h5', h6'⟩ := hQ env e hs hf h3 h5 h6
    refine .quant (by rw [isForall_freshenL]; exact hf) (by rw [hO.special]; exact h1) (hO.args h2)
      (fun h => h3 ((hO.freeCall env _).mp h)) ((free_freshenL_iff (fun env s => ?_) env e).mpr h4) h5' h6'
    rw [letOf_freshenL, Option.isSome_map, hO.freeCall, letVarOf_freshenL]
    refine or_congr Iff.rfl ⟨fun ⟨x, u, hx, hu⟩ => ?_, fun ⟨x, u, hx, hu⟩ => ?_⟩
    · cases hl : letVarOf s with
      | none => rw [hl] at hx; cases hx
      | some p =>
        rw [hl] at hx
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨p.1, p.2, rfl, fun h => hu ((hO.freeHead env _).mpr h)⟩
    · exact ⟨x, freshenL ρ env u, by rw [hx]; rfl, fun h => hu ((hO.freeHead env _).mp h)⟩
  | @mk v e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih =>
    intro hs
    refine .mk (by rw [hO.special]; exact h1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hO.args h10) ?_
    · intro c' b' ha
      rw [assumeOf_freshenL] at ha
      cases hae : assumeOf e with
      | none => rw [hae] at ha; cases ha
      | some p =>
        rw [hae] at ha
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨k1, k2, k3⟩ := h2 p.1 p.2 hae
        refine ⟨fun hs => (hO.freeCall env _).mpr (k1 (by rwa [hO.polarized] at hs)), ?_, ?_⟩
        · rw [mentions_freshenL (fun env t => hO.special env t)]; exact k2
        · exact (free_freshenL_iff (fun env s => by rw [letVarOf_freshenL, Option.isSome_map]) env _).mpr k3
    · intro x w hx
      rw [letVarOf_freshenL] at hx
      cases hl : letVarOf e with
      | none => rw [hl] at hx; cases hx
      | some p =>
        rw [hl] at hx
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        obtain ⟨k1, k2⟩ := h3 p.1 p.2 hl
        rw [k1]
        exact ⟨by simp [freshenL], (qFree_freshenL hO.call env).mpr k2⟩
    · intro ms b hl m hm x w hx
      rw [letOf_freshenL] at hl
      cases hle : letOf e with
      | none => rw [hle] at hl; cases hl
      | some p =>
        rw [hle] at hl
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
        rw [letVarOf_freshenL] at hx
        cases hlv : letVarOf m0 with
        | none => rw [hlv] at hx; cases hx
        | some q =>
          rw [hlv] at hx
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, -⟩ := hx
          exact noShadow_freshenL (h4 p.1 p.2 hle m0 hm0 q.1 q.2 hlv)
    · intro f' a' he
      obtain ⟨f, a, rfl, rfl, rfl⟩ := fr_inv_apply he
      obtain ⟨k1, k2⟩ := h5 f a rfl
      exact ⟨by rw [hO.call]; exact k1, markOf_freshenL k2⟩
    · intro x' y' he
      obtain ⟨x, y, rfl, rfl, rfl⟩ := fr_inv_and he
      obtain ⟨k1, k2⟩ := h6 x y rfl
      rw [andParts_freshenL]
      refine ⟨fun hv => by rw [List.length_map]; exact k1 hv, fun q hq => ?_⟩
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
      exact Gen.AndKept.freshenL (k2 q0 hq0)
    · intro x' y' he
      obtain ⟨x, y, rfl, rfl, rfl⟩ := fr_inv_or he
      obtain ⟨k1, k2⟩ := h7 x y rfl
      rw [orParts_freshenL]
      refine ⟨fun hv => by rw [List.length_map]; exact k1 hv, fun q hq => ?_⟩
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
      exact Gen.OrKept.freshenL (k2 q0 hq0)
    · intro x' y' he
      obtain ⟨x, y, rfl, rfl, rfl⟩ := fr_inv_imp he
      exact Gen.OrKept.freshenL (h8 x y rfl)
    · intro b' hb'
      obtain ⟨env', hb⟩ := bodiesOf_freshenL_eq ρ env e
      rw [hb] at hb'
      obtain ⟨b, hb0, rfl⟩ := List.mem_map.mp hb'
      refine (free_freshenL_iff (fun env s => ?_) env' b).mpr (h9 b hb0)
      rw [hO.call, letVarOf_freshenL, Option.isSome_map, hO.headless]
    · intro a' ha'
      rw [argsOf_freshenL] at ha'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
      by_cases hvis : freshenL ρ env a ∈ visited (freshenL ρ env e)
      · rw [decide_eq_true hvis]
        rw [visited_freshenL] at hvis
        obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hvis
        rw [← hbe]
        have := ih b (visited_sub hb) (hS _ _ _ (visited_sub hb) hs)
        rwa [decide_eq_true hb] at this
      · rw [decide_eq_false hvis]
        have hna : a ∉ visited e := fun h => hvis (by rw [visited_freshenL]; exact List.mem_map_of_mem h)
        have := ih a ha (hS _ _ _ ha hs)
        rwa [decide_eq_false hna] at this

end tame

/-! ## Inox's operations -/

theorem chainB_freshenL (env : List ((native_String × SmtType) × native_String)) (f : SmtTerm) :
    chainB (freshenL ρ env f) = chainB f := by
  fun_induction chainB f with
  | case1 g a ih => simp only [freshenL, chainB, ih]
  | case2 t ht =>
    have hA : ∀ g a, freshenL ρ env t ≠ .Apply g a := fun g a h => by
      obtain ⟨g', a', rfl, -, -⟩ := fr_inv_apply h; exact ht g' a' rfl
    have l : ∀ d, (∀ g a, d ≠ .Apply g a) → chainB d = ((argsOf d).isEmpty && (bodiesOf d).isEmpty) := by
      intro d hd; unfold chainB; split
      · exact absurd rfl (hd _ _)
      · rfl
    obtain ⟨env', hb⟩ := bodiesOf_freshenL_eq ρ env t
    rw [l _ hA, argsOf_freshenL, hb, List.isEmpty_map, List.isEmpty_map]

theorem spine_fst_not_apply (f g a : SmtTerm) : (spine f).1 ≠ .Apply g a := by
  fun_induction spine f with
  | case1 f _ ih => exact ih
  | case2 t ht => exact ht g a

/-- The chain of `k` applications of `t` to itself. -/
def appChain (t : SmtTerm) : Nat → SmtTerm
  | 0 => t
  | k + 1 => .Apply (appChain t k) t

theorem spine_appChain {t : SmtTerm} (ht : ∀ g a, t ≠ .Apply g a) : ∀ k, spine (appChain t k) = (t, k)
  | 0 => by cases t <;> first | rfl | exact absurd rfl (ht _ _)
  | k + 1 => by simp only [appChain, spine, spine_appChain ht k]

section inox

variable {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}

theorem inoxOps_headless_freshenL (env : List ((native_String × SmtType) × native_String)) (t : SmtTerm) :
    Headless (inoxOps heads refs bnd) (freshenL ρ env t) ↔ Headless (inoxOps heads refs bnd) t := by
  constructor
  · intro h f y hf
    have := h (freshenL ρ env f) (freshenL ρ env y) (by rw [spine_freshenL, hf])
    rwa [← inoxOps_call_freshenL env (.Apply f y)]
  · intro h f y hf
    show inoxHeadCall heads (spine f) = false
    by_cases hA : ∃ g a, t = .Apply g a
    · obtain ⟨g, a, rfl⟩ := hA
      exact absurd hf (spine_fst_not_apply f _ _)
    have hA' : ∀ g a, t ≠ .Apply g a := fun g a e => hA ⟨g, a, e⟩
    generalize spine f = sp at hf ⊢
    obtain ⟨hd, k⟩ := sp
    simp only at hf; subst hf
    rw [inoxHeadCall_freshenL]
    have : inoxHeadCall heads (spine (appChain t k)) = false := h (appChain t k) t (by rw [spine_appChain hA'])
    rwa [spine_appChain hA'] at this

/-- **Inox's operations don't see the names of variables and binders.** -/
theorem inoxOps_opsFreshen : OpsFreshen (inoxOps heads refs bnd) ρ where
  special env t := by
    cases t
    case Apply f a => simp only [freshenL, inoxOps]; rw [chainB_freshenL]
    all_goals rfl
  call := inoxOps_call_freshenL
  quotEq _ _ := rfl
  truthOf env t := by
    cases t
    case Apply f a =>
      simp only [freshenL, inoxOps]
      rw [spine_freshenL]
      obtain ⟨hd, k⟩ := spine f
      cases hd <;> simp [freshenL]
      split_ifs <;> simp
    all_goals rfl
  headless := inoxOps_headless_freshenL

end inox

/-! ## The quantifiers of Inox's operations -/

/-- The environment renames each binder by `ρ`. -/
def RenEnv (ρ : native_String → native_String) (env : List ((native_String × SmtType) × native_String)) : Prop :=
  ∀ p ∈ env, p.2 = ρ p.1.1

/-- A `choice` whose binder is a name that `ρ` makes: the renaming, which keeps the binders of `choice`, may
capture with it. -/
def ChoiceIn (ρ : native_String → native_String) (s : SmtTerm) : Prop :=
  ∃ w V b q, s = .choice w V b ∧ ρ q = w

/-- The bodies of the binders that `mentionsVar` walks into. -/
def scopeOf : SmtTerm → List SmtTerm
  | .exists _ _ b | .forall _ _ b | .choice _ _ b => [b]
  | _ => []

/-- No `choice` in `t`, as far as `mentionsVar` walks, has a binder that `ρ` makes. -/
inductive ChoiceFree (ρ : native_String → native_String) : SmtTerm → Prop
  | mk {t : SmtTerm} : ¬ ChoiceIn ρ t → (∀ a ∈ argsOf t, ChoiceFree ρ a) → (∀ b ∈ scopeOf t, ChoiceFree ρ b) →
      ChoiceFree ρ t

theorem ChoiceFree.not {t : SmtTerm} (h : ChoiceFree ρ t) : ¬ ChoiceIn ρ t := by cases h; assumption
theorem ChoiceFree.args {t : SmtTerm} (h : ChoiceFree ρ t) : ∀ a ∈ argsOf t, ChoiceFree ρ a := by cases h; assumption
theorem ChoiceFree.scope {t : SmtTerm} (h : ChoiceFree ρ t) : ∀ b ∈ scopeOf t, ChoiceFree ρ b := by
  cases h; assumption

theorem lookup_mem {env : List ((native_String × SmtType) × native_String)} {k : native_String × SmtType}
    {z : native_String} (h : env.lookup k = some z) : (k, z) ∈ env := by
  induction env with
  | nil => simp at h
  | cons p env ih =>
    obtain ⟨k', z'⟩ := p
    simp only [List.lookup_cons] at h
    split at h
    · next he => cases h; rw [beq_iff_eq.mp he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem RenEnv.cons {env : List ((native_String × SmtType) × native_String)} (h : RenEnv ρ env) (x : native_String)
    (T : SmtType) : RenEnv ρ (((x, T), ρ x) :: env) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · rfl
  · exact h p hp

theorem ren_cons_of {env : List ((native_String × SmtType) × native_String)} {x y : native_String} {T U : SmtType}
    (h : ren env y U = ρ y) : ren (((x, T), ρ x) :: env) y U = ρ y := by
  by_cases he : (y, U) = (x, T)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp [ren]
  · rw [ren_cons_ne he, h]

theorem ren_ne_of {env : List ((native_String × SmtType) × native_String)} (hρ : Function.Injective ρ)
    (he : RenEnv ρ env) {w y : native_String} {U : SmtType} (hwy : w ≠ y) (hw : ∀ q, ρ q ≠ w) :
    ren env w U ≠ ρ y := by
  unfold ren
  cases hl : env.lookup (w, U) with
  | none => simpa using fun h => hw y h.symm
  | some z =>
    intro hz
    have hz' : z = ρ w := he _ (lookup_mem hl)
    simp only [Option.getD_some] at hz
    exact hwy (hρ (hz' ▸ hz))

theorem mentionsVar_default {x : native_String} {T : SmtType} {n : Nat} {t : SmtTerm}
    (h1 : ∀ a A, t ≠ .Var a A) (h2 : ∀ w V b, t ≠ .exists w V b) (h3 : ∀ w V b, t ≠ .forall w V b)
    (h4 : ∀ w V b, t ≠ .choice w V b) :
    mentionsVar x T (n + 1) t = (argsOf t).attach.any fun ⟨a, _⟩ => mentionsVar x T n a := by
  rw [mentionsVar]
  all_goals first | exact fun a b h => h1 a b h | exact fun a b c h => h2 a b c h | exact fun a b c h => h3 a b c h |
    exact fun a b c h => h4 a b c h

/-- **The renaming keeps the mentions of a variable**, renamed as its binder, where `ρ` is injective and makes no
name of a binder of a `choice`. -/
theorem mentionsVar_freshenL (hρ : Function.Injective ρ) {y : native_String} {U : SmtType} :
    ∀ (n : Nat) (env : List ((native_String × SmtType) × native_String)) (c : SmtTerm), RenEnv ρ env →
      ren env y U = ρ y → ChoiceFree ρ c → mentionsVar y U n c = true →
      mentionsVar (ρ y) U n (freshenL ρ env c) = true
  | 0, _, _, _, _, _, _ => by simp [mentionsVar]
  | n + 1, env, c, he, hy, hf, hm => by
    by_cases hV : ∃ a A, c = .Var a A
    · obtain ⟨a, A, rfl⟩ := hV
      simp only [mentionsVar, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp [freshenL, mentionsVar, hy]
    by_cases hE : ∃ w V b, c = .exists w V b
    · obtain ⟨w, V, b, rfl⟩ := hE
      simp only [mentionsVar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hm
      obtain ⟨hne, hb⟩ := hm
      simp only [freshenL, mentionsVar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne]
      refine ⟨?_, mentionsVar_freshenL hρ n _ b (he.cons w V) (ren_cons_of hy) (hf.scope b (by simp [scopeOf])) hb⟩
      rcases hne with h | h
      · exact .inl fun h' => h (hρ h')
      · exact .inr h
    by_cases hA : ∃ w V b, c = .forall w V b
    · obtain ⟨w, V, b, rfl⟩ := hA
      simp only [mentionsVar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hm
      obtain ⟨hne, hb⟩ := hm
      simp only [freshenL, mentionsVar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne]
      refine ⟨?_, mentionsVar_freshenL hρ n _ b (he.cons w V) (ren_cons_of hy) (hf.scope b (by simp [scopeOf])) hb⟩
      rcases hne with h | h
      · exact .inl fun h' => h (hρ h')
      · exact .inr h
    by_cases hC : ∃ w V b, c = .choice w V b
    · obtain ⟨w, V, b, rfl⟩ := hC
      simp only [mentionsVar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hm
      obtain ⟨hne, hb⟩ := hm
      simp only [freshenL, mentionsVar, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne]
      refine ⟨?_, mentionsVar_freshenL hρ n env b he hy (hf.scope b (by simp [scopeOf])) hb⟩
      rcases hne with h | h
      · exact .inl (ren_ne_of hρ he h fun q hq => hf.not ⟨w, V, b, q, rfl, hq⟩)
      · exact .inr h
    have n1 : ∀ a A, c ≠ .Var a A := fun a A h => hV ⟨a, A, h⟩
    have n2 : ∀ w V b, c ≠ .exists w V b := fun w V b h => hE ⟨w, V, b, h⟩
    have n3 : ∀ w V b, c ≠ .forall w V b := fun w V b h => hA ⟨w, V, b, h⟩
    have n4 : ∀ w V b, c ≠ .choice w V b := fun w V b h => hC ⟨w, V, b, h⟩
    rw [mentionsVar_default n1 n2 n3 n4] at hm
    rw [mentionsVar_default
      (by intro a A h; cases c <;> simp only [freshenL, reduceCtorEq] at h; exact n1 _ _ rfl)
      (by intro w V b h; cases c <;> simp only [freshenL, reduceCtorEq] at h; exact n2 _ _ _ rfl)
      (by intro w V b h; cases c <;> simp only [freshenL, reduceCtorEq] at h; exact n3 _ _ _ rfl)
      (by intro w V b h; cases c <;> simp only [freshenL, reduceCtorEq] at h; exact n4 _ _ _ rfl)]
    simp only [List.any_eq_true] at hm ⊢
    obtain ⟨⟨a, ha⟩, _, hm⟩ := hm
    exact ⟨⟨freshenL ρ env a, by rw [argsOf_freshenL]; exact List.mem_map_of_mem ha⟩, List.mem_attach _ _,
      mentionsVar_freshenL hρ n env a he hy (hf.args a ha) hm⟩

theorem existsVars_freshenL :
    ∀ (env : List ((native_String × SmtType) × native_String)) (b : SmtTerm), ∃ env',
      existsVars (freshenL ρ env b) = ((existsVars b).1.map (fun q => (ρ q.1, q.2)), freshenL ρ env' (existsVars b).2) ∧
      (RenEnv ρ env → RenEnv ρ env') ∧ (∀ y U, ren env y U = ρ y → ren env' y U = ρ y) ∧
      ∀ q ∈ (existsVars b).1, ren env' q.1 q.2 = ρ q.1
  | env, b => by
    by_cases hE : ∃ x T c, b = .exists x T c
    · obtain ⟨x, T, c, rfl⟩ := hE
      have : sizeOf c < sizeOf (SmtTerm.exists x T c) := by simp
      obtain ⟨env', h1, h2, h3, h4⟩ := existsVars_freshenL (((x, T), ρ x) :: env) c
      refine ⟨env', ?_, fun he => h2 (he.cons x T), fun y U hy => h3 y U (ren_cons_of hy), ?_⟩
      · simp only [freshenL, existsVars, h1, List.map_cons]
      · intro q hq
        simp only [existsVars, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact h3 _ _ (by simp [ren])
        · exact h4 q hq
    · have hE' : ∀ x T c, freshenL ρ env b ≠ .exists x T c := fun x T c h => by
        cases b <;> simp [freshenL] at h
        exact hE ⟨_, _, _, rfl⟩
      have h1 : existsVars b = ([], b) := by
        cases b <;> first | rfl | exact (hE ⟨_, _, _, rfl⟩).elim
      have h2 : existsVars (freshenL ρ env b) = ([], freshenL ρ env b) := by
        generalize hf : freshenL ρ env b = f at hE'
        cases f <;> first | rfl | exact (hE' _ _ _ rfl).elim
      refine ⟨env, ?_, id, fun _ _ h => h, ?_⟩
      · rw [h1, h2]; rfl
      · rw [h1]; simp
termination_by _ b => sizeOf b

theorem ChoiceFree.existsVars : ∀ {b : SmtTerm}, ChoiceFree ρ b → ChoiceFree ρ (existsVars b).2
  | b, h => by
    by_cases hE : ∃ x T c, b = .exists x T c
    · obtain ⟨x, T, c, rfl⟩ := hE
      have : sizeOf c < sizeOf (SmtTerm.exists x T c) := by simp
      simp only [Gen.existsVars]
      exact ChoiceFree.existsVars (h.scope c (by simp [scopeOf]))
    · have h1 : Gen.existsVars b = ([], b) := by
        cases b <;> first | rfl | exact (hE ⟨_, _, _, rfl⟩).elim
      rw [h1]; exact h
termination_by b => sizeOf b

theorem ChoiceFree.andParts : ∀ {t c : SmtTerm}, ChoiceFree ρ t → c ∈ Gen.andParts t → ChoiceFree ρ c
  | t, c, h, hc => by
    by_cases hA : ∃ x y, t = .and x y
    · obtain ⟨x, y, rfl⟩ := hA
      have : sizeOf y < sizeOf (SmtTerm.and x y) := by simp
      simp only [Gen.andParts, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact h.args _ (by simp [argsOf])
      · exact ChoiceFree.andParts (h.args y (by simp [argsOf])) hc
    · unfold Gen.andParts at hc
      split at hc
      · exact absurd ⟨_, _, rfl⟩ hA
      · simp at hc
      · rw [List.mem_singleton.mp hc]; exact h
termination_by t => sizeOf t

theorem guardedConjs_false : ∀ (before l : List SmtTerm), guardedConjs (fun _ => false) before l = l
  | _, [] => rfl
  | before, c :: cs => by simp [guardedConjs, guardedConjs_false]

/-- **The conjuncts without variables of a renamed quantifier of Inox's operations are renamed conjuncts without
variables of the quantifier**, where `ρ` is injective and makes no name of a binder of a `choice`, in an
environment that renames by `ρ`. -/
theorem inoxOps_conj_freshenL {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}
    (hρ : Function.Injective ρ) {env : List ((native_String × SmtType) × native_String)} {e : SmtTerm}
    (he : RenEnv ρ env) (hc : ChoiceFree ρ e) (hf : isForall e = true)
    {x' : SmtTerm × List (native_String × SmtType)} (hx' : x' ∈ quantConjs (inoxOps heads refs bnd) (freshenL ρ env e))
    (hx2 : x'.2 = []) : ∃ env' x, RenEnv ρ env' ∧ x ∈ quantConjs (inoxOps heads refs bnd) e ∧ x.2 = [] ∧
      x'.1 = freshenL ρ env' x.1 ∧ ChoiceFree ρ x.1 := by
  obtain ⟨x, T, b, rfl⟩ := exists_of_isForall hf
  have hb : ∃ P, (Gen.existsVars b).2 = .not P := by
    have := hf
    simp only [isForall, asForall] at this
    revert this
    split
    · next vs P hv => intro _; exact ⟨P, by rw [hv]⟩
    · intro h; simp at h
  obtain ⟨P, hP⟩ := hb
  have hev : Gen.existsVars b = ((Gen.existsVars b).1, .not P) := by rw [← hP]
  have hfv0 : forallVars (.not (.exists x T b)) = ((x, T) :: (Gen.existsVars b).1, P) := by
    simp only [forallVars, asForall]
    rw [hev]; rfl
  obtain ⟨env', h1, h2, h3, h4⟩ := existsVars_freshenL (ρ := ρ) (((x, T), ρ x) :: env) b
  have hfv : forallVars (freshenL ρ env (.not (.exists x T b))) =
      ((ρ x, T) :: (Gen.existsVars b).1.map (fun q => (ρ q.1, q.2)), freshenL ρ env' P) := by
    simp only [freshenL, forallVars, asForall, h1, hP]
    rfl
  have hall : ∀ q ∈ (x, T) :: (Gen.existsVars b).1, ren env' q.1 q.2 = ρ q.1 := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h3 _ _ (by simp [ren])
    · exact h4 q hq
  have hcP : ChoiceFree ρ P := by
    have := (((hc.args (.exists x T b) (by simp [argsOf])).scope b (by simp [scopeOf]))).existsVars
    rw [hP] at this
    exact this.args P (by simp [argsOf])
  have hq : ∀ e, quantConjs (inoxOps heads refs bnd) e = (Gen.andParts (forallVars e).2).map
      (fun c => (c, (forallVars e).1.filter fun q => mentionsVar q.1 q.2 1000 c)) := by
    intro e; simp [quantConjs, forallConjuncts, inoxOps, guardedConjs_false]
  rw [hq, hfv] at hx'
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx'
  simp only at hc' hx2 ⊢
  rw [andParts_freshenL] at hc'
  obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hc'
  refine ⟨env', _, h2 (he.cons x T), by rw [hq, hfv0]; exact List.mem_map_of_mem hcm, ?_, rfl, hcP.andParts hcm⟩
  refine List.filter_eq_nil_iff.mpr fun q hq' hm => List.filter_eq_nil_iff.mp hx2 (ρ q.1, q.2) ?_
    (mentionsVar_freshenL hρ 1000 env' c (h2 (he.cons x T)) (hall q hq') (hcP.andParts hcm) hm)
  rcases List.mem_cons.mp hq' with rfl | hq'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hq')

/-- **The conjuncts without variables of Inox's quantifiers keep having no calls** when the binders are renamed
by an injective `ρ` that makes no name of a binder of a `choice`, in an environment that renames by `ρ`. -/
theorem inoxOps_quantFresh {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}
    (hρ : Function.Injective ρ) :
    QuantFresh (inoxOps heads refs bnd) ρ (fun env e => RenEnv ρ env ∧ ChoiceFree ρ e) := by
  intro env e ⟨he, hc⟩ hf _ _ h6
  refine ⟨fun a ha => by simp [inoxOps] at ha, fun x' hx' hx2 => ?_⟩
  obtain ⟨env', x, -, hx, hx0, heq, -⟩ := inoxOps_conj_freshenL hρ he hc hf hx' hx2
  rw [heq]
  exact (inoxOps_opsFreshen.freeCall env' x.1).mpr (h6 x hx hx0)

/-- **A tame term stays tame for Inox's operations when its binders are renamed** by an injective `ρ` that makes
no name of a binder of a `choice` of the term, in an environment that renames by `ρ` (such as `[]`, as
`truthOf` renames). -/
theorem inoxOps_tameAt_freshenL {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}
    (hρ : Function.Injective ρ) {env : List ((native_String × SmtType) × native_String)} (he : RenEnv ρ env)
    {st v : Bool} {t : SmtTerm} (ht : TameAt (inoxOps heads refs bnd) st v t) (hc : ChoiceFree ρ t) :
    TameAt (inoxOps heads refs bnd) st v (freshenL ρ env t) :=
  tameAt_freshenL inoxOps_opsFreshen (inoxOps_quantFresh hρ) (fun _ _ a ha hs => ⟨hs.1, hs.2.args a ha⟩) env ht
    ⟨he, hc⟩

theorem renEnv_nil : RenEnv ρ [] := fun _ h => by cases h

/-! ## Shaped terms stay shaped -/

theorem ChoiceFree.sub {t u : SmtTerm} (h : ChoiceFree ρ t) (hs : SubIn t u) : ChoiceFree ρ u := by
  induction hs with
  | refl => exact h
  | arg ha _ ih => exact ih (h.args _ ha)

section inoxShaped

variable {heads : List (native_String × Nat)} {refs : Refs} {bnd : Binders}

theorem inoxOps_headOk_freshenL (env : List ((native_String × SmtType) × native_String)) (t : SmtTerm) :
    HeadOk (inoxOps heads refs bnd) (freshenL ρ env t) ↔ HeadOk (inoxOps heads refs bnd) t := by
  unfold HeadOk
  rw [spine_freshenL, inoxOps_headless_freshenL, inoxOps_call_freshenL]

theorem kept_freshenL {env : List ((native_String × SmtType) × native_String)} {s : SmtTerm} (h : Kept s) :
    Kept (freshenL ρ env s) := by
  refine ⟨Gen.AndKept.freshenL h.1, Gen.OrKept.freshenL h.2.1, fun x hx => ?_⟩
  obtain ⟨a, b, rfl, -, hb⟩ := fr_inv_imp hx
  exact h.2.2 a (by rw [freshenL_eq_bool.mp hb])

/-- **A shaped term stays shaped for Inox's operations when its binders are renamed** by an injective `ρ` that
makes no name of a binder of a `choice` of the term, in an environment that renames by `ρ` (such as `[]`, as
`truthOf` renames). -/
theorem inoxOps_shaped_freshenL (hρ : Function.Injective ρ) {st : Bool} {t : SmtTerm}
    (h : Shaped (inoxOps heads refs bnd) st t) :
    ∀ {env : List ((native_String × SmtType) × native_String)}, RenEnv ρ env → ChoiceFree ρ t →
      Shaped (inoxOps heads refs bnd) st (freshenL ρ env t) := by
  induction h with
  | @mk a h1 h2 h3 h4 h5 _ h7 ih =>
    intro env he hc
    refine .mk (inoxOps_tameAt_freshenL hρ he h1 hc) ((inoxOps_qFree_freshenL env).mpr h2) ?_ ?_ ?_ ?_ ?_
    · refine (free_freshenL_iff (fun env s => ?_) env a).mpr h3
      rw [letVarOf_freshenL]
      constructor
      · rintro ⟨x, v, hx, hv⟩
        cases hl : letVarOf s with
        | none => rw [hl] at hx; cases hx
        | some p =>
          rw [hl] at hx
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact ⟨p.1, p.2, rfl, fun hb => hv ((inoxOps_opsFreshen.freeHead env _).mpr hb)⟩
      · rintro ⟨x, v, hx, hv⟩
        exact ⟨x, freshenL ρ env v, by rw [hx]; rfl, fun hb => hv ((inoxOps_opsFreshen.freeHead env _).mp hb)⟩
    · intro s' hs' f' x' he'
      obtain ⟨s, hs, rfl⟩ := subIn_freshenL hs'
      obtain ⟨g, x, rfl, -, rfl⟩ := fr_inv_apply he'
      exact (inoxOps_headOk_freshenL env x).mpr (h4 _ hs g x rfl)
    · intro s' hs'
      obtain ⟨s, hs, rfl⟩ := subIn_freshenL hs'
      exact kept_freshenL (h5 s hs)
    · intro s' hs' hq x' hx' h0
      obtain ⟨s, hs, rfl⟩ := subIn_freshenL hs'
      rw [isForall_freshenL] at hq
      obtain ⟨env', x, he', hx, hx0, heq, hcx⟩ := inoxOps_conj_freshenL hρ he (hc.sub hs) hq hx' h0
      rw [heq]
      exact ih s hs hq x hx hx0 he' hcx
    · intro s' hs' hq x' hx' h0
      obtain ⟨s, hs, rfl⟩ := subIn_freshenL hs'
      rw [isForall_freshenL] at hq
      obtain ⟨env', x, -, hx, hx0, heq, -⟩ := inoxOps_conj_freshenL hρ he (hc.sub hs) hq hx' h0
      rw [heq]
      exact (inoxOps_headOk_freshenL env' x.1).mpr (h7 s hs hq x hx hx0)

end inoxShaped

/-! ## A check for `ChoiceFree` -/

theorem scopeOf_lt {t b : SmtTerm} (h : b ∈ scopeOf t) : sizeOf b < sizeOf t := by
  cases t <;> simp [scopeOf] at h <;> subst h <;> simp

/-- No binder of a `choice` of `t`, as far as `mentionsVar` walks, is a name that `p` says. -/
def choiceNamesOk (p : native_String → Bool) (t : SmtTerm) : Bool :=
  (match t with
    | .choice w _ _ => !p w
    | _ => true) &&
  (argsOf t).attach.all (fun ⟨a, _⟩ => choiceNamesOk p a) && (scopeOf t).attach.all (fun ⟨b, _⟩ => choiceNamesOk p b)
termination_by sizeOf t
decreasing_by
  · exact argsOf_lt ‹_›
  · exact scopeOf_lt ‹_›

/-- **`ChoiceFree` of a check of the names of the binders of `choice`**: where `ρ` makes names that `p` says (such
as Inox's fresh names, `isFreshName`) and no binder of a `choice` has such a name. -/
theorem choiceFree_of_check {p : native_String → Bool} (hp : ∀ q, p (ρ q) = true) :
    ∀ t, choiceNamesOk p t = true → ChoiceFree ρ t
  | t, h => by
    have h' := h
    unfold choiceNamesOk at h'
    simp only [Bool.and_eq_true, List.all_eq_true] at h'
    obtain ⟨⟨-, h2⟩, h3⟩ := h'
    refine .mk (fun ⟨w, V, b, q, he, hq⟩ => ?_) (fun a ha => ?_) (fun b hb => ?_)
    · subst he hq; unfold choiceNamesOk at h; simp [hp] at h
    · have := argsOf_lt ha
      exact choiceFree_of_check hp a (h2 ⟨a, ha⟩ (List.mem_attach _ _))
    · have := scopeOf_lt hb
      exact choiceFree_of_check hp b (h3 ⟨b, hb⟩ (List.mem_attach _ _))
termination_by t => sizeOf t

end Inox.Rules.Coverage.Gen
