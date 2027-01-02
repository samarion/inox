/- Copyright 2009-2026 EPFL, Lausanne -/
module
public import Inox.Rules.Coverage.GeneratorCost
public import Inox.Rules.Coverage.GeneratorShaped
import all Inox.Semantics
import all Cpc.SmtEval

@[expose] public section

/-!
# Tame templates stay tame at tame arguments

A refinement of a call is its template with the arguments of the call at the parameters (`substSmt σ`). Where the
template is tame, deep and keeps its quantifiers without calls, and its parameters are only operands of terms whose
own conditions don't look at their operands (no connective, no function of a call, no binder, no condition of an
assumption: `PSafe`), the refinement is tame, deep and keeps its quantifiers without calls at arguments that are
(`ArgOk`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge Sites

abbrev Subst := List (native_String × SmtType × SmtTerm)

/-- `a` is a constant that `σ` replaces: a parameter. -/
def Moved (σ : Subst) (a : SmtTerm) : Prop := ∃ s T, a = .UConst s T ∧ substConst σ s T ≠ .UConst s T

/-- `σ` leaves the constants of `t` alone. -/
def Fixes (σ : Subst) (t : SmtTerm) : Prop := ∀ s T, Fresh.mentions s T t = true → substConst σ s T = .UConst s T

/-- The connectives, whose own conditions (`TameAt`, `condDepth`, the marks) look at their operands. -/
def connB : SmtTerm → Bool
  | .ite .. | .and .. | .or .. | .imp .. | .not .. | .xor .. => true
  | _ => false

/-- **Where the parameters of a template are**: only as operands of terms that are no connectives, never in the
body of a binder or the condition of an assumption. -/
structure PSafe (σ : Subst) (t : SmtTerm) : Prop where
  args : ∀ u, SubB t u → ∀ a ∈ argsOf u, Moved σ a → connB u = false
  bodies : ∀ u, SubB t u → ∀ b ∈ bodiesOf u, Fixes σ b
  asm : ∀ u, SubB t u → ∀ c b, assumeOf u = some (c, b) → Fixes σ c

theorem substSmt_of_fixes {σ : Subst} :
    ∀ t : SmtTerm, (∀ s T, Fresh.mentions s T t = true → substConst σ s T = .UConst s T) → substSmt σ t = t := by
  intro t ht
  fun_induction substSmt σ t <;> simp_all [Fresh.mentions, or_imp, forall_and]

theorem SubB.trans {t u w : SmtTerm} (h : SubB t u) (h' : SubB u w) : SubB t w := by
  induction h with
  | refl => exact h'
  | arg ha _ ih => exact .arg ha (ih h')
  | body hb _ ih => exact .body hb (ih h')

theorem PSafe.sub {σ : Subst} {t u : SmtTerm} (h : PSafe σ t) (hs : SubB t u) : PSafe σ u :=
  ⟨fun w hw => h.args w (hs.trans hw), fun w hw => h.bodies w (hs.trans hw), fun w hw => h.asm w (hs.trans hw)⟩

theorem HeadsFixed.sub {σ : Subst} {t u : SmtTerm} (h : HeadsFixed σ t) (hs : SubB t u) : HeadsFixed σ u :=
  fun w hw => h w (hs.trans hw)

theorem Fixes.subst {σ : Subst} {t : SmtTerm} (h : Fixes σ t) : substSmt σ t = t := substSmt_of_fixes t h

theorem not_moved {σ : Subst} {a : SmtTerm} (h : ¬ Moved σ a) : ∀ s T, a = .UConst s T → substConst σ s T = .UConst s T :=
  fun s T ha => Classical.byContradiction fun hn => h ⟨s, T, ha, hn⟩

section inv
variable {σ : Subst} {d : SmtTerm}

theorem subst_bool (hd : ¬ Moved σ d) {b : Bool} : substSmt σ d = .Boolean b ↔ d = .Boolean b := by
  constructor
  · intro h
    cases d
    case UConst s T => rw [substSmt, not_moved hd s T rfl] at h; cases h
    all_goals first | (simp only [substSmt] at h; cases h; rfl) | (simp only [substSmt] at h; cases h)
  · rintro rfl; rfl

theorem subst_uconst (hd : ¬ Moved σ d) {s : native_String} {T : SmtType} :
    substSmt σ d = .UConst s T ↔ d = .UConst s T := by
  constructor
  · intro h
    cases d
    case UConst s' T' => rw [substSmt, not_moved hd s' T' rfl] at h; exact h
    all_goals simp only [substSmt] at h; cases h
  · rintro rfl; rw [substSmt, not_moved hd _ _ rfl]

theorem inv_and (hd : ¬ Moved σ d) {x' y' : SmtTerm} :
    substSmt σ d = .and x' y' → ∃ x y, d = .and x y ∧ substSmt σ x = x' ∧ substSmt σ y = y' := by
  intro h
  cases d
  case UConst s T => rw [substSmt, not_moved hd s T rfl] at h; cases h
  all_goals first | (simp only [substSmt] at h; obtain ⟨⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩) |
    (simp only [substSmt] at h; cases h)
theorem inv_or (hd : ¬ Moved σ d) {x' y' : SmtTerm} :
    substSmt σ d = .or x' y' → ∃ x y, d = .or x y ∧ substSmt σ x = x' ∧ substSmt σ y = y' := by
  intro h
  cases d
  case UConst s T => rw [substSmt, not_moved hd s T rfl] at h; cases h
  all_goals first | (simp only [substSmt] at h; obtain ⟨⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩) |
    (simp only [substSmt] at h; cases h)
theorem inv_imp (hd : ¬ Moved σ d) {x' y' : SmtTerm} :
    substSmt σ d = .imp x' y' → ∃ x y, d = .imp x y ∧ substSmt σ x = x' ∧ substSmt σ y = y' := by
  intro h
  cases d
  case UConst s T => rw [substSmt, not_moved hd s T rfl] at h; cases h
  all_goals first | (simp only [substSmt] at h; obtain ⟨⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩) |
    (simp only [substSmt] at h; cases h)
theorem inv_xor (hd : ¬ Moved σ d) {x' y' : SmtTerm} :
    substSmt σ d = .xor x' y' → ∃ x y, d = .xor x y ∧ substSmt σ x = x' ∧ substSmt σ y = y' := by
  intro h
  cases d
  case UConst s T => rw [substSmt, not_moved hd s T rfl] at h; cases h
  all_goals first | (simp only [substSmt] at h; obtain ⟨⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩) |
    (simp only [substSmt] at h; cases h)
theorem inv_apply (hd : ¬ Moved σ d) {x' y' : SmtTerm} :
    substSmt σ d = .Apply x' y' → ∃ x y, d = .Apply x y ∧ substSmt σ x = x' ∧ substSmt σ y = y' := by
  intro h
  cases d
  case UConst s T => rw [substSmt, not_moved hd s T rfl] at h; cases h
  all_goals first | (simp only [substSmt] at h; obtain ⟨⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩) |
    (simp only [substSmt] at h; cases h)

theorem inv_ite (hd : ¬ Moved σ d) {x' y' z' : SmtTerm} :
    substSmt σ d = .ite x' y' z' → ∃ x y z, d = .ite x y z ∧ substSmt σ x = x' ∧ substSmt σ y = y' ∧ substSmt σ z = z' := by
  intro h
  cases d
  case UConst s T => rw [substSmt, not_moved hd s T rfl] at h; cases h
  all_goals first | (simp only [substSmt] at h; obtain ⟨⟩ := h; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩) |
    (simp only [substSmt] at h; cases h)

theorem inv_not (hd : ¬ Moved σ d) {x' : SmtTerm} :
    substSmt σ d = .not x' → ∃ x, d = .not x ∧ substSmt σ x = x' := by
  intro h
  cases d
  case UConst s T => rw [substSmt, not_moved hd s T rfl] at h; cases h
  all_goals first | (simp only [substSmt] at h; obtain ⟨⟩ := h; exact ⟨_, rfl, rfl⟩) |
    (simp only [substSmt] at h; cases h)

theorem isAndB_subst (hd : ¬ Moved σ d) : Sites.isAndB (substSmt σ d) = Sites.isAndB d := by
  cases h : Sites.isAndB (substSmt σ d)
  · cases d <;> simp_all [Sites.isAndB, substSmt]
  · cases hs : substSmt σ d <;> rw [hs] at h <;>
      first | (obtain ⟨x, y, rfl, -, -⟩ := inv_and hd hs; rfl) | simp [Sites.isAndB] at h

theorem isOrB_subst (hd : ¬ Moved σ d) : Sites.isOrB (substSmt σ d) = Sites.isOrB d := by
  cases h : Sites.isOrB (substSmt σ d)
  · cases d <;> simp_all [Sites.isOrB, substSmt]
  · cases hs : substSmt σ d <;> rw [hs] at h <;>
      first | (obtain ⟨x, y, rfl, -, -⟩ := inv_or hd hs; rfl) | simp [Sites.isOrB] at h

end inv

section parts
variable {σ : Subst}

theorem PSafe.conn {t a : SmtTerm} (h : PSafe σ t) (hc : connB t = true) (ha : a ∈ argsOf t) : ¬ Moved σ a :=
  fun hm => by have := h.args t .refl a ha hm; rw [hc] at this; cases this

theorem andParts_single {u : SmtTerm} (h1 : Sites.isAndB u = false) (h2 : u ≠ .Boolean true) : andParts u = [u] := by
  cases u <;> simp_all [andParts, Sites.isAndB]

theorem orParts_single {u : SmtTerm} (h1 : Sites.isOrB u = false) (h2 : u ≠ .Boolean false) : orParts u = [u] := by
  cases u <;> simp_all [orParts, Sites.isOrB]

theorem andParts_subst : ∀ (t : SmtTerm), ¬ Moved σ t → PSafe σ t → andParts (substSmt σ t) = (andParts t).map (substSmt σ)
  | t, hm, hp => by
    cases ha : Sites.isAndB t
    · have ha' : Sites.isAndB (substSmt σ t) = false := by rw [isAndB_subst hm, ha]
      by_cases hb : t = .Boolean true
      · subst hb; rfl
      · have hb' : substSmt σ t ≠ .Boolean true := fun h => hb ((subst_bool hm).mp h)
        rw [andParts_single ha hb, andParts_single ha' hb']; rfl
    · obtain ⟨x, y, rfl⟩ : ∃ x y, t = .and x y := by cases t <;> simp_all [Sites.isAndB]
      have hy : ¬ Moved σ y := hp.conn rfl (by simp [argsOf])
      have := andParts_subst y hy (hp.sub (.arg (by simp [argsOf]) .refl))
      simp only [substSmt, andParts, List.map_cons, this]
termination_by t => sizeOf t

theorem orParts_subst : ∀ (t : SmtTerm), ¬ Moved σ t → PSafe σ t → orParts (substSmt σ t) = (orParts t).map (substSmt σ)
  | t, hm, hp => by
    cases ha : Sites.isOrB t
    · have ha' : Sites.isOrB (substSmt σ t) = false := by rw [isOrB_subst hm, ha]
      by_cases hb : t = .Boolean false
      · subst hb; rfl
      · have hb' : substSmt σ t ≠ .Boolean false := fun h => hb ((subst_bool hm).mp h)
        rw [orParts_single ha hb, orParts_single ha' hb']; rfl
    · obtain ⟨x, y, rfl⟩ : ∃ x y, t = .or x y := by cases t <;> simp_all [Sites.isOrB]
      have hy : ¬ Moved σ y := hp.conn rfl (by simp [argsOf])
      have := orParts_subst y hy (hp.sub (.arg (by simp [argsOf]) .refl))
      simp only [substSmt, orParts, List.map_cons, this]
termination_by t => sizeOf t

/-- The parts of a conjunction are its operands, or itself, so none is a parameter. -/
theorem andParts_sub : ∀ {t p : SmtTerm}, p ∈ andParts t → SubB t p
  | t, p, h => by
    cases t
    case and x y =>
      simp only [andParts, List.mem_cons] at h
      rcases h with rfl | h
      · exact .arg (by simp [argsOf]) .refl
      · exact .arg (by simp [argsOf]) (andParts_sub h)
    case Boolean b =>
      cases b
      · simp only [andParts, List.mem_singleton] at h; subst h; exact .refl
      · simp [andParts] at h
    all_goals simp only [andParts, List.mem_singleton] at h; subst h; exact .refl
termination_by t => sizeOf t

theorem orParts_sub : ∀ {t p : SmtTerm}, p ∈ orParts t → SubB t p
  | t, p, h => by
    cases t
    case or x y =>
      simp only [orParts, List.mem_cons] at h
      rcases h with rfl | h
      · exact .arg (by simp [argsOf]) .refl
      · exact .arg (by simp [argsOf]) (orParts_sub h)
    case Boolean b =>
      cases b
      · simp [orParts] at h
      · simp only [orParts, List.mem_singleton] at h; subst h; exact .refl
    all_goals simp only [orParts, List.mem_singleton] at h; subst h; exact .refl
termination_by t => sizeOf t

theorem andParts_moved : ∀ {t p : SmtTerm}, ¬ Moved σ t → PSafe σ t → p ∈ andParts t → ¬ Moved σ p
  | t, p, hm, hp, h => by
    cases t
    case and x y =>
      simp only [andParts, List.mem_cons] at h
      rcases h with rfl | h
      · exact hp.conn rfl (by simp [argsOf])
      · exact andParts_moved (hp.conn rfl (by simp [argsOf])) (hp.sub (.arg (by simp [argsOf]) .refl)) h
    case Boolean b =>
      cases b
      · simp only [andParts, List.mem_singleton] at h; subst h; exact hm
      · simp [andParts] at h
    all_goals simp only [andParts, List.mem_singleton] at h; subst h; exact hm
termination_by t => sizeOf t

theorem orParts_moved : ∀ {t p : SmtTerm}, ¬ Moved σ t → PSafe σ t → p ∈ orParts t → ¬ Moved σ p
  | t, p, hm, hp, h => by
    cases t
    case or x y =>
      simp only [orParts, List.mem_cons] at h
      rcases h with rfl | h
      · exact hp.conn rfl (by simp [argsOf])
      · exact orParts_moved (hp.conn rfl (by simp [argsOf])) (hp.sub (.arg (by simp [argsOf]) .refl)) h
    case Boolean b =>
      cases b
      · simp [orParts] at h
      · simp only [orParts, List.mem_singleton] at h; subst h; exact hm
    all_goals simp only [orParts, List.mem_singleton] at h; subst h; exact hm
termination_by t => sizeOf t

theorem foldr_and_subst (l : List SmtTerm) :
    (l.map (substSmt σ)).foldr SmtTerm.and (.Boolean true) = substSmt σ (l.foldr SmtTerm.and (.Boolean true)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, ih, substSmt]

theorem foldr_or_subst (l : List SmtTerm) :
    (l.map (substSmt σ)).foldr SmtTerm.or (.Boolean false) = substSmt σ (l.foldr SmtTerm.or (.Boolean false)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, ih, substSmt]

theorem AndKept.subst {q : SmtTerm} (hm : ¬ Moved σ q) (hp : PSafe σ q) (h : Sites.AndKept q) :
    Sites.AndKept (substSmt σ q) := by
  intro ha
  rw [isAndB_subst hm] at ha
  obtain ⟨h1, h2⟩ := h ha
  rw [andParts_subst q hm hp, foldr_and_subst, h1]
  refine ⟨rfl, fun hm' => ?_⟩
  obtain ⟨p, hp', he⟩ := List.mem_map.mp hm'
  exact h2 ((subst_bool (andParts_moved hm hp hp')).mp he ▸ hp')

theorem OrKept.subst {q : SmtTerm} (hm : ¬ Moved σ q) (hp : PSafe σ q) (h : Sites.OrKept q) :
    Sites.OrKept (substSmt σ q) := by
  intro ha
  rw [isOrB_subst hm] at ha
  obtain ⟨h1, h2⟩ := h ha
  rw [orParts_subst q hm hp, foldr_or_subst, h1]
  refine ⟨rfl, fun hm' => ?_⟩
  obtain ⟨p, hp', he⟩ := List.mem_map.mp hm'
  exact h2 ((subst_bool (orParts_moved hm hp hp')).mp he ▸ hp')

theorem argsOf_subst {t : SmtTerm} (hm : ¬ Moved σ t) : argsOf (substSmt σ t) = (argsOf t).map (substSmt σ) := by
  by_cases hu : ∃ s T, t = .UConst s T
  · obtain ⟨s, T, rfl⟩ := hu
    rw [substSmt, not_moved hm s T rfl]; rfl
  · cases t <;> simp [substSmt, argsOf] at hu ⊢

theorem bodiesOf_subst {t : SmtTerm} (hm : ¬ Moved σ t) : bodiesOf (substSmt σ t) = (bodiesOf t).map (substSmt σ) := by
  by_cases hu : ∃ s T, t = .UConst s T
  · obtain ⟨s, T, rfl⟩ := hu
    rw [substSmt, not_moved hm s T rfl]; rfl
  · exact Gen.bodiesOf_substSmt σ t fun s T h => hu ⟨s, T, h⟩

theorem visited_subst {t : SmtTerm} (hm : ¬ Moved σ t) (hp : PSafe σ t) :
    visited (substSmt σ t) = (visited t).map (substSmt σ) := by
  by_cases hA : ∃ x y, t = .and x y
  · obtain ⟨x, y, rfl⟩ := hA
    have hy := isAndB_subst (σ := σ) (hp.conn rfl (a := y) (by simp [argsOf]))
    simp only [substSmt, visited, hy]
    split <;> rfl
  by_cases hO : ∃ x y, t = .or x y
  · obtain ⟨x, y, rfl⟩ := hO
    have hy := isOrB_subst (σ := σ) (hp.conn rfl (a := y) (by simp [argsOf]))
    simp only [substSmt, visited, hy]
    split <;> rfl
  have ha : isAndB t = false := by cases t <;> simp_all [isAndB]
  have ho : isOrB t = false := by cases t <;> simp_all [isOrB]
  rw [visited_eq ha ho, visited_eq (by rw [isAndB_subst hm, ha]) (by rw [isOrB_subst hm, ho]), argsOf_subst hm]

theorem assumeOf_subst {t c' b' : SmtTerm} (hm : ¬ Moved σ t) (hp : PSafe σ t)
    (h : assumeOf (substSmt σ t) = some (c', b')) : ∃ c b, assumeOf t = some (c, b) ∧ substSmt σ c = c' ∧ substSmt σ b = b' := by
  obtain ⟨z', hz⟩ := LetsTame.assumeOf_some h
  obtain ⟨x, y, z, rfl, hx, hy, -⟩ := inv_ite hm hz
  have hxm : ¬ Moved σ x := hp.conn rfl (by simp [argsOf])
  obtain ⟨c, d, rfl, hc, hd⟩ := inv_xor hxm hx
  have hdm : ¬ Moved σ d := (hp.sub (.arg (by simp [argsOf]) .refl)).conn (t := .xor c d) rfl (by simp [argsOf])
  rw [(subst_bool hdm).mp hd]
  exact ⟨c, y, rfl, hc, hy⟩

theorem markOf_subst {t : SmtTerm} (hm : ¬ Moved σ t) (hp : PSafe σ t) (h : markOf t = none)
    (hl : letOf (substSmt σ t) = none) (hv : letVarOf (substSmt σ t) = none) : markOf (substSmt σ t) = none := by
  refine markOf_none ?_ hl hv
  cases ha : assumeOf (substSmt σ t) with
  | none => rfl
  | some p =>
    obtain ⟨c, b, hab, -, -⟩ := assumeOf_subst hm hp ha
    rw [markOf_of_assumeOf hab] at h; cases h

end parts


section tame
variable {o : Ops} {σ : Subst} {st : Bool}

/-- What the substitution needs of the operations: whether a term that is no parameter, and whose chains of
applications keep their functions, is special or a call doesn't change; and only constants are functions of calls. -/
structure OpsSubst (o : Ops) (σ : Subst) : Prop where
  special : ∀ t, HeadsFixed σ t → ¬ Moved σ t → o.special (substSmt σ t) = o.special t
  call : ∀ t, HeadsFixed σ t → ¬ Moved σ t → o.call (substSmt σ t) = o.call t
  headConst : ∀ t, ¬ Headless o t → ∃ s T, t = .UConst s T

/-- **What the arguments put at the parameters need**: they are tame, deep, keep their quantifiers without
calls, and are calls or have no function of a call at the bottom of their chains. -/
def ArgOk (o : Ops) (st : Bool) (c : SmtTerm) : Prop :=
  TameAt o st true c ∧ Deep c ∧ QFree o c ∧ (Headless o (spine c).1 ∨ o.call c = true)

theorem connB_false {t : SmtTerm} (h : connB t = false) : isAndB t = false ∧ isOrB t = false := by
  cases t <;> simp_all [connB, isAndB, isOrB]

theorem not_headless_subst (hO : OpsSubst o σ) {a : SmtTerm} (hm : ¬ Moved σ a) (hh : HeadsFixed σ a)
    (hn : ¬ Headless o (spine (substSmt σ a)).1) : ¬ Headless o (spine a).1 := by
  by_cases hA : ∃ g b, a = .Apply g b
  · obtain ⟨g, b, rfl⟩ := hA
    have h := hh _ .refl g b rfl
    rwa [spine_substSmt σ (.Apply g b) (by simpa [spine] using h)] at hn
  · have hs : spine a = (a, 0) := by cases a <;> simp_all [spine]
    have hs' : spine (substSmt σ a) = (substSmt σ a, 0) := by
      cases h : substSmt σ a <;> simp only [spine]
      case Apply g b => exact absurd (let ⟨x, y, hx, _⟩ := inv_apply hm h; ⟨x, y, hx⟩) hA
    rw [hs'] at hn
    obtain ⟨s, T, he⟩ := hO.headConst _ hn
    have ha := (subst_uconst hm).mp he
    rw [hs]; simp only
    rw [he] at hn; rw [ha]; exact hn

theorem subst_forall {y : native_String} {T : SmtType} {c : SmtTerm} (hb : Fixes σ c) :
    substSmt σ (.not (.exists y T c)) = .not (.exists y T c) := by
  simp only [substSmt, hb.subst]

/-- **A tame template is tame at tame arguments**, where its parameters are at safe places. -/
theorem tameAt_subst (hO : OpsSubst o σ) (hσ : ∀ s T, substConst σ s T ≠ .UConst s T → ArgOk o st (substConst σ s T)) :
    ∀ (t : SmtTerm) (v : Bool), TameAt o st v t → PSafe σ t → HeadsFixed σ t → LetFree (substSmt σ t) →
      (Moved σ t → v = true) → TameAt o st v (substSmt σ t)
  | t, v, ht, hp, hh, hl, hv => by
    by_cases hm : Moved σ t
    · obtain ⟨s, T, rfl, hn⟩ := hm
      rw [hv ⟨s, T, rfl, hn⟩, substSmt]; exact (hσ s T hn).1
    have hfree : ∀ c, Sites.LetFree c → (letVarOf c = none ∧ letOf c = none) := fun c hc => by
      have := (show Free _ c from hc).not
      constructor
      · cases h : letVarOf c with
        | none => rfl
        | some p => exact absurd (.inl (by simp [h])) this
      · cases h : letOf c with
        | none => rfl
        | some p => exact absurd (.inr (by simp [h])) this
    cases ht with
    | closedQ hf h1 h2 h3 h4 =>
      obtain ⟨y, T, c, rfl⟩ := exists_of_isForall hf
      rw [subst_forall (hp.bodies (.exists y T c) (.arg (by simp [argsOf]) .refl) c (by simp [bodiesOf]))]
      exact .closedQ hf h1 h2 h3 h4
    | quant hf h1 h2 h3 h4 h5 h6 =>
      obtain ⟨y, T, c, rfl⟩ := exists_of_isForall hf
      rw [subst_forall (hp.bodies (.exists y T c) (.arg (by simp [argsOf]) .refl) c (by simp [bodiesOf]))]
      exact .quant hf h1 h2 h3 h4 h5 h6
    | mk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      obtain ⟨hlv, hlo⟩ := hfree _ hl
      refine .mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hO.special t hh hm]; exact h1
      · intro c' b' ha
        obtain ⟨c, b, ha0, rfl, rfl⟩ := assumeOf_subst hm hp ha
        rw [(hp.asm t .refl c b ha0).subst]; exact h2 c b ha0
      · intro x w hx; rw [hlv] at hx; cases hx
      · intro ms b hx; rw [hlo] at hx; cases hx
      · intro f' a' he
        obtain ⟨f, a, rfl, rfl, rfl⟩ := inv_apply hm he
        obtain ⟨hc, hmk⟩ := h5 f a rfl
        have hhf : HeadsFixed σ f := hh.sub (.arg (by simp [argsOf]) .refl)
        have hfm : ¬ Moved σ f := by
          rintro ⟨s, T, rfl, hn⟩
          exact hn (by simpa [spine, substSmt] using hh _ .refl (.UConst s T) a rfl)
        have hlf := hfree _ ((show Free _ _ from hl).args (substSmt σ f)
          (by rw [argsOf_subst hm]; exact List.mem_map_of_mem (a := f) (by simp [argsOf])))
        exact ⟨by rw [hO.call f hhf hfm]; exact hc,
          markOf_subst hfm (hp.sub (.arg (by simp [argsOf]) .refl)) hmk hlf.2 hlf.1⟩
      · intro x' y' he
        obtain ⟨x, y, rfl, rfl, rfl⟩ := inv_and hm he
        obtain ⟨hc, hk⟩ := h6 x y rfl
        rw [andParts_subst (.and x y) hm hp]
        refine ⟨fun hv' => by rw [List.length_map]; exact hc hv', fun q hq => ?_⟩
        obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
        exact Gen.AndKept.subst (andParts_moved hm hp hq0) (hp.sub (andParts_sub hq0)) (hk q0 hq0)
      · intro x' y' he
        obtain ⟨x, y, rfl, rfl, rfl⟩ := inv_or hm he
        obtain ⟨hc, hk⟩ := h7 x y rfl
        rw [orParts_subst (.or x y) hm hp]
        refine ⟨fun hv' => by rw [List.length_map]; exact hc hv', fun q hq => ?_⟩
        obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
        exact Gen.OrKept.subst (orParts_moved hm hp hq0) (hp.sub (orParts_sub hq0)) (hk q0 hq0)
      · intro x' y' he
        obtain ⟨x, y, rfl, rfl, rfl⟩ := inv_imp hm he
        exact Gen.OrKept.subst (hp.conn rfl (by simp [argsOf])) (hp.sub (.arg (by simp [argsOf]) .refl)) (h8 x y rfl)
      · intro b' hb'
        rw [bodiesOf_subst hm] at hb'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
        rw [(hp.bodies t .refl b hb).subst]; exact h9 b hb
      · intro a' ha' hnh hnc
        rw [argsOf_subst hm] at ha'
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
        by_cases ham : Moved σ a
        · obtain ⟨s, T, rfl, hn⟩ := ham
          rw [substSmt] at hnh hnc
          rcases (hσ s T hn).2.2.2 with h | h
          · exact absurd h hnh
          · rw [h] at hnc; cases hnc
        · have hha : HeadsFixed σ a := hh.sub (.arg ha .refl)
          have hc : o.call a = false := by rw [← hO.call a hha ham]; exact hnc
          obtain ⟨y, rfl⟩ := h10 a ha (not_headless_subst hO ham hha hnh) hc
          exact ⟨substSmt σ y, rfl⟩
      · intro a' ha'
        have ha'' := ha'
        rw [argsOf_subst hm] at ha'
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
        by_cases hvis : substSmt σ a ∈ visited (substSmt σ t)
        · rw [decide_eq_true hvis]
          rw [visited_subst hm hp] at hvis
          obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hvis
          rw [← hbe]
          have hbarg := visited_sub hb
          have htb := h11 b hbarg
          rw [decide_eq_true hb] at htb
          exact tameAt_subst hO hσ b true htb (hp.sub (.arg hbarg .refl)) (hh.sub (.arg hbarg .refl))
            ((show Free _ _ from hl).args _ (by rw [argsOf_subst hm]; exact List.mem_map_of_mem hbarg)) fun _ => rfl
        · rw [decide_eq_false hvis]
          have hna : a ∉ visited t := fun h => hvis (by rw [visited_subst hm hp]; exact List.mem_map_of_mem h)
          have hta := h11 a ha
          rw [decide_eq_false hna] at hta
          refine tameAt_subst hO hσ a false hta (hp.sub (.arg ha .refl)) (hh.sub (.arg ha .refl))
            ((show Free _ _ from hl).args _ ha'') fun hma => absurd ?_ hna
          obtain ⟨h1, h2⟩ := connB_false (hp.args t .refl a ha hma)
          rw [visited_eq h1 h2]; exact ha
termination_by t => sizeOf t
decreasing_by all_goals first | exact argsOf_lt hbarg | exact argsOf_lt ha

theorem inv_exists (hd : ¬ Moved σ d) {y : native_String} {T : SmtType} {b' : SmtTerm} :
    substSmt σ d = .exists y T b' → ∃ b, d = .exists y T b ∧ substSmt σ b = b' := by
  intro h
  cases d
  case UConst s T => rw [substSmt, not_moved hd s T rfl] at h; cases h
  all_goals first | (simp only [substSmt] at h; obtain ⟨⟩ := h; exact ⟨_, rfl, rfl⟩) |
    (simp only [substSmt] at h; cases h)

/-- The subterms of an instance: those of the template, substituted, and those of the arguments. -/
theorem subIn_subst : ∀ {t s : SmtTerm}, SubIn (substSmt σ t) s →
    (∃ s₀, SubIn t s₀ ∧ ¬ Moved σ s₀ ∧ s = substSmt σ s₀) ∨
      ∃ x T, substConst σ x T ≠ .UConst x T ∧ SubIn (substConst σ x T) s
  | t, s, h => by
    by_cases hm : Moved σ t
    · obtain ⟨x, T, rfl, hn⟩ := hm
      rw [substSmt] at h
      exact .inr ⟨x, T, hn, h⟩
    cases h with
    | refl => exact .inl ⟨t, .refl, hm, rfl⟩
    | arg ha hs =>
      rw [argsOf_subst hm] at ha
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
      rcases subIn_subst hs with ⟨s₀, h1, h2, h3⟩ | h
      · exact .inl ⟨s₀, .arg ha' h1, h2, h3⟩
      · exact .inr h
termination_by t => sizeOf t
decreasing_by exact argsOf_lt ha'

theorem condDepth_zero {t : SmtTerm} (ha : ∀ x y, t ≠ .and x y) (ho : ∀ x y, t ≠ .or x y) (hn : ∀ x, t ≠ .not x)
    (hi : ∀ x y, t ≠ .imp x y) : condDepth t = 0 := by
  cases t <;> simp_all [condDepth]

theorem condDepth_subst : ∀ {t : SmtTerm}, ¬ Moved σ t → PSafe σ t → condDepth (substSmt σ t) = condDepth t
  | t, hm, hp => by
    by_cases hA : ∃ x y, t = .and x y
    · obtain ⟨x, y, rfl⟩ := hA
      have hx := hp.conn (a := x) rfl (by simp [argsOf])
      have hy := hp.conn (a := y) rfl (by simp [argsOf])
      simp only [substSmt, condDepth, condDepth_subst hx (hp.sub (.arg (by simp [argsOf]) .refl)),
        condDepth_subst hy (hp.sub (.arg (by simp [argsOf]) .refl))]
      have e1 : (substSmt σ x == .Boolean false) = (x == .Boolean false) := by
        by_cases h : x = .Boolean false
        · subst h; rfl
        · have h' : substSmt σ x ≠ .Boolean false := fun e => h ((subst_bool hx).mp e)
          simp [h, h']
      have e2 : (substSmt σ y == .Boolean false) = (y == .Boolean false) := by
        by_cases h : y = .Boolean false
        · subst h; rfl
        · have h' : substSmt σ y ≠ .Boolean false := fun e => h ((subst_bool hy).mp e)
          simp [h, h']
      rw [e1, e2]
    by_cases hO : ∃ x y, t = .or x y
    · obtain ⟨x, y, rfl⟩ := hO
      have hx := hp.conn (a := x) rfl (by simp [argsOf])
      have hy := hp.conn (a := y) rfl (by simp [argsOf])
      simp only [substSmt, condDepth, condDepth_subst hx (hp.sub (.arg (by simp [argsOf]) .refl)),
        condDepth_subst hy (hp.sub (.arg (by simp [argsOf]) .refl))]
      have e1 : (substSmt σ x == .Boolean true) = (x == .Boolean true) := by
        by_cases h : x = .Boolean true
        · subst h; rfl
        · have h' : substSmt σ x ≠ .Boolean true := fun e => h ((subst_bool hx).mp e)
          simp [h, h']
      have e2 : (substSmt σ y == .Boolean true) = (y == .Boolean true) := by
        by_cases h : y = .Boolean true
        · subst h; rfl
        · have h' : substSmt σ y ≠ .Boolean true := fun e => h ((subst_bool hy).mp e)
          simp [h, h']
      rw [e1, e2]
    by_cases hI : ∃ x y, t = .imp x y
    · obtain ⟨x, y, rfl⟩ := hI
      have hx := hp.conn (a := x) rfl (by simp [argsOf])
      have hy := hp.conn (a := y) rfl (by simp [argsOf])
      simp only [substSmt, condDepth, condDepth_subst hx (hp.sub (.arg (by simp [argsOf]) .refl)),
        condDepth_subst hy (hp.sub (.arg (by simp [argsOf]) .refl))]
      have e2 : (substSmt σ y == .Boolean true) = (y == .Boolean true) := by
        by_cases h : y = .Boolean true
        · subst h; rfl
        · have h' : substSmt σ y ≠ .Boolean true := fun e => h ((subst_bool hy).mp e)
          simp [h, h']
      rw [e2]
    by_cases hN : ∃ x, t = .not x
    · obtain ⟨x, rfl⟩ := hN
      have hx := hp.conn (a := x) rfl (by simp [argsOf])
      simp only [substSmt, condDepth, condDepth_subst hx (hp.sub (.arg (by simp [argsOf]) .refl))]
    have h1 : ∀ x y, t ≠ .and x y := fun x y h => hA ⟨x, y, h⟩
    have h2 : ∀ x y, t ≠ .or x y := fun x y h => hO ⟨x, y, h⟩
    have h3 : ∀ x y, t ≠ .imp x y := fun x y h => hI ⟨x, y, h⟩
    have h4 : ∀ x, t ≠ .not x := fun x h => hN ⟨x, h⟩
    rw [condDepth_zero h1 h2 h4 h3, condDepth_zero (fun x y h => ?_) (fun x y h => ?_) (fun x h => ?_) (fun x y h => ?_)]
    · obtain ⟨a, b, rfl, -, -⟩ := inv_and hm h; exact h1 a b rfl
    · obtain ⟨a, b, rfl, -, -⟩ := inv_or hm h; exact h2 a b rfl
    · obtain ⟨a, rfl, -⟩ := inv_not hm h; exact h4 a rfl
    · obtain ⟨a, b, rfl, -, -⟩ := inv_imp hm h; exact h3 a b rfl
termination_by t => sizeOf t

/-- **A deep template is deep at deep arguments.** -/
theorem deep_subst (hσ : ∀ s T, substConst σ s T ≠ .UConst s T → ArgOk o st (substConst σ s T)) {t : SmtTerm}
    (hd : Deep t) (hp : PSafe σ t) : Deep (substSmt σ t) := fun s hs => by
  rcases subIn_subst hs with ⟨s₀, h1, h2, rfl⟩ | ⟨x, T, hn, h⟩
  · rw [condDepth_subst h2 (hp.sub h1.subB)]; exact hd s₀ h1
  · exact (hσ x T hn).2.1 s h

/-- **A template that keeps its quantifiers without calls does at arguments that do.** -/
theorem qFree_subst (hσ : ∀ s T, substConst σ s T ≠ .UConst s T → ArgOk o st (substConst σ s T)) :
    ∀ {t : SmtTerm}, QFree o t → PSafe σ t → QFree o (substSmt σ t)
  | t, hq, hp => by
    by_cases hm : Moved σ t
    · obtain ⟨x, T, rfl, hn⟩ := hm
      rw [substSmt]; exact (hσ x T hn).2.2.1
    refine .mk (fun ⟨hf, hc⟩ => ?_) (fun a' ha' => ?_) (fun b' hb' => ?_)
    · obtain ⟨y, T, c', he⟩ := exists_of_isForall hf
      obtain ⟨x, rfl, hx⟩ := inv_not hm he
      obtain ⟨c, rfl, hc'⟩ := inv_exists (hp.conn rfl (by simp [argsOf])) hx
      have hfix : Fixes σ c := hp.bodies (.exists y T c) (.arg (by simp [argsOf]) .refl) c (by simp [bodiesOf])
      rw [subst_forall hfix] at hf hc
      exact (show Free _ _ from hq).not ⟨hf, hc⟩
    · rw [argsOf_subst hm] at ha'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
      exact qFree_subst hσ ((show Free _ _ from hq).args a ha) (hp.sub (.arg ha .refl))
    · rw [bodiesOf_subst hm] at hb'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      rw [(hp.bodies t .refl b hb).subst]
      exact (show Free _ _ from hq).bodies b hb
termination_by t => sizeOf t
decreasing_by exact argsOf_lt ha

theorem forall_subst {t : SmtTerm} (hm : ¬ Moved σ t) (hp : PSafe σ t) (hf : isForall (substSmt σ t) = true) :
    substSmt σ t = t := by
  obtain ⟨y, T, c', he⟩ := exists_of_isForall hf
  obtain ⟨x, rfl, hx⟩ := inv_not hm he
  obtain ⟨c, rfl, -⟩ := inv_exists (hp.conn rfl (by simp [argsOf])) hx
  exact subst_forall (hp.bodies (.exists y T c) (.arg (by simp [argsOf]) .refl) c (by simp [bodiesOf]))

/-- What the arguments put at the parameters need, in the terms of what `rec` keeps (`Shaped`). -/
def ArgS (o : Ops) (st : Bool) (c : SmtTerm) : Prop := Shaped o st c ∧ HeadOk o c ∧ Deep c

theorem ArgS.ok {c : SmtTerm} (h : ArgS o st c) : ArgOk o st c :=
  ⟨h.1.tameAt true, h.2.2, h.1.qfree, h.2.1⟩

theorem headOk_subst (hO : OpsSubst o σ) {x : SmtTerm} (hm : ¬ Moved σ x) (hh : HeadsFixed σ x) (h : HeadOk o x) :
    HeadOk o (substSmt σ x) := by
  rcases h with h | h
  · exact .inl (Classical.byContradiction fun hn => not_headless_subst hO hm hh hn h)
  · exact .inr (by rw [hO.call x hh hm]; exact h)

/-- **A template in the shape that the generator keeps is in it at arguments that are**, where its parameters are
at safe places. -/
theorem shaped_subst (hO : OpsSubst o σ) (hσ : ∀ s T, substConst σ s T ≠ .UConst s T → ArgS o st (substConst σ s T))
    {t : SmtTerm} (ht : Shaped o st t) (hp : PSafe σ t) (hh : HeadsFixed σ t) (hl : LetFree (substSmt σ t)) :
    Shaped o st (substSmt σ t) := by
  have hσ' : ∀ s T, substConst σ s T ≠ .UConst s T → ArgOk o st (substConst σ s T) := fun s T h => (hσ s T h).ok
  refine .mk (tameAt_subst hO hσ' t true ht.tame hp hh hl fun _ => rfl) (qFree_subst hσ' ht.qfree hp)
    ((show Free _ _ from hl).weaken fun _ ⟨_, _, hx, _⟩ => .inl (by simp [hx])) ?_ ?_ ?_ ?_
  · intro s hs f x he
    rcases subIn_subst hs with ⟨s₀, h1, h2, rfl⟩ | ⟨y, T, hn, hc⟩
    · obtain ⟨f₀, x₀, rfl, -, rfl⟩ := inv_apply h2 he
      by_cases hxm : Moved σ x₀
      · obtain ⟨y, T, rfl, hn⟩ := hxm
        rw [substSmt]; exact (hσ y T hn).2.1
      · exact headOk_subst hO hxm (hh.sub (h1.subB.trans (.arg (by simp [argsOf]) .refl)))
          (ht.appArg _ h1 f₀ x₀ rfl)
    · exact (hσ y T hn).1.appArg s hc f x he
  · intro s hs
    rcases subIn_subst hs with ⟨s₀, h1, h2, rfl⟩ | ⟨y, T, hn, hc⟩
    · obtain ⟨k1, k2, k3⟩ := ht.kept s₀ h1
      have hp₀ := hp.sub h1.subB
      refine ⟨Gen.AndKept.subst h2 hp₀ k1, Gen.OrKept.subst h2 hp₀ k2, fun x he => ?_⟩
      obtain ⟨a, b, rfl, -, hb⟩ := inv_imp h2 he
      exact k3 a (by rw [(subst_bool (hp₀.conn rfl (by simp [argsOf]))).mp hb])
    · exact (hσ y T hn).1.kept s hc
  · intro s hs hf x hx h0
    rcases subIn_subst hs with ⟨s₀, h1, h2, rfl⟩ | ⟨y, T, hn, hc⟩
    · have he := forall_subst h2 (hp.sub h1.subB) hf
      rw [he] at hf hx
      exact (ht.conj s₀ h1 hf x hx h0).1
    · exact (hσ y T hn).1.conj s hc hf x hx h0 |>.1
  · intro s hs hf x hx h0
    rcases subIn_subst hs with ⟨s₀, h1, h2, rfl⟩ | ⟨y, T, hn, hc⟩
    · have he := forall_subst h2 (hp.sub h1.subB) hf
      rw [he] at hf hx
      exact (ht.conj s₀ h1 hf x hx h0).2
    · exact (hσ y T hn).1.conj s hc hf x hx h0 |>.2

end tame

end Inox.Rules.Coverage.Gen
