/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Generator

@[expose] public section

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh

/-! ## Terms that mention no blocker -/

/-- The body of a quantifier, whose subterms the generator reads too (the conjuncts of the `Forall`
case). -/
def bodiesOf : SmtTerm → List SmtTerm
  | .forall _ _ b => [b]
  | _ => []

/-- No subterm of the term, outside of binders but those of quantifiers, is one that `isB` says
(`Inox.Fresh.argsOf`, `bodiesOf`). -/
inductive Free (isB : SmtTerm → Prop) : SmtTerm → Prop
  | mk {t : SmtTerm} : ¬ isB t → (∀ a ∈ argsOf t, Free isB a) → (∀ b ∈ bodiesOf t, Free isB b) → Free isB t

variable {isB isC : SmtTerm → Prop}

theorem Free.not (h : Free isB t) : ¬ isB t := by cases h; assumption
theorem Free.args (h : Free isB t) : ∀ a ∈ argsOf t, Free isB a := by cases h; assumption
theorem Free.bodies (h : Free isB t) : ∀ b ∈ bodiesOf t, Free isB b := by cases h; assumption

/-- A term that mentions none of what `isB` says mentions none of what a stronger `isC` says. -/
theorem Free.weaken (h : Free isB t) (hC : ∀ u, isC u → isB u) : Free isC t := by
  induction h with
  | mk hn _ _ iha ihb => exact .mk (fun h => hn (hC _ h)) iha ihb

/-- A term with arguments is no quantifier. -/
theorem bodiesOf_of_args {t : SmtTerm} (h : argsOf t ≠ []) : bodiesOf t = [] := by
  cases t <;> simp_all [argsOf, bodiesOf]

theorem list_of_length1 {as : List SmtTerm} (h : as.length = 1) : [as.getD 0 .None] = as := by
  rcases as with _ | ⟨a, _ | ⟨b, as⟩⟩ <;> simp_all
theorem list_of_length2 {as : List SmtTerm} (h : as.length = 2) :
    [as.getD 0 .None, as.getD 1 .None] = as := by
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, as⟩⟩⟩ <;> simp_all
theorem list_of_length3 {as : List SmtTerm} (h : as.length = 3) :
    [as.getD 0 .None, as.getD 1 .None, as.getD 2 .None] = as := by
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, as⟩⟩⟩⟩ <;> simp_all
theorem list_of_length0 {as : List SmtTerm} (h : as.length = 0) : [] = as := by
  rcases as with _ | ⟨a, as⟩ <;> simp_all

theorem argsOf_withArgsOf (t : SmtTerm) (as : List SmtTerm) (h : as.length = (argsOf t).length) :
    argsOf (withArgsOf t as) = as := by
  cases t <;> simp only [argsOf, withArgsOf, List.length_cons, List.length_nil] at h ⊢ <;>
    first | exact list_of_length0 (by omega) | exact list_of_length1 (by omega) | exact list_of_length2 (by omega) | exact list_of_length3 (by omega)

theorem withArgsOf_uconst (t : SmtTerm) (as : List SmtTerm) {s : native_String} {T : SmtType}
    (h : withArgsOf t as = .UConst s T) : t = .UConst s T := by
  cases t <;> simp only [withArgsOf] at h <;> first | exact h | cases h

/-- What `isB` says holds only of terms without arguments (`argsOf`) that aren't Booleans, such as
constants: the terms that the generator doesn't build. -/
def Leafy (isB : SmtTerm → Prop) : Prop := ∀ t, isB t → argsOf t = [] ∧ ∀ b, t ≠ .Boolean b

theorem Leafy.of_uconst (h : ∀ t, isB t → ∃ s T, t = SmtTerm.UConst s T) : Leafy isB := by
  intro t ht
  obtain ⟨s, T, rfl⟩ := h t ht
  exact ⟨by simp [argsOf], fun _ h => by cases h⟩

theorem withArgsOf_of_nil (t : SmtTerm) (as : List SmtTerm) (h : argsOf t = []) : withArgsOf t as = t := by
  cases t <;> simp only [argsOf, withArgsOf, reduceCtorEq] at h ⊢

theorem run_mapArgsM_pure (g : SmtTerm → SmtTerm) (t : SmtTerm) :
    Id.run (mapArgsM (fun s => pure (g s)) t) = withArgsOf t ((argsOf t).map g) := by
  unfold mapArgsM
  simp [List.mapM_pure]

section
variable (hB : Leafy isB)
include hB

theorem free_withArgsOf {t : SmtTerm} {as : List SmtTerm} (ht : Free isB t) (has : ∀ a ∈ as, Free isB a)
    (hl : as.length = (argsOf t).length) : Free isB (withArgsOf t as) := by
  by_cases h0 : argsOf t = []
  · have : as = [] := List.eq_nil_of_length_eq_zero (by simpa [h0] using hl)
    subst this
    rw [withArgsOf_of_nil t [] h0]; exact ht
  have h1 : argsOf (withArgsOf t as) ≠ [] := by
    rw [argsOf_withArgsOf t as hl]; intro h; subst h; exact h0 (List.eq_nil_of_length_eq_zero (by simpa using hl.symm))
  refine ⟨fun h => h1 (hB _ h).1, fun a ha => has a (argsOf_withArgsOf t as hl ▸ ha), fun b hb => ?_⟩
  rw [bodiesOf_of_args h1] at hb; cases hb

theorem free_of_args {t : SmtTerm} (hn : ¬ (argsOf t = [] ∧ ∀ b, t ≠ .Boolean b)) (h : ∀ a ∈ argsOf t, Free isB a) :
    Free isB t :=
  ⟨fun hb => hn (hB _ hb), h, fun b hb => by
    have h0 : argsOf t ≠ [] := fun h0 => hn ⟨h0, fun c hc => by subst hc; simp [bodiesOf] at hb⟩
    rw [bodiesOf_of_args h0] at hb; cases hb⟩

theorem free_bool (b : Bool) : Free isB (.Boolean b) :=
  free_of_args hB (fun h => h.2 b rfl) (by simp [argsOf])

theorem free_not {a : SmtTerm} (ha : Free isB a) : Free isB (.not a) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, ha])

theorem free_and {a b : SmtTerm} (ha : Free isB a) (hb : Free isB b) : Free isB (.and a b) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, ha, hb])

theorem free_or {a b : SmtTerm} (ha : Free isB a) (hb : Free isB b) : Free isB (.or a b) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, ha, hb])

theorem free_imp {a b : SmtTerm} (ha : Free isB a) (hb : Free isB b) : Free isB (.imp a b) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, ha, hb])

theorem free_eq {a b : SmtTerm} (ha : Free isB a) (hb : Free isB b) : Free isB (.eq a b) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, ha, hb])

theorem free_ite {c a b : SmtTerm} (hc : Free isB c) (ha : Free isB a) (hb : Free isB b) :
    Free isB (.ite c a b) :=
  free_of_args hB (by simp [argsOf]) (by simp [argsOf, hc, ha, hb])

theorem free_andOf {xs : List SmtTerm} (h : ∀ x ∈ xs, Free isB x) : Free isB (andOf xs) := by
  have key : ∀ ys : List SmtTerm, (∀ x ∈ ys, Free isB x) → Free isB (ys.foldr .and (.Boolean true)) := by
    intro ys
    induction ys with
    | nil => intro _; exact free_bool hB true
    | cons y ys ih => intro h; exact free_and hB (h y (by simp)) (ih fun x hx => h x (by simp [hx]))
  unfold andOf; split
  · exact free_bool hB true
  · exact key _ h

theorem free_orOf {xs : List SmtTerm} (h : ∀ x ∈ xs, Free isB x) : Free isB (orOf xs) := by
  have key : ∀ ys : List SmtTerm, (∀ x ∈ ys, Free isB x) → Free isB (ys.foldr .or (.Boolean false)) := by
    intro ys
    induction ys with
    | nil => intro _; exact free_bool hB false
    | cons y ys ih => intro h; exact free_or hB (h y (by simp)) (ih fun x hx => h x (by simp [hx]))
  unfold orOf; split
  · exact free_bool hB false
  · exact key _ h
end

theorem Free.arg {t a : SmtTerm} (h : Free isB t) (ha : a ∈ argsOf t) : Free isB a := h.args a ha

/-- A property of terms that their arguments inherit, such as `Free` or having no call outside
quantifiers. -/
def ArgClosed (P : SmtTerm → Prop) : Prop := ∀ {t a : SmtTerm}, P t → a ∈ argsOf t → P a

theorem argClosed_free : ArgClosed (Free isB) := fun h ha => h.arg ha

section
variable {P : SmtTerm → Prop} (hP : ArgClosed P)
include hP

theorem andParts_closed : ∀ {e : SmtTerm}, P e → ∀ x ∈ andParts e, P x := by
  intro e
  fun_induction andParts e with
  | case1 x y ih =>
    intro h z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hP h (by simp [argsOf])
    · exact ih (hP h (by simp [argsOf])) z hz
  | case2 => intro _ z hz; simp at hz
  | case3 t _ _ => intro h z hz; simp only [List.mem_singleton] at hz; subst hz; exact h

theorem orParts_closed : ∀ {e : SmtTerm}, P e → ∀ x ∈ orParts e, P x := by
  intro e
  fun_induction orParts e with
  | case1 x y ih =>
    intro h z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hP h (by simp [argsOf])
    · exact ih (hP h (by simp [argsOf])) z hz
  | case2 => intro _ z hz; simp at hz
  | case3 t _ _ => intro h z hz; simp only [List.mem_singleton] at hz; subst hz; exact h
end

theorem free_andParts {e : SmtTerm} (h : Free isB e) : ∀ x ∈ andParts e, Free isB x :=
  andParts_closed argClosed_free h

theorem free_orParts {e : SmtTerm} (h : Free isB e) : ∀ x ∈ orParts e, Free isB x :=
  orParts_closed argClosed_free h

theorem mem_simpler {u st x : SmtTerm} {es : List SmtTerm} (h : x ∈ simpler u st es) : x ∈ es := by
  unfold simpler at h
  simp only [List.mem_eraseDups] at h
  split at h
  · exact (List.mem_filter.mp (List.mem_of_mem_take h)).1
  · exact (List.mem_filter.mp h).1

section
variable (hB : Leafy isB)
include hB

theorem free_andC {es : List SmtTerm} (h : ∀ x ∈ es, Free isB x) : Free isB (andC es) := by
  have hf : ∀ x ∈ es.flatMap (fun e => match e with
      | .and _ _ => andParts e
      | e => [e]), Free isB x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · exact free_andParts (h _ he) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ he
  have key : ∀ l : List SmtTerm, (∀ x ∈ l, Free isB x) → Free isB (match l with
      | [] => .Boolean true
      | [x] => x
      | xs => andOf xs) := by
    intro l hl
    split
    · exact free_bool hB true
    · exact hl _ (List.mem_singleton_self _)
    · exact free_andOf hB hl
  unfold andC
  exact key _ fun x hx => hf x (mem_simpler hx)

theorem free_orC {es : List SmtTerm} (h : ∀ x ∈ es, Free isB x) : Free isB (orC es) := by
  have hf : ∀ x ∈ es.flatMap (fun e => match e with
      | .or _ _ => orParts e
      | e => [e]), Free isB x := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · exact free_orParts (h _ he) x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h _ he
  have key : ∀ l : List SmtTerm, (∀ x ∈ l, Free isB x) → Free isB (match l with
      | [] => .Boolean false
      | [x] => x
      | xs => orOf xs) := by
    intro l hl
    split
    · exact free_bool hB false
    · exact hl _ (List.mem_singleton_self _)
    · exact free_orOf hB hl
  unfold orC
  exact key _ fun x hx => hf x (mem_simpler hx)

theorem free_negate : ∀ (n : Nat) {e : SmtTerm}, Free isB e → Free isB (negate n e)
  | 0, _, h => free_not hB h
  | n + 1, e, h => by
    unfold negate
    split
    · exact h.arg (by simp [argsOf])
    · exact free_andC hB (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact h.arg (by simp [argsOf])
        · exact free_negate n (h.arg (by simp [argsOf])))
    · exact free_andC hB (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact free_negate n (free_orParts h y hy))
    · exact free_orC hB (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact free_negate n (free_andParts h y hy))
    all_goals first
      | exact free_not hB h
      | exact free_bool hB _
      | exact free_of_args hB (by simp [argsOf]) (by
          intro a ha; simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> exact h.arg (by simp [argsOf]))
      | exact free_ite hB (h.arg (by simp [argsOf])) (free_negate n (h.arg (by simp [argsOf])))
          (free_negate n (h.arg (by simp [argsOf])))

theorem free_notC {e : SmtTerm} (h : Free isB e) : Free isB (notC e) := free_negate hB 1000 h

theorem free_impliesC : ∀ (n : Nat) {l r : SmtTerm}, Free isB l → Free isB r → Free isB (impliesC n l r)
  | 0, _, _, hl, hr => free_imp hB hl hr
  | n + 1, l, r, hl, hr => by
    unfold impliesC
    split
    · exact free_bool hB true
    · exact free_bool hB true
    · exact hr
    · exact free_not hB hl
    · exact free_impliesC n (free_andC hB (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hl
        · exact hr.arg (by simp [argsOf]))) (hr.arg (by simp [argsOf]))
    · exact free_imp hB hl hr

theorem free_replaceT {a b : SmtTerm} (hb : Free isB b) :
    ∀ (n : Nat) {t : SmtTerm}, Free isB t → Free isB (replaceT a b n t)
  | 0, _, h => h
  | n + 1, t, h => by
    unfold replaceT
    split
    · exact hb
    · rw [run_mapArgsM_pure]
      exact free_withArgsOf (isB := isB) hB h (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact free_replaceT hb n (h.arg hy)) (by simp)
end

section
variable {P : SmtTerm → Prop} (hP : ArgClosed P)
include hP

theorem assumeOf_closed {e c b : SmtTerm} (h : assumeOf e = some (c, b)) (he : P e) : P c ∧ P b := by
  unfold assumeOf at h
  split at h
  · cases h
    have hx := hP he (a := .xor c (.Boolean false)) (by simp [argsOf])
    exact ⟨hP hx (by simp [argsOf]), hP he (by simp [argsOf])⟩
  · cases h

theorem letVarOf_closed {m v : SmtTerm} {x : native_String} (h : letVarOf m = some (x, v)) (hm : P m) : P v := by
  unfold letVarOf at h
  split at h
  · cases h; exact hP hm (by simp [argsOf])
  · cases h

theorem letMarks_closed {c : SmtTerm} (hc : P c) : ∀ m ∈ letMarks c, P m := by
  intro m hm
  unfold letMarks at hm
  split at hm
  · simp only [List.mem_singleton] at hm; subst hm
    exact hP hc (by simp [argsOf])
  · obtain ⟨y, hy, hym⟩ := List.mem_filterMap.mp hm
    split at hym
    · cases hym; exact hP (andParts_closed hP hc _ hy) (by simp [argsOf])
    · cases hym

theorem letOf_closed {e b : SmtTerm} {marks : List SmtTerm} (h : letOf e = some (marks, b)) (he : P e) :
    (∀ m ∈ marks, P m) ∧ P b := by
  unfold letOf at h
  split at h
  · next _ c b' _ =>
    have hc := hP he (a := .xor c (.Boolean true)) (by simp [argsOf])
    have hc' : P c := hP hc (by simp [argsOf])
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨letMarks_closed hP hc', hP he (by simp [argsOf])⟩
  · cases h
end

theorem free_assumeOf {e c b : SmtTerm} (h : assumeOf e = some (c, b)) (he : Free isB e) :
    Free isB c ∧ Free isB b := assumeOf_closed argClosed_free h he

theorem free_letVarOf {m v : SmtTerm} {x : native_String} (h : letVarOf m = some (x, v)) (hm : Free isB m) :
    Free isB v := letVarOf_closed argClosed_free h hm

theorem free_letMarks {c : SmtTerm} (hc : Free isB c) : ∀ m ∈ letMarks c, Free isB m :=
  letMarks_closed argClosed_free hc

theorem free_letOf {e b : SmtTerm} {marks : List SmtTerm} (h : letOf e = some (marks, b)) (he : Free isB e) :
    (∀ m ∈ marks, Free isB m) ∧ Free isB b := letOf_closed argClosed_free h he

/-! ## What the generator keeps of the paths -/

/-- The definitions of the paths that the state holds are of blockers, on paths of blockers, under
conditions that mention none of the blockers that `isC` says. For the expressions, `isC` is `isB`:
the conditions mention no blocker. The conditions of the typings may mention blockers that the
instance makes, or its start (`GeneratorTypesPaths`): `isC` says the others, and where the
conditions mention blockers, the levels of the steps order them (`GeneratorLevels`). -/
structure Inv (isB isC : SmtTerm → Prop) (s : St) : Prop where
  paths : ∀ q ∈ s.clauses.paths, isB q.1 ∧ isB q.2.1 ∧ Free isC q.2.2.1
  /-- the constructions of quotients that their symbols stand for mention no blocker -/
  builds : ∀ x ∈ s.builds, Free isB x.2
  /-- the representatives read mention no blocker -/
  reads : ∀ x ∈ s.reads, Free isB x.2

/-- `m` keeps `Inv` and gives what `Q` says. -/
def Ok (isB isC : SmtTerm → Prop) {α : Type} (m : G α) (Q : α → Prop) : Prop :=
  ∀ s, Inv isB isC s → Q (m s).1 ∧ Inv isB isC (m s).2

theorem ok_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Ok isB isC (pure a : G α) Q :=
  fun _ hs => ⟨h, hs⟩

theorem ok_bind {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : β → Prop}
    (hm : Ok isB isC m Q) (hf : ∀ a, Q a → Ok isB isC (f a) R) : Ok isB isC (m >>= f) R :=
  fun s hs => hf _ (hm s hs).1 _ (hm s hs).2

theorem ok_mono {α : Type} {m : G α} {Q R : α → Prop} (hm : Ok isB isC m Q) (h : ∀ a, Q a → R a) :
    Ok isB isC m R :=
  fun s hs => ⟨h _ (hm s hs).1, (hm s hs).2⟩

theorem modifyC_run (f : Clauses → Clauses) (s : St) :
    G.modifyC f s = ((), { s with clauses := f s.clauses }) := rfl

theorem ok_modifyC {f : Clauses → Clauses} (hf : ∀ c, (f c).paths = c.paths) :
    Ok isB isC (G.modifyC f) (fun _ => True) := by
  intro s hs
  rw [modifyC_run]
  refine ⟨trivial, ⟨fun q hq => hs.paths q ?_, hs.builds, hs.reads⟩⟩
  simpa [hf] using hq

theorem ok_fresh (o : Ops) (pfx : String) (T : SmtType) :
    Ok isB isC (G.fresh o pfx T) (fun r => ∃ n, r = o.fresh n pfx T) := by
  intro s hs
  exact ⟨⟨s.next, rfl⟩, ⟨hs.paths, hs.builds, hs.reads⟩⟩

theorem ok_guarded (b e : SmtTerm) (t : Tag) : Ok isB isC (G.guarded b e t) (fun _ => True) :=
  ok_modifyC fun _ => rfl

theorem ok_defn (e : SmtTerm) (t : Tag) : Ok isB isC (G.defn e t) (fun _ => True) :=
  ok_modifyC fun _ => rfl

theorem ok_meaning (l r : SmtTerm) : Ok isB isC (G.meaning l r) (fun _ => True) := by
  unfold G.meaning; split
  · exact ok_pure trivial
  · exact ok_modifyC fun _ => rfl

theorem ok_outside (e : SmtTerm) : Ok isB isC (G.outside e) (fun _ => True) :=
  ok_modifyC fun _ => rfl

theorem ok_failure (o : Ops) (g c : SmtTerm) (cs : String) : Ok isB isC (G.failure o g c cs) (fun _ => True) := by
  unfold G.failure
  split
  · exact ok_guarded _ _ _
  · refine ok_bind (ok_fresh o _ _) fun f _ => ?_
    refine ok_bind (ok_modifyC fun _ => rfl) fun _ _ => ?_
    refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
    refine ok_bind (ok_meaning _ _) fun _ _ => ?_
    exact ok_defn _ _

theorem ok_define {g id c : SmtTerm} (cs role : String) (hg : isB g) (hid : isB id) (hc : Free isC c) :
    Ok isB isC (G.define g id c cs role) (fun _ => True) := by
  unfold G.define
  refine ok_bind (Q := fun _ => True) ?_ fun _ _ => ok_meaning _ _
  intro s hs
  rw [modifyC_run]
  refine ⟨trivial, ⟨fun q hq => ?_, hs.builds, hs.reads⟩⟩
  simp only [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact hs.paths q hq
  · exact ⟨hid, hg, hc⟩

theorem mem_facts {next : SmtTerm → List SmtTerm} : ∀ {fs ps : List SmtTerm} {q : SmtTerm × List SmtTerm},
    q ∈ simpleGroups.facts next fs ps → q.1 ∈ ps
  | _, [], _, h => by simp [simpleGroups.facts] at h
  | fs, e :: es, q, h => by
    simp only [simpleGroups.facts, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (mem_facts h)

theorem mem_group (o : Ops) (l : List (SmtTerm × List SmtTerm)) :
    ∀ g ∈ simpleGroups.group o l, ∀ x ∈ g, x ∈ l.map (·.1) := by
  fun_induction simpleGroups.group o l with
  | case1 => intro g hg; simp at hg
  | case2 e f rest _ span ih =>
    intro g hg x hx
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem ((List.takeWhile_sublist _).subset hq)
    · have := ih g hg x hx
      simp only [List.map_cons, List.mem_cons]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp this
      exact .inr (List.mem_map_of_mem (List.mem_of_mem_drop hq))
  | case3 e f rest _ ih =>
    intro g hg x hx
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp only [List.mem_singleton] at hx; subst hx; simp
    · simp only [List.map_cons, List.mem_cons]; exact .inr (ih g hg x hx)

theorem mem_simpleGroups {o : Ops} {fs ps : List SmtTerm} {next : SmtTerm → List SmtTerm} {g : List SmtTerm}
    (hg : g ∈ simpleGroups o fs ps next) {x : SmtTerm} (hx : x ∈ g) : x ∈ ps := by
  unfold simpleGroups at hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (mem_group o _ g hg x hx)
  exact mem_facts hq

theorem ok_mapM {f : SmtTerm → G SmtTerm} {Q : SmtTerm → Prop} :
    ∀ {l : List SmtTerm}, (∀ a ∈ l, Ok isB isC (f a) Q) →
      Ok isB isC (l.mapM f) (fun rs => rs.length = l.length ∧ ∀ r ∈ rs, Q r)
  | [], _ => ok_pure (by simp)
  | a :: l, h => by
    rw [List.mapM_cons]
    refine ok_bind (h a (by simp)) fun b hb => ?_
    refine ok_bind (ok_mapM fun a ha => h a (by simp [ha])) fun bs hbs => ok_pure ?_
    refine ⟨by simp [hbs.1], fun r hr => ?_⟩
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb
    · exact hbs.2 r hr

/-- What the generator needs of the blockers and of its fresh symbols: the blockers are constants,
the fresh blockers (`b`) are blockers, and the other fresh symbols mention none. -/
structure Good (o : Ops) (isB : SmtTerm → Prop) : Prop where
  leaf : ∀ t, isB t → ∃ s T, t = SmtTerm.UConst s T
  freshB : ∀ n, isB (o.fresh n "b" .Bool)
  freshFree : ∀ n pfx T, pfx ≠ "b" → Free isB (o.fresh n pfx T)
  /-- the invariant of a construction mentions only what it and its symbol do -/
  invFree : ∀ res v inv, o.invariant res v = some inv → Free isB res → Free isB v → Free isB inv
  /-- the value that a read of a representative is of is a part of it -/
  quotArgFree : ∀ e x, o.quotArg e = some x → Free isB e → Free isB x
  /-- a read of a representative mentions only what it and the representation do -/
  reselectFree : ∀ e r, Free isB e → Free isB r → Free isB (o.reselect e r)
  /-- the read of a representative of a value mentions only what the value does -/
  repSelFree : ∀ re, Free isB re → Free isB (o.repSel re)
  /-- the call of an equivalence mentions only what the equality and the representatives do -/
  eqvFree : ∀ e r1 r2, Free isB e → Free isB r1 → Free isB r2 → Free isB (o.eqvCall e r1 r2)
  /-- the assumptions lifted out of a quantifier, and what is left of it, are parts of it -/
  liftFree : ∀ e, Free isB e → (∀ a ∈ (o.liftAsm e).1, Free isB a) ∧ Free isB (o.liftAsm e).2

theorem ok_fresh_b {o : Ops} (hG : Good o isB) : Ok isB isC (G.fresh o "b" .Bool) isB :=
  ok_mono (ok_fresh o "b" .Bool) fun _ ⟨n, h⟩ => h ▸ hG.freshB n

theorem ok_fresh_free {o : Ops} (hG : Good o isB) {pfx : String} (hp : pfx ≠ "b") (T : SmtType) :
    Ok isB isC (G.fresh o pfx T) (Free isB) :=
  ok_mono (ok_fresh o pfx T) fun _ ⟨n, h⟩ => h ▸ hG.freshFree n pfx T hp

theorem ok_recOp {o : Ops} {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hL : Leafy isB) (hr : ∀ a ∈ argsOf e, Ok isB isC (r a) (Free isB))
    (he : Free isB e) : Ok isB isC (recOp o r p fs e) (Free isB) := by
  unfold recOp
  refine ok_bind (Q := Free isB) ?_ fun res hres => ?_
  · unfold mapArgsM
    exact ok_bind (ok_mapM hr) fun as has => ok_pure (free_withArgsOf hL he has.2 has.1)
  · split
    · split
      · exact ok_pure hres
      · split
        · exact ok_bind (ok_failure o p _ _) fun _ _ => ok_pure hres
        · exact ok_pure hres
    · exact ok_pure hres

theorem ok_noteBuild (cls : Option SmtTerm) (v : SmtTerm) {res : SmtTerm} (hr : Free isB res) :
    Ok isB isC (G.noteBuild cls v res) (fun _ => True) := by
  unfold G.noteBuild; split
  · refine fun s hs => ⟨trivial, ⟨hs.paths, fun x hx => ?_, hs.reads⟩⟩
    change x ∈ s.builds ++ [(v, res)] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hs.builds x hx
    · exact hr
  · exact ok_pure trivial

theorem ok_noteRead (p re : SmtTerm) {rep : SmtTerm} (hr : Free isB rep) :
    Ok isB isC (G.noteRead p re rep) (fun _ => True) := by
  refine fun s hs => ⟨trivial, ⟨hs.paths, hs.builds, fun x hx => ?_⟩⟩
  change x ∈ s.reads ++ [((p, re), rep)] at hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hs.reads x hx
  · exact hr

theorem ok_get : Ok isB isC (get : G St) (Inv isB isC) := fun _ hs => ⟨hs, hs⟩

theorem mem_of_lookup {α β : Type} [BEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → ∃ a', (a', b) ∈ l
  | [], h => by simp at h
  | (a', b') :: l, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨a', List.mem_cons_self⟩
    · obtain ⟨a'', h⟩ := mem_of_lookup h; exact ⟨a'', List.mem_cons_of_mem _ h⟩

theorem ok_quotRep {o : Ops} (hG : Good o isB) {p re : SmtTerm} (hre : Free isB re) :
    Ok isB isC (quotRep o p re) (Free isB) := by
  unfold quotRep
  refine ok_bind ok_get fun st hst => ?_
  split
  · next rr h => obtain ⟨_, h⟩ := mem_of_lookup h; exact ok_pure (hst.builds _ h)
  · split
    · next rep h => obtain ⟨_, h⟩ := mem_of_lookup h; exact ok_pure (hst.reads _ h)
    · refine ok_bind (ok_fresh_free hG (by decide) _) fun rep hrep => ok_bind (ok_guarded _ _ _) fun _ _ =>
        ok_bind (ok_meaning _ _) fun _ _ => ?_
      refine ok_bind (Q := fun _ => True) ?_ fun _ _ => ok_bind (ok_noteRead p re hrep) fun _ _ => ok_pure hrep
      unfold G.readValue
      split
      · exact ok_pure trivial
      · exact ok_bind (ok_fresh _ _ _) fun _ _ => ok_bind (ok_guarded _ _ _) fun _ _ => ok_meaning _ _

theorem ok_own {α : Type} {m : G α} {Q : α → Prop} (hm : Ok isB isC m Q) : Ok isB isC (G.own m) Q := by
  unfold G.own
  refine ok_bind ok_get fun st hst => ?_
  refine ok_bind (Q := fun _ => True) (fun _ _ => ⟨trivial, ⟨hst.paths, (fun _ h => by cases h),
    (fun _ h => by cases h)⟩⟩) fun _ _ => ?_
  exact ok_bind hm fun a ha => ok_bind (Q := fun _ => True)
    (fun _ hs => ⟨trivial, ⟨hs.paths, hst.builds, hst.reads⟩⟩) fun _ _ => ok_pure ha

theorem ok_recCons {o : Ops} (hG : Good o isB) {r : SmtTerm → G SmtTerm} {p : SmtTerm}
    {fs : List SmtTerm} {e : SmtTerm}
    (hL : Leafy isB) (hr : ∀ a, Free isB a → Ok isB isC (r a) (Free isB))
    (he : Free isB e) : Ok isB isC (recCons o r p fs e) (Free isB) := by
  unfold recCons
  refine ok_bind (Q := Free isB) ?_ fun res hres => ?_
  · unfold mapArgsM
    exact ok_bind (ok_mapM fun a _ => hr a (he.arg ‹_›)) fun as has =>
      ok_pure (free_withArgsOf hL he has.2 has.1)
  refine ok_bind (ok_fresh_free hG (by split <;> decide) _) fun v hv => ?_
  refine ok_bind (ok_guarded _ _ _) fun _ _ => ok_bind (ok_meaning _ _) fun _ _ =>
    ok_bind (ok_noteBuild _ _ hres) fun _ _ => ?_
  split
  · split
    · exact ok_pure hv
    · split
      · next inv hinv =>
        exact ok_bind (hr inv (hG.invFree _ _ _ hinv hres hv)) fun c _ =>
          ok_bind (ok_failure o p c _) fun _ _ => ok_pure hv
      · exact ok_pure hv
  · exact ok_pure hv

/-- **The generator keeps its paths apart**: on a path of a blocker, of an expression that mentions
no blocker, what each case gives mentions no blocker, and the paths that it defines are of blockers,
on paths of blockers, under conditions that mention no blocker. -/
theorem ok_mapM' {α : Type} {f : α → G SmtTerm} {Q : SmtTerm → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, Ok isB isC (f a) Q) → Ok isB isC (l.mapM f) (fun rs => ∀ r ∈ rs, Q r)
  | [], _ => ok_pure (by simp)
  | a :: l, h => by
    rw [List.mapM_cons]
    refine ok_bind (h a (by simp)) fun b hb => ?_
    refine ok_bind (ok_mapM' fun a ha => h a (by simp [ha])) fun bs hbs => ok_pure ?_
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb
    · exact hbs r hr

theorem ok_quant (p : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (q : SmtTerm) :
    Ok isB isC (G.quant p pol inst q) (fun _ => True) :=
  ok_modifyC fun _ => rfl

theorem ok_noteFailure (f : SmtTerm) : Ok isB isC (G.noteFailure f) (fun _ => True) :=
  ok_modifyC fun _ => rfl

theorem free_forallVars : (q : SmtTerm) → Free isB q → Free isB (forallVars q).2
  | q, h => by
    cases q
    case «forall» x T b => simpa [forallVars] using free_forallVars b (h.bodies b (by simp [bodiesOf]))
    all_goals (simp only [forallVars]; exact h)
termination_by q => sizeOf q

section
variable (hB : Leafy isB)
include hB

theorem free_guardedConjs {mayFail : SmtTerm → Bool} : ∀ {before cs : List SmtTerm},
    (∀ y ∈ before, Free isB y) → (∀ y ∈ cs, Free isB y) → ∀ x ∈ guardedConjs mayFail before cs, Free isB x
  | _, [], _, _, x, hx => by simp [guardedConjs] at hx
  | before, c :: cs, hb, hc, x, hx => by
    simp only [guardedConjs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have hf : ∀ y ∈ before.filter mayFail, Free isB y := fun y hy => hb y (List.mem_filter.mp hy).1
      revert hf
      split <;> intro hf
      · exact hc c (by simp)
      · exact free_imp hB (free_andC hB hf) (hc c (by simp))
    · exact free_guardedConjs (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · exact hb y hy
        · simp only [List.mem_singleton] at hy; subst hy; exact hc _ (by simp))
        (fun y hy => hc y (by simp [hy])) x hx

theorem free_forallConjuncts {o : Ops} {vs : List (native_String × SmtType)} {b : SmtTerm} (hb : Free isB b) :
    ∀ x ∈ forallConjuncts o vs b, Free isB x.1 := by
  intro x hx
  unfold forallConjuncts at hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  exact free_guardedConjs hB (by simp) (free_andParts hb) c hc

theorem ok_recForall {o : Ops} (hG : Good o isB) {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm}
    {p e : SmtTerm} {pol : Option Bool} (hp : isB p)
    (hr : ∀ p' a pol', isB p' → Free isB a → Ok isB isC (r p' a pol') (Free isB)) (he : Free isB e) :
    Ok isB isC (recForall o r p e pol) (Free isB) := by
  unfold recForall
  obtain ⟨hasm, hq⟩ := hG.liftFree e he
  generalize o.liftAsm e = lq at hasm hq
  obtain ⟨asms, q⟩ := lq
  dsimp only at hasm hq ⊢
  refine ok_bind (ok_mapM' (Q := Free isB) fun a ha => hr p a _ hp (hasm a ha)) fun _ _ => ?_
  generalize hvb : forallVars q = vb
  obtain ⟨vs, b⟩ := vb
  have hb : Free isB b := by have := free_forallVars _ hq; rw [hvb] at this; exact this
  dsimp only
  refine ok_bind (ok_mapM' (Q := Free isB) fun x hx => ?_) fun res hres => ok_pure (free_andC hB hres)
  obtain ⟨c, args⟩ := x
  have hc : Free isB c := free_forallConjuncts hB hb _ hx
  dsimp only
  split
  · exact hr p c pol hp hc
  · split
    · exact ok_bind (ok_quant _ _ _ _) fun _ _ => ok_pure (free_bool hB true)
    · exact ok_bind (ok_fresh_free hG (by decide) _) fun i hi => ok_bind (ok_guarded _ _ _) fun _ _ =>
        ok_bind (ok_meaning _ _) fun _ _ => ok_bind (ok_quant _ _ _ _) fun _ _ => ok_pure hi
    · exact ok_bind (ok_fresh_free hG (by decide) _) fun i hi => ok_bind (ok_guarded _ _ _) fun _ _ =>
        ok_bind (ok_meaning _ _) fun _ _ => ok_bind (ok_fresh_free hG (by decide) _) fun _ _ =>
        ok_bind (ok_defn _ _) fun _ _ => ok_bind (ok_quant _ _ _ _) fun _ _ => ok_bind (ok_quant _ _ _ _) fun _ _ =>
        ok_pure hi

end

theorem ok_gen {o : Ops} (hG : Good o isB) (hC : ∀ u, isC u → isB u) : ∀ n : Nat,
    (∀ p fs e pol, isB p → Free isB e → Ok isB isC (rec o n p fs e pol) (Free isB)) ∧
    (∀ p fs ms b pol, isB p → (∀ m ∈ ms, Free isB m) → Free isB b →
      Ok isB isC (recLets o n p fs ms b pol) (Free isB)) ∧
    (∀ p fs ps pol, isB p → (∀ x ∈ ps, Free isB x) → Ok isB isC (recAnd o n p fs ps pol) (Free isB)) ∧
    (∀ r p fs xs pol, isB p → (∀ x ∈ xs, Free isB x) → Ok isB isC (andChain o n r p fs xs pol) (Free isB)) ∧
    (∀ p fs ps pol, isB p → (∀ x ∈ ps, Free isB x) → Ok isB isC (recOr o n p fs ps pol) (Free isB)) ∧
    (∀ r p fs xs pol, isB p → (∀ x ∈ xs, Free isB x) → Ok isB isC (orChain o n r p fs xs pol) (Free isB))
  | 0 => by
    refine ⟨fun p fs e pol _ he => ?_, fun p fs ms b pol _ _ hb => ?_, fun p fs ps pol _ hps => ?_,
      fun r p fs xs pol _ hxs => ?_, fun p fs ps pol _ hps => ?_, fun r p fs xs pol _ hxs => ?_⟩
    · rw [rec]; exact ok_bind (ok_outside e) fun _ _ => ok_pure he
    · rw [recLets]; exact ok_bind (ok_outside b) fun _ _ => ok_pure hb
    · rw [recAnd]; exact ok_bind (ok_outside _) fun _ _ => ok_pure (free_andOf (Leafy.of_uconst hG.leaf) hps)
    · rw [andChain]; exact ok_bind (ok_guarded _ _ _) fun _ _ => ok_pure (free_andOf (Leafy.of_uconst hG.leaf) hxs)
    · rw [recOr]; exact ok_bind (ok_outside _) fun _ _ => ok_pure (free_orOf (Leafy.of_uconst hG.leaf) hps)
    · rw [orChain]; exact ok_bind (ok_guarded _ _ _) fun _ _ => ok_pure (free_orOf (Leafy.of_uconst hG.leaf) hxs)
  | n + 1 => by
    obtain ⟨hrec, hlets, hand, hachain, hor, hochain⟩ := ok_gen hG hC n
    have hL := Leafy.of_uconst hG.leaf
    refine ⟨fun p fs e pol hp he => ?_, fun p fs ms b pol hp hms hb => ?_, fun p fs ps pol hp hps => ?_,
      fun r p fs xs pol hp hxs => ?_, fun p fs ps pol hp hps => ?_, fun r p fs xs pol hp hxs => ?_⟩
    · unfold rec
      by_cases hs : o.special e = true
      · simp only [hs, ↓reduceIte]; exact ok_bind (ok_outside e) fun _ _ => ok_pure he
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        obtain ⟨hc, hb⟩ := free_assumeOf hab he
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]; exact ok_bind (ok_outside e) fun _ _ => ok_pure he
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · exact ok_bind (ok_fresh_free hG (by decide) _) fun f hf =>
              ok_bind (ok_guarded _ _ _) fun _ _ => ok_bind (ok_meaning _ _) fun _ _ =>
              ok_bind (ok_noteFailure _) fun _ _ => ok_bind (ok_defn _ _) fun _ _ =>
              ok_bind (ok_fresh_b hG) fun h hh =>
              ok_bind (ok_define _ _ hp hh ((free_not hL hf).weaken hC)) fun _ _ =>
              ok_bind (hrec h fs c _ hh hc) fun _ _ => ok_bind (ok_guarded _ _ _) fun _ _ =>
              hrec p fs b pol hp hb
          · split
            · exact ok_bind (hrec p fs c _ hp hc) fun c' _ =>
                ok_bind (ok_failure o p c' _) fun _ _ => hrec p fs b pol hp hb
            · exact ok_bind (ok_fresh_free hG (by decide) _) fun f hf =>
                ok_bind (ok_guarded _ _ _) fun _ _ => ok_bind (ok_meaning _ _) fun _ _ =>
                ok_bind (ok_noteFailure _) fun _ _ => ok_bind (ok_defn _ _) fun _ _ =>
                ok_bind (ok_fresh_b hG) fun h hh => ok_bind (ok_fresh_b hG) fun fl hfl =>
                ok_bind (ok_define _ _ hp hh ((free_not hL hf).weaken hC)) fun _ _ =>
                ok_bind (ok_define _ _ hp hfl (hf.weaken hC)) fun _ _ =>
                ok_bind (hrec h fs c _ hh hc) fun _ _ => ok_bind (ok_guarded _ _ _) fun _ _ =>
                ok_bind (hrec fl fs c _ hfl hc) fun _ _ => ok_bind (ok_guarded _ _ _) fun _ _ =>
                hrec p fs b pol hp hb
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb =>
        obtain ⟨marks, b⟩ := mb
        obtain ⟨hms, hb⟩ := free_letOf hl he
        exact hlets p fs marks b pol hp hms hb
      | none =>
      dsimp only
      cases e
      all_goals try dsimp only
      all_goals first
        | exact ok_recOp hL (fun a ha => hrec p fs a none hp (he.arg ha)) he
        | (split
           · next x hx =>
             exact ok_bind (hrec p fs x none hp (hG.quotArgFree _ _ hx he)) fun x' hx' =>
               ok_bind (ok_quotRep hG hx') fun r hr => ok_pure (hG.reselectFree _ _ he hr)
           · split
             · exact ok_recCons hG hL (fun a ha => hrec p fs a none hp ha) he
             · exact ok_recOp hL (fun a ha => hrec p fs a none hp (he.arg ha)) he)
        | skip
      case eq a b =>
        have ha : Free isB a := he.arg (by simp [argsOf])
        have hb : Free isB b := he.arg (by simp [argsOf])
        cases hq : o.quotEq (.eq a b)
        rotate_left
        · exact ok_bind (hrec p fs a none hp ha) fun re1 h1 => ok_bind (hrec p fs b none hp hb) fun re2 h2 =>
            ok_bind (ok_fresh_free hG (by decide) _) fun qe hqe => ok_bind (ok_guarded _ _ _) fun _ _ =>
            ok_bind (ok_meaning _ _) fun _ _ =>
            ok_bind (hrec p fs _ none hp (hG.repSelFree _ h1)) fun r1 hr1 =>
            ok_bind (hrec p fs _ none hp (hG.repSelFree _ h2)) fun r2 hr2 =>
            ok_bind (hrec p fs _ none hp (hG.eqvFree _ _ _ he hr1 hr2)) fun _ _ =>
            ok_bind (ok_guarded _ _ _) fun _ _ => ok_pure hqe
        · dsimp only
          split
          · next x hx =>
            exact ok_bind (hrec p fs x none hp (hG.quotArgFree _ _ hx he)) fun x' hx' =>
              ok_bind (ok_quotRep hG hx') fun r hr => ok_pure (hG.reselectFree _ _ he hr)
          · split
            · exact ok_recCons hG hL (fun a ha => hrec p fs a none hp ha) he
            · exact ok_recOp hL (fun a ha => hrec p fs a none hp (he.arg ha)) he
      case «forall» x T b =>
        exact ok_recForall hL hG hp (fun p' a pol' hp' ha => hrec p' fs a pol' hp' ha) he
      case not x =>
        exact ok_bind (hrec p fs x _ hp (he.arg (by simp [argsOf]))) fun x' hx' => ok_pure (free_not hL hx')
      case imp l r =>
        have hl : Free isB l := he.arg (by simp [argsOf])
        have hr : Free isB r := he.arg (by simp [argsOf])
        split
        · exact hor p fs _ pol hp (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact free_not hL hl
            · exact hr)
        · exact ok_bind (hrec p fs l none hp hl) fun l' hl' => ok_bind (hrec p fs r none hp hr) fun r' hr' =>
            ok_pure (free_impliesC hL 1000 hl' hr')
      case and => exact hand p fs _ pol hp (free_andParts he)
      case or => exact hor p fs _ pol hp (free_orParts he)
      case ite c t el =>
        have hc : Free isB c := he.arg (by simp [argsOf])
        have ht : Free isB t := he.arg (by simp [argsOf])
        have hel : Free isB el := he.arg (by simp [argsOf])
        split
        · exact ok_pure he
        · refine ok_bind (ok_fresh_b hG) fun b1 hb1 => ok_bind (ok_fresh_b hG) fun b2 hb2 =>
            ok_bind (ok_fresh_free hG (by decide) _) fun r hr => ?_
          refine ok_bind (hrec p fs c none hp hc) fun c' hc' => ?_
          refine ok_bind (ok_define _ _ hp hb1 (hc'.weaken hC)) fun _ _ => ?_
          refine ok_bind (ok_define _ _ hp hb2 ((free_notC hL hc').weaken hC)) fun _ _ => ?_
          refine ok_bind (ok_own (hrec b1 _ t pol hb1 ht)) fun t' ht' => ?_
          refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
          refine ok_bind (ok_own (hrec b2 _ el pol hb2 hel)) fun el' hel' => ?_
          refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
          exact ok_bind (ok_meaning _ _) fun _ _ => ok_pure hr
    · cases ms with
      | nil => rw [recLets]; exact hrec p fs b pol hp hb
      | cons m ms =>
        rw [recLets]
        split
        · exact hlets p fs ms b pol hp (fun m' h => hms m' (by simp [h])) hb
        · next x v hv =>
          have hvf := free_letVarOf hv (hms m (by simp))
          refine ok_bind (hrec p fs v none hp hvf) fun re hre => ?_
          refine ok_bind (Q := Free isB) ?_ fun bound hbound =>
            hlets p fs ms _ pol hp (fun m' h => hms m' (by simp [h])) (free_replaceT hL hbound 1000 hb)
          unfold letBound
          split
          · exact ok_pure hre
          · exact ok_bind (ok_fresh_free hG (by decide) _) fun lt hlt =>
              ok_bind (ok_guarded _ _ _) fun _ _ => ok_bind (ok_meaning _ _) fun _ _ => ok_pure hlt
    · rw [recAnd]
      have hg : ∀ x ∈ (simpleGroups o fs ps conjunctsF).map andC, Free isB x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact free_andC hL fun y hy => hps y (mem_simpleGroups hg hy)
      split
      · next x hx => exact ok_pure (hg x (by rw [hx]; simp))
      · exact ok_bind (ok_fresh_free hG (by decide) _) fun r hr =>
          ok_bind (hachain r p fs _ pol hp hg) fun m _ => ok_bind (ok_meaning _ _) fun _ _ => ok_pure hr
    · cases xs with
      | nil => rw [andChain]; exact ok_bind (ok_guarded _ _ _) fun _ _ => ok_pure (free_bool hL true)
      | cons x xs =>
        cases xs with
        | nil =>
          rw [andChain]
          exact ok_bind (hrec p fs x pol hp (hxs x (by simp))) fun x' hx' =>
            ok_bind (ok_guarded _ _ _) fun _ _ => ok_pure hx'
        | cons y ys =>
          rw [andChain]
          rotate_left
          · simp
          refine ok_bind (hrec p fs x _ hp (hxs x (by simp))) fun x' hx' => ?_
          refine ok_bind (ok_fresh_b hG) fun b hb => ?_
          refine ok_bind (ok_define _ _ hp hb (hx'.weaken hC)) fun _ _ => ?_
          refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
          exact ok_bind (hachain r b _ (y :: ys) pol hb (fun z hz => hxs z (by simp_all))) fun rest hrest =>
            ok_pure (free_and hL hx' hrest)
    · rw [recOr]
      have hg : ∀ x ∈ (simpleGroups o fs ps negatedF).map orC, Free isB x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact free_orC hL fun y hy => hps y (mem_simpleGroups hg hy)
      split
      · next x hx => exact ok_pure (hg x (by rw [hx]; simp))
      · exact ok_bind (ok_fresh_free hG (by decide) _) fun r hr =>
          ok_bind (hochain r p fs _ pol hp hg) fun m _ => ok_bind (ok_meaning _ _) fun _ _ => ok_pure hr
    · cases xs with
      | nil => rw [orChain]; exact ok_bind (ok_guarded _ _ _) fun _ _ => ok_pure (free_bool hL false)
      | cons x xs =>
        cases xs with
        | nil =>
          rw [orChain]
          exact ok_bind (hrec p fs x pol hp (hxs x (by simp))) fun x' hx' =>
            ok_bind (ok_guarded _ _ _) fun _ _ => ok_pure hx'
        | cons y ys =>
          rw [orChain]
          rotate_left
          · simp
          refine ok_bind (hrec p fs x _ hp (hxs x (by simp))) fun x' hx' => ?_
          refine ok_bind (ok_fresh_b hG) fun b hb => ?_
          refine ok_bind (ok_define _ _ hp hb ((free_notC hL hx').weaken hC)) fun _ _ => ?_
          refine ok_bind (ok_guarded _ _ _) fun _ _ => ?_
          exact ok_bind (hochain r b _ (y :: ys) pol hb (fun z hz => hxs z (by simp_all))) fun rest hrest =>
            ok_pure (free_or hL hx' hrest)

/-- **The generator's path definitions are in the blocker's shape**: generating the clauses of an
expression that mentions no blocker, from a blocker `start`, every path definition `(id, g, c)`
defines a blocker `id` on a path `g` of a blocker, under a condition `c` that mentions no
blocker. -/
theorem genClauses_paths {o : Ops} (hG : Good o isB) {start e : SmtTerm} (hs : isB start)
    (he : Free isB e) (pol : Option Bool) (next : Nat) :
    ∀ q ∈ (genClauses o start e pol next).1.paths, isB q.1 ∧ isB q.2.1 ∧ Free isB q.2.2.1 := by
  have h := ((ok_gen hG (fun _ h => h) (genFuel e)).1 start [] e pol hs he) { next } ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  simp only [genClauses]
  exact h.2.paths

theorem genBody_paths {o : Ops} (hG : Good o isB) {start call e : SmtTerm} (hs : isB start)
    (he : Free isB e) (failing : Bool) (next : Nat) :
    ∀ q ∈ (genBody o start call e failing next).1.paths, isB q.1 ∧ isB q.2.1 ∧ Free isB q.2.2.1 := by
  have h := ((ok_gen hG (fun _ h => h) (genFuel e)).1 start [] e none hs he) { next } ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  simp only [genBody]
  exact h.2.paths

/-- The same of an instance of a quantifier (`genQuant`), at any matcher and blocker. -/
theorem genQuant_paths {o : Ops} (hG : Good o isB) {start e dom : SmtTerm} (hs : isB start)
    (he : Free isB e) (inst : Option SmtTerm) (failing : Bool) (next : Nat) :
    ∀ q ∈ (genQuant o start e dom inst failing next).1.paths, isB q.1 ∧ isB q.2.1 ∧ Free isB q.2.2.1 := by
  have h := ((ok_gen hG (fun _ h => h) (genFuel e)).1 start [] e none hs he) { next } ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  unfold genQuant
  exact h.2.paths
