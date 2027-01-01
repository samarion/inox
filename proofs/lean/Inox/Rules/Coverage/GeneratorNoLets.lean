/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach

@[expose] public section

/-!
# The generator adds no lets

The marks of lets (`markVar`, read by `letVarOf`) are conditionals whose condition is
`(xor (= x y) true)` of two strings. `rec` consumes the marks of the lets that it meets (`recLets`), and
what it builds of other terms has none: its conditionals are those of the source, the conditions of the
merged arguments (`ifC` of a fresh blocker) and the negations of conditionals (`negate`), whose
conditions are those of the source.

`NoLets t` says that no subterm of `t` (outside of binders but those of quantifiers) is a mark. On such
inputs, what `rec`, `recLets`, `recAnd`, `andChain`, `recOr` and `orChain` make is `NoLets`, and so is
the body of every printed clause (`hiddenTag` false) that they add (`gen_noLets`, `gen_adds`). The clauses
of the state that the run starts from may have marks: the statement is about the clauses that the run adds
after them. `mergeCalls` rewrites the clauses of the branches of a conditional, which the run itself added.

The statement needs of the operations that the guard of a term without marks has none (`GuardKeeps`), and
what `Hyp` says (fresh symbols are constants; no quotients, no constructions with invariants, no lifted
assumptions).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Sites

/-- No subterm of `t` is the mark of a let variable (`letVarOf`). -/
def NoLets (t : SmtTerm) : Prop := Free (fun s => (letVarOf s).isSome = true) t

/-! ## Terms without marks -/

theorem NoLets.arg {t a : SmtTerm} (h : NoLets t) (ha : a ∈ argsOf t) : NoLets a := Free.arg h ha
theorem NoLets.bodies {t : SmtTerm} (h : NoLets t) : ∀ b ∈ bodiesOf t, NoLets b := Free.bodies h

theorem NoLets.noMark {t : SmtTerm} (h : NoLets t) : letVarOf t = none := by
  have hn := Free.not h
  cases hv : letVarOf t
  · rfl
  · rw [hv] at hn; simp at hn

theorem argClosed_noLets : ArgClosed NoLets := fun h ha => NoLets.arg h ha

/-- Whether a conditional is a mark depends on its condition only. -/
theorem letVarOf_ite_congr {c a b x y : SmtTerm} (h : letVarOf (.ite c a b) = none) :
    letVarOf (.ite c x y) = none := by
  unfold letVarOf
  split
  · next heq => cases heq; simp [letVarOf] at h
  · rfl

theorem letVarOf_ite_uconst (s : native_String) (T : SmtType) (x y : SmtTerm) :
    letVarOf (.ite (.UConst s T) x y) = none := by simp [letVarOf]

theorem noLets_mk {t : SmtTerm} (hv : letVarOf t = none) (ha : ∀ a ∈ argsOf t, NoLets a)
    (hb : ∀ b ∈ bodiesOf t, NoLets b) : NoLets t :=
  ⟨by simp [hv], ha, hb⟩

theorem noLets_of_args {t : SmtTerm} (hv : letVarOf t = none) (hb : bodiesOf t = [])
    (ha : ∀ a ∈ argsOf t, NoLets a) : NoLets t :=
  noLets_mk hv ha (by simp [hb])

theorem noLets_bool (b : Bool) : NoLets (.Boolean b) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf])

theorem noLets_uconst (s : native_String) (T : SmtType) : NoLets (.UConst s T) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf])

theorem noLets_of_uconst {t : SmtTerm} (h : ∃ s T, t = .UConst s T) : NoLets t := by
  obtain ⟨s, T, rfl⟩ := h; exact noLets_uconst s T

theorem noLets_not {a : SmtTerm} (ha : NoLets a) : NoLets (.not a) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf, ha])

theorem noLets_and {a b : SmtTerm} (ha : NoLets a) (hb : NoLets b) : NoLets (.and a b) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem noLets_or {a b : SmtTerm} (ha : NoLets a) (hb : NoLets b) : NoLets (.or a b) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem noLets_imp {a b : SmtTerm} (ha : NoLets a) (hb : NoLets b) : NoLets (.imp a b) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem noLets_eq {a b : SmtTerm} (ha : NoLets a) (hb : NoLets b) : NoLets (.eq a b) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem noLets_apply {a b : SmtTerm} (ha : NoLets a) (hb : NoLets b) : NoLets (.Apply a b) :=
  noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by simp [argsOf, ha, hb])

theorem noLets_ite {c a b : SmtTerm} (hv : letVarOf (.ite c a b) = none) (hc : NoLets c) (ha : NoLets a)
    (hb : NoLets b) : NoLets (.ite c a b) :=
  noLets_of_args hv (by simp [bodiesOf]) (by simp [argsOf, hc, ha, hb])

theorem noLets_andOf {xs : List SmtTerm} (h : ∀ x ∈ xs, NoLets x) : NoLets (andOf xs) :=
  free_andOf' (by simp [letVarOf]) (fun _ _ => by simp [letVarOf]) h

theorem noLets_orOf {xs : List SmtTerm} (h : ∀ x ∈ xs, NoLets x) : NoLets (orOf xs) :=
  free_orOf' (by simp [letVarOf]) (fun _ _ => by simp [letVarOf]) h

theorem noLets_andC {es : List SmtTerm} (h : ∀ x ∈ es, NoLets x) : NoLets (andC es) :=
  free_andC' (by simp [letVarOf]) (fun _ _ => by simp [letVarOf]) h

theorem noLets_orC {es : List SmtTerm} (h : ∀ x ∈ es, NoLets x) : NoLets (orC es) :=
  free_orC' (by simp [letVarOf]) (fun _ _ => by simp [letVarOf]) h

theorem noLets_pair {a b : SmtTerm} (ha : NoLets a) (hb : NoLets b) : ∀ x ∈ [a, b], NoLets x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

/-- `negate` makes no mark: its conditionals are those of the term, with the same conditions. -/
theorem noLets_negate : ∀ (n : Nat) {e : SmtTerm}, NoLets e → NoLets (negate n e)
  | 0, _, h => noLets_not h
  | n + 1, e, h => by
    unfold negate
    split
    · exact h.arg (by simp [argsOf])
    · exact noLets_andC (noLets_pair (h.arg (by simp [argsOf])) (noLets_negate n (h.arg (by simp [argsOf]))))
    · exact noLets_andC (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact noLets_negate n (free_orParts h y hy))
    · exact noLets_orC (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact noLets_negate n (free_andParts h y hy))
    all_goals first
      | exact noLets_not h
      | exact noLets_bool _
      | exact noLets_of_args (by simp [letVarOf]) (by simp [bodiesOf]) (by
          intro a ha; simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> exact h.arg (by simp [argsOf]))
      | exact noLets_ite (letVarOf_ite_congr h.noMark) (h.arg (by simp [argsOf]))
          (noLets_negate n (h.arg (by simp [argsOf]))) (noLets_negate n (h.arg (by simp [argsOf])))

theorem noLets_notC {e : SmtTerm} (h : NoLets e) : NoLets (notC e) := noLets_negate 1000 h

theorem noLets_impliesC : ∀ (n : Nat) {l r : SmtTerm}, NoLets l → NoLets r → NoLets (impliesC n l r)
  | 0, _, _, hl, hr => noLets_imp hl hr
  | n + 1, l, r, hl, hr => by
    unfold impliesC
    split
    · exact noLets_bool true
    · exact noLets_bool true
    · exact hr
    · exact noLets_not hl
    · exact noLets_impliesC n (noLets_andC (noLets_pair hl (hr.arg (by simp [argsOf])))) (hr.arg (by simp [argsOf]))
    · exact noLets_imp hl hr

/-- `ifC` makes no mark where its condition makes none of a conditional, as a constant doesn't. -/
theorem noLets_ifC {c t e : SmtTerm} (hcv : ∀ x y, letVarOf (.ite c x y) = none) (hc : NoLets c)
    (ht : NoLets t) (he : NoLets e) : NoLets (ifC c t e) := by
  unfold ifC
  split
  · exact ht
  · split <;> (try split) <;> (try split) <;> first
      | exact hc | exact ht | exact he
      | exact noLets_notC hc
      | exact noLets_orC (noLets_pair hc he)
      | exact noLets_orC (noLets_pair (noLets_notC hc) ht)
      | exact noLets_andC (noLets_pair (noLets_notC hc) he)
      | exact noLets_andC (noLets_pair hc ht)
      | exact noLets_ite (hcv _ _) hc ht he

/-- The operation of a term that is no conditional, at arguments without marks, has none. -/
theorem noLets_withArgsOf {t : SmtTerm} {as : List SmtTerm} (hI : ∀ c a b, t ≠ .ite c a b) (ht : NoLets t)
    (has : ∀ a ∈ as, NoLets a) (hl : as.length = (argsOf t).length) : NoLets (withArgsOf t as) := by
  refine ⟨fun hv => ?_, fun a ha => has a (argsOf_withArgsOf t as hl ▸ ha),
    fun b hb => ht.bodies b (bodies_withArgsOf hl hb)⟩
  unfold letVarOf at hv
  split at hv
  · next heq => obtain ⟨c', x', y', h'⟩ := withArgsOf_ite heq; exact hI c' x' y' h'
  · simp at hv

/-- Replacing a subterm by a constant makes no mark. -/
theorem noLets_replaceT {a b : SmtTerm} (hb : ∃ s T, b = .UConst s T) :
    ∀ (n : Nat) {t : SmtTerm}, NoLets t → NoLets (replaceT a b n t)
  | 0, _, h => h
  | n + 1, t, h => by
    unfold replaceT
    split
    · exact noLets_of_uconst hb
    · rw [run_mapArgsM_pure]
      refine ⟨fun hv => ?_, fun y hy => ?_, fun d hd => h.bodies d (bodies_withArgsOf (by simp) hd)⟩
      · obtain ⟨⟨x, w⟩, hw⟩ := Option.isSome_iff_exists.mp hv
        obtain ⟨v, hv', -⟩ := letVarOf_replaceT hb hw
        rw [h.noMark] at hv'; cases hv'
      · rw [argsOf_withArgsOf t _ (by simp)] at hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact noLets_replaceT hb n (h.arg hz)

theorem noLets_foldl_apply : ∀ {args : List SmtTerm} {h : SmtTerm}, NoLets h → (∀ a ∈ args, NoLets a) →
    NoLets (args.foldl .Apply h)
  | [], _, hh, _ => hh
  | a :: args, _, hh, ha => by
    simp only [List.foldl_cons]
    exact noLets_foldl_apply (noLets_apply hh (ha a (by simp))) fun x hx => ha x (by simp [hx])

/-- The body of a let has marks: a term without marks is no let. -/
theorem letOf_mark {e b : SmtTerm} {ms : List SmtTerm} (h : letOf e = some (ms, b)) :
    ∃ m ∈ ms, (letVarOf m).isSome = true := by
  unfold letOf at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · next hne =>
        cases h
        cases h1 : (letMarks _).isEmpty
        · cases h2 : (letMarks _).all (fun m => (letVarOf m).isSome)
          · rw [h1, h2] at hne; simp at hne
          · obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ (by simpa using h1)
            exact ⟨m, hm, List.all_eq_true.mp h2 m hm⟩
        · rw [h1] at hne; simp at hne
  · cases h

theorem NoLets.letOf_none {e : SmtTerm} (h : NoLets e) : letOf e = none := by
  cases hl : letOf e with
  | none => rfl
  | some mb =>
    obtain ⟨ms, b⟩ := mb
    obtain ⟨m, hm, hv⟩ := letOf_mark hl
    exact absurd hv (Free.not ((letOf_closed argClosed_noLets hl h).1 m hm))

theorem NoLets.assumeOf {e c b : SmtTerm} (h : NoLets e) (hab : Gen.assumeOf e = some (c, b)) :
    NoLets c ∧ NoLets b :=
  assumeOf_closed argClosed_noLets hab h

/-! ## The clauses that a run adds -/

/-- The printed guarded clauses have bodies without marks. -/
def Printed (gs : List (SmtTerm × SmtTerm × Tag)) : Prop := ∀ q ∈ gs, hiddenTag q.2.2 = false → NoLets q.2.1

theorem Printed.nil : Printed [] := fun _ h => by cases h

theorem Printed.append {a b : List (SmtTerm × SmtTerm × Tag)} (ha : Printed a) (hb : Printed b) :
    Printed (a ++ b) := fun q hq hh => by
  rcases List.mem_append.mp hq with hq | hq
  · exact ha q hq hh
  · exact hb q hq hh

theorem Printed.sub {a b : List (SmtTerm × SmtTerm × Tag)} (hb : Printed b) (h : ∀ x ∈ a, x ∈ b) : Printed a :=
  fun q hq hh => hb q (h q hq) hh

theorem printed_replaceCall {c v : SmtTerm} (hv : ∃ s T, v = .UConst s T) {gs : List (SmtTerm × SmtTerm × Tag)}
    (h : Printed gs) : Printed (replaceCall c v gs) := by
  intro q hq hh
  unfold replaceCall at hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  cases hxh : hiddenTag x.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact noLets_replaceT hv 1000 (h x hx hxh)
  · simp [hxh] at hh

/-- The guarded clauses are those of `pre`, then clauses whose printed bodies have no marks. -/
def NInv (pre : List (SmtTerm × SmtTerm × Tag)) (s : St) : Prop :=
  ∃ new, s.clauses.guarded = pre ++ new ∧ Printed new

/-- `m` keeps `NInv pre` and gives what `Q` says. -/
def NOk (pre : List (SmtTerm × SmtTerm × Tag)) {α : Type} (m : G α) (Q : α → Prop) : Prop :=
  ∀ s, NInv pre s → Q (m s).1 ∧ NInv pre (m s).2

section
variable {pre : List (SmtTerm × SmtTerm × Tag)}

theorem NInv.le {s : St} (h : NInv pre s) : pre.length ≤ s.clauses.guarded.length := by
  obtain ⟨new, h1, -⟩ := h; rw [h1]; simp

theorem nok_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : NOk pre (pure a : G α) Q :=
  fun _ hs => ⟨h, hs⟩

theorem nok_bind {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : β → Prop}
    (hm : NOk pre m Q) (hf : ∀ a, Q a → NOk pre (f a) R) : NOk pre (m >>= f) R :=
  fun s hs => hf _ (hm s hs).1 _ (hm s hs).2

theorem nok_mono {α : Type} {m : G α} {Q R : α → Prop} (hm : NOk pre m Q) (h : ∀ a, Q a → R a) :
    NOk pre m R :=
  fun s hs => ⟨h _ (hm s hs).1, (hm s hs).2⟩

theorem nok_modifyC {f : Clauses → Clauses} (hg : ∀ c, (f c).guarded = c.guarded := by intro; rfl) :
    NOk pre (G.modifyC f) (fun _ => True) := by
  intro s hs
  rw [modifyC_run]
  obtain ⟨new, h1, h2⟩ := hs
  exact ⟨trivial, new, (hg _).trans h1, h2⟩

theorem nok_get : NOk pre (get : G St) (NInv pre) := fun _ hs => ⟨hs, hs⟩

theorem nok_fresh {o : Ops} (hO : Hyp o) (pfx : String) (T : SmtType) :
    NOk pre (G.fresh o pfx T) (fun r => ∃ s U, r = .UConst s U) :=
  fun s hs => ⟨hO.freshLeaf s.next pfx T, hs⟩

theorem nok_guarded (b e : SmtTerm) (t : Tag) (he : hiddenTag t = false → NoLets e) :
    NOk pre (G.guarded b e t) (fun _ => True) := by
  intro s hs
  obtain ⟨new, h1, h2⟩ := hs
  refine ⟨trivial, new ++ [(b, e, t)], ?_, h2.append ?_⟩
  · change s.clauses.guarded ++ [(b, e, t)] = _
    rw [h1, List.append_assoc]
  · intro q hq hh
    simp only [List.mem_singleton] at hq; subst hq; exact he hh

theorem nok_hidden (b e : SmtTerm) : NOk pre (G.guarded b e meantTag) (fun _ => True) :=
  nok_guarded b e meantTag fun h => absurd h (by decide)

theorem nok_defn (e : SmtTerm) (t : Tag) : NOk pre (G.defn e t) (fun _ => True) := nok_modifyC

theorem nok_meaning (l r : SmtTerm) : NOk pre (G.meaning l r) (fun _ => True) := by
  unfold G.meaning; split
  · exact nok_pure trivial
  · exact nok_modifyC

theorem nok_outside (e : SmtTerm) : NOk pre (G.outside e) (fun _ => True) := nok_modifyC

theorem nok_noteFailure (f : SmtTerm) : NOk pre (G.noteFailure f) (fun _ => True) := nok_modifyC

theorem nok_quant (p : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (q : SmtTerm) :
    NOk pre (G.quant p pol inst q) (fun _ => True) := nok_modifyC

theorem nok_define (g id c : SmtTerm) (cs role : String) : NOk pre (G.define g id c cs role) (fun _ => True) := by
  unfold G.define
  exact nok_bind nok_modifyC fun _ _ => nok_meaning _ _

theorem nok_failure {o : Ops} (hO : Hyp o) (g c : SmtTerm) (cs : String) (hc : NoLets c) :
    NOk pre (G.failure o g c cs) (fun _ => True) := by
  unfold G.failure
  split
  · exact nok_guarded _ _ _ fun _ => hc
  · refine nok_bind (nok_fresh hO _ _) fun f hf => ?_
    refine nok_bind nok_modifyC fun _ _ => ?_
    refine nok_bind (nok_guarded _ _ _ fun _ => noLets_eq (noLets_of_uconst hf) (noLets_not hc)) fun _ _ => ?_
    refine nok_bind (nok_meaning _ _) fun _ _ => ?_
    exact nok_defn _ _

theorem nok_own {α : Type} {m : G α} {Q : α → Prop} (hm : NOk pre m Q) : NOk pre (G.own m) Q := by
  unfold G.own
  refine nok_bind nok_get fun st hst => ?_
  refine nok_bind (Q := fun _ => True) (fun _ _ => ⟨trivial, hst⟩) fun _ _ => ?_
  exact nok_bind hm fun a ha => nok_bind (Q := fun _ => True) (fun _ hs => ⟨trivial, hs⟩) fun _ _ => nok_pure ha

theorem nok_mapM' {α : Type} {f : α → G SmtTerm} {Q : SmtTerm → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, NOk pre (f a) Q) → NOk pre (l.mapM f) (fun rs => ∀ r ∈ rs, Q r)
  | [], _ => nok_pure (by simp)
  | a :: l, h => by
    rw [List.mapM_cons]
    refine nok_bind (h a (by simp)) fun b hb => ?_
    refine nok_bind (nok_mapM' fun a ha => h a (by simp [ha])) fun bs hbs => nok_pure ?_
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hb
    · exact hbs r hr

theorem nok_letBound {o : Ops} (hO : Hyp o) {p re : SmtTerm} (hre : NoLets re) :
    NOk pre (letBound o p re) (fun b => ∃ s T, b = .UConst s T) := by
  unfold letBound
  split
  · next s T => exact nok_pure ⟨s, T, rfl⟩
  · exact nok_bind (nok_fresh hO _ _) fun lt hlt =>
      nok_bind (nok_guarded _ _ _ fun _ => noLets_eq (noLets_of_uconst hlt) hre) fun _ _ =>
        nok_bind (nok_meaning _ _) fun _ _ => nok_pure hlt

theorem nok_floor {o : Ops} (hO : Hyp o) {e : SmtTerm} (T : SmtType) (he : NoLets e) :
    NOk pre (G.floor o e T) NoLets := by
  unfold G.floor
  refine nok_bind (nok_outside e) fun _ _ => ?_
  split
  · exact nok_pure he
  · exact nok_mono (nok_fresh hO _ _) fun _ h => noLets_of_uconst h

end

/-- The guard of a partial operation without marks has none. -/
def GuardKeeps (o : Ops) : Prop := ∀ e g, o.guard e = some g → NoLets e → NoLets g

section
variable {o : Ops} (hO : Hyp o) (hG : GuardKeeps o)
variable {pre : List (SmtTerm × SmtTerm × Tag)}

include hO hG in
theorem nok_recOp {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hr : ∀ a ∈ argsOf e, NOk pre (r a) NoLets) (hI : ∀ c a b, e ≠ .ite c a b) (he : NoLets e) :
    NOk pre (recOp o r p fs e) NoLets := by
  unfold recOp
  refine nok_bind (Q := NoLets) ?_ fun res hres => ?_
  · unfold mapArgsM
    refine nok_bind (Q := fun as => as.length = (argsOf e).length ∧ ∀ a ∈ as, NoLets a) ?_ fun as has =>
      nok_pure (noLets_withArgsOf hI he has.2 has.1)
    have key : ∀ l : List SmtTerm, (∀ a ∈ l, NOk pre (r a) NoLets) →
        NOk pre (l.mapM r) (fun as => as.length = l.length ∧ ∀ a ∈ as, NoLets a) := by
      intro l
      induction l with
      | nil => intro _; exact nok_pure (by simp)
      | cons a l ih =>
        intro h
        rw [List.mapM_cons]
        refine nok_bind (h a (by simp)) fun b hb => ?_
        refine nok_bind (ih fun a ha => h a (by simp [ha])) fun bs hbs => nok_pure ⟨by simp [hbs.1], fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hb
        · exact hbs.2 x hx
    exact key _ hr
  · split
    · split
      · exact nok_pure hres
      · split
        · next g' hg' =>
          exact nok_bind (nok_failure hO p _ _ (hG _ _ hg' hres)) fun _ _ => nok_pure hres
        · exact nok_pure hres
    · exact nok_pure hres

include hO in
theorem nok_recForall {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm} {p e : SmtTerm} {pol : Option Bool}
    (hr : ∀ p' a pol', NoLets a → NOk pre (r p' a pol') NoLets) (he : NoLets e) :
    NOk pre (recForall o r p e pol) NoLets := by
  unfold recForall
  rw [hO.noLift e]
  dsimp only
  refine nok_bind (nok_mapM' (Q := fun _ => True) fun a ha => by simp at ha) fun _ _ => ?_
  generalize hvb : forallVars e = vb
  obtain ⟨vs, b⟩ := vb
  have hb : NoLets b := by have := free_forallVars _ he; rw [hvb] at this; exact this
  dsimp only
  refine nok_bind (nok_mapM' (Q := NoLets) fun x hx => ?_) fun res hres => nok_pure (noLets_andC hres)
  obtain ⟨c, args⟩ := x
  have hc : NoLets c := forallConjuncts_closed argClosed_noLets (fun _ _ => noLets_imp)
    (fun _ => noLets_andC) hb _ hx
  dsimp only
  split
  · exact hr p c pol hc
  · split
    · exact nok_bind (nok_quant _ _ _ _) fun _ _ => nok_pure (noLets_bool true)
    · exact nok_bind (nok_fresh hO _ _) fun i hi => nok_bind (nok_hidden _ _) fun _ _ =>
        nok_bind (nok_meaning _ _) fun _ _ => nok_bind (nok_quant _ _ _ _) fun _ _ => nok_pure (noLets_of_uconst hi)
    · exact nok_bind (nok_fresh hO _ _) fun i hi => nok_bind (nok_hidden _ _) fun _ _ =>
        nok_bind (nok_meaning _ _) fun _ _ => nok_bind (nok_fresh hO _ _) fun _ _ =>
        nok_bind (nok_defn _ _) fun _ _ => nok_bind (nok_quant _ _ _ _) fun _ _ => nok_bind (nok_quant _ _ _ _) fun _ _ =>
        nok_pure (noLets_of_uconst hi)

/-! ### The merge of the calls of the branches of a conditional -/

theorem noLets_callsOf {gs : List (SmtTerm × SmtTerm × Tag)} (h : Printed gs) :
    ∀ x ∈ callsOf o gs, NoLets x.1 :=
  free_callsOf (isC := fun s => (letVarOf s).isSome = true) h

include hO in
theorem nok_mergedBlocker (mb : List (List SmtTerm × SmtTerm)) (bl : List SmtTerm) :
    NOk pre (G.mergedBlocker o mb bl) (fun _ => True) := by
  unfold G.mergedBlocker
  split
  · exact nok_pure trivial
  · exact nok_bind (nok_fresh hO _ _) fun _ _ => nok_bind (nok_defn _ _) fun _ _ =>
      nok_bind (nok_meaning _ _) fun _ _ => nok_pure trivial

include hO in
theorem nok_mergedArg {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ∀ q a, NoLets a → NOk pre (r q a) NoLets)
    {cond bm ta ea : SmtTerm} (hc : ∃ s T, cond = .UConst s T) (hta : NoLets ta) (hea : NoLets ea) :
    NOk pre (G.mergedArg o r cond bm ta ea) NoLets := by
  obtain ⟨s, T, rfl⟩ := hc
  unfold G.mergedArg
  refine nok_bind (hr bm _ (noLets_ifC (letVarOf_ite_uconst s T) (noLets_uconst s T) hta hea)) fun a ha => ?_
  split
  · exact nok_pure ha
  · split
    · exact nok_pure ha
    · exact nok_bind (nok_fresh hO _ _) fun av hav =>
        nok_bind (nok_guarded _ _ _ fun _ => noLets_eq (noLets_of_uconst hav) ha) fun _ _ =>
        nok_bind (nok_meaning _ _) fun _ _ => nok_pure (noLets_of_uconst hav)

include hO in
theorem nok_mergeLoop {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ q a, NoLets a → ∀ pre, NOk pre (r q a) NoLets) {cond : SmtTerm} (hc : ∃ s T, cond = .UConst s T)
    (ms0 : List (SmtTerm × SmtTerm)) :
    ∀ (k : Nat) (ms : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))) (mb : List (List SmtTerm × SmtTerm))
      (T E : List (SmtTerm × SmtTerm × Tag)),
      (∀ x ∈ ms, NoLets x.1.1 ∧ NoLets x.2.1) → Printed T → Printed E → ∀ pre,
      NOk pre (G.mergeLoop o r cond ms0 k ms mb T E) (fun TE => Printed TE.1 ∧ Printed TE.2)
  | 0, _, _, T, E, _, hT, hE, _ => by unfold G.mergeLoop; exact nok_pure ⟨hT, hE⟩
  | _ + 1, [], _, T, E, _, hT, hE, _ => by unfold G.mergeLoop; exact nok_pure ⟨hT, hE⟩
  | k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E, hms, hT, hE, pre => by
    have htc : NoLets tc := (hms _ List.mem_cons_self).1
    have hec : NoLets ec := (hms _ List.mem_cons_self).2
    unfold G.mergeLoop
    refine nok_bind nok_get fun _ _ => ?_
    dsimp only
    split
    · exact nok_mergeLoop hr hc ms0 k rest mb T E (fun x hx => hms x (List.mem_cons_of_mem _ hx)) hT hE pre
    refine nok_bind (nok_fresh hO _ _) fun v hv => ?_
    refine nok_bind (nok_mergedBlocker hO _ _) fun bmb _ => ?_
    obtain ⟨bm, mb'⟩ := bmb
    dsimp only
    refine nok_bind (nok_mapM' (Q := NoLets) fun x hx => ?_) fun args hargs => ?_
    · obtain ⟨ta, ea⟩ := x
      have hz := List.of_mem_zip hx
      exact nok_mergedArg hO (fun q a ha => hr q a ha pre) hc ((free_spineOf tc htc).2 ta hz.1)
        ((free_spineOf ec hec).2 ea hz.2)
    have hcall := noLets_foldl_apply (free_spineOf tc htc).1 hargs
    refine nok_bind (nok_guarded _ _ _ fun _ => noLets_eq (noLets_of_uconst hv) hcall) fun _ _ => ?_
    refine nok_bind (nok_meaning _ _) fun _ _ => ?_
    refine nok_mergeLoop hr hc ms0 k _ mb' _ _ ?_ (printed_replaceCall hv hT) (printed_replaceCall hv hE) pre
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hms y (List.mem_cons_of_mem _ hy)
    exact ⟨noLets_replaceT hv 1000 this.1, noLets_replaceT hv 1000 this.2⟩

include hO in
/-- **The merge of the calls of the branches adds no mark**, where the clauses of the branches, from the
`k0`-th, are among those that the run added (`pre.length ≤ k0`, `pre.length ≤ k1`): it rewrites them with
fresh constants for the merged calls, and the clauses of the merged arguments are those of `r`. -/
theorem nok_mergeCalls {r : SmtTerm → SmtTerm → G SmtTerm}
    (hr : ∀ q a, NoLets a → ∀ pre, NOk pre (r q a) NoLets) {cond : SmtTerm} (hc : ∃ s T, cond = .UConst s T)
    {k0 k1 : Nat} (hk0 : pre.length ≤ k0) (hk1 : pre.length ≤ k1) :
    NOk pre (G.mergeCalls o r cond k0 k1) (fun _ => True) := by
  unfold G.mergeCalls
  refine nok_bind nok_get fun st hst => ?_
  obtain ⟨new, hgs, hnew⟩ := hst
  have hdrop : ∀ {k : Nat}, pre.length ≤ k → st.clauses.guarded.drop k = new.drop (k - pre.length) := by
    intro k hk
    rw [hgs, List.drop_append, List.drop_eq_nil_of_le hk, List.nil_append]
  have htake : st.clauses.guarded.take k0 = pre ++ new.take (k0 - pre.length) := by
    rw [hgs, List.take_append, List.take_of_length_le hk0]
  dsimp only
  split
  · exact nok_pure trivial
  refine nok_bind (Q := fun _ => True) (fun s _ => ⟨trivial, new.take (k0 - pre.length), ?_,
    hnew.sub fun x hx => List.mem_of_mem_take hx⟩) fun _ _ => ?_
  · rw [modifyC_run]; exact htake
  have hT : Printed ((st.clauses.guarded.drop k0).take (k1 - k0)) :=
    hnew.sub fun x hx => by
      have hx := List.mem_of_mem_take hx
      rw [hdrop hk0] at hx; exact List.mem_of_mem_drop hx
  have hE : Printed (st.clauses.guarded.drop k1) :=
    hnew.sub fun x hx => by rw [hdrop hk1] at hx; exact List.mem_of_mem_drop hx
  refine nok_bind (nok_mergeLoop hO hr hc _ _ _ [] _ _ (fun x hx => ⟨noLets_callsOf hT _ (mem_toMerge hx).1,
    noLets_callsOf hE _ (mem_toMerge hx).2⟩) hT hE pre) fun TE hTE => ?_
  obtain ⟨T', E'⟩ := TE
  obtain ⟨hT', hE'⟩ := hTE
  intro s hs
  obtain ⟨new2, h2, hn2⟩ := hs
  refine ⟨trivial, new.take (k0 - pre.length) ++ T' ++ E' ++ new2.drop (k0 - pre.length), ?_,
    (((hnew.sub fun x hx => List.mem_of_mem_take hx).append hT').append hE').append
      (hn2.sub fun x hx => List.mem_of_mem_drop hx)⟩
  rw [modifyC_run]
  change st.clauses.guarded.take k0 ++ T' ++ E' ++ s.clauses.guarded.drop k0 = _
  rw [htake, h2, List.drop_append, List.drop_eq_nil_of_le hk0, List.nil_append]
  simp only [List.append_assoc]

/-! ### The generator -/

set_option linter.unusedTactic false in
include hO hG in
/-- **The generator adds no lets**: on terms without marks, what each case makes has none, and so have
the bodies of the printed clauses that it adds after those of `pre`. `recLets` is given the values of
its marks and a body without marks (a body of a let whose marks are all gone). -/
theorem gen_noLets : ∀ n : Nat,
    (∀ p fs e pol, NoLets e → ∀ pre, NOk pre (rec o n p fs e pol) NoLets) ∧
    (∀ p fs ms b pol, (∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → NoLets v) → NoLets b →
      ∀ pre, NOk pre (recLets o n p fs ms b pol) NoLets) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, NoLets x) → ∀ pre, NOk pre (recAnd o n p fs ps pol) NoLets) ∧
    (∀ r p fs xs pol, NoLets r → (∀ x ∈ xs, NoLets x) → ∀ pre, NOk pre (andChain o n r p fs xs pol) NoLets) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, NoLets x) → ∀ pre, NOk pre (recOr o n p fs ps pol) NoLets) ∧
    (∀ r p fs xs pol, NoLets r → (∀ x ∈ xs, NoLets x) → ∀ pre, NOk pre (orChain o n r p fs xs pol) NoLets)
  | 0 => by
    refine ⟨fun p fs e pol he pre => ?_, fun p fs ms b pol _ hb pre => ?_, fun p fs ps pol hps pre => ?_,
      fun r p fs xs pol hr hxs pre => ?_, fun p fs ps pol hps pre => ?_, fun r p fs xs pol hr hxs pre => ?_⟩
    · rw [rec]; exact nok_floor hO _ he
    · rw [recLets]; exact nok_floor hO _ hb
    · rw [recAnd]; exact nok_floor hO _ (noLets_andOf hps)
    · rw [andChain]
      exact nok_bind (nok_floor hO _ (noLets_andOf hxs)) fun v hv =>
        nok_bind (nok_guarded _ _ _ fun _ => noLets_eq hr hv) fun _ _ => nok_pure hv
    · rw [recOr]; exact nok_floor hO _ (noLets_orOf hps)
    · rw [orChain]
      exact nok_bind (nok_floor hO _ (noLets_orOf hxs)) fun v hv =>
        nok_bind (nok_guarded _ _ _ fun _ => noLets_eq hr hv) fun _ _ => nok_pure hv
  | n + 1 => by
    obtain ⟨hrec, hlets, hand, hachain, hor, hochain⟩ := gen_noLets n
    refine ⟨fun p fs e pol he pre => ?_, fun p fs ms b pol hms hb pre => ?_, fun p fs ps pol hps pre => ?_,
      fun r p fs xs pol hr hxs pre => ?_, fun p fs ps pol hps pre => ?_, fun r p fs xs pol hr hxs pre => ?_⟩
    · unfold rec
      by_cases hs : o.special e = true
      · simp only [hs, ↓reduceIte]; exact nok_bind (nok_outside e) fun _ _ => nok_pure he
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        obtain ⟨hc, hb⟩ := he.assumeOf hab
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]; exact nok_bind (nok_outside e) fun _ _ => nok_pure he
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · exact nok_bind (nok_fresh hO _ _) fun f _ =>
              nok_bind (nok_hidden _ _) fun _ _ => nok_bind (nok_meaning _ _) fun _ _ =>
              nok_bind (nok_noteFailure _) fun _ _ => nok_bind (nok_defn _ _) fun _ _ =>
              nok_bind (nok_fresh hO _ _) fun h _ =>
              nok_bind (nok_define _ _ _ _ _) fun _ _ =>
              nok_bind (hrec h fs c _ hc pre) fun c'' hc'' => nok_bind (nok_guarded _ _ _ fun _ => hc'') fun _ _ =>
              hrec p fs b pol hb pre
          · split
            · exact nok_bind (hrec p fs c _ hc pre) fun c' hc' =>
                nok_bind (nok_failure hO p c' _ hc') fun _ _ => hrec p fs b pol hb pre
            · exact nok_bind (nok_fresh hO _ _) fun f _ =>
                nok_bind (nok_hidden _ _) fun _ _ => nok_bind (nok_meaning _ _) fun _ _ =>
                nok_bind (nok_noteFailure _) fun _ _ => nok_bind (nok_defn _ _) fun _ _ =>
                nok_bind (nok_fresh hO _ _) fun h _ => nok_bind (nok_fresh hO _ _) fun fl _ =>
                nok_bind (nok_define _ _ _ _ _) fun _ _ =>
                nok_bind (nok_define _ _ _ _ _) fun _ _ =>
                nok_bind (hrec h fs c _ hc pre) fun c'' hc'' => nok_bind (nok_guarded _ _ _ fun _ => hc'') fun _ _ =>
                nok_bind (hrec fl fs c _ hc pre) fun e' he' =>
                nok_bind (nok_guarded _ _ _ fun _ => noLets_not he') fun _ _ =>
                hrec p fs b pol hb pre
      | none =>
      dsimp only
      rw [he.letOf_none]
      dsimp only
      have hq := hO.noQuotEq e
      have hqa := hO.noQuotArg e
      have hcl := hO.noClass e
      have hk := hO.noInv e
      cases e
      case «forall» x T b' =>
        exact nok_recForall hO (fun p' a pol' ha => hrec p' fs a pol' ha pre) he
      all_goals try dsimp only
      all_goals try simp only [hq, hqa, hcl, hk, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      all_goals first
        | exact nok_recOp hO hG (fun a ha => hrec p fs a none (he.arg ha) pre) (fun _ _ _ h => by cases h) he
        | skip
      case not x =>
        exact nok_bind (hrec p fs x _ (he.arg (by simp [argsOf])) pre) fun x' hx' => nok_pure (noLets_not hx')
      case imp l r =>
        have hl : NoLets l := he.arg (by simp [argsOf])
        have hr : NoLets r := he.arg (by simp [argsOf])
        split
        · exact hor p fs _ pol (noLets_pair (noLets_not hl) hr) pre
        · exact nok_bind (hrec p fs l none hl pre) fun l' hl' => nok_bind (hrec p fs r none hr pre) fun r' hr' =>
            nok_pure (noLets_impliesC 1000 hl' hr')
      case and x y => exact hand p fs _ pol (free_andParts he) pre
      case or x y => exact hor p fs _ pol (free_orParts he) pre
      case ite c t el =>
        have hc : NoLets c := he.arg (by simp [argsOf])
        have ht : NoLets t := he.arg (by simp [argsOf])
        have hel : NoLets el := he.arg (by simp [argsOf])
        split
        · exact nok_pure he
        · refine nok_bind (nok_fresh hO _ _) fun b1 hb1 => nok_bind (nok_fresh hO _ _) fun b2 _ =>
            nok_bind (nok_fresh hO _ _) fun r hr => ?_
          refine nok_bind (hrec p fs c none hc pre) fun c' hc' => ?_
          refine nok_bind (nok_define _ _ _ _ _) fun _ _ => ?_
          refine nok_bind (nok_define _ _ _ _ _) fun _ _ => ?_
          refine nok_bind nok_get fun _ h0 => ?_
          refine nok_bind (nok_own (hrec b1 _ t pol ht pre)) fun t' ht' => ?_
          refine nok_bind (nok_guarded _ _ _ fun _ => noLets_eq (noLets_of_uconst hr) ht') fun _ _ => ?_
          refine nok_bind nok_get fun _ h1 => ?_
          refine nok_bind (nok_own (hrec b2 _ el pol hel pre)) fun el' hel' => ?_
          refine nok_bind (nok_guarded _ _ _ fun _ => noLets_eq (noLets_of_uconst hr) hel') fun _ _ => ?_
          refine nok_bind (nok_mergeCalls hO (fun q a ha pre => hrec q [] a none ha pre) hb1 h0.le h1.le)
            fun _ _ => ?_
          exact nok_bind (nok_meaning _ _) fun _ _ => nok_pure (noLets_of_uconst hr)
    · cases ms with
      | nil => rw [recLets]; exact hrec p fs b pol hb pre
      | cons m ms =>
        rw [recLets]
        split
        · exact hlets p fs ms b pol (fun m' h => hms m' (by simp [h])) hb pre
        · next x v hv =>
          have hvf : NoLets v := hms m (by simp) x v hv
          refine nok_bind (hrec p fs v none hvf pre) fun re hre => ?_
          refine nok_bind (nok_letBound hO hre) fun bound hbound => ?_
          exact hlets p fs ms _ pol (fun m' h => hms m' (by simp [h])) (noLets_replaceT hbound 1000 hb) pre
    · rw [recAnd]
      have hg : ∀ x ∈ (simpleGroups o fs ps conjunctsF).map andC, NoLets x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact noLets_andC fun y hy => hps y (mem_simpleGroups hg hy)
      split
      · next x hx => exact nok_pure (hg x (by rw [hx]; simp))
      · exact nok_bind (nok_fresh hO _ _) fun r hr =>
          nok_bind (hachain r p fs _ pol (noLets_of_uconst hr) hg pre) fun _ _ => nok_bind (nok_meaning _ _) fun _ _ =>
            nok_pure (noLets_of_uconst hr)
    · cases xs with
      | nil =>
        rw [andChain]
        exact nok_bind (nok_guarded _ _ _ fun _ => noLets_eq hr (noLets_bool true)) fun _ _ => nok_pure (noLets_bool true)
      | cons x xs =>
        cases xs with
        | nil =>
          rw [andChain]
          exact nok_bind (hrec p fs x pol (hxs x (by simp)) pre) fun x' hx' =>
            nok_bind (nok_guarded _ _ _ fun _ => noLets_eq hr hx') fun _ _ => nok_pure hx'
        | cons y ys =>
          rw [andChain]
          rotate_left
          · simp
          refine nok_bind (hrec p fs x _ (hxs x (by simp)) pre) fun x' hx' => ?_
          refine nok_bind (nok_fresh hO _ _) fun b hb => ?_
          refine nok_bind (nok_define _ _ _ _ _) fun _ _ => ?_
          refine nok_bind (nok_guarded _ _ _ fun _ =>
            noLets_impliesC 1000 (noLets_notC (noLets_of_uconst hb)) (noLets_notC hr)) fun _ _ => ?_
          exact nok_bind (hachain r b _ (y :: ys) pol hr (fun z hz => hxs z (by simp_all)) pre) fun rest hrest =>
            nok_pure (noLets_and hx' hrest)
    · rw [recOr]
      have hg : ∀ x ∈ (simpleGroups o fs ps negatedF).map orC, NoLets x := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
        exact noLets_orC fun y hy => hps y (mem_simpleGroups hg hy)
      split
      · next x hx => exact nok_pure (hg x (by rw [hx]; simp))
      · exact nok_bind (nok_fresh hO _ _) fun r hr =>
          nok_bind (hochain r p fs _ pol (noLets_of_uconst hr) hg pre) fun _ _ => nok_bind (nok_meaning _ _) fun _ _ =>
            nok_pure (noLets_of_uconst hr)
    · cases xs with
      | nil =>
        rw [orChain]
        exact nok_bind (nok_guarded _ _ _ fun _ => noLets_eq hr (noLets_bool false)) fun _ _ => nok_pure (noLets_bool false)
      | cons x xs =>
        cases xs with
        | nil =>
          rw [orChain]
          exact nok_bind (hrec p fs x pol (hxs x (by simp)) pre) fun x' hx' =>
            nok_bind (nok_guarded _ _ _ fun _ => noLets_eq hr hx') fun _ _ => nok_pure hx'
        | cons y ys =>
          rw [orChain]
          rotate_left
          · simp
          refine nok_bind (hrec p fs x _ (hxs x (by simp)) pre) fun x' hx' => ?_
          refine nok_bind (nok_fresh hO _ _) fun b hb => ?_
          refine nok_bind (nok_define _ _ _ _ _) fun _ _ => ?_
          refine nok_bind (nok_guarded _ _ _ fun _ =>
            noLets_impliesC 1000 (noLets_notC (noLets_of_uconst hb)) hr) fun _ _ => ?_
          exact nok_bind (hochain r b _ (y :: ys) pol hr (fun z hz => hxs z (by simp_all)) pre) fun rest hrest =>
            nok_pure (noLets_or hx' hrest)

end

/-! ## From any state -/

/-- From any state, `m` gives what `Q` says, keeps the guarded clauses as a prefix, and the printed clauses
that it adds after them have no marks. -/
def AddsNoLets {α : Type} (m : G α) (Q : α → Prop) : Prop :=
  ∀ s, Q (m s).1 ∧ s.clauses.guarded <+: (m s).2.clauses.guarded ∧
    Printed ((m s).2.clauses.guarded.drop s.clauses.guarded.length)

theorem adds_of_nok {α : Type} {m : G α} {Q : α → Prop} (h : ∀ pre, NOk pre m Q) : AddsNoLets m Q := by
  intro s
  obtain ⟨hq, new, h1, h2⟩ := h s.clauses.guarded s ⟨[], by simp, Printed.nil⟩
  refine ⟨hq, ⟨new, h1.symm⟩, ?_⟩
  rw [h1, List.drop_left]
  exact h2

/-- **The generator adds no lets**, from any state: `gen_noLets` in the form of `AddsNoLets`. -/
theorem gen_adds {o : Ops} (hO : Hyp o) (hG : GuardKeeps o) (n : Nat) :
    (∀ p fs e pol, NoLets e → AddsNoLets (rec o n p fs e pol) NoLets) ∧
    (∀ p fs ms b pol, (∀ m ∈ ms, ∀ x v, letVarOf m = some (x, v) → NoLets v) → NoLets b →
      AddsNoLets (recLets o n p fs ms b pol) NoLets) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, NoLets x) → AddsNoLets (recAnd o n p fs ps pol) NoLets) ∧
    (∀ r p fs xs pol, NoLets r → (∀ x ∈ xs, NoLets x) → AddsNoLets (andChain o n r p fs xs pol) NoLets) ∧
    (∀ p fs ps pol, (∀ x ∈ ps, NoLets x) → AddsNoLets (recOr o n p fs ps pol) NoLets) ∧
    (∀ r p fs xs pol, NoLets r → (∀ x ∈ xs, NoLets x) → AddsNoLets (orChain o n r p fs xs pol) NoLets) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := gen_noLets hO hG n
  exact ⟨fun p fs e pol he => adds_of_nok (h1 p fs e pol he),
    fun p fs ms b pol hms hb => adds_of_nok (h2 p fs ms b pol hms hb),
    fun p fs ps pol hps => adds_of_nok (h3 p fs ps pol hps),
    fun r p fs xs pol hr hxs => adds_of_nok (h4 r p fs xs pol hr hxs),
    fun p fs ps pol hps => adds_of_nok (h5 p fs ps pol hps),
    fun r p fs xs pol hr hxs => adds_of_nok (h6 r p fs xs pol hr hxs)⟩

end Inox.Rules.Coverage.Gen
