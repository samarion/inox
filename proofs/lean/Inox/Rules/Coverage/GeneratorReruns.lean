/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach
public import Inox.Rules.Coverage.GeneratorRecCalls

@[expose] public section

/-!
# The calls of a merged argument rerun the calls of the branch that their guard takes

`mergedArg` runs `rec` on the conditional `ifC b1 ta ea` of the arguments `ta`, `ea` of two calls of the
branches of a conditional on the blocker `b1`, under the merged blocker `q`. Each call of the printed clauses
and of the conditions of the paths that the run adds, and of its result, reruns a call of `ta` or `ea` of the
branch that its guard takes (`RerunAt`): this is `ArgRun` of GeneratorReach, for every fuel.

The proof follows the run with an invariant on the clauses that it adds (`CS`): their guards go through the
guard of the run (`Desc`), their calls rerun calls of the branch that their guard takes. The guard of a run only goes down the paths (and the merged blockers) that the run
adds, where what reruns under a guard reruns under those below it (`RerunAt.desc`). The merges of the calls
of the branches of a conditional inside the run use `ArgRun` of the fuel below (`ArgRunS`), whose reruns of
the calls of the inner merged argument rerun, through the inner merged blocker, the calls of the branches of
the inner conditional, which rerun those of `ta`, `ea` (`MergeCtxR.rerunAt`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Sites

/-! ## What the program must be -/

/-- What the proof needs of the program: `Hyp`, and conditionals, conjunctions and disjunctions that aren't
special. -/
structure CallHyp (o : Ops) : Prop extends Hyp o where
  specialIte : ∀ c x y, o.special (.ite c x y) = false
  specialOr : ∀ x y, o.special (.or x y) = false
  specialAnd : ∀ x y, o.special (.and x y) = false

/-! ## The calls of a term -/

section
variable {o : Ops} {P Q : SmtTerm → Prop}

/-- Each call of `t` is one that `P` says. -/
def Cl (o : Ops) (P : SmtTerm → Prop) (t : SmtTerm) : Prop := ∀ fi, CallIn o t fi → P fi

theorem Cl.weaken {t : SmtTerm} (h : Cl o P t) (hPQ : ∀ f, P f → Q f) : Cl o Q t := fun fi hfi => hPQ fi (h fi hfi)

theorem cl_of_calls {t : SmtTerm} {us : List SmtTerm} (h : ∀ f, CallIn o t f → ∃ u ∈ us, CallIn o u f)
    (hu : ∀ u ∈ us, Cl o P u) : Cl o P t := fun fi hfi => by
  obtain ⟨u, hu', h'⟩ := h fi hfi
  exact hu u hu' fi h'

theorem cl_of_sub {t u : SmtTerm} (h : ∀ f, CallIn o t f → CallIn o u f) (hu : Cl o P u) : Cl o P t :=
  fun fi hfi => hu fi (h fi hfi)

theorem cl_of_noCall {t : SmtTerm} (h : NoCall o t) : Cl o P t := fun fi hfi => (h fi hfi).elim

end

/-! ## Subterms -/

/-- `u` is `t` or in an argument of it. -/
inductive SubT : SmtTerm → SmtTerm → Prop
  | refl (t : SmtTerm) : SubT t t
  | arg {t a u : SmtTerm} : a ∈ argsOf t → SubT a u → SubT t u

section
variable {o : Ops}

theorem SubT.trans {t u w : SmtTerm} (h : SubT t u) (h' : SubT u w) : SubT t w := by
  induction h with
  | refl => exact h'
  | arg ha _ ih => exact .arg ha (ih h')

theorem SubT.callIn {t u s : SmtTerm} (h : SubT t u) (hs : CallIn o u s) : CallIn o t s := by
  induction h with
  | refl => exact hs
  | arg ha _ ih => exact .arg ha (ih hs)

theorem SubT.free {P : SmtTerm → Prop} {t u : SmtTerm} (h : SubT t u) (ht : Free P t) : Free P u := by
  induction h with
  | refl => exact ht
  | arg ha _ ih => exact ih (ht.arg ha)

theorem SubT.cl {P : SmtTerm → Prop} {t u : SmtTerm} (h : SubT t u) (ht : Cl o P t) : Cl o P u :=
  cl_of_sub (fun _ hs => h.callIn hs) ht

theorem subT_arg {t a : SmtTerm} (ha : a ∈ argsOf t) : SubT t a := .arg ha (.refl a)

theorem argClosed_subT (e : SmtTerm) : ArgClosed (SubT e) := fun h ha => h.trans (subT_arg ha)

theorem subT_spineOf (t : SmtTerm) : SubT t (spineOf t).1 ∧ ∀ a ∈ (spineOf t).2, SubT t a := by
  cases t
  case Apply f a =>
    obtain ⟨h1, h2⟩ := subT_spineOf f
    have hf : SubT (.Apply f a) f := subT_arg (by simp [argsOf])
    refine ⟨by simpa [spineOf] using hf.trans h1, fun x hx => ?_⟩
    simp only [spineOf, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hf.trans (h2 x hx)
    · exact subT_arg (by simp [argsOf])
  all_goals exact ⟨by simpa [spineOf] using SubT.refl _, by simp [spineOf]⟩
termination_by sizeOf t

theorem subT_fnCalls : ∀ (n : Nat) {t c : SmtTerm}, c ∈ fnCalls o n t → SubT t c
  | 0, _, _, hc => by simp [fnCalls] at hc
  | n + 1, t, c, hc => by
    unfold fnCalls at hc
    split at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact .refl _
      · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
        exact ((subT_spineOf t).2 a ha).trans (subT_fnCalls n hc)
    · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
      exact (subT_arg ha).trans (subT_fnCalls n hc)

end

/-! ## The calls and the lets of the terms that the generator builds -/

section
variable {o : Ops} (hO : CallHyp o)
include hO

theorem CallHyp.noCall_fresh (n : Nat) (pfx : String) (T : SmtType) : NoCall o (o.fresh n pfx T) :=
  fun _ hs => hO.callIn_fresh hs

theorem CallHyp.noCall_uconst (c : native_String) (T : SmtType) : NoCall o (.UConst c T) := fun _ hs => by
  cases hs with
  | here hc => rw [hO.not_call (by intro _ _ h; cases h)] at hc; cases hc
  | arg ha _ => simp [argsOf] at ha
  | body hb _ => simp [bodiesOf] at hb

theorem CallHyp.noCall_bool (b : Bool) : NoCall o (.Boolean b) := fun _ hs => hO.callIn_bool hs

variable {P : SmtTerm → Prop}

theorem CallHyp.cl_args {t : SmtTerm} (h : ∀ f a, t ≠ .Apply f a) (hb : bodiesOf t = [])
    (ha : ∀ a ∈ argsOf t, Cl o P a) : Cl o P t :=
  cl_of_calls (fun _ hs => hO.callIn_args h hs hb) ha

theorem CallHyp.cl_not {x : SmtTerm} (hx : Cl o P x) : Cl o P (.not x) :=
  hO.cl_args (by intro _ _ h; cases h) rfl (by simpa [argsOf] using hx)

theorem CallHyp.cl_eq {x y : SmtTerm} (hx : Cl o P x) (hy : Cl o P y) : Cl o P (.eq x y) :=
  hO.cl_args (by intro _ _ h; cases h) rfl (by simp [argsOf, hx, hy])

theorem CallHyp.cl_and {x y : SmtTerm} (hx : Cl o P x) (hy : Cl o P y) : Cl o P (.and x y) :=
  hO.cl_args (by intro _ _ h; cases h) rfl (by simp [argsOf, hx, hy])

theorem CallHyp.cl_or {x y : SmtTerm} (hx : Cl o P x) (hy : Cl o P y) : Cl o P (.or x y) :=
  hO.cl_args (by intro _ _ h; cases h) rfl (by simp [argsOf, hx, hy])

theorem CallHyp.cl_ite {c x y : SmtTerm} (hc : Cl o P c) (hx : Cl o P x) (hy : Cl o P y) : Cl o P (.ite c x y) :=
  hO.cl_args (by intro _ _ h; cases h) rfl (by simp [argsOf, hc, hx, hy])

theorem CallHyp.cl_bool (b : Bool) : Cl o P (.Boolean b) := cl_of_noCall (hO.noCall_bool b)

theorem CallHyp.cl_fresh (n : Nat) (pfx : String) (T : SmtType) : Cl o P (o.fresh n pfx T) :=
  cl_of_noCall (hO.noCall_fresh n pfx T)

theorem CallHyp.cl_uconst (c : native_String) (T : SmtType) : Cl o P (.UConst c T) :=
  cl_of_noCall (hO.noCall_uconst c T)

theorem CallHyp.cl_andC {es : List SmtTerm} (h : ∀ e ∈ es, Cl o P e) : Cl o P (andC es) :=
  cl_of_calls (fun _ hs => hO.callIn_andC hs) h

theorem CallHyp.cl_orC {es : List SmtTerm} (h : ∀ e ∈ es, Cl o P e) : Cl o P (orC es) :=
  cl_of_calls (fun _ hs => hO.callIn_orC hs) h

theorem CallHyp.cl_notC {e : SmtTerm} (h : Cl o P e) : Cl o P (notC e) :=
  cl_of_sub (fun _ hs => hO.callIn_notC hs) h

theorem CallHyp.cl_impliesC (n : Nat) {l r : SmtTerm} (hl : Cl o P l) (hr : Cl o P r) : Cl o P (impliesC n l r) :=
  cl_of_calls (us := [l, r]) (fun _ hs => by
    rcases hO.callIn_impliesC n hs with h' | h'
    · exact ⟨l, by simp, h'⟩
    · exact ⟨r, by simp, h'⟩) (by simp [hl, hr])

theorem CallHyp.cl_andOf {xs : List SmtTerm} (h : ∀ x ∈ xs, Cl o P x) : Cl o P (andOf xs) := by
  unfold andOf; split
  · exact hO.cl_bool true
  · exact cl_of_calls (fun _ hs => hO.callIn_foldr_and hs) h

theorem CallHyp.cl_orOf {xs : List SmtTerm} (h : ∀ x ∈ xs, Cl o P x) : Cl o P (orOf xs) := by
  unfold orOf; split
  · exact hO.cl_bool false
  · exact cl_of_calls (fun _ hs => hO.callIn_foldr_or hs) h

theorem CallHyp.cl_ifC {c x y : SmtTerm} (hc : Cl o P c) (hx : Cl o P x) (hy : Cl o P y) : Cl o P (ifC c x y) := by
  unfold ifC
  split
  · exact hx
  · split
    all_goals first
      | exact hc
      | exact hO.cl_notC hc
      | exact hO.cl_orC (by simp [hc, hx, hy, hO.cl_notC hc])
      | exact hO.cl_andC (by simp [hc, hx, hy, hO.cl_notC hc])
      | (split
         · exact hx
         · split
           · exact hy
           · exact hO.cl_ite hc hx hy)

end

/-! ## Reruns under a guard, and under the guards below it -/

/-- A merged argument: the conditional `ifC b1 ta ea` of the arguments `ta`, `ea` of two calls of the branches
of the conditional on the blocker `b1`, under the merged blocker `q`. -/
structure MA where
  q : SmtTerm
  b1 : SmtTerm
  ta : SmtTerm
  ea : SmtTerm

/-- Each call of `t`, under the guard `g`, reruns a call of the branch of `D` that `g` takes. -/
abbrev Kn (o : Ops) (D : MA) (c : Clauses) (g t : SmtTerm) : Prop := Cl o (RerunAt o c D.q D.b1 D.ta D.ea g) t

/-- `g` is below `p`: it is `p`, or the blocker of a path that continues one below `p`, or a merged blocker
each of whose blockers is below `p`. -/
abbrev Desc (c : Clauses) (p g : SmtTerm) : Prop := Gen.Through c.paths c.defs p g

section
variable {o : Ops} {D : MA}

theorem kn_iff_reruns {c : Clauses} {g t : SmtTerm} : Kn o D c g t ↔ Reruns o c D.q g D.b1 D.ta D.ea t := Iff.rfl

theorem Desc.mono {c c' : Clauses} (hc : CSub c c') {p g : SmtTerm} (h : Desc c p g) : Desc c' p g :=
  Gen.Through.mono h (fun x hx => hc.paths x hx) hc.defs

theorem Desc.trans {c : Clauses} {p q g : SmtTerm} (h : Desc c p q) (h' : Desc c q g) : Desc c p g :=
  Gen.Through.trans h' h

theorem through_desc {c : Clauses} {x g g' : SmtTerm} (h : Sites.Through c x g) (hd : Desc c g g') :
    Sites.Through c x g' := by
  induction hd with
  | here => exact h
  | path hr _ ih => exact .row hr ih
  | merged hd _ ih => exact .merge hd ih

theorem Sites.Side.desc {c : Clauses} {g g' b1 : SmtTerm} {u : Bool} (h : Side c g b1 u) (hd : Desc c g g') :
    Side c g' b1 u := by
  cases h with
  | pos h => exact .pos (through_desc h hd)
  | neg h1 h2 h => exact .neg h1 h2 (through_desc h hd)
  | negc h1 h => exact .negc h1 (through_desc h hd)
  | posp h1 hx h => exact .posp h1 hx (through_desc h hd)
  | negp h1 hx h => exact .negp h1 hx (through_desc h hd)

theorem Sites.Excl.desc {c : Clauses} {g g' b : SmtTerm} (h : Excl c g b) (hd : Desc c g g') : Excl c g' b := by
  obtain ⟨b1, h⟩ := h
  exact ⟨b1, h.imp (fun h => ⟨h.1.desc hd, h.2⟩) fun h => ⟨h.1.desc hd, h.2⟩⟩

theorem Sites.Taken.desc {c : Clauses} {g g' b1 ta ea fi₀ : SmtTerm} (h : Taken o c g b1 ta ea fi₀) (hd : Desc c g g') :
    Taken o c g' b1 ta ea fi₀ :=
  h.imp (fun h => ⟨h.1, h.2.imp id (·.desc hd)⟩) fun h => ⟨h.1, h.2.imp id (·.desc hd)⟩

theorem Sites.Picks.desc {c : Clauses} {g g' x t : SmtTerm} (h : Picks o c g x t) (hd : Desc c g g') : Picks o c g' x t := by
  induction h with
  | refl => exact .refl
  | args hl _ ih => exact .args hl fun i a b ha hb => ih i a b ha hb
  | mean hm _ ih => exact .mean hm ih
  | ite hs _ ih => exact .ite (hs.desc hd) ih
  | rerun h => exact .rerun h
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem Sites.RerunAt.desc {c : Clauses} {q b1 ta ea g fi : SmtTerm} (h : RerunAt o c q b1 ta ea g fi) :
    ∀ {g'}, Desc c g g' → RerunAt o c q b1 ta ea g' fi := by
  induction h with
  | taken hp hk => exact fun hd => .taken hp (Sites.Taken.desc hk hd)
  | pick _ hp ih => exact fun hd => .pick (ih hd) (hp.desc hd)
  | merge f hd hg hq hp hr _ =>
    exact fun hd' => .merge f hd (through_desc hg hd') (fun b hb he => hq b hb fun hx => he (hx.desc hd'))
      (fun b hb he => hp b hb fun hx => he (hx.desc hd')) fun b hb he => hr b hb fun hx => he (hx.desc hd')

theorem Kn.desc {c : Clauses} {g g' t : SmtTerm} (h : Kn o D c g t) (hd : Desc c g g') : Kn o D c g' t :=
  fun fi hfi => (h fi hfi).desc hd

theorem Kn.mono {c c' : Clauses} (hc : CSub c c') {g t : SmtTerm} (h : Kn o D c g t) : Kn o D c' g t :=
  fun fi hfi => (h fi hfi).mono hc

end

/-! ## Runs whose clauses rerun the calls of the branches

A run on the path `p`, below the merged blocker `D.q`: each printed clause and path condition that it adds is
under a guard below `p`, and its calls rerun calls of the branch of `D` that its guard takes. -/

/-- From `s` to `s'`, on the path `p`: the state grows, and the printed clauses and paths added are under guards
below `p`, with their calls rerun under their guards; the paths added define blockers. -/
structure CS (o : Ops) (D : MA) (p : SmtTerm) (s s' : St) : Prop where
  grow : Grow s s'
  means : s.clauses.meanings <+: s'.clauses.meanings
  cls : ∀ x ∈ s'.clauses.guarded.drop s.clauses.guarded.length, hiddenTag x.2.2 = false →
    Thr s' p x.1 ∧ Kn o D s'.clauses x.1 x.2.1
  pth : ∀ y ∈ s'.clauses.paths.drop s.clauses.paths.length,
    Blk o y.1 ∧ Thr s' p y.2.1 ∧ Kn o D s'.clauses y.2.1 y.2.2.1

/-- What the terms that `K` says being known under `p` gives, where the blockers that `A` says are below `p`. -/
def Der (o : Ops) (D : MA) (p : SmtTerm) (A K : SmtTerm → Prop) (t : SmtTerm) : Prop :=
  ∀ c : Clauses, (∀ g, A g → Desc c p g) → (∀ u, K u → Kn o D c p u) → Kn o D c p t

/-- Every run of `m` on the path `p` below `D.q`, from a state where the blockers that `A` says are below `p` and
the terms that `K` says are known under `p`, keeps `CS`, gives a result that `Q` says, and knows under `p` the
terms that `R` says of the result. -/
def CK (o : Ops) (D : MA) (p : SmtTerm) (A K : SmtTerm → Prop) {α : Type} (m : G α) (Q : α → Prop)
    (R : α → SmtTerm → Prop) : Prop :=
  ∀ s, Thr s D.q p → (∀ g, A g → Thr s p g) → (∀ u, K u → Kn o D s.clauses p u) →
    CS o D p s (m s).2 ∧ Q (m s).1 ∧ ∀ t, R (m s).1 t → Kn o D (m s).2.clauses p t

section
variable {o : Ops} {D : MA} {p : SmtTerm} {A A' K K' : SmtTerm → Prop}

theorem Grow.csub {s s' : St} (h : Grow s s') (hm : s.clauses.meanings <+: s'.clauses.meanings) :
    CSub s.clauses s'.clauses :=
  ⟨fun _ hx => h.paths.subset hx, fun _ hx => h.defs.subset hx, fun _ hx => hm.subset hx⟩

theorem CS.csub {s s' : St} (h : CS o D p s s') : CSub s.clauses s'.clauses := h.grow.csub h.means

theorem CS.kn {s s' : St} {g t : SmtTerm} (h : CS o D p s s') (ht : Kn o D s.clauses g t) : Kn o D s'.clauses g t :=
  ht.mono h.csub

theorem CS.thr {s s' : St} {x g : SmtTerm} (h : CS o D p s s') (ht : Thr s x g) : Thr s' x g := ht.mono h.grow

theorem CS.refl (s : St) : CS o D p s s :=
  ⟨Grow.refl s, List.prefix_refl _, fun _ hx => (nmem_drop_len hx).elim, fun _ hx => (nmem_drop_len hx).elim⟩

theorem mem_drop_append_len {α : Type} {l t : List α} {n : Nat} {x : α} (hn : n ≤ l.length)
    (hx : x ∈ (l ++ t).drop n) : x ∈ l.drop n ∨ x ∈ (l ++ t).drop l.length := by
  rw [List.drop_append_of_le_length hn] at hx
  rcases List.mem_append.mp hx with h | h
  · exact .inl h
  · exact .inr (by rw [List.drop_left]; exact h)

theorem CS.trans {s1 s2 s3 : St} (h : CS o D p s1 s2) (h' : CS o D p s2 s3) : CS o D p s1 s3 := by
  refine ⟨h.grow.trans h'.grow, h.means.trans h'.means, fun x hx hh => ?_, fun y hy => ?_⟩
  · obtain ⟨t, ht⟩ := h'.grow.guarded
    rw [← ht] at hx
    rcases mem_drop_append_len h.grow.guarded.length_le hx with hx | hx
    · obtain ⟨h1, h2⟩ := h.cls x hx hh; exact ⟨h'.thr h1, h'.kn h2⟩
    · rw [ht] at hx; exact h'.cls x hx hh
  · obtain ⟨t, ht⟩ := h'.grow.paths
    rw [← ht] at hy
    rcases mem_drop_append_len h.grow.paths.length_le hy with hy | hy
    · obtain ⟨h1, h2, h3⟩ := h.pth y hy; exact ⟨h1, h'.thr h2, h'.kn h3⟩
    · rw [ht] at hy; exact h'.pth y hy

/-- A run on a path `p'` below `p` is one on `p`. -/
theorem CS.lift {p' : SmtTerm} {s s' : St} (h : CS o D p' s s') (hp : Thr s p p') : CS o D p s s' :=
  ⟨h.grow, h.means, fun x hx hh => ⟨(h.cls x hx hh).1.trans (h.thr hp), (h.cls x hx hh).2⟩,
    fun y hy => ⟨(h.pth y hy).1, (h.pth y hy).2.1.trans (h.thr hp), (h.pth y hy).2.2⟩⟩

theorem cs_of_eq {s s' : St} (hn : s.next ≤ s'.next) (hg : s'.clauses.guarded = s.clauses.guarded)
    (hp : s'.clauses.paths = s.clauses.paths) (hd : s.clauses.defs <+: s'.clauses.defs)
    (hm : s.clauses.meanings <+: s'.clauses.meanings) : CS o D p s s' :=
  ⟨⟨hn, hg ▸ List.prefix_refl _, hp ▸ List.prefix_refl _, hd⟩, hm, fun x hx => by rw [hg] at hx; simp at hx,
    fun q hq => by rw [hp] at hq; simp at hq⟩

theorem Der.of {t : SmtTerm} (h : K t) : Der o D p A K t := fun _ _ hs => hs t h

theorem Der.weaken {t : SmtTerm} (h : Der o D p A K t) (hA : ∀ g, A g → A' g) (hK : ∀ u, K u → K' u) :
    Der o D p A' K' t :=
  fun c ha hs => h c (fun g hg => ha g (hA g hg)) fun u hu => hs u (hK u hu)

theorem ck_pure {α : Type} {Q : α → Prop} {R : α → SmtTerm → Prop} {a : α} (hQ : Q a)
    (hR : ∀ t, R a t → Der o D p A K t) : CK o D p A K (pure a : G α) Q R :=
  fun s _ ha hs => ⟨CS.refl s, hQ, fun t ht => hR t ht s.clauses ha hs⟩

theorem ck_bind {α β : Type} {m : G α} {f : α → G β} {Q : α → Prop} {R : α → SmtTerm → Prop} {Q' : β → Prop}
    {R' : β → SmtTerm → Prop} (hm : CK o D p A K m Q R)
    (hf : ∀ a, Q a → CK o D p A (fun t => K t ∨ R a t) (f a) Q' R') :
    CK o D p A K (m >>= f) Q' R' := fun s hq ha hs => by
  rw [run_bind]
  obtain ⟨h1, hQ, hr⟩ := hm s hq ha hs
  obtain ⟨h2, hQ', hr'⟩ := hf _ hQ (m s).2 (h1.thr hq) (fun g hg => h1.thr (ha g hg)) fun t ht => by
    rcases ht with ht | ht
    · exact h1.kn (hs t ht)
    · exact hr t ht
  exact ⟨h1.trans h2, hQ', hr'⟩

theorem CK.mono {α : Type} {m : G α} {Q Q' : α → Prop} {R R' : α → SmtTerm → Prop} (hm : CK o D p A K m Q R)
    (hQ : ∀ a, Q a → Q' a) (hR : ∀ a t, R' a t → R a t) : CK o D p A K m Q' R' := fun s hq ha hs => by
  obtain ⟨h1, h2, h3⟩ := hm s hq ha hs
  exact ⟨h1, hQ _ h2, fun t ht => h3 t (hR _ t ht)⟩

theorem CK.weakenK {α : Type} {m : G α} {Q : α → Prop} {R : α → SmtTerm → Prop} (hm : CK o D p A K m Q R)
    (hA : ∀ g, A g → A' g) (hK : ∀ t, K t → Der o D p A' K' t) : CK o D p A' K' m Q R := fun s hq ha hs =>
  hm s hq (fun g hg => ha g (hA g hg)) fun t ht =>
    hK t ht s.clauses (fun g hg => ha g hg) hs

theorem ck_modifyC {f : Clauses → Clauses} (hg : ∀ c, (f c).guarded = c.guarded) (hp : ∀ c, (f c).paths = c.paths)
    (hd : ∀ c, c.defs <+: (f c).defs) (hm : ∀ c, c.meanings <+: (f c).meanings) :
    CK o D p A K (G.modifyC f) (fun _ => True) (fun _ _ => False) := fun s _ _ _ => by
  rw [run_modifyC]
  exact ⟨cs_of_eq (Nat.le_refl _) (hg _) (hp _) (hd _) (hm _), trivial, fun _ h => h.elim⟩

theorem ck_get : CK o D p A K (get : G St) (fun _ => True) (fun _ _ => False) := fun s _ _ _ => by
  rw [run_get]; exact ⟨CS.refl s, trivial, fun _ h => h.elim⟩

theorem ck_fresh (hO : CallHyp o) (pfx : String) (T : SmtType) :
    CK o D p A K (G.fresh o pfx T) (fun v => ∃ k, v = o.fresh k pfx T) (fun v t => t = v) := fun s _ _ _ => by
  rw [run_fresh]
  exact ⟨cs_of_eq (by simp) rfl rfl (List.prefix_refl _) (List.prefix_refl _), ⟨_, rfl⟩, fun t ht => by
    subst ht; exact cl_of_noCall (hO.noCall_fresh _ _ _)⟩

theorem ck_fresh_blk (hO : CallHyp o) :
    CK o D p A K (G.fresh o "b" .Bool) (fun v => Blk o v) (fun v t => t = v) :=
  (ck_fresh hO "b" .Bool).mono (fun _ ⟨k, h⟩ => ⟨k, h⟩) fun _ _ h => h

/-- A printed clause under `b`, which is `p` or below it, of a term known under `p`. -/
theorem ck_guarded {b e : SmtTerm} {t : Tag} (hb : b = p ∨ A b) (he : Der o D p A K e) :
    CK o D p A K (G.guarded b e t) (fun _ => True) (fun _ _ => False) := fun s _ ha hs => by
  have hbt : Thr s p b := by rcases hb with rfl | hb; exact .here; exact ha b hb
  refine ⟨⟨⟨Nat.le_refl _, ⟨[(b, e, t)], rfl⟩, List.prefix_refl _, List.prefix_refl _⟩, List.prefix_refl _,
    fun x hx _ => ?_, fun q hq => (nmem_drop_len hq).elim⟩, trivial, fun _ h => h.elim⟩
  change x ∈ (s.clauses.guarded ++ [(b, e, t)]).drop s.clauses.guarded.length at hx
  rw [List.drop_left] at hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact ⟨hbt.mono (Grow.refl s |> fun _ => ⟨Nat.le_refl _, ⟨[(b, e, t)], rfl⟩, List.prefix_refl _, List.prefix_refl _⟩),
    Kn.mono (c := s.clauses) (c' := { s.clauses with guarded := s.clauses.guarded ++ [(b, e, t)] }) ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
      ((he s.clauses (fun g hg => ha g hg) hs).desc hbt)⟩

theorem ck_guardedHidden {b e : SmtTerm} {t : Tag} (ht : hiddenTag t = true) :
    CK o D p A K (G.guarded b e t) (fun _ => True) (fun _ _ => False) := fun s _ _ _ => by
  refine ⟨⟨⟨Nat.le_refl _, ⟨[(b, e, t)], rfl⟩, List.prefix_refl _, List.prefix_refl _⟩, List.prefix_refl _,
    fun x hx hh => ?_, fun q hq => (nmem_drop_len hq).elim⟩, trivial, fun _ h => h.elim⟩
  change x ∈ (s.clauses.guarded ++ [(b, e, t)]).drop s.clauses.guarded.length at hx
  rw [List.drop_left] at hx
  simp only [List.mem_singleton] at hx
  subst hx
  rw [ht] at hh; cases hh

theorem ck_defn (e : SmtTerm) (t : Tag) : CK o D p A K (G.defn e t) (fun _ => True) (fun _ _ => False) :=
  ck_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => ⟨[(e, t)], rfl⟩) (fun _ => List.prefix_refl _)

theorem ck_meaning (l r : SmtTerm) : CK o D p A K (G.meaning l r) (fun _ => True) (fun _ _ => False) := by
  unfold G.meaning; split
  · exact ck_pure trivial fun _ h => h.elim
  · exact ck_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => List.prefix_refl _) (fun _ => ⟨[(l, r)], rfl⟩)

theorem ck_outside (e : SmtTerm) : CK o D p A K (G.outside e) (fun _ => True) (fun _ _ => False) :=
  ck_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => List.prefix_refl _) (fun _ => List.prefix_refl _)

theorem ck_noteFailure (f : SmtTerm) : CK o D p A K (G.noteFailure f) (fun _ => True) (fun _ _ => False) :=
  ck_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => List.prefix_refl _) (fun _ => List.prefix_refl _)

theorem ck_quant (q : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (f : SmtTerm) :
    CK o D p A K (G.quant q pol inst f) (fun _ => True) (fun _ _ => False) :=
  ck_modifyC (fun _ => rfl) (fun _ => rfl) (fun _ => List.prefix_refl _) (fun _ => List.prefix_refl _)

theorem ck_noteBuild (cls : Option SmtTerm) (v res : SmtTerm) :
    CK o D p A K (G.noteBuild cls v res) (fun _ => True) (fun _ _ => False) := by
  unfold G.noteBuild; split
  · exact fun s _ _ _ => ⟨cs_of_eq (Nat.le_refl _) rfl rfl (List.prefix_refl _) (List.prefix_refl _), trivial,
      fun _ h => h.elim⟩
  · exact ck_pure trivial fun _ h => h.elim

theorem ck_own {α : Type} {m : G α} {Q : α → Prop} {R : α → SmtTerm → Prop} (hm : CK o D p A K m Q R) :
    CK o D p A K (G.own m) Q R := fun s hq ha hs => by
  obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩, hQ, hR⟩ := hm { s with builds := [], reads := [] } hq ha hs
  exact ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩, hQ, hR⟩

/-- **A path defines a blocker below `p`**, on a guard below `p`, under a condition known under `p`; the run after
it knows the blocker below `p`. -/
theorem ck_define_bind {β : Type} {g id c : SmtTerm} {cs role : String} {k : G β} {Q : β → Prop}
    {R : β → SmtTerm → Prop} (hid : Blk o id) (hg : g = p ∨ A g) (hc : Der o D p A K c)
    (hk : CK o D p (fun x => A x ∨ x = id) K k Q R) :
    CK o D p A K (G.define g id c cs role >>= fun _ => k) Q R := by
  unfold G.define
  rw [bind_assoc]
  intro s hq ha hs
  rw [run_bind]
  generalize hs1 : (G.modifyC (fun c' => { c' with paths := c'.paths ++ [(id, g, c, (cs, role))] }) s).2 = s1
  have hgt : Thr s p g := by rcases hg with rfl | hg; exact .here; exact ha g hg
  have hrow : (id, g, c, (cs, role)) ∈ s1.clauses.paths := by
    rw [← hs1]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have c1 : CS o D p s s1 := by
    rw [← hs1]
    refine ⟨⟨Nat.le_refl _, List.prefix_refl _, ⟨[_], rfl⟩, List.prefix_refl _⟩, List.prefix_refl _,
      fun _ hx => (nmem_drop_len hx).elim, fun y hy => ?_⟩
    change y ∈ (s.clauses.paths ++ [(id, g, c, (cs, role))]).drop s.clauses.paths.length at hy
    rw [List.drop_left] at hy
    simp only [List.mem_singleton] at hy
    subst hy
    have g1 : Grow s { s with clauses := { s.clauses with paths := s.clauses.paths ++ [(id, g, c, (cs, role))] } } :=
      ⟨Nat.le_refl _, List.prefix_refl _, ⟨[_], rfl⟩, List.prefix_refl _⟩
    exact ⟨hid, hgt.mono g1, (((hc s.clauses (fun x hx => ha x hx) hs).desc hgt).mono
      (g1.csub (List.prefix_refl _)))⟩
  have hthr : Thr s1 p id := .path hrow (c1.thr hgt)
  have h2 := ck_bind (ck_meaning (D := D) (p := p) (A := fun x => A x ∨ x = id) (K := K) id (andC [g, c]))
    (fun _ _ => hk.weakenK (fun _ h => h) fun t ht => Der.of (Or.inl ht)) s1 (c1.thr hq)
    (fun x hx => by rcases hx with hx | rfl; exact c1.thr (ha x hx); exact hthr) fun t ht => c1.kn (hs t ht)
  exact ⟨c1.trans h2.1, h2.2⟩

theorem ck_mapM {Kx : SmtTerm → Prop} {α β : Type} {f : α → G β} {Q : β → Prop} {R : β → SmtTerm → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, CK o D p A Kx (f a) Q R) →
      CK o D p A Kx (l.mapM f) (fun bs => bs.length = l.length ∧ ∀ b ∈ bs, Q b) (fun bs t => ∃ b ∈ bs, R b t)
  | [], _ => ck_pure ⟨rfl, by simp⟩ fun _ ⟨_, h, _⟩ => by simp at h
  | a :: l, h => by
    rw [List.mapM_cons]
    refine ck_bind (h a (by simp)) fun b hb => ?_
    refine ck_bind ((ck_mapM (Kx := fun t => Kx t ∨ R b t) fun a' ha' => (h a' (List.mem_cons_of_mem _ ha')).weakenK
      (fun _ h => h) fun t ht => Der.of (.inl ht))) fun bs hbs => ck_pure ⟨by simp [hbs.1], ?_⟩ ?_
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hb
      · exact hbs.2 x hx
    · rintro t ⟨x, hx, ht⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Der.of (.inl (.inr ht))
      · exact Der.of (.inr ⟨x, hx, ht⟩)

/-- A run on a blocker `b` below `p`: its clauses are below `p`, and it knows what it knows under `b`. -/
theorem CK.child {b : SmtTerm} {α : Type} {m : G α} {Q : α → Prop} {R : α → SmtTerm → Prop}
    {Ab Kb : SmtTerm → Prop} (hm : CK o D b Ab Kb m Q R) (hb : b = p ∨ A b)
    (hA : ∀ s, Thr s D.q p → (∀ g, A g → Thr s p g) → Thr s p b → ∀ g, Ab g → Thr s b g)
    (hK : ∀ c : Clauses, (∀ g, A g → Desc c p g) → Desc c p b → (∀ u, K u → Kn o D c p u) → ∀ u, Kb u → Kn o D c b u) :
    CK o D p A K m Q (fun a t => R a t ∧ False) := fun s hq ha hs => by
  have hbt : Thr s p b := by rcases hb with rfl | hb; exact .here; exact ha b hb
  obtain ⟨h1, h2, _⟩ := hm s (hbt.trans hq) (hA s hq ha hbt) (hK s.clauses ha hbt hs)
  exact ⟨h1.lift hbt, h2, fun _ ht => ht.2.elim⟩

end

end Inox.Rules.Coverage.Gen
