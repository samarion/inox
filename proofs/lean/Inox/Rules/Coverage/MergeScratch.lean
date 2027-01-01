module

public import Inox.Rules.Coverage.GeneratorReach
public import Inox.Rules.Coverage.GeneratorRecCalls
import all Inox.Rules.Coverage.Generator
import all Inox.Rules.Coverage.GeneratorPaths
import all Inox.Rules.Coverage.GeneratorReach

@[expose] public section

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge
namespace Sites

section
variable {o : Ops} {start e₀ : SmtTerm}

theorem bind_run' {α β : Type} (m : G α) (f : α → G β) (s : St) : (m >>= f) s = f (m s).1 (m s).2 := rfl
theorem pure_run' {α : Type} (a : α) (s : St) : (pure a : G α) s = (a, s) := rfl
theorem get_run' (s : St) : (get : G St) s = (s, s) := rfl
theorem fresh_run' (o : Ops) (pfx : String) (T : SmtType) (s : St) :
    G.fresh o pfx T s = (o.fresh s.next pfx T, { s with next := s.next + 1 }) := rfl
theorem guarded_run' (b e : SmtTerm) (t : Tag) (s : St) :
    G.guarded b e t s = ((), { s with clauses := { s.clauses with guarded := s.clauses.guarded ++ [(b, e, t)] } }) := rfl
theorem defn_run' (e : SmtTerm) (t : Tag) (s : St) :
    G.defn e t s = ((), { s with clauses := { s.clauses with defs := s.clauses.defs ++ [(e, t)] } }) := rfl
theorem meaning_run' (l r : SmtTerm) (s : St) :
    G.meaning l r s = if l == r then ((), s) else
      ((), { s with clauses := { s.clauses with meanings := s.clauses.meanings ++ [(l, r)] } }) := by
  unfold G.meaning; split <;> rfl

/-- The merged blockers so far are the disjunctions of their blockers. -/
def MbOk (c : Clauses) (mb : List (List SmtTerm × SmtTerm)) : Prop :=
  ∀ p ∈ mb, ∃ t, (.eq (orC p.1) p.2, t) ∈ c.defs

theorem MbOk.mono {c c' : Clauses} (hc : CSub c c') {mb : List (List SmtTerm × SmtTerm)} (h : MbOk c mb) :
    MbOk c' mb := fun p hp => let ⟨t, ht⟩ := h p hp; ⟨t, hc.defs _ ht⟩

theorem mergedBlocker_run (s : St) (mb : List (List SmtTerm × SmtTerm)) (bl : List SmtTerm) (hmb : MbOk s.clauses mb) :
    (G.mergedBlocker o mb bl s).2.clauses.guarded = s.clauses.guarded ∧
    (G.mergedBlocker o mb bl s).2.clauses.paths = s.clauses.paths ∧
    CSub s.clauses (G.mergedBlocker o mb bl s).2.clauses ∧
    MbOk (G.mergedBlocker o mb bl s).2.clauses (G.mergedBlocker o mb bl s).1.2 ∧
    ∃ bl', (∃ t, (.eq (orC bl') (G.mergedBlocker o mb bl s).1.1, t) ∈ (G.mergedBlocker o mb bl s).2.clauses.defs) ∧
      ∀ b ∈ bl', b ∈ bl := by
  unfold G.mergedBlocker
  cases hf : mb.find? (fun x => sameBlockers x.1 bl) with
  | some p =>
    obtain ⟨bl0, b⟩ := p
    simp only [pure_run']
    obtain ⟨hs, hm⟩ := And.intro (List.find?_some hf) (List.mem_of_find?_eq_some hf)
    refine ⟨trivial, trivial, CSub.refl _, hmb, bl0, hmb _ hm, fun x hx => ?_⟩
    simp only [sameBlockers, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hs
    exact hs.1 x hx
  | none =>
    simp only [bind_run', fresh_run', defn_run', meaning_run']
    split <;> simp only [pure_run'] <;>
      refine ⟨trivial, trivial, ⟨Sub.refl _, fun d hd => by simp [hd], fun m hm => by simp [hm]⟩, fun p hp => ?_, bl,
        ⟨("merge-calls", "equation"), by simp⟩, fun _ h => h⟩ <;>
      · simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · obtain ⟨t, ht⟩ := hmb p hp; exact ⟨t, by simp [ht]⟩
        · exact ⟨("merge-calls", "equation"), by simp⟩

theorem Inv.grow {s s' : St} (hs : Inv o start e₀ s) (hg : s'.clauses.guarded = s.clauses.guarded)
    (hp : s'.clauses.paths = s.clauses.paths) (hc : CSub s.clauses s'.clauses) : Inv o start e₀ s' :=
  ⟨fun q hq ht => (hs.1 q (hg ▸ hq) ht).mono hc, fun q hq => (hs.2.1 q (hp ▸ hq)).mono hc,
    fun q hq => hs.2.2 q (hp ▸ hq)⟩

theorem Inv.guard {s : St} (hs : Inv o start e₀ s) {b e : SmtTerm} {t : Tag}
    (he : hiddenTag t = false → CallsM o start e₀ { s.clauses with guarded := s.clauses.guarded ++ [(b, e, t)] } b e) :
    Inv o start e₀ { s with clauses := { s.clauses with guarded := s.clauses.guarded ++ [(b, e, t)] } } := by
  have hc : CSub s.clauses { s.clauses with guarded := s.clauses.guarded ++ [(b, e, t)] } :=
    ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
  refine ⟨fun q hq ht => ?_, fun q hq => (hs.2.1 q hq).mono hc, hs.2.2⟩
  simp only [List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · exact (hs.1 q hq ht).mono hc
  · exact he ht

/-- A merged argument: its calls rerun those of the branch its guard takes, and it picks to the conditional of
the arguments of the branches, under any guard. -/
def ArgOk (o : Ops) (c : Clauses) (bm b1 ta ea arg : SmtTerm) : Prop :=
  Reruns o c bm b1 ta ea arg ∧ ∀ g, Picks o c g arg (ifC b1 ta ea)

theorem ArgOk.mono {c c' : Clauses} (hc : CSub c c') {bm b1 ta ea arg : SmtTerm} (h : ArgOk o c bm b1 ta ea arg) :
    ArgOk o c' bm b1 ta ea arg := ⟨h.1.mono hc, fun g => (h.2 g).mono hc⟩

theorem ArgOk.side {c : Clauses} {bm b1 ta ea arg : SmtTerm} (h : ArgOk o c bm b1 ta ea arg) {g : SmtTerm} {u : Bool}
    (hs : Side c g b1 u) : Picks o c g arg (if u then ta else ea) := .trans (h.2 g) (.ite hs .refl)

theorem reruns_fresh (hO : Hyp o) {c : Clauses} {g b1 ta ea : SmtTerm} (n : Nat) (pfx : String) (T : SmtType) :
    Reruns o c g b1 ta ea (o.fresh n pfx T) := fun _ h => (hO.callIn_fresh h).elim

theorem reruns_uconst (hO : Hyp o) {c : Clauses} {g b1 ta ea : SmtTerm} (x : native_String) (T : SmtType) :
    Reruns o c g b1 ta ea (.UConst x T) := fun _ h => by
  cases h with
  | here hc => rw [hO.not_call (fun _ _ h => by cases h)] at hc; cases hc
  | arg ha _ => simp [argsOf] at ha
  | body hb _ => simp [bodiesOf] at hb

/-- **A merged argument keeps the invariant**: the clauses of `rec` on the conditional of the arguments under
the merged blocker, and the definition of the fresh symbol that names it, have their calls at merged sites. -/
theorem mergedArg_run (hO : Hyp o) {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ArgRun o r) {s : St}
    (hs : Inv o start e₀ s) {bm b1 tc ec ta ea : SmtTerm} {tb eb bl : List SmtTerm} (hb1 : Blk o b1)
    (hctx : MergeCtx o start e₀ s.clauses bm b1 tc ec tb eb bl)
    (hta : ∀ fi, CallIn o ta fi → CallIn o tc fi) (hea : ∀ fi, CallIn o ea fi → CallIn o ec fi) :
    Inv o start e₀ (G.mergedArg o r b1 bm ta ea s).2 ∧ CSub s.clauses (G.mergedArg o r b1 bm ta ea s).2.clauses ∧
      (∀ x ∈ s.clauses.guarded, x ∈ (G.mergedArg o r b1 bm ta ea s).2.clauses.guarded) ∧
      ArgOk o (G.mergedArg o r b1 bm ta ea s).2.clauses bm b1 ta ea (G.mergedArg o r b1 bm ta ea s).1 := by
  obtain ⟨hc1, hg1, hnew, hpaths, hres, hout⟩ := hr bm b1 ta ea s hb1
  have hctx1 := hctx.mono hc1
  have hinv1 : Inv o start e₀ (r bm (ifC b1 ta ea) s).2 := by
    refine ⟨fun x hx ht => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · by_cases hxo : x ∈ s.clauses.guarded
      · exact (hs.1 x hxo ht).mono hc1
      · obtain ⟨hth, hre⟩ := hnew x hx hxo ht
        exact hctx1.callsM hta hea hth hre
    · by_cases hyo : y ∈ s.clauses.paths
      · exact (hs.2.1 y hyo).mono hc1
      · obtain ⟨_, hth, hre⟩ := hpaths y hy hyo
        exact hctx1.callsM hta hea hth hre
    · by_cases hyo : y ∈ s.clauses.paths
      · exact hs.2.2 y hyo
      · exact (hpaths y hy hyo).1
  have hok1 : ArgOk o (r bm (ifC b1 ta ea) s).2.clauses bm b1 ta ea (r bm (ifC b1 ta ea) s).1 :=
    ⟨hres, fun _ => .rerun hout⟩
  unfold G.mergedArg
  simp only [bind_run']
  generalize ha : (r bm (ifC b1 ta ea) s) = R at *
  obtain ⟨a, s1⟩ := R
  dsimp only at *
  split
  · exact ⟨hinv1, hc1, hg1, hok1⟩
  · split
    · exact ⟨hinv1, hc1, hg1, hok1⟩
    · simp only [bind_run', fresh_run', guarded_run', meaning_run']
      have hcall : CallsM o start e₀ { s1.clauses with guarded := s1.clauses.guarded ++
          [(bm, .eq (o.fresh s1.next "arg" (o.sortOf (ifC b1 ta ea))) a, ("merge-calls", "definition"))] } bm
          (.eq (o.fresh s1.next "arg" (o.sortOf (ifC b1 ta ea))) a) := by
        have hc3 : CSub s1.clauses { s1.clauses with guarded := s1.clauses.guarded ++
            [(bm, .eq (o.fresh s1.next "arg" (o.sortOf (ifC b1 ta ea))) a, ("merge-calls", "definition"))] } :=
          ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
        intro fi hfi
        obtain ⟨x, hx, hfx⟩ := hO.callIn_args (fun _ _ h => by cases h) hfi
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact (hO.callIn_fresh hfx).elim
        · exact (hctx1.mono hc3).callsM hta hea .here (hres.mono hc3) fi hfx
      have hinv3 := Inv.guard (s := { s1 with next := s1.next + 1 }) hinv1 fun _ => hcall
      split
      · next heq =>
        rw [beq_iff_eq] at heq
        simp only [pure_run']
        refine ⟨hinv3, hc1.trans ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩, fun x hx => by simp [hg1 x hx], ?_⟩
        refine ⟨reruns_fresh hO _ _ _, fun g => ?_⟩
        rw [heq]; refine Picks.mono ?_ (hok1.2 g); exact ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
      · have hc4 : CSub s1.clauses { s1.clauses with guarded := s1.clauses.guarded ++
            [(bm, .eq (o.fresh s1.next "arg" (o.sortOf (ifC b1 ta ea))) a, ("merge-calls", "definition"))], meanings := s1.clauses.meanings ++ [(o.fresh s1.next "arg" (o.sortOf (ifC b1 ta ea)), a)] } :=
          ⟨Sub.refl _, fun _ h => h, fun _ h => by simp [h]⟩
        simp only [pure_run']
        refine ⟨hinv3.grow rfl rfl ⟨Sub.refl _, fun _ h => h, fun _ h => by simp [h]⟩, hc1.trans hc4,
          fun x hx => by simp [hg1 x hx], reruns_fresh hO _ _ _, fun g => ?_⟩
        exact .mean (by simp) ((hok1.2 g).mono hc4)

/-! #### Chains of applications -/

theorem spineOf_foldl (t : SmtTerm) : (spineOf t).2.foldl .Apply (spineOf t).1 = t := by
  fun_induction spineOf t
  · next f a h as hs ih => rw [hs] at ih; simp [ih]
  · rfl

theorem callIn_foldl_of_head {h fi : SmtTerm} (hh : CallIn o h fi) :
    ∀ xs : List SmtTerm, CallIn o (xs.foldl .Apply h) fi
  | [] => hh
  | x :: xs => by
    simp only [List.foldl_cons]
    exact callIn_foldl_of_head (.arg (by simp [argsOf]) hh) xs

theorem callIn_foldl_of_arg {a fi : SmtTerm} (ha : CallIn o a fi) :
    ∀ (xs : List SmtTerm) (h : SmtTerm), a ∈ xs → CallIn o (xs.foldl .Apply h) fi
  | [], _, hx => by simp at hx
  | x :: xs, h, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact callIn_foldl_of_head (.arg (by simp [argsOf]) ha) xs
    · exact callIn_foldl_of_arg ha xs _ hx

theorem callIn_prefix : ∀ (xs : List SmtTerm) (h : SmtTerm) (j : Nat),
    o.call ((xs.take j).foldl .Apply h) = true → CallIn o (xs.foldl .Apply h) ((xs.take j).foldl .Apply h)
  | xs, h, 0, hc => by simp only [List.take_zero, List.foldl_nil] at hc ⊢; exact callIn_foldl_of_head (.here hc) xs
  | [], h, j + 1, hc => by simp only [List.take_nil, List.foldl_nil] at hc ⊢; exact .here hc
  | x :: xs, h, j + 1, hc => by
    simp only [List.take_succ_cons, List.foldl_cons] at hc ⊢
    exact callIn_prefix xs _ j hc

theorem callIn_foldl_cases : ∀ (xs : List SmtTerm) (h fi : SmtTerm), CallIn o (xs.foldl .Apply h) fi →
    CallIn o h fi ∨ (∃ a ∈ xs, CallIn o a fi) ∨
      ∃ j, 0 < j ∧ fi = (xs.take j).foldl .Apply h ∧ o.call fi = true
  | [], _, _, hf => .inl hf
  | x :: xs, h, fi, hf => by
    simp only [List.foldl_cons] at hf
    rcases callIn_foldl_cases xs _ fi hf with hf | ⟨a, ha, hf⟩ | ⟨j, hj, rfl, hc⟩
    · cases hf with
      | here hc => exact .inr (.inr ⟨1, by omega, by simp, hc⟩)
      | arg ha hs =>
        simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact .inl hs
        · exact .inr (.inl ⟨_, by simp, hs⟩)
      | body hb _ => simp [bodiesOf] at hb
    · exact .inr (.inl ⟨a, List.mem_cons_of_mem _ ha, hf⟩)
    · exact .inr (.inr ⟨j + 1, by omega, by simp, hc⟩)

theorem spine_foldl : ∀ (xs : List SmtTerm) (h : SmtTerm),
    spine (xs.foldl .Apply h) = ((spine h).1, (spine h).2 + xs.length)
  | [], h => by simp
  | x :: xs, h => by
    simp only [List.foldl_cons, List.length_cons]
    rw [spine_foldl xs]; simp only [spine]; congr 1; omega

theorem call_foldl_eq (hO : Hyp o) {h : SmtTerm} {as bs : List SmtTerm} (hl : as.length = bs.length) :
    o.call (as.foldl .Apply h) = o.call (bs.foldl .Apply h) := by
  rcases List.eq_nil_or_concat as with rfl | ⟨as', a, rfl⟩
  · rw [List.eq_nil_of_length_eq_zero hl.symm]
  rcases List.eq_nil_or_concat bs with rfl | ⟨bs', b, rfl⟩
  · simp at hl
  simp only [List.concat_eq_append, List.length_append] at hl ⊢
  rw [List.foldl_append, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
  exact hO.callHead _ _ _ _ (by rw [spine_foldl, spine_foldl]; simp at hl; rw [hl])

/-- **The merged arguments keep the invariant**, each an `ArgOk` of its pair of arguments. -/
theorem mergedArgs_run (hO : Hyp o) {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ArgRun o r)
    {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm} (hb1 : Blk o b1) {f : SmtTerm × SmtTerm → G SmtTerm}
    (hf : ∀ p, f p = G.mergedArg o r b1 bm p.1 p.2) :
    ∀ (L : List (SmtTerm × SmtTerm)) (s : St), Inv o start e₀ s → MergeCtx o start e₀ s.clauses bm b1 tc ec tb eb bl →
      (∀ p ∈ L, (∀ fi, CallIn o p.1 fi → CallIn o tc fi) ∧ (∀ fi, CallIn o p.2 fi → CallIn o ec fi)) →
      Inv o start e₀ (L.mapM f s).2 ∧
      CSub s.clauses (L.mapM f s).2.clauses ∧
      (∀ x ∈ s.clauses.guarded, x ∈ (L.mapM f s).2.clauses.guarded) ∧
      List.Forall₂ (fun p a => ArgOk o (L.mapM f s).2.clauses bm b1 p.1 p.2 a)
        L (L.mapM f s).1
  | [], s, hs, _, _ => ⟨hs, CSub.refl _, fun _ h => h, .nil⟩
  | p :: L, s, hs, hctx, hL => by
    simp only [List.mapM_cons, bind_run', pure_run', hf p]
    obtain ⟨hs1, hc1, hg1, hok1⟩ := mergedArg_run hO hr hs hb1 hctx (hL p (by simp)).1 (hL p (by simp)).2
    obtain ⟨hs2, hc2, hg2, hok2⟩ := mergedArgs_run hO hr hb1 hf L _ hs1 (hctx.mono hc1) fun q hq => hL q (by simp [hq])
    exact ⟨hs2, hc1.trans hc2, fun x hx => hg2 x (hg1 x hx), .cons (hok1.mono hc2) hok2⟩

theorem Picks.foldl₂ {c : Clauses} {g : SmtTerm} {as bs : List SmtTerm} (hab : List.Forall₂ (Picks o c g) as bs) :
    ∀ {h h' : SmtTerm}, Picks o c g h h' → Picks o c g (as.foldl .Apply h) (bs.foldl .Apply h') := by
  induction hab with
  | nil => exact fun hh => hh
  | @cons a b as bs hx _ ih =>
    intro h h' hh
    simp only [List.foldl_cons]
    refine ih ?_
    have := Picks.args (o := o) (c := c) (g := g) (t := .Apply h .None) (as := [h, a]) (bs := [h', b]) rfl
      (fun i x y hx' hy' => by
        match i, hx', hy' with
        | 0, hx', hy' => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx' hy'; subst hx' hy'; exact hh
        | 1, hx', hy' => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx' hy'
                         subst hx' hy'; exact hx
        | i + 2, hx', hy' => simp at hx')
    simpa [withArgsOf] using this

theorem forall₂_mem_right' {α β : Type} {R : α → β → Prop} {L : List α} {M : List β} (h : List.Forall₂ R L M) {b : β}
    (hb : b ∈ M) : ∃ a ∈ L, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- The merged arguments pick, under a guard on a side of the conditional, to the arguments of that side. -/
theorem picks_args_side {c : Clauses} {bm b1 g : SmtTerm} {u : Bool} (hs : Side c g b1 u) :
    ∀ {L : List (SmtTerm × SmtTerm)} {args : List SmtTerm},
      List.Forall₂ (fun p a => ArgOk o c bm b1 p.1 p.2 a) L args →
      List.Forall₂ (Picks o c g) args (L.map fun p => if u then p.1 else p.2)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hL => .cons (h.side hs) (picks_args_side hs hL)

open Classical in
/-- **The call of the merged arguments has its calls at merged sites** under the merged blocker: the function
and the arguments are those of both calls, or their calls rerun theirs, and a call that applies the function
to the first merged arguments picks, on each side, to the call of the first arguments of that side. -/
theorem MergeCtx.callsM_call (hO : Hyp o) {c : Clauses} {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm}
    (hctx : MergeCtx o start e₀ c bm b1 tc ec tb eb bl) (hh : (spineOf tc).1 = (spineOf ec).1)
    (hl : (spineOf tc).2.length = (spineOf ec).2.length) {args : List SmtTerm}
    (hargs : List.Forall₂ (fun p a => ArgOk o c bm b1 p.1 p.2 a) ((spineOf tc).2.zip (spineOf ec).2) args)
    (n : Nat) (pfx : String) (T : SmtType) :
    CallsM o start e₀ c bm (.eq (o.fresh n pfx T) (args.foldl .Apply (spineOf tc).1)) := by
  have toT : ∀ fi, CallIn o ((spineOf tc).2.foldl .Apply (spineOf tc).1) fi → CallIn o tc fi := by
    intro fi h; rwa [spineOf_foldl tc] at h
  have toE : ∀ fi, CallIn o ((spineOf ec).2.foldl .Apply (spineOf tc).1) fi → CallIn o ec fi := by
    intro fi h; rw [hh] at h; rwa [spineOf_foldl ec] at h
  have hlen : args.length = (spineOf tc).2.length := by rw [← hargs.length_eq]; simp [hl]
  have hT : ((spineOf tc).2.zip (spineOf ec).2).map (fun p => if true then p.1 else p.2) = (spineOf tc).2 := by
    simp [List.map_fst_zip, hl]
  have hE : ((spineOf tc).2.zip (spineOf ec).2).map (fun p => if false then p.1 else p.2) = (spineOf ec).2 := by
    simp [List.map_snd_zip, hl]
  obtain ⟨t0, hd⟩ := hctx.defn
  intro fi hfi
  obtain ⟨x, hx, hfx⟩ := hO.callIn_args (fun _ _ h => by cases h) hfi
  simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact (hO.callIn_fresh hfx).elim
  rcases callIn_foldl_cases _ _ _ hfx with hf | ⟨a, ha, hf⟩ | ⟨j, hj, rfl, hc⟩
  · refine .merge (fun _ => fi) hd .here (fun b hb _ => ?_) fun _ _ _ => .refl
    rcases hctx.sub b hb with hb | hb
    · exact (hctx.tcalls b hb).1 fi (toT _ <| callIn_foldl_of_head hf _)
    · exact (hctx.ecalls b hb).1 fi (toE _ <| callIn_foldl_of_head hf _)
  · obtain ⟨p, hp, hok⟩ := forall₂_mem_right' hargs ha
    exact hctx.callsM (fun fi h => toT _ <| callIn_foldl_of_arg h _ _ (List.of_mem_zip hp).1)
      (fun fi h => toE _ <| callIn_foldl_of_arg h _ _ (List.of_mem_zip hp).2) .here hok.1 fi hf
  · have hlj : ∀ ys : List SmtTerm, ys.length = args.length → (args.take j).length = (ys.take j).length := by
      intro ys hy; simp [hy]
    refine .merge (fun b => if b ∈ tb then ((spineOf tc).2.take j).foldl .Apply (spineOf tc).1
        else ((spineOf ec).2.take j).foldl .Apply (spineOf tc).1) hd .here (fun b hb _ => ?_) fun b hb _ => ?_
    · by_cases hbt : b ∈ tb
      · simp only [hbt, ↓reduceIte]
        refine (hctx.tcalls b hbt).1 _ (toT _ <| callIn_prefix _ _ j ?_)
        rwa [← call_foldl_eq hO (hlj _ hlen.symm)]
      · simp only [hbt, ↓reduceIte]
        have hbe := (hctx.sub b hb).resolve_left hbt
        refine (hctx.ecalls b hbe).1 _ (toE _ <| callIn_prefix _ _ j ?_)
        rwa [← call_foldl_eq hO (hlj _ (by rw [hlen, hl]))]
    · by_cases hbt : b ∈ tb
      · simp only [hbt, ↓reduceIte]
        have := picks_args_side (hctx.tcalls b hbt).2 hargs
        rw [hT] at this
        exact Picks.foldl₂ (List.forall₂_take j this) .refl
      · simp only [hbt, ↓reduceIte]
        have hbe := (hctx.sub b hb).resolve_left hbt
        have := picks_args_side (hctx.ecalls b hbe).2 hargs
        rw [hE] at this
        exact Picks.foldl₂ (List.forall₂_take j this) .refl

/-- Replacing `a` by a fresh symbol that picks to it keeps the calls at merged sites. -/
theorem CallsM.replaceT (hO : Hyp o) {c : Clauses} {g a t : SmtTerm} {n : Nat} {pfx : String} {T : SmtType}
    (hp : Picks o c g (o.fresh n pfx T) a) (h : CallsM o start e₀ c g t) (k : Nat) :
    CallsM o start e₀ c g (Gen.replaceT a (o.fresh n pfx T) k t) := by
  obtain ⟨x, U, hx⟩ := hO.freshLeaf n pfx T
  intro fi hfi
  obtain ⟨fi₀, k', h0, rfl⟩ := callIn_replaceT hO (by rw [hx]; rfl) (by rw [hx]; rfl) (hO.freshHead n pfx T)
    (hO.freshCall n pfx T) k hfi
  exact .pick (h fi₀ h0) (picks_replaceT hp k' fi₀)

/-- The clauses of a branch on a side of the conditional, each with its calls at merged sites. -/
def TOk (o : Ops) (start e₀ : SmtTerm) (c : Clauses) (b1 : SmtTerm) (T : List (SmtTerm × SmtTerm × Tag)) (u : Bool) :
    Prop :=
  ∀ x ∈ T, hiddenTag x.2.2 = false → CallsM o start e₀ c x.1 x.2.1 ∧ Side c x.1 b1 u

theorem TOk.mono {c c' : Clauses} (hc : CSub c c') {b1 : SmtTerm} {T : List (SmtTerm × SmtTerm × Tag)} {u : Bool}
    (h : TOk o start e₀ c b1 T u) : TOk o start e₀ c' b1 T u :=
  fun x hx ht => ⟨(h x hx ht).1.mono hc, (h x hx ht).2.mono hc⟩

theorem TOk.replaceCall (hO : Hyp o) {c : Clauses} {b1 a : SmtTerm} {T : List (SmtTerm × SmtTerm × Tag)} {u : Bool}
    {n : Nat} {pfx : String} {U : SmtType} (hp : ∀ g, Side c g b1 u → Picks o c g (o.fresh n pfx U) a)
    (h : TOk o start e₀ c b1 T u) : TOk o start e₀ c b1 (Gen.replaceCall a (o.fresh n pfx U) T) u := by
  intro x' hx' ht
  unfold Gen.replaceCall at hx'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
  split at ht
  · next hh => simp only [hh] at ht; cases ht
  · next hh =>
    simp only [hh]
    have ⟨hc, hs⟩ := h x hx (by simpa using hh)
    exact ⟨hc.replaceT hO (hp _ hs) _, hs⟩

/-- The pairs still to merge: the calls of each, at merged sites under their blockers, each on its side. -/
def PairsOk (o : Ops) (start e₀ : SmtTerm) (c : Clauses) (b1 : SmtTerm)
    (rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))) : Prop :=
  ∀ p ∈ rest, (∀ b ∈ p.1.2, CallsM o start e₀ c b p.1.1 ∧ Side c b b1 true) ∧
    (∀ b ∈ p.2.2, CallsM o start e₀ c b p.2.1 ∧ Side c b b1 false)

theorem PairsOk.mono {c c' : Clauses} (hc : CSub c c') {b1 : SmtTerm}
    {rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm))} (h : PairsOk o start e₀ c b1 rest) :
    PairsOk o start e₀ c' b1 rest := fun p hp =>
  ⟨fun b hb => ⟨((h p hp).1 b hb).1.mono hc, ((h p hp).1 b hb).2.mono hc⟩,
    fun b hb => ⟨((h p hp).2 b hb).1.mono hc, ((h p hp).2 b hb).2.mono hc⟩⟩

theorem callFn_eq (t : SmtTerm) : callFn t = ((spineOf t).1, (spineOf t).2.length) := by
  unfold callFn; rfl

/-- **The merge loop keeps the invariant**: each merged pair adds the clauses of its merged arguments and of
its merged call, at merged sites, and the clauses of the branches and the pairs still to merge, with the
calls replaced by the merged call symbol, keep their calls at merged sites. -/
theorem mergeLoop_run (hO : Hyp o) {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ArgRun o r) {b1 : SmtTerm}
    (hb1 : Blk o b1) (ms : List (SmtTerm × SmtTerm)) :
    ∀ (k : Nat) (rest : List ((SmtTerm × List SmtTerm) × (SmtTerm × List SmtTerm)))
      (mb : List (List SmtTerm × SmtTerm)) (T E : List (SmtTerm × SmtTerm × Tag)) (s : St),
      Inv o start e₀ s → TOk o start e₀ s.clauses b1 T true → TOk o start e₀ s.clauses b1 E false →
      PairsOk o start e₀ s.clauses b1 rest → MbOk s.clauses mb →
      Inv o start e₀ (G.mergeLoop o r b1 ms k rest mb T E s).2 ∧
      CSub s.clauses (G.mergeLoop o r b1 ms k rest mb T E s).2.clauses ∧
      (∀ x ∈ s.clauses.guarded, x ∈ (G.mergeLoop o r b1 ms k rest mb T E s).2.clauses.guarded) ∧
      TOk o start e₀ (G.mergeLoop o r b1 ms k rest mb T E s).2.clauses b1 (G.mergeLoop o r b1 ms k rest mb T E s).1.1 true ∧
      TOk o start e₀ (G.mergeLoop o r b1 ms k rest mb T E s).2.clauses b1 (G.mergeLoop o r b1 ms k rest mb T E s).1.2 false
  | 0, _, _, T, E, s, hs, hT, hE, _, _ => by
    simp only [G.mergeLoop, pure_run']; exact ⟨hs, CSub.refl _, fun _ h => h, hT, hE⟩
  | k + 1, [], _, T, E, s, hs, hT, hE, _, _ => by
    simp only [G.mergeLoop, pure_run']; exact ⟨hs, CSub.refl _, fun _ h => h, hT, hE⟩
  | k + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E, s, hs, hT, hE, hP, hM => by
    have hPr : PairsOk o start e₀ s.clauses b1 rest := fun p hp => hP p (List.mem_cons_of_mem _ hp)
    have hP0 := hP _ List.mem_cons_self
    simp only [G.mergeLoop, bind_run', get_run']
    by_cases hcond : (!coneOk (List.filter (fun x => !hiddenTag x.2.2) (T ++ E)) s.clauses.paths ms
        (tc :: ec :: List.flatMap (fun x => [x.1.1, x.2.1]) rest) ((spineOf tc).2 ++ (spineOf ec).2 ++ tb ++ eb) ||
        eqOfCall (List.filter (fun x => !hiddenTag x.2.2) (T ++ E)) tc ||
        eqOfCall (List.filter (fun x => !hiddenTag x.2.2) (T ++ E)) ec || callFn tc != callFn ec) = true
    · simp only [hcond, ↓reduceIte]
      exact mergeLoop_run hO hr hb1 ms k rest mb T E s hs hT hE hPr hM
    · simp only [hcond, ↓reduceIte, Bool.false_eq_true]
      have hcf : callFn tc = callFn ec := by
        by_contra hne; apply hcond; simp [hne]
      rw [callFn_eq, callFn_eq, Prod.mk.injEq] at hcf
      obtain ⟨hh, hl⟩ := hcf
      simp only [bind_run', fresh_run']
      obtain ⟨hg2, hp2, hc2, hM2, bl', hd2, hbl'⟩ :=
        mergedBlocker_run (o := o) { s with next := s.next + 1 } mb (tb ++ eb).eraseDups hM
      generalize G.mergedBlocker o mb (tb ++ eb).eraseDups { s with next := s.next + 1 } = B at *
      obtain ⟨⟨bm, mb'⟩, s2⟩ := B
      dsimp only at *
      have hs2 : Inv o start e₀ s2 := Inv.grow (s := { s with next := s.next + 1 }) hs hg2 hp2 hc2
      have hctx : MergeCtx o start e₀ s2.clauses bm b1 tc ec tb eb bl' :=
        { defn := hd2
          sub := fun b hb => by simpa [List.mem_eraseDups] using hbl' b hb
          tcalls := fun b hb => ⟨(hP0.1 b hb).1.mono hc2, (hP0.1 b hb).2.mono hc2⟩
          ecalls := fun b hb => ⟨(hP0.2 b hb).1.mono hc2, (hP0.2 b hb).2.mono hc2⟩ }
      have hL : ∀ p ∈ (spineOf tc).2.zip (spineOf ec).2,
          (∀ fi, CallIn o p.1 fi → CallIn o tc fi) ∧ (∀ fi, CallIn o p.2 fi → CallIn o ec fi) := by
        intro p hp
        refine ⟨fun fi h => ?_, fun fi h => ?_⟩
        · have := callIn_foldl_of_arg h _ (spineOf tc).1 (List.of_mem_zip hp).1
          rwa [spineOf_foldl] at this
        · have := callIn_foldl_of_arg h _ (spineOf ec).1 (List.of_mem_zip hp).2
          rwa [spineOf_foldl] at this
      obtain ⟨hs3, hc3, hg3, hargs⟩ := mergedArgs_run (f := fun x => G.mergedArg o r b1 bm x.1 x.2) hO hr hb1
        (fun _ => rfl) _ s2 hs2 hctx hL
      generalize List.mapM (fun x => G.mergedArg o r b1 bm x.1 x.2) ((spineOf tc).2.zip (spineOf ec).2) s2 = A at *
      obtain ⟨args, s3⟩ := A
      dsimp only at *
      simp only [guarded_run', meaning_run']
      have hc34 : CSub s3.clauses { s3.clauses with guarded := s3.clauses.guarded ++
          [(bm, .eq (o.fresh s.next "call" (o.sortOf tc)) (args.foldl .Apply (spineOf tc).1), ("merge-calls", "definition"))] } :=
        ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
      have hs4 := Inv.guard hs3 fun _ =>
        ((hctx.mono hc3).callsM_call hO hh hl hargs s.next "call" (o.sortOf tc)).mono hc34
      have hT' : ((spineOf tc).2.zip (spineOf ec).2).map (fun p => if true then p.1 else p.2) = (spineOf tc).2 := by
        simp [List.map_fst_zip, hl]
      have hE' : ((spineOf tc).2.zip (spineOf ec).2).map (fun p => if false then p.1 else p.2) = (spineOf ec).2 := by
        simp [List.map_snd_zip, hl]
      -- the merged call picks, on each side, to the call of that side
      have hpc : ∀ (c : Clauses), CSub s3.clauses c → ∀ g, (Side c g b1 true → Picks o c g (args.foldl .Apply (spineOf tc).1) tc) ∧
          (Side c g b1 false → Picks o c g (args.foldl .Apply (spineOf tc).1) ec) := by
        intro c hc g
        have hargs' := hargs.imp fun _ _ h => h.mono hc
        refine ⟨fun hs => ?_, fun hs => ?_⟩
        · have := Picks.foldl₂ (picks_args_side hs hargs') (Picks.refl (t := (spineOf tc).1) (o := o) (c := c) (g := g))
          rwa [hT', spineOf_foldl] at this
        · have := Picks.foldl₂ (picks_args_side hs hargs') (Picks.refl (t := (spineOf tc).1) (o := o) (c := c) (g := g))
          have h2 := spineOf_foldl ec; rw [← hh] at h2; rwa [hE', h2] at this
      have fin : ∀ s5 : St, Inv o start e₀ s5 → CSub s3.clauses s5.clauses →
          (∀ x ∈ s3.clauses.guarded, x ∈ s5.clauses.guarded) →
          (∀ g, Side s5.clauses g b1 true → Picks o s5.clauses g (o.fresh s.next "call" (o.sortOf tc)) tc) →
          (∀ g, Side s5.clauses g b1 false → Picks o s5.clauses g (o.fresh s.next "call" (o.sortOf tc)) ec) →
          let R := G.mergeLoop o r b1 ms k
            (List.map (fun x => ((replaceT tc (o.fresh s.next "call" (o.sortOf tc)) 1000 x.1.1, x.1.2),
              replaceT ec (o.fresh s.next "call" (o.sortOf tc)) 1000 x.2.1, x.2.2)) rest) mb'
            (replaceCall tc (o.fresh s.next "call" (o.sortOf tc)) T)
            (replaceCall ec (o.fresh s.next "call" (o.sortOf tc)) E) s5
          Inv o start e₀ R.2 ∧ CSub s.clauses R.2.clauses ∧ (∀ x ∈ s.clauses.guarded, x ∈ R.2.clauses.guarded) ∧
            TOk o start e₀ R.2.clauses b1 R.1.1 true ∧ TOk o start e₀ R.2.clauses b1 R.1.2 false := by
        intro s5 hs5 hc5 hg5 hpT hpE
        have hc05 : CSub s.clauses s5.clauses := hc2.trans (hc3.trans hc5)
        have hP' : PairsOk o start e₀ s5.clauses b1 (List.map (fun x => ((replaceT tc (o.fresh s.next "call" (o.sortOf tc)) 1000 x.1.1, x.1.2),
              replaceT ec (o.fresh s.next "call" (o.sortOf tc)) 1000 x.2.1, x.2.2)) rest) := by
          intro p' hp'
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
          refine ⟨fun b hb => ?_, fun b hb => ?_⟩
          · have ⟨hcb, hsb⟩ := (hPr p hp).1 b hb
            exact ⟨(hcb.mono hc05).replaceT hO (hpT b (hsb.mono hc05)) _, hsb.mono hc05⟩
          · have ⟨hcb, hsb⟩ := (hPr p hp).2 b hb
            exact ⟨(hcb.mono hc05).replaceT hO (hpE b (hsb.mono hc05)) _, hsb.mono hc05⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := mergeLoop_run hO hr hb1 ms k _ mb' _ _ s5 hs5
          ((hT.mono hc05).replaceCall hO hpT) ((hE.mono hc05).replaceCall hO hpE) hP' ((hM2.mono hc3).mono hc5)
        exact ⟨h1, hc05.trans h2, fun x hx => h3 x (hg5 x (hg3 x (hg2 ▸ hx))), h4, h5⟩
      split
      · next hveq =>
        rw [beq_iff_eq] at hveq
        refine fin _ hs4 hc34 (fun x hx => by simp [hx]) (fun g hs => ?_) (fun g hs => ?_)
        · exact Eq.mpr (congrArg (fun x => Picks o _ g x tc) hveq) ((hpc _ hc34 g).1 hs)
        · exact Eq.mpr (congrArg (fun x => Picks o _ g x ec) hveq) ((hpc _ hc34 g).2 hs)
      · have hc45 : CSub s3.clauses { s3.clauses with guarded := s3.clauses.guarded ++
            [(bm, .eq (o.fresh s.next "call" (o.sortOf tc)) (args.foldl .Apply (spineOf tc).1), ("merge-calls", "definition"))], meanings := s3.clauses.meanings ++ [(o.fresh s.next "call" (o.sortOf tc), args.foldl .Apply (spineOf tc).1)] } :=
          ⟨Sub.refl _, fun _ h => h, fun _ h => by simp [h]⟩
        refine fin _ (hs4.grow rfl rfl ⟨Sub.refl _, fun _ h => h, fun _ h => by simp [h]⟩) hc45
          (fun x hx => by simp [hx]) (fun g hs => .mean (by simp) ((hpc _ hc45 g).1 hs))
          (fun g hs => .mean (by simp) ((hpc _ hc45 g).2 hs))

/-- A call that `fnCalls` lists is in the term: its calls are calls of the term. -/
theorem callIn_of_fnCalls : ∀ {n : Nat} {t u : SmtTerm}, u ∈ fnCalls o n t → ∀ fi, CallIn o u fi → CallIn o t fi
  | 0, _, _, h => by simp [fnCalls] at h
  | n + 1, t, u, h => by
    unfold fnCalls at h
    intro fi hfi
    by_cases hc : o.fnCall t = true
    · simp only [hc, ↓reduceIte, List.mem_cons, List.mem_flatMap] at h
      rcases h with rfl | ⟨a, ha, hu⟩
      · exact hfi
      · have := callIn_foldl_of_arg (callIn_of_fnCalls hu fi hfi) _ (spineOf t).1 ha
        rwa [spineOf_foldl] at this
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap] at h
      obtain ⟨a, ha, hu⟩ := h
      exact .arg ha (callIn_of_fnCalls hu fi hfi)

/-- The blockers of a call of the clauses are the guards of printed clauses that have it. -/
theorem blockers_of_callsOf {gs : List (SmtTerm × SmtTerm × Tag)} {y : SmtTerm × List SmtTerm}
    (h : y ∈ callsOf o gs) : ∀ b ∈ y.2, ∃ x ∈ gs, hiddenTag x.2.2 = false ∧ x.1 = b ∧ y.1 ∈ fnCalls o 1000 x.2.1 := by
  unfold callsOf at h
  dsimp only at h
  obtain ⟨fi, _, rfl⟩ := List.mem_map.mp h
  intro b hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hb)
  obtain ⟨hq, hqe⟩ := List.mem_filter.mp hq
  obtain ⟨x, hx, hqx⟩ := List.mem_flatMap.mp hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hqx
  obtain ⟨hx, hh⟩ := List.mem_filter.mp hx
  simp only [beq_iff_eq] at hqe
  subst hqe
  exact ⟨x, hx, by simpa using hh, rfl, hc⟩

theorem modifyC_run' (f : Clauses → Clauses) (s : St) :
    G.modifyC f s = ((), { s with clauses := f s.clauses }) := rfl

/-- **`mergeCalls` keeps the invariant**, where the clauses of the then branch are guarded on the then side of
the conditional on `b1`, and those of the else branch on the else side. -/
theorem mergeCalls_run (hO : Hyp o) {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ArgRun o r) {b1 : SmtTerm}
    (hb1 : Blk o b1) (k0 k1 : Nat) (s : St) (hs : Inv o start e₀ s)
    (hT : ∀ x ∈ (s.clauses.guarded.drop k0).take (k1 - k0), hiddenTag x.2.2 = false → Side s.clauses x.1 b1 true)
    (hE : ∀ x ∈ s.clauses.guarded.drop k1, hiddenTag x.2.2 = false → Side s.clauses x.1 b1 false) :
    Inv o start e₀ (G.mergeCalls o r b1 k0 k1 s).2 ∧ CSub s.clauses (G.mergeCalls o r b1 k0 k1 s).2.clauses := by
  unfold G.mergeCalls
  simp only [bind_run', get_run']
  by_cases h0 : (toMerge o ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1)).isEmpty = true
  · simp only [h0, ↓reduceIte, pure_run']; exact ⟨hs, CSub.refl _⟩
  simp only [h0, Bool.false_eq_true, ↓reduceIte, bind_run', modifyC_run']
  have hc0 : CSub s.clauses { s.clauses with guarded := s.clauses.guarded.take k0 } := ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
  have hs0 : Inv o start e₀ { s with clauses := { s.clauses with guarded := s.clauses.guarded.take k0 } } :=
    ⟨fun q hq ht => (hs.1 q (List.mem_of_mem_take hq) ht).mono hc0, fun q hq => (hs.2.1 q hq).mono hc0, hs.2.2⟩
  have hTm : ∀ x ∈ (s.clauses.guarded.drop k0).take (k1 - k0), x ∈ s.clauses.guarded :=
    fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)
  have hEm : ∀ x ∈ s.clauses.guarded.drop k1, x ∈ s.clauses.guarded := fun x hx => List.mem_of_mem_drop hx
  have hTok : TOk o start e₀ s.clauses b1 ((s.clauses.guarded.drop k0).take (k1 - k0)) true :=
    fun x hx ht => ⟨hs.1 x (hTm x hx) ht, hT x hx ht⟩
  have hEok : TOk o start e₀ s.clauses b1 (s.clauses.guarded.drop k1) false :=
    fun x hx ht => ⟨hs.1 x (hEm x hx) ht, hE x hx ht⟩
  have hP : PairsOk o start e₀ s.clauses b1
      (toMerge o ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_toMerge hp
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨x, hx, hh, rfl, hf⟩ := blockers_of_callsOf h1 b hb
      exact ⟨fun fi h => hs.1 x (hTm x hx) hh fi (callIn_of_fnCalls hf fi h), hT x hx hh⟩
    · obtain ⟨x, hx, hh, rfl, hf⟩ := blockers_of_callsOf h2 b hb
      exact ⟨fun fi h => hs.1 x (hEm x hx) hh fi (callIn_of_fnCalls hf fi h), hE x hx hh⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := mergeLoop_run hO hr hb1 s.clauses.meanings _ _ [] _ _ _ hs0
    (hTok.mono hc0) (hEok.mono hc0) (hP.mono hc0) (fun _ h => by cases h)
  generalize G.mergeLoop o r b1 s.clauses.meanings _ _ [] _ _ _ = R at *
  obtain ⟨⟨T', E'⟩, s2⟩ := R
  dsimp only at *
  have hc2 : CSub s2.clauses { s2.clauses with
      guarded := s.clauses.guarded.take k0 ++ T' ++ E' ++ s2.clauses.guarded.drop k0 } :=
    ⟨Sub.refl _, fun _ h => h, fun _ h => h⟩
  refine ⟨⟨fun q hq ht => ?_, fun q hq => (h1.2.1 q hq).mono hc2, h1.2.2⟩, hc0.trans (h2.trans hc2)⟩
  simp only [List.mem_append] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · exact (h1.1 q (h3 q hq) ht).mono hc2
  · exact (h4 q hq ht).1.mono hc2
  · exact (h5 q hq ht).1.mono hc2
  · exact (h1.1 q (List.mem_of_mem_drop hq) ht).mono hc2

theorem through_of_gen {c : Clauses} {P : List (SmtTerm × SmtTerm × SmtTerm × Tag)} {D : List (SmtTerm × Tag)}
    (hP : ∀ q ∈ P, q ∈ c.paths) (hD : ∀ d ∈ D, d ∈ c.defs) {x g : SmtTerm} (h : Gen.Through P D x g) :
    Through c x g := by
  induction h with
  | here => exact .here
  | path hr _ ih => exact .row (hP _ hr) ih
  | merged hd _ ih => exact .merge (hD _ hd) ih

theorem guardsThrough_own {α : Type} {p : SmtTerm} {m : G α} {s : St}
    (h : GuardsThrough p m { s with builds := [], reads := [] }) : GuardsThrough p (G.own m) s := h

theorem own_clauses {α : Type} (m : G α) (s : St) :
    (G.own m s).2.clauses = (m { s with builds := [], reads := [] }).2.clauses ∧
      (G.own m s).1 = (m { s with builds := [], reads := [] }).1 := ⟨rfl, rfl⟩

/-- **The branches of a conditional, then the merge of their calls, keep the invariant**: the printed clauses
of the then branch are guarded through its blocker `b1`, those of the else branch through `b2`, the
blocker of the path on the negated condition, so each is on its side of the conditional on `b1`. -/
theorem spec_iteTail (hO : Hyp o) {pre : List PathRow → Prop} (hpre : Mono pre) {n : Nat}
    {b1 b2 p c' r t el : SmtTerm} {fs1 fs2 : List SmtTerm} {pol : Option Bool} {t1 t2 : Tag}
    (hb1 : Blk o b1) (hrows : ∀ P, pre P → (b1, p, c', t1) ∈ P ∧ (b2, p, notC c', t2) ∈ P)
    (hR : ArgRun o (fun q a => rec o n q [] a none)) {Qt Qe : SmtTerm → Prop}
    (ht : Spec o start e₀ (G.own (rec o n b1 fs1 t pol)) pre (fun _ a => Qt a))
    (htg : ∀ a, Qt a → Spec o start e₀ (G.guarded b1 (.eq r a) ("if-expr", "then")) pre (fun _ _ => True))
    (he : Spec o start e₀ (G.own (rec o n b2 fs2 el pol)) pre (fun _ a => Qe a))
    (heg : ∀ a, Qe a → Spec o start e₀ (G.guarded b2 (.eq r a) ("if-expr", "else")) pre (fun _ _ => True))
    {β : Type} {k : SmtTerm → SmtTerm → G β} {Qk : List PathRow → β → Prop}
    (hk : ∀ a a', Qt a → Qe a' → Spec o start e₀ (k a a') pre Qk) :
    Spec o start e₀ (do
      let k0 := (← get).clauses.guarded.length
      let t' ← G.own (rec o n b1 fs1 t pol)
      G.guarded b1 (.eq r t') ("if-expr", "then")
      let k1 := (← get).clauses.guarded.length
      let el' ← G.own (rec o n b2 fs2 el pol)
      G.guarded b2 (.eq r el') ("if-expr", "else")
      G.mergeCalls o (fun q a => rec o n q [] a none) b1 k0 k1
      k t' el') pre Qk := by
  intro st hs hp
  simp only [bind_run', get_run']
  -- the then branch
  obtain ⟨hsA, hsubA, hqA⟩ := ht st hs hp
  obtain ⟨-, hgA, hpA, hdA, hthA⟩ := guardsThrough_own (s := st) ((guards_levels o n).1 b1 fs1 t pol _)
  generalize G.own (rec o n b1 fs1 t pol) st = A at *
  obtain ⟨a, sA⟩ := A
  dsimp only at *
  obtain ⟨X, hX⟩ := hgA
  have hpA' := hpre _ _ hsubA hp
  obtain ⟨hsB, hsubB, -⟩ := htg a hqA sA hsA hpA'
  simp only [guarded_run'] at hsB hsubB ⊢
  -- the else branch
  obtain ⟨hsC, hsubC, hqC⟩ := he _ hsB (hpre _ _ hsubB hpA')
  obtain ⟨-, hgC, hpC, hdC, hthC⟩ := guardsThrough_own (s := { sA with clauses := { sA.clauses with guarded := sA.clauses.guarded ++ [(b1, .eq r a, ("if-expr", "then"))] } }) ((guards_levels o n).1 b2 fs2 el pol _)
  generalize G.own (rec o n b2 fs2 el pol) _ = C at *
  obtain ⟨a', sC⟩ := C
  dsimp only at *
  obtain ⟨Y, hY⟩ := hgC
  have hpC' := hpre _ _ hsubC (hpre _ _ hsubB hpA')
  obtain ⟨hsD, hsubD, -⟩ := heg a' hqC sC hsC hpC'
  simp only [guarded_run'] at hsD hsubD ⊢
  have hlen : (sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length =
      (st.clauses.guarded ++ (X ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))])).length := by rw [← hX]; simp
  have hDg : sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))] =
      (st.clauses.guarded ++ (X ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))])) ++ (Y ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]) := by
    rw [← hY, ← hX]; simp
  have hTm : ((sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]).drop st.clauses.guarded.length).take
      ((sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length - st.clauses.guarded.length) =
      X ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))] := by
    rw [hDg, hlen, List.append_assoc, List.drop_left, List.length_append, Nat.add_sub_cancel_left, List.take_left]
  have hEm : (sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]).drop
      (sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length = Y ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))] := by
    rw [hDg, hlen, List.drop_left]
  have hXA : sA.clauses.guarded.drop st.clauses.guarded.length = X := by rw [← hX, List.drop_left]
  have hYC : sC.clauses.guarded.drop (sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length = Y := by
    rw [← hY, List.drop_left]
  rw [hXA] at hthA
  rw [hYC] at hthC
  have hdefs : ∀ d ∈ sA.clauses.defs, d ∈ sC.clauses.defs := fun d h => hdC.subset h
  obtain ⟨hr1, hr2⟩ := hrows _ hp
  have hsubAC : Sub sA.clauses.paths sC.clauses.paths := hsubB.trans hsubC
  have hT : ∀ x ∈ ((sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]).drop st.clauses.guarded.length).take
      ((sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length - st.clauses.guarded.length),
      hiddenTag x.2.2 = false → Side { sC.clauses with guarded := sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))] } x.1 b1 true := by
    rw [hTm]
    intro x hx hh
    rcases List.mem_append.mp hx with hx | hx
    · refine .pos (through_of_gen ?_ ?_ (hthA x hx hh))
      · exact fun q hq => hsubAC q hq
      · exact hdefs
    · simp only [List.mem_singleton] at hx; subst hx; exact .pos .here
  have hE : ∀ x ∈ (sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))]).drop
      (sA.clauses.guarded ++ [(b1, SmtTerm.eq r a, ("if-expr", "then"))]).length,
      hiddenTag x.2.2 = false → Side { sC.clauses with guarded := sC.clauses.guarded ++ [(b2, SmtTerm.eq r a', ("if-expr", "else"))] } x.1 b1 false := by
    rw [hEm]
    have hsub0 : Sub st.clauses.paths sC.clauses.paths := hsubA.trans hsubAC
    intro x hx hh
    rcases List.mem_append.mp hx with hx | hx
    · refine .neg (hsub0 _ hr1) (hsub0 _ hr2) (through_of_gen ?_ ?_ (hthC x hx hh))
      · exact fun q hq => hq
      · exact fun d hd => hd
    · simp only [List.mem_singleton] at hx; subst hx; exact .neg (hsub0 _ hr1) (hsub0 _ hr2) .here
  obtain ⟨hsE, hcE⟩ := mergeCalls_run hO hR hb1 _ _ _ hsD hT hE
  generalize G.mergeCalls o (fun q a => rec o n q [] a none) b1 _ _ _ = E at *
  obtain ⟨u, sE⟩ := E
  dsimp only at *
  have hsub0E : Sub st.clauses.paths sE.clauses.paths := (hsubA.trans hsubAC).trans hcE.paths
  obtain ⟨hsF, hsubF, hQ⟩ := hk a a' hqA hqC sE hsE (hpre _ _ hsub0E hp)
  exact ⟨hsF, hsub0E.trans hsubF, hQ⟩

end

end Sites
end Inox.Rules.Coverage.Gen
