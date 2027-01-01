module

public import Inox.Rules.Coverage.GeneratorReach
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
    {bm b1 tc ec : SmtTerm} {tb eb bl : List SmtTerm} (hb1 : Blk o b1) :
    ∀ (L : List (SmtTerm × SmtTerm)) (s : St), Inv o start e₀ s → MergeCtx o start e₀ s.clauses bm b1 tc ec tb eb bl →
      (∀ p ∈ L, (∀ fi, CallIn o p.1 fi → CallIn o tc fi) ∧ (∀ fi, CallIn o p.2 fi → CallIn o ec fi)) →
      Inv o start e₀ (L.mapM (fun p => G.mergedArg o r b1 bm p.1 p.2) s).2 ∧
      CSub s.clauses (L.mapM (fun p => G.mergedArg o r b1 bm p.1 p.2) s).2.clauses ∧
      (∀ x ∈ s.clauses.guarded, x ∈ (L.mapM (fun p => G.mergedArg o r b1 bm p.1 p.2) s).2.clauses.guarded) ∧
      List.Forall₂ (fun p a => ArgOk o (L.mapM (fun p => G.mergedArg o r b1 bm p.1 p.2) s).2.clauses bm b1 p.1 p.2 a)
        L (L.mapM (fun p => G.mergedArg o r b1 bm p.1 p.2) s).1
  | [], s, hs, _, _ => ⟨hs, CSub.refl _, fun _ h => h, .nil⟩
  | p :: L, s, hs, hctx, hL => by
    simp only [List.mapM_cons, bind_run', pure_run']
    obtain ⟨hs1, hc1, hg1, hok1⟩ := mergedArg_run hO hr hs hb1 hctx (hL p (by simp)).1 (hL p (by simp)).2
    obtain ⟨hs2, hc2, hg2, hok2⟩ := mergedArgs_run hO hr hb1 L _ hs1 (hctx.mono hc1) fun q hq => hL q (by simp [hq])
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

end

end Sites
end Inox.Rules.Coverage.Gen
