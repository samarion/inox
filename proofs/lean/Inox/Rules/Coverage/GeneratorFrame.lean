/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Generator

@[expose] public section

/-!
# The runs of the generator don't read the guarded clauses they are given

The generator appends to the guarded clauses of its state, and reads them only for their number (the
`.ite` case of `rec` takes the lengths `k0` and `k1`, from which `mergeCalls` slices the clauses of the
branches). So a run keeps the guarded clauses it starts with first, and running it where the first of
them are others gives the same result, with those others in front (`Framed`, `framed_levels`). The merge
of the calls (`mergeLoop`) runs on the clauses of the branches set aside; this is what lets a proof about
it put them back.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm

/-- The state `s` with the guarded clauses `L` in place of its first `k`. -/
def withPrefix (s : St) (L : List (SmtTerm × SmtTerm × Tag)) (k : Nat) : St :=
  { s with clauses := { s.clauses with guarded := L ++ s.clauses.guarded.drop k } }

/-- The run of `m` keeps the guarded clauses of the state first, and running it with others in place of
the first `k` of them gives the same result and the same state with those in front. -/
def Framed {α : Type} (m : G α) : Prop :=
  ∀ s, s.clauses.guarded <+: (m s).2.clauses.guarded ∧
    ∀ k ≤ s.clauses.guarded.length, ∀ L, m (withPrefix s L k) = ((m s).1, withPrefix (m s).2 L k)

/-- The shape of `Framed` where all the guarded clauses of the state are replaced. -/
theorem Framed.all {α : Type} {m : G α} (h : Framed m) (s : St) (L : List (SmtTerm × SmtTerm × Tag)) :
    m (withPrefix s L s.clauses.guarded.length) =
      ((m s).1, withPrefix (m s).2 L s.clauses.guarded.length) :=
  (h s).2 _ (Nat.le_refl _) L

@[simp] theorem withPrefix_guarded (s : St) (L : List (SmtTerm × SmtTerm × Tag)) (k : Nat) :
    (withPrefix s L k).clauses.guarded = L ++ s.clauses.guarded.drop k := rfl

theorem withPrefix_zero_nil (s : St) : withPrefix s [] 0 = s := rfl

/-! ## The combinators -/

theorem bind_apply {α β : Type} (m : G α) (f : α → G β) (s : St) : (m >>= f) s = f (m s).1 (m s).2 := rfl
theorem pure_apply {α : Type} (a : α) (s : St) : (pure a : G α) s = (a, s) := rfl
theorem get_apply (s : St) : (get : G St) s = (s, s) := rfl
theorem set_apply (s s' : St) : (set s' : G PUnit) s = (⟨⟩, s') := rfl
theorem modify_apply (f : St → St) (s : St) : (modify f : G PUnit) s = (⟨⟩, f s) := rfl

theorem framed_pure {α : Type} (a : α) : Framed (pure a : G α) :=
  fun _ => ⟨List.prefix_refl _, fun _ _ _ => rfl⟩

theorem framed_bind {α β : Type} {m : G α} {f : α → G β} (hm : Framed m) (hf : ∀ a, Framed (f a)) :
    Framed (m >>= f) := by
  intro s
  obtain ⟨h1, h2⟩ := hm s
  obtain ⟨h3, h4⟩ := hf (m s).1 (m s).2
  refine ⟨h1.trans h3, fun k hk L => ?_⟩
  rw [bind_apply, bind_apply, h2 k hk L]
  exact h4 k (Nat.le_trans hk h1.length_le) L

theorem framed_seq {β : Type} {m : G Unit} {f : G β} (hm : Framed m) (hf : Framed f) :
    Framed (m >>= fun _ => f) :=
  framed_bind hm fun _ => hf

theorem framed_ite {α : Type} {c : Prop} [Decidable c] {m₁ m₂ : G α} (h₁ : Framed m₁) (h₂ : Framed m₂) :
    Framed (if c then m₁ else m₂) := by
  split <;> assumption

/-- A run that reads of the state only what `withPrefix` keeps. -/
theorem framed_get_bind {α : Type} {f : St → G α} (hf : ∀ s, Framed (f s))
    (he : ∀ s L k, f (withPrefix s L k) = f s) : Framed (get >>= f) := by
  intro s
  obtain ⟨h1, h2⟩ := hf s s
  refine ⟨h1, fun k hk L => ?_⟩
  rw [bind_apply, get_apply, bind_apply, get_apply]
  simp only
  rw [he]
  exact h2 k hk L

theorem framed_mapM {α β : Type} {f : α → G β} (hf : ∀ a, Framed (f a)) :
    ∀ xs : List α, Framed (xs.mapM f)
  | [] => framed_pure _
  | x :: xs => by
    rw [List.mapM_cons]
    exact framed_bind (hf x) fun b => framed_bind (framed_mapM hf xs) fun bs => framed_pure _

/-- A change of the clauses that appends to the guarded ones what it reads of the rest. -/
theorem framed_modifyC {f : Clauses → Clauses}
    (hf : ∀ c, ∃ X, (f c).guarded = c.guarded ++ X ∧ ∀ g, f { c with guarded := g } = { f c with guarded := g ++ X }) :
    Framed (G.modifyC f) := by
  intro s
  obtain ⟨X, h1, h2⟩ := hf s.clauses
  refine ⟨by show s.clauses.guarded <+: (f s.clauses).guarded; rw [h1]; exact List.prefix_append _ _,
    fun k hk L => ?_⟩
  show ((), { s with clauses := f { s.clauses with guarded := L ++ s.clauses.guarded.drop k } }) =
    ((), { s with clauses := { f s.clauses with guarded := L ++ (f s.clauses).guarded.drop k } })
  rw [h2, h1, List.drop_append_of_le_length hk, List.append_assoc]

theorem framed_modify_other {f : St → St} (hf : ∀ s, (f s).clauses = s.clauses)
    (hw : ∀ s L k, f (withPrefix s L k) = withPrefix (f s) L k) : Framed (modify f : G Unit) := by
  intro s
  refine ⟨by show s.clauses.guarded <+: (f s).clauses.guarded; rw [hf]; exact List.prefix_refl _,
    fun k hk L => ?_⟩
  show ((), f (withPrefix s L k)) = ((), withPrefix (f s) L k)
  rw [hw]

/-! ## The steps of the generator -/

theorem framed_fresh (o : Ops) (pfx : String) (T : SmtType) : Framed (G.fresh o pfx T) :=
  fun _ => ⟨List.prefix_refl _, fun _ _ _ => rfl⟩

theorem framed_guarded (b e : SmtTerm) (t : Tag) : Framed (G.guarded b e t) :=
  framed_modifyC fun _ => ⟨[(b, e, t)], rfl, fun _ => rfl⟩

theorem framed_defn (e : SmtTerm) (t : Tag) : Framed (G.defn e t) :=
  framed_modifyC fun c => ⟨[], by simp, fun _ => by simp⟩

theorem framed_meaning (l r : SmtTerm) : Framed (G.meaning l r) := by
  unfold G.meaning
  exact framed_ite (framed_pure _) (framed_modifyC fun c => ⟨[], by simp, fun _ => by simp⟩)

theorem framed_outside (e : SmtTerm) : Framed (G.outside e) :=
  framed_modifyC fun c => ⟨[], by simp, fun _ => by simp⟩

theorem framed_noteFailure (f : SmtTerm) : Framed (G.noteFailure f) :=
  framed_modifyC fun c => ⟨[], by simp, fun _ => by simp⟩

theorem framed_quant (p : SmtTerm) (pol : Bool) (inst : Option SmtTerm) (q : SmtTerm) :
    Framed (G.quant p pol inst q) :=
  framed_modifyC fun c => ⟨[], by simp, fun _ => by simp⟩

theorem framed_define (g id cond : SmtTerm) (cs role : String) : Framed (G.define g id cond cs role) :=
  framed_seq (framed_modifyC fun c => ⟨[], by simp, fun _ => by simp⟩) (framed_meaning _ _)

theorem framed_failure (o : Ops) (g cond : SmtTerm) (cs : String) : Framed (G.failure o g cond cs) := by
  unfold G.failure
  refine framed_ite (framed_guarded _ _ _) (framed_bind (framed_fresh _ _ _) fun f => ?_)
  exact framed_seq (framed_modifyC fun c => ⟨[], by simp, fun _ => by simp⟩)
    (framed_seq (framed_guarded _ _ _) (framed_seq (framed_meaning _ _) (framed_defn _ _)))

theorem framed_noteBuild (cls : Option SmtTerm) (v res : SmtTerm) : Framed (G.noteBuild cls v res) := by
  unfold G.noteBuild
  exact framed_ite (framed_modify_other (fun _ => rfl) fun _ _ _ => rfl) (framed_pure _)

theorem framed_noteRead (p re rep : SmtTerm) : Framed (G.noteRead p re rep) :=
  framed_modify_other (fun _ => rfl) fun _ _ _ => rfl

theorem framed_readValue (o : Ops) (p re : SmtTerm) : Framed (G.readValue o p re) := by
  unfold G.readValue
  split
  · exact framed_pure _
  · exact framed_bind (framed_fresh _ _ _) fun q =>
      framed_seq (framed_guarded _ _ _) (framed_seq (framed_meaning _ _) (framed_pure _))

theorem framed_own {α : Type} {m : G α} (hm : Framed m) : Framed (G.own m) := by
  intro s
  obtain ⟨h1, h2⟩ := hm { s with builds := [], reads := [] }
  refine ⟨h1, fun k hk L => ?_⟩
  have h := h2 k hk L
  simp only [G.own, bind_apply, get_apply, set_apply, modify_apply, pure_apply, withPrefix] at h ⊢
  rw [h]

theorem framed_letBound (o : Ops) (p re : SmtTerm) : Framed (letBound o p re) := by
  unfold letBound
  split
  · exact framed_pure _
  · exact framed_bind (framed_fresh _ _ _) fun lt =>
      framed_seq (framed_guarded _ _ _) (framed_seq (framed_meaning _ _) (framed_pure _))

theorem framed_mapArgsM {r : SmtTerm → G SmtTerm} (hr : ∀ a, Framed (r a)) (e : SmtTerm) :
    Framed (mapArgsM r e) :=
  framed_bind (framed_mapM hr _) fun _ => framed_pure _

theorem framed_recOp (o : Ops) {r : SmtTerm → G SmtTerm} (hr : ∀ a, Framed (r a)) (p : SmtTerm)
    (fs : List SmtTerm) (e : SmtTerm) : Framed (recOp o r p fs e) := by
  unfold recOp
  refine framed_bind (framed_mapArgsM hr e) fun res => ?_
  repeat' first
    | exact framed_pure _
    | exact framed_seq (framed_failure _ _ _ _) (framed_pure _)
    | split

theorem framed_recCons (o : Ops) {r : SmtTerm → G SmtTerm} (hr : ∀ a, Framed (r a)) (p : SmtTerm)
    (fs : List SmtTerm) (e : SmtTerm) : Framed (recCons o r p fs e) := by
  unfold recCons
  refine framed_bind (framed_mapArgsM hr e) fun res => framed_bind (framed_fresh _ _ _) fun v =>
    framed_seq (framed_guarded _ _ _) (framed_seq (framed_meaning _ _) (framed_seq (framed_noteBuild _ _ _) ?_))
  repeat' first
    | exact framed_pure _
    | exact framed_bind (hr _) fun _ => framed_seq (framed_failure _ _ _ _) (framed_pure _)
    | split

theorem framed_quotRep (o : Ops) (p re : SmtTerm) : Framed (quotRep o p re) := by
  unfold quotRep
  refine framed_get_bind (fun s => ?_) (fun _ _ _ => rfl)
  repeat' first
    | exact framed_pure _
    | exact framed_bind (framed_fresh _ _ _) fun rep => framed_seq (framed_guarded _ _ _)
        (framed_seq (framed_meaning _ _) (framed_seq (framed_readValue _ _ _)
          (framed_seq (framed_noteRead _ _ _) (framed_pure _))))
    | split

theorem framed_recForall (o : Ops) {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm}
    (hr : ∀ p a pol, Framed (r p a pol)) (p e : SmtTerm) (pol : Option Bool) :
    Framed (recForall o r p e pol) := by
  unfold recForall
  refine framed_bind (framed_mapM (fun a => hr _ _ _) _) fun _ =>
    framed_bind (framed_mapM (fun x => ?_) _) fun _ => framed_pure _
  repeat' first
    | exact hr _ _ _
    | exact framed_seq (framed_quant _ _ _ _) (framed_pure _)
    | exact framed_bind (framed_fresh _ _ _) fun inst => framed_seq (framed_guarded _ _ _)
        (framed_seq (framed_meaning _ _) (framed_seq (framed_quant _ _ _ _) (framed_pure _)))
    | exact framed_bind (framed_fresh _ _ _) fun inst => framed_seq (framed_guarded _ _ _)
        (framed_seq (framed_meaning _ _) (framed_bind (framed_fresh _ _ _) fun ni =>
          framed_seq (framed_defn _ _) (framed_seq (framed_quant _ _ _ _)
            (framed_seq (framed_quant _ _ _ _) (framed_pure _)))))
    | split

/-! ## The merge of the calls -/

theorem framed_mergedBlocker (o : Ops) (mb : List (List SmtTerm × SmtTerm)) (bl : List SmtTerm) :
    Framed (G.mergedBlocker o mb bl) := by
  unfold G.mergedBlocker
  split
  · exact framed_pure _
  · exact framed_bind (framed_fresh _ _ _) fun b =>
      framed_seq (framed_defn _ _) (framed_seq (framed_meaning _ _) (framed_pure _))

theorem framed_mergedArg (o : Ops) {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ∀ q a, Framed (r q a))
    (cond bm ta ea : SmtTerm) : Framed (G.mergedArg o r cond bm ta ea) := by
  unfold G.mergedArg
  refine framed_bind (hr _ _) fun a => ?_
  repeat' first
    | exact framed_pure _
    | exact framed_bind (framed_fresh _ _ _) fun av =>
        framed_seq (framed_guarded _ _ _) (framed_seq (framed_meaning _ _) (framed_pure _))
    | split

theorem framed_mergeLoop (o : Ops) {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ∀ q a, Framed (r q a))
    (cond : SmtTerm) (ms : List (SmtTerm × SmtTerm)) :
    ∀ n ps mb T E, Framed (G.mergeLoop o r cond ms n ps mb T E)
  | 0, _, _, _, _ => by unfold G.mergeLoop; exact framed_pure _
  | n + 1, [], _, _, _ => by unfold G.mergeLoop; exact framed_pure _
  | n + 1, ((tc, tb), (ec, eb)) :: rest, mb, T, E => by
    unfold G.mergeLoop
    refine framed_get_bind (fun s => ?_) (fun _ _ _ => rfl)
    refine framed_ite (framed_mergeLoop o hr cond ms n _ _ _ _) ?_
    exact framed_bind (framed_fresh _ _ _) fun v => framed_bind (framed_mergedBlocker _ _ _) fun bmb =>
      framed_bind (framed_mapM (fun _ => framed_mergedArg o hr _ _ _ _) _) fun args =>
        framed_seq (framed_guarded _ _ _) (framed_seq (framed_meaning _ _) (framed_mergeLoop o hr cond ms n _ _ _ _))

theorem modifyC_apply (f : Clauses → Clauses) (s : St) :
    G.modifyC f s = ((), { s with clauses := f s.clauses }) := rfl

/-- `mergeCalls` keeps the guarded clauses before the `k0`-th, and where the first `k` of them are others,
with `k0` and `k1` shifted as their number, it gives the same result with those in front. -/
theorem mergeCalls_shift (o : Ops) {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ∀ q a, Framed (r q a))
    (cond : SmtTerm) (s : St) {k0 k1 : Nat} (h01 : k0 ≤ k1) :
    s.clauses.guarded.take k0 <+: (G.mergeCalls o r cond k0 k1 s).2.clauses.guarded ∧
    ∀ k ≤ k0, k ≤ s.clauses.guarded.length → ∀ L, G.mergeCalls o r cond (k0 - k + L.length) (k1 - k + L.length) (withPrefix s L k) =
      ((G.mergeCalls o r cond k0 k1 s).1, withPrefix (G.mergeCalls o r cond k0 k1 s).2 L k) := by
  have hT : ∀ k ≤ k0, ∀ L : List (SmtTerm × SmtTerm × Tag),
      ((L ++ s.clauses.guarded.drop k).drop (k0 - k + L.length)).take (k1 - k + L.length - (k0 - k + L.length)) =
        (s.clauses.guarded.drop k0).take (k1 - k0) := by
    intro k hk L
    rw [show k0 - k + L.length = L.length + (k0 - k) by omega,
      show k1 - k + L.length - (L.length + (k0 - k)) = k1 - k0 by omega, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
    congr 2; omega
  have hE : ∀ k ≤ k0, ∀ L : List (SmtTerm × SmtTerm × Tag),
      (L ++ s.clauses.guarded.drop k).drop (k1 - k + L.length) = s.clauses.guarded.drop k1 := by
    intro k hk L
    rw [show k1 - k + L.length = L.length + (k1 - k) by omega, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
    congr 1; omega
  have hP : ∀ k ≤ k0, ∀ L : List (SmtTerm × SmtTerm × Tag),
      (L ++ s.clauses.guarded.drop k).take (k0 - k + L.length) = L ++ (s.clauses.guarded.take k0).drop k := by
    intro k hk L
    rw [show k0 - k + L.length = L.length + (k0 - k) by omega, List.take_append,
      List.take_of_length_le (by omega), List.drop_take, Nat.add_sub_cancel_left]
  have hA : ∀ (Y : List (SmtTerm × SmtTerm × Tag)) (t : St) (k : Nat) (L : List (SmtTerm × SmtTerm × Tag)),
      G.modifyC (fun c => { c with guarded := L ++ Y.drop k }) (withPrefix t L k) =
        ((), withPrefix (G.modifyC (fun c => { c with guarded := Y }) t).2 L k) := fun _ _ _ _ => rfl
  have hB : ∀ (X Y : List (SmtTerm × SmtTerm × Tag)) (t : St) (k : Nat), k ≤ t.clauses.guarded.length →
      ∀ L, G.modifyC (fun c => { c with guarded := c.guarded ++ X ++ Y }) (withPrefix t L k) =
        ((), withPrefix (G.modifyC (fun c => { c with guarded := c.guarded ++ X ++ Y }) t).2 L k) :=
    fun X Y t k hk L => ((framed_modifyC fun _ => ⟨X ++ Y, by simp, fun _ => by simp⟩) t).2 k hk L
  let s0 := (G.modifyC (fun c => { c with guarded := s.clauses.guarded.take k0 }) s).2
  have hs0 : s0.clauses.guarded = s.clauses.guarded.take k0 := rfl
  refine ⟨?_, fun k hk hkg L => ?_⟩
  · simp only [G.mergeCalls, bind_apply, get_apply]
    by_cases hm : (toMerge o ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1)).isEmpty = true
    · simp only [hm, ↓reduceIte]; exact List.take_prefix _ _
    · rw [Bool.not_eq_true] at hm
      simp only [hm, Bool.false_eq_true, ↓reduceIte]
      simp only [bind_apply]
      rw [modifyC_apply]
      exact List.IsPrefix.trans ((framed_mergeLoop o hr cond _ _ _ _ _ _) s0).1
        (List.prefix_append_of_prefix (List.prefix_append_of_prefix (List.prefix_refl _)))
  · simp only [G.mergeCalls, bind_apply, get_apply, withPrefix_guarded, hT k hk L, hE k hk L, hP k hk L]
    have hm : (withPrefix s L k).clauses.meanings = s.clauses.meanings := rfl
    rw [hm]
    by_cases hm : (toMerge o ((s.clauses.guarded.drop k0).take (k1 - k0)) (s.clauses.guarded.drop k1)).isEmpty = true
    · simp only [hm, ↓reduceIte]; rfl
    · rw [Bool.not_eq_true] at hm
      simp only [hm, Bool.false_eq_true, ↓reduceIte]
      simp only [bind_apply]
      rw [hA]
      have hk0 : k ≤ s0.clauses.guarded.length := by
        rw [hs0, List.length_take]; omega
      rw [((framed_mergeLoop o hr cond _ _ _ _ _ _) s0).2 k hk0 L]
      exact hB _ _ _ _ (Nat.le_trans hk0 ((framed_mergeLoop o hr cond _ _ _ _ _ _) s0).1.length_le) L

/-- What `mergeCalls` gives of the shifted runs (`mergeCalls_shift`), of any run of two lengths. -/
def Shifted {α : Type} (M : Nat → Nat → G α) : Prop :=
  ∀ s k0 k1, k0 ≤ k1 → s.clauses.guarded.take k0 <+: (M k0 k1 s).2.clauses.guarded ∧
    ∀ k ≤ k0, k ≤ s.clauses.guarded.length → ∀ L, M (k0 - k + L.length) (k1 - k + L.length) (withPrefix s L k) =
      ((M k0 k1 s).1, withPrefix (M k0 k1 s).2 L k)

theorem shifted_mergeCalls (o : Ops) {r : SmtTerm → SmtTerm → G SmtTerm} (hr : ∀ q a, Framed (r q a))
    (cond : SmtTerm) : Shifted (G.mergeCalls o r cond) :=
  fun s _ _ h01 => mergeCalls_shift o hr cond s h01

/-- The run of the branches of a conditional, from the number of the guarded clauses before the first
(`k0`): it takes that number and the one before the second branch (`k1`), which are shifted where
the first clauses are others. -/
theorem framed_branches {α β γ δ : Type} {A : G α} {gA : α → G Unit} {C : α → G β} {gC : α → β → G Unit}
    {M : Nat → Nat → G δ} {K : α → β → δ → G γ} (hA : Framed A) (hgA : ∀ a, Framed (gA a))
    (hC : ∀ a, Framed (C a)) (hgC : ∀ a b, Framed (gC a b)) (hM : Shifted M) (hK : ∀ a b d, Framed (K a b d)) :
    Framed (get >>= fun s0 => A >>= fun a => gA a >>= fun _ => get >>= fun s2 => C a >>= fun b =>
      gC a b >>= fun _ => M s0.clauses.guarded.length s2.clauses.guarded.length >>= fun d => K a b d) := by
  intro s
  obtain ⟨p1, e1⟩ := hA s
  obtain ⟨p2, e2⟩ := hgA (A s).1 (A s).2
  obtain ⟨p3, e3⟩ := hC (A s).1 (gA (A s).1 (A s).2).2
  obtain ⟨p4, e4⟩ := hgC (A s).1 (C (A s).1 (gA (A s).1 (A s).2).2).1 (C (A s).1 (gA (A s).1 (A s).2).2).2
  have p12 := p1.trans p2
  have p14 := (p12.trans p3).trans p4
  obtain ⟨p5, e5⟩ := hM (gC (A s).1 (C (A s).1 (gA (A s).1 (A s).2).2).1 (C (A s).1 (gA (A s).1 (A s).2).2).2).2
    s.clauses.guarded.length (gA (A s).1 (A s).2).2.clauses.guarded.length p12.length_le
  rw [← List.prefix_iff_eq_take.1 p14] at p5
  obtain ⟨p6, e6⟩ := hK (A s).1 (C (A s).1 (gA (A s).1 (A s).2).2).1
    (M s.clauses.guarded.length (gA (A s).1 (A s).2).2.clauses.guarded.length
      (gC (A s).1 (C (A s).1 (gA (A s).1 (A s).2).2).1 (C (A s).1 (gA (A s).1 (A s).2).2).2).2).1
    (M s.clauses.guarded.length (gA (A s).1 (A s).2).2.clauses.guarded.length
      (gC (A s).1 (C (A s).1 (gA (A s).1 (A s).2).2).1 (C (A s).1 (gA (A s).1 (A s).2).2).2).2).2
  refine ⟨by simp only [bind_apply, get_apply]; exact p5.trans p6, fun k hk L => ?_⟩
  have hk2 := Nat.le_trans hk p12.length_le
  have hk4 := Nat.le_trans hk p14.length_le
  simp only [bind_apply, get_apply]
  rw [e1 k hk L, e2 k (Nat.le_trans hk p1.length_le) L, e3 k hk2 L, e4 k (Nat.le_trans hk2 p3.length_le) L]
  simp only [withPrefix_guarded, List.length_append, List.length_drop]
  rw [show L.length + (s.clauses.guarded.length - k) = s.clauses.guarded.length - k + L.length by omega,
    show L.length + ((gA (A s).1 (A s).2).2.clauses.guarded.length - k) =
      (gA (A s).1 (A s).2).2.clauses.guarded.length - k + L.length by omega]
  rw [e5 k hk hk4 L]
  exact e6 k (Nat.le_trans hk p5.length_le) L


end Inox.Rules.Coverage.Gen
