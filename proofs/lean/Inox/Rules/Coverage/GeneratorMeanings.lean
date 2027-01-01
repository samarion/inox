/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach
public import Inox.Rules.Coverage.GeneratorClash
public import Inox.Rules.Coverage.GeneratorPrinted

@[expose] public section

/-!
# The conditions of the paths, as the checker reads them

`bodySites_reach` (`GeneratorReach.lean`) gives each call that a template emits a `Reach` derivation under
the source conditions whose generated forms define the blockers on its path (`PathLits`, `Origin`). The check
reads these conditions by their values (`red`) under the literals of the blocker, which its definition
`(= b (and g c))` gives of the generated condition `c`. This file links the two where the generator keeps the
structure of a condition (`Keep`): `rec` gives back the condition itself (`rec_keep`), and the literals of
the generated forms give the source conditions their values (`Dec`, `dec_of_pathLits`). `dec_of_under` does it
under the literals that the check makes of the blocker, following the definitions that the certificate prints
(`PrintedAs`), and `site_red` puts it together for a site, with its call the plain source call where the
generator keeps the arguments (`site_call_keep`).

Where `rec` replaces a condition by a fresh Boolean symbol (a conjunction, a disjunction, an `ite` or an
implication that mentions calls), the literals of the blocker are about that symbol, whose meaning the checker
doesn't put back (`bindsOf` leaves out the Boolean constants): the eighth gap of `accepted-rules.md`.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

/-! ## Terms without marks -/

/-- No subterm of `t` is the mark of an assumption or of a let. -/
inductive Unmarked : SmtTerm → Prop
  | mk {t : SmtTerm} : markOf t = none → (∀ a ∈ argsOf t, Unmarked a) → Unmarked t

theorem withArgsOf_argsOf (t : SmtTerm) : withArgsOf t (argsOf t) = t := by
  cases t <;> rfl

theorem plainOf_unmarked : ∀ {t : SmtTerm}, Unmarked t → plainOf t = t
  | t, .mk hm ha => by
    rw [plainOf_none hm]
    have : (argsOf t).map plainOf = argsOf t := by
      conv => rhs; rw [← List.map_id (argsOf t)]
      exact List.map_congr_left fun a h => plainOf_unmarked (ha a h)
    rw [this, withArgsOf_argsOf]
termination_by t => sizeOf t
decreasing_by exact argsOf_lt ‹_›

/-! ## The conditions that the generator gives back -/

/-- What `m` gives, whatever the state. -/
def Ret {α : Type} (m : G α) (a : α) : Prop := ∀ st, (m st).1 = a

theorem ret_pure {α : Type} (a : α) : Ret (pure a : G α) a := fun _ => rfl

theorem ret_bind {α β : Type} {m : G α} {f : α → G β} {a : α} {b : β} (hm : Ret m a) (hf : Ret (f a) b) :
    Ret (m >>= f) b := fun st => by
  show (f (m st).1 (m st).2).1 = b
  rw [hm st]; exact hf _

theorem ret_seq {α β : Type} {m : G α} {f : α → G β} {b : β} (hf : ∀ a, Ret (f a) b) : Ret (m >>= f) b :=
  fun _ => hf _ _

theorem ret_mapM {f : SmtTerm → G SmtTerm} : ∀ {l : List SmtTerm}, (∀ a ∈ l, Ret (f a) a) → Ret (l.mapM f) l
  | [], _ => ret_pure _
  | a :: l, h => by
    rw [List.mapM_cons]
    refine ret_bind (h a (by simp)) (ret_bind (ret_mapM fun a ha => h a (by simp [ha])) (ret_pure _))

/-- The operators that `rec` walks by `recOp`. -/
def opCase : SmtTerm → Bool
  | .not _ | .imp _ _ | .and _ _ | .or _ _ | .ite _ _ _ => false
  | _ => true

/-- The conditions that `rec`, with the facts `fs`, gives back as they are: operators (`recOp`), calls
among them, of such arguments; negations; and the simple `ite`, conjunctions, disjunctions and implications
that `andC`, `orC` and `impliesC` rebuild as they are. -/
inductive Keep (o : Ops) (fs : List SmtTerm) : SmtTerm → Prop
  | op {e : SmtTerm} : o.special e = false → assumeOf e = none → letOf e = none → opCase e = true →
      (∀ a ∈ argsOf e, Keep o fs a) → Keep o fs e
  | not {x : SmtTerm} : o.special (.not x) = false → Keep o fs x → Keep o fs (.not x)
  | ite {c a b : SmtTerm} : o.special (.ite c a b) = false → assumeOf (.ite c a b) = none →
      letOf (.ite c a b) = none → isSimple o fs (.ite c a b) = true → Keep o fs (.ite c a b)
  | and {x y : SmtTerm} : o.special (.and x y) = false →
      (simpleGroups o fs (andParts (.and x y)) conjunctsF).map andC = [.and x y] →
      andOf (andParts (.and x y)) = .and x y → Keep o fs (.and x y)
  | or {x y : SmtTerm} : o.special (.or x y) = false →
      (simpleGroups o fs (orParts (.or x y)) negatedF).map orC = [.or x y] →
      orOf (orParts (.or x y)) = .or x y → Keep o fs (.or x y)
  | imp {l r : SmtTerm} : o.special (.imp l r) = false → isSimple o fs (.imp l r) = true → Keep o fs l →
      Keep o fs r → impliesC 1000 l r = .imp l r → Keep o fs (.imp l r)

theorem ret_recOp {o : Ops} {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (h : ∀ a ∈ argsOf e, Ret (r a) a) : Ret (recOp o r p fs e) e := by
  unfold recOp mapArgsM
  refine ret_bind (ret_bind (ret_mapM h) (ret_pure _)) ?_
  rw [withArgsOf_argsOf]
  split
  · split
    · exact ret_pure _
    · split
      · exact ret_seq fun _ => ret_pure _
      · exact ret_pure _
  · exact ret_pure _

theorem ret_outside (e : SmtTerm) : Ret (do G.outside e; pure e : G SmtTerm) e := ret_seq fun _ => ret_pure _

/-- **The generator gives back the conditions that it keeps**, at any depth. -/
theorem rec_keep {o : Ops} {fs : List SmtTerm} {x : SmtTerm} (h : Keep o fs x) :
    ∀ n p pol, Ret (rec o n p fs x pol) x := by
  induction h with
  | @op e hs ha hl hc _ ih =>
    intro n p pol
    cases n with
    | zero => rw [rec]; exact ret_outside e
    | succ n =>
      unfold rec
      simp only [hs, Bool.false_eq_true, ↓reduceIte, ha, hl]
      split
      all_goals first
        | (simp [opCase] at hc; done)
        | exact ret_recOp fun a h => ih a h n p none
  | @not x hs _ ih =>
    intro n p pol
    cases n with
    | zero => rw [rec]; exact ret_outside _
    | succ n =>
      unfold rec
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      exact ret_bind (ih n p _) (ret_pure _)
  | @ite c a b hs ha hl hsim =>
    intro n p pol
    cases n with
    | zero => rw [rec]; exact ret_outside _
    | succ n =>
      unfold rec
      simp only [hs, Bool.false_eq_true, ↓reduceIte, ha, hl, hsim]
      exact ret_pure _
  | @and x y hs hg hof =>
    intro n p pol
    cases n with
    | zero => rw [rec]; exact ret_outside _
    | succ n =>
      unfold rec
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have ha : assumeOf (.and x y) = none := rfl
      have hl : letOf (.and x y) = none := rfl
      simp only [ha, hl]
      cases n with
      | zero => rw [recAnd]; rw [hof]; exact ret_outside _
      | succ n => rw [recAnd]; simp only [hg]; exact ret_pure _
  | @or x y hs hg hof =>
    intro n p pol
    cases n with
    | zero => rw [rec]; exact ret_outside _
    | succ n =>
      unfold rec
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have ha : assumeOf (.or x y) = none := rfl
      have hl : letOf (.or x y) = none := rfl
      simp only [ha, hl]
      cases n with
      | zero => rw [recOr]; rw [hof]; exact ret_outside _
      | succ n => rw [recOr]; simp only [hg]; exact ret_pure _
  | @imp l r hs hsim _ _ hi ihl ihr =>
    intro n p pol
    cases n with
    | zero => rw [rec]; exact ret_outside _
    | succ n =>
      unfold rec
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have ha : assumeOf (.imp l r) = none := rfl
      have hl : letOf (.imp l r) = none := rfl
      simp only [ha, hl, hsim, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ret_bind (ihl n p none) (ret_bind (ihr n p none) ?_)
      rw [hi]; exact ret_pure _

/-- What the generator made of a condition that it keeps is that condition. -/
theorem out_keep {o : Ops} {x c : SmtTerm} (h : ∀ fs, Keep o fs x) (ho : Out o x c) : c = x := by
  obtain ⟨n, p, fs, pol, st, rfl⟩ := ho
  exact rec_keep (h fs) n p pol st

/-! ## The values of the source conditions on a path -/

/-- The literals `K`, where the generated condition `c` holds, give the source conditions `extra` their values. -/
def Linked (K : List (SmtTerm × Bool)) (w : SmtTerm → SmtTerm) (c : SmtTerm) (extra : List (SmtTerm × Bool)) : Prop :=
  Holds K (w c) → ∀ l ∈ extra, Dec K (w (plainOf l.1)) l.2

section
variable {o : Ops} {K : List (SmtTerm × Bool)} {w : SmtTerm → SmtTerm}

/-- The condition of an `ite` that the generator keeps, where it holds. -/
theorem linked_pos {x c : SmtTerm} (hx : ∀ fs, Keep o fs x) (hu : Unmarked x) (ho : Out o x c) :
    Linked K w c [(x, true)] := by
  intro h l hl
  simp only [List.mem_singleton] at hl; subst hl
  rw [out_keep hx ho] at h
  rw [plainOf_unmarked hu]; exact h.dec

/-- The condition of an `ite` that the generator keeps, where its negation holds. -/
theorem linked_neg (hF : NoFalse K) (hw : Homo w) {x c : SmtTerm} (hx : ∀ fs, Keep o fs x) (hu : Unmarked x)
    (hn : negClear 1000 x = true) (ho : Out o x c) : Linked K w (notC c) [(x, false)] := by
  intro h l hl
  simp only [List.mem_singleton] at hl; subst hl
  rw [out_keep hx ho] at h
  rw [plainOf_unmarked hu]; exact dec_of_holds_notC hF hw hn h

/-- A group of operands of a conjunction that the generator keeps, where it holds. -/
theorem linked_andG (hF : NoFalse K) (hw : Homo w) {g : List SmtTerm} {x' : SmtTerm}
    (hx : ∀ fs, Keep o fs (andC g)) (hu : ∀ q ∈ g, Unmarked q) (ho : Out o (andC g) x') :
    Linked K w x' (g.map (·, true)) := by
  intro h l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  rw [out_keep hx ho] at h
  rw [plainOf_unmarked (hu q hq)]; exact dec_of_holds_andC hF hw h q hq

theorem orParts_foldr : ∀ {xs : List SmtTerm}, (∀ x ∈ xs, x ≠ .Boolean false) →
    orParts (xs.foldr .or (.Boolean false)) = xs
  | [], _ => by simp [orParts]
  | x :: xs, h => by
    simp only [List.foldr_cons, orParts]
    rw [orParts_foldr fun y hy => h y (by simp [hy])]

/-- Where the negation of a disjunction holds, the negation of each of its operands does. -/
theorem holds_negate_of_orC (hF : NoFalse K) (hw : Homo w) {g : List SmtTerm} (h : Holds K (w (notC (orC g)))) :
    ∀ q ∈ g, orFlat q = [q] → q ≠ .Boolean false →
      Holds K (w (negate 1000 q)) ∨ Holds K (w (negate 999 q)) := by
  rw [orC_eq] at h
  have hno : ∀ x ∈ simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat), x ≠ .Boolean false := by
    intro x hx
    unfold simpler at hx
    simp only [List.mem_eraseDups] at hx
    have : x ∈ List.filter (· != SmtTerm.Boolean false) (g.flatMap orFlat) := by
      split at hx
      · exact List.mem_of_mem_take hx
      · exact hx
    simpa using (List.mem_filter.mp this).2
  have hres : ∀ x ∈ simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat),
      Holds K (w (negate 1000 x)) ∨ Holds K (w (negate 999 x)) := by
    generalize simpler (.Boolean false) (.Boolean true) (g.flatMap orFlat) = xs at h hno ⊢
    rcases xs with _ | ⟨y, _ | ⟨z, zs⟩⟩
    · simp
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact .inl h
    · intro x hx
      refine .inr ?_
      have h' : Holds K (w (negate 1000 ((y :: z :: zs).foldr .or (.Boolean false)))) := h
      simp only [List.foldr_cons] at h'
      unfold negate at h'
      simp only at h'
      have hp : orParts (.or y (.or z (zs.foldr .or (.Boolean false)))) = y :: z :: zs := by
        have := orParts_foldr (xs := y :: z :: zs) hno
        simpa using this
      rw [hp] at h'
      exact holds_andC hF hw h' _ (List.mem_map_of_mem hx)
  intro q hq hf hq0
  have hmem : q ∈ g.flatMap orFlat := List.mem_flatMap.mpr ⟨q, hq, by simp [hf]⟩
  rcases simpler_complete hmem hq0 with ht | hq'
  · rcases hres _ ht with h | h <;>
    · simp only [negate, Bool.not_true] at h
      rw [hw.bool] at h
      exact (not_holds_false hF h).elim
  · exact hres _ hq'

/-- A group of operands of a disjunction that the generator keeps, where its negation holds: each operand is
false, and where it is a negation `(not y)`, `y` is true. -/
theorem linked_orG (hF : NoFalse K) (hw : Homo w) {g : List SmtTerm} {x' : SmtTerm}
    (hx : ∀ fs, Keep o fs (orC g))
    (hq : ∀ q ∈ g, Unmarked q ∧ orFlat q = [q] ∧ q ≠ .Boolean false ∧ negClear 1000 q = true ∧
      negClear 999 q = true)
    (ho : Out o (orC g) x') : Linked K w (notC x') (g.flatMap orLits) := by
  intro h l hl
  rw [out_keep hx ho] at h
  obtain ⟨q, hqg, hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨hu, hf, h0, hn1, hn2⟩ := hq q hqg
  have hneg := holds_negate_of_orC hF hw h q hqg hf h0
  unfold orLits at hl
  simp only [List.mem_cons] at hl
  rcases hl with rfl | hl
  · rw [plainOf_unmarked hu]
    rcases hneg with h | h
    · exact dec_of_holds_negate hF hw 1000 q hn1 h
    · exact dec_of_holds_negate hF hw 999 q hn2 h
  · split at hl
    · next y =>
      simp only [List.mem_singleton] at hl; subst hl
      have hy : Unmarked y := by cases hu with | mk _ ha => exact ha y (by simp [argsOf])
      rw [plainOf_unmarked hy]
      rcases hneg with h | h <;>
      · simp only [negate] at h; exact h.dec
    · simp at hl

/-- **The literals of the blockers on a path give the source conditions of the path their values**: where the
literals `K` make the blocker `g` hold, and the definition of each blocker makes its path and its condition hold
where it holds (as `closeK` does with the definitions `(= b (and g c))`, `holds_path`), each condition of the
path, of which the literals of the generated one give the source ones (`Linked`), has its value. -/
theorem dec_of_pathLits {start : SmtTerm} {P : List PathRow}
    (hdef : ∀ b g c t, (b, g, c, t) ∈ P → Holds K (w b) → Holds K (w g) ∧ Holds K (w c))
    (hlink : ∀ b g c t extra, (b, g, c, t) ∈ P → Origin o c extra → Linked K w c extra)
    {g : SmtTerm} {L : List (SmtTerm × Bool)} (hp : PathLits o start P g L) (hg : Holds K (w g)) :
    ∀ l ∈ L, Dec K (w (plainOf l.1)) l.2 := by
  induction hp with
  | start => simp
  | @step g' b cond t L' extra _ hrow hor ih =>
    obtain ⟨hg', hc⟩ := hdef _ _ _ _ hrow hg
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact ih hg' l hl
    · exact hlink _ _ _ _ _ hrow hor hc l hl

/-- **A site is reached by `reachesW`** under literals that make its blocker hold, where they are coherent and the
conditions of the path are linked. -/
theorem reachesW_of_site {start e₀ : SmtTerm} {P : List PathRow} (hO : Hyp o) (hK : Coherent K)
    (hdef : ∀ b g c t, (b, g, c, t) ∈ P → Holds K (w b) → Holds K (w g) ∧ Holds K (w c))
    (hlink : ∀ b g c t extra, (b, g, c, t) ∈ P → Origin o c extra → Linked K w c extra)
    {g fi : SmtTerm} (hs : Site o start e₀ P g fi) (hg : Holds K (w g)) :
    ∃ s, o.call s = true ∧ reachesW w K (w (plainOf s)) true (plainOf e₀) = true ∧
      ∃ as, List.Forall₂ (Out o) (argsOf s) as ∧ fi = withArgsOf s as := by
  obtain ⟨L, s, hL, hr, hc, has⟩ := hs.reach hO
  exact ⟨s, hc, reachesW_of_reach_dec w hK (fun x b hx => dec_of_pathLits hdef hlink hL hg (x, b) hx) hr, has⟩

end

/-! ## The literals under the blocker, as the check makes them -/

/-- `PathLits`, with the number of blockers on the way. -/
inductive PathLitsD (o : Ops) (start : SmtTerm) (P : List PathRow) : Nat → SmtTerm → List (SmtTerm × Bool) → Prop
  | start : PathLitsD o start P 0 start []
  | step {m : Nat} {g b cond : SmtTerm} {t : Tag} {L extra : List (SmtTerm × Bool)} : PathLitsD o start P m g L →
      (b, g, cond, t) ∈ P → Origin o cond extra → PathLitsD o start P (m + 1) b (L ++ extra)

theorem PathLits.depth {o : Ops} {start : SmtTerm} {P : List PathRow} {g : SmtTerm} {L : List (SmtTerm × Bool)}
    (h : PathLits o start P g L) : ∃ m, PathLitsD o start P m g L := by
  induction h with
  | start => exact ⟨0, .start⟩
  | step _ hr ho ih => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, .step hm hr ho⟩

theorem holds_const {K : List (SmtTerm × Bool)} {s : native_String} {T : SmtType} (h : Holds K (.UConst s T)) :
    (.UConst s T, true) ∈ K := by
  cases h with
  | lits h => exact h.self

theorem holds_mono {K K' : List (SmtTerm × Bool)} (hK : ∀ l ∈ K, l ∈ K') {t : SmtTerm} (h : Holds K t) :
    Holds K' t := by
  induction h with
  | lits h => exact .lits fun l hl => hK l (h l hl)
  | and _ _ ihx ihy => exact .and ihx ihy
  | tt => exact .tt

section
variable {o : Ops} {K : List (SmtTerm × Bool)} {w : SmtTerm → SmtTerm}

/-- **The definitions of the blockers, which `closeK` follows, give the conditions of the path their values**:
where the literals `X` make the blocker `g` true, at the end of a path of `m` blockers, each defined (`defs`) as
the conjunction of its path and its condition, seen through `w`, whose paths are constants, `closeK` with
at least `m` rounds makes known what gives each source condition of the path its value. -/
theorem dec_of_closeK (hF : NoFalse K) (hw : Homo w) {start : SmtTerm} {P : List PathRow}
    {defs : List (SmtTerm × SmtTerm)}
    (hrow : ∀ b g c t, (b, g, c, t) ∈ P → (w b, w (andC [g, c])) ∈ defs)
    (hconst : ∀ b g c t, (b, g, c, t) ∈ P → ∃ s T, w g = .UConst s T)
    (hlink : ∀ b g c t extra, (b, g, c, t) ∈ P → Origin o c extra → Linked K w c extra)
    {m : Nat} {g : SmtTerm} {L : List (SmtTerm × Bool)} (hp : PathLitsD o start P m g L) :
    ∀ N X, m ≤ N → (w g, true) ∈ X → (∀ l ∈ closeK defs N X, l ∈ K) → ∀ l ∈ L, Dec K (w (plainOf l.1)) l.2 := by
  induction hp with
  | start => simp
  | @step m g' b cond t L' extra _ hrow' hor ih =>
    intro N X hN hb hX
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hsub := closeK_def defs hb (hrow _ _ _ _ hrow') N'
    have hX' : ∀ l ∈ closeK defs N' (lits (w (andC [g', cond])) true), l ∈ K := fun l hl => hX l (hsub l hl)
    have hin : ∀ l ∈ lits (w (andC [g', cond])) true, l ∈ K := fun l hl => hX' l (closeK_sub defs N' l hl)
    obtain ⟨hg', hc⟩ := holds_path hF hw (.lits hin)
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨s', T', hs'⟩ := hconst _ _ _ _ hrow'
      have hF' : NoFalse (lits (w (andC [g', cond])) true) := fun h => hF (hin _ h)
      have hg'' := (holds_path hF' hw (.lits fun l hl => hl)).1
      rw [hs'] at hg''
      have hmem := holds_const hg''
      rw [← hs'] at hmem
      exact ih N' _ (by omega) hmem hX' l hl
    · exact hlink _ _ _ _ _ hrow' hor hc l hl

/-- The same, under the literals that the check makes of the blocker (`Paths.under`, `Paths.withNorm`),
where the path has no more blockers than `closeK` takes rounds. -/
theorem dec_of_under (p : Paths) {g : SmtTerm} (hF : NoFalse (p.withNorm (p.under (w g)))) (hw : Homo w)
    {start : SmtTerm} {P : List PathRow} (hrow : ∀ b g c t, (b, g, c, t) ∈ P → (w b, w (andC [g, c])) ∈ p.defs)
    (hconst : ∀ b g c t, (b, g, c, t) ∈ P → ∃ s T, w g = .UConst s T)
    (hlink : ∀ b g' c t extra, (b, g', c, t) ∈ P → Origin o c extra → Linked (p.withNorm (p.under (w g))) w c extra)
    {m : Nat} {L : List (SmtTerm × Bool)} (hp : PathLitsD o start P m g L)
    (hm : m ≤ p.defs.length + p.ones.length) :
    ∀ l ∈ L, Dec (p.withNorm (p.under (w g))) (w (plainOf l.1)) l.2 :=
  dec_of_closeK hF hw (fun b g c t h => List.mem_append_left _ (hrow b g c t h)) hconst hlink hp _ _ hm
    (by unfold lits; exact List.mem_cons_self)
    fun l hl => withNorm_sub p _ l (under_sub p _ l hl)

end

/-- The definitions of the paths that a certificate prints, among the steps before a target, are those
that the check reads (`doneDefs`). -/
theorem defs_of_printed {w : SmtTerm → SmtTerm} {c : Clauses} {ts : List Eo.Term} {sts done : List Extend.Step}
    (h : PrintedAs w c ts sts) (hd : ∀ st ∈ sts, st ∈ done) :
    ∀ b g cond t, (b, g, cond, t) ∈ c.paths → (w b, w (andC [g, cond])) ∈ doneDefs done := by
  intro b g cond t hx
  obtain ⟨B, R, hs, hB, hR⟩ := h.paths _ hx
  refine List.mem_filterMap.mpr ⟨_, hd _ hs, ?_⟩
  simp [hB, hR]

/-! ## The call of the certificate -/

theorem forall₂_out_keep {o : Ops} : ∀ {l as : List SmtTerm}, List.Forall₂ (Out o) l as →
    (∀ a ∈ l, ∀ fs, Keep o fs a) → as = l
  | [], [], .nil, _ => rfl
  | a :: _, _ :: _, .cons ho h, hk => by
    rw [out_keep (hk a (by simp)) ho, forall₂_out_keep h (fun x hx => hk x (by simp [hx]))]

/-- Where the generator keeps the arguments of a call, the call that it emits is the source's. -/
theorem site_call_keep {o : Ops} {s : SmtTerm} {as : List SmtTerm} (h : List.Forall₂ (Out o) (argsOf s) as)
    (hk : ∀ a ∈ argsOf s, ∀ fs, Keep o fs a) : withArgsOf s as = s := by
  rw [forall₂_out_keep h hk, withArgsOf_argsOf]

/-- **A site, under the literals that the check makes of its blocker**: the check reads the conditions of its
path by their values (`red`) where they don't clash (`clashK`, else the check accepts the call for that, and
`NoHiddenClash` for the two forms that it doesn't look for), where the literals are closed (`ClosedB`,
`closedB_under`), and where the generator keeps the arguments of the call and the call has no marks, the call that it emits is the plain source call, which evaluation reaches (`Reach`). So, where `w`
is the substitution of the parameters on these source terms, the site meets the premise of
`enablesSemBQ_of_reach`. -/
theorem site_red {o : Ops} (hO : Hyp o) (p : Paths) {w : SmtTerm → SmtTerm} (hw : Homo w)
    {start e₀ g fi : SmtTerm} {P : List PathRow}
    (hC : ClosedB (p.withNorm (p.under (w g)))) (hcl : clashK (p.withNorm (p.under (w g))) = false)
    (hH : NoHiddenClash (p.withNorm (p.under (w g))))
    (hrow : ∀ b g' c t, (b, g', c, t) ∈ P → (w b, w (andC [g', c])) ∈ p.defs)
    (hconst : ∀ b g' c t, (b, g', c, t) ∈ P → ∃ s T, w g' = .UConst s T)
    (hlink : ∀ b g' c t extra, (b, g', c, t) ∈ P → Origin o c extra → Linked (p.withNorm (p.under (w g))) w c extra)
    (hdepth : ∀ m L, PathLitsD o start P m g L → m ≤ p.defs.length + p.ones.length)
    (hs : Site o start e₀ P g fi) :
    ∃ L s, (∀ x v, (x, v) ∈ L → red (p.withNorm (p.under (w g))) (w (plainOf x)) = .Boolean v) ∧
      Reach L true e₀ (plainOf s) ∧ o.call s = true ∧
      ((∀ a ∈ argsOf s, ∀ fs, Keep o fs a) → Unmarked s → fi = plainOf s) := by
  have hF := noFalse_of_clashK hcl
  obtain ⟨L, s, hL, hr, hc, as, has, hfi⟩ := hs.reach hO
  obtain ⟨m, hm⟩ := hL.depth
  refine ⟨L, s, fun x v hx => red_of_dec_clash hC hcl hH (dec_of_under p hF hw hrow hconst hlink hm (hdepth m L hm) (x, v) hx),
    hr, hc, fun hk hu => ?_⟩
  rw [hfi, site_call_keep has hk, plainOf_unmarked hu]

end Sites

end Inox.Rules.Coverage.Gen
