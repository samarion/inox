/- Copyright 2009-2026 EPFL, Lausanne -/
module
public import Inox.Rules.Coverage.GeneratorReach
import all Inox.Semantics
import all Cpc.SmtEval

@[expose] public section

/-!
# The cost of a term, which pays for the walks of the refinements of its calls

`costW o C t`: one for each node of `t` outside of binders (as `termSize`), and for each call, `C` of its
function at the cost of its arguments: what the walk of the refinement of the call costs. With `C f m` the cost of
the template of `f` where its parameters cost `m`, by recursion on the declaration order, a refinement costs less
than its call (`costW_subst`), so the budget `β := costW` pays for the walks (`Budget`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh

/-- The cost of `t`, where a call of `f` whose arguments cost `s` costs `C f s` more. -/
def costW (o : Ops) (C : SmtTerm → Nat → Nat) (t : SmtTerm) : Nat :=
  let s := ((argsOf t).attach.map fun ⟨a, _⟩ => costW o C a).sum
  1 + s + (if o.call t then C (spine t).1 s else 0)
termination_by sizeOf t
decreasing_by exact argsOf_lt ‹_›

theorem costW_eq (o : Ops) (C : SmtTerm → Nat → Nat) (t : SmtTerm) :
    costW o C t = 1 + ((argsOf t).map (costW o C)).sum +
      (if o.call t then C (spine t).1 ((argsOf t).map (costW o C)).sum else 0) := by
  rw [costW]; simp

theorem termSize_le_costW (o : Ops) (C : SmtTerm → Nat → Nat) (t : SmtTerm) : termSize t ≤ costW o C t := by
  rw [Sites.termSize_eq, costW_eq]
  have : ((argsOf t).map termSize).sum ≤ ((argsOf t).map (costW o C)).sum :=
    Sites.LetsTame.sum_map_le fun a _ => termSize_le_costW o C a
  split <;> omega
termination_by sizeOf t
decreasing_by exact argsOf_lt ‹_›

theorem costW_arg (o : Ops) (C : SmtTerm → Nat → Nat) {t a : SmtTerm} (h : a ∈ argsOf t) :
    costW o C a < costW o C t := by
  rw [costW_eq o C t]
  have := Sites.le_sum_of_mem (List.mem_map_of_mem (f := costW o C) h)
  split <;> omega

/-- The cost of `t` where the constants that `σ` binds (its parameters) cost `m`. -/
def costS (o : Ops) (C : SmtTerm → Nat → Nat) (σ : List (native_String × SmtType × SmtTerm)) (m : Nat) :
    SmtTerm → Nat
  | .UConst s T => if (σ.find? (fun e => e.1 == s && e.2.1 == T)).isSome then m else costW o C (.UConst s T)
  | t => 1 + ((argsOf t).attach.map fun ⟨a, _⟩ => costS o C σ m a).sum +
      (if o.call t then C (spine t).1 ((argsOf t).attach.map fun ⟨a, _⟩ => costS o C σ m a).sum else 0)
termination_by t => sizeOf t
decreasing_by all_goals exact argsOf_lt ‹_›

theorem costS_eq (o : Ops) (C : SmtTerm → Nat → Nat) (σ : List (native_String × SmtType × SmtTerm)) (m : Nat)
    (t : SmtTerm) (hu : ∀ s T, t ≠ .UConst s T) :
    costS o C σ m t = 1 + ((argsOf t).map (costS o C σ m)).sum +
      (if o.call t then C (spine t).1 ((argsOf t).map (costS o C σ m)).sum else 0) := by
  cases t <;> first | exact absurd rfl (hu _ _) | (rw [costS] <;> simp)

/-- The functions of the applications in `t` are kept by the substitution `σ`: no parameter is applied. -/
def HeadsFixed (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm) : Prop :=
  ∀ u, SubIn t u → ∀ f a, u = SmtTerm.Apply f a → substSmt σ (spine f).1 = (spine f).1

theorem spine_substSmt_aux (σ : List (native_String × SmtType × SmtTerm)) :
    ∀ n (f : SmtTerm), sizeOf f < n → substSmt σ (spine f).1 = (spine f).1 → spine (substSmt σ f) = spine f
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, f, hn, h => by
    cases f
    case Apply g b =>
      simp only [spine] at h
      show spine (.Apply (substSmt σ g) (substSmt σ b)) = _
      have : sizeOf g < n := by simp at hn; omega
      simp only [spine, spine_substSmt_aux σ n g this h]
    all_goals (simp only [spine] at h; rw [h])

theorem spine_substSmt (σ : List (native_String × SmtType × SmtTerm)) (f : SmtTerm)
    (h : substSmt σ (spine f).1 = (spine f).1) : spine (substSmt σ f) = spine f :=
  spine_substSmt_aux σ _ f (Nat.lt_succ_self _) h

theorem costS_uconst (o : Ops) (C : SmtTerm → Nat → Nat) (σ : List (native_String × SmtType × SmtTerm)) (m : Nat)
    (s : native_String) (T : SmtType) :
    costS o C σ m (.UConst s T) = if (σ.find? (fun e => e.1 == s && e.2.1 == T)).isSome then m else
      1 + (if o.call (.UConst s T) then C (spine (.UConst s T)).1 0 else 0) := by
  rw [costS, costW_eq]; simp [argsOf]

/-- `costS` grows with the cost of the parameters, where `C` does. -/
theorem costS_mono {o : Ops} {C : SmtTerm → Nat → Nat} (hC : ∀ f m m', m ≤ m' → C f m ≤ C f m')
    {σ : List (native_String × SmtType × SmtTerm)} {m m' : Nat} (hm : m ≤ m') :
    ∀ t, costS o C σ m t ≤ costS o C σ m' t
  | t => by
    by_cases hu : ∃ s T, t = .UConst s T
    · obtain ⟨s, T, rfl⟩ := hu
      rw [costS_uconst, costS_uconst]; split <;> omega
    have hu' : ∀ s T, t ≠ .UConst s T := fun s T h => hu ⟨s, T, h⟩
    rw [costS_eq o C σ m t hu', costS_eq o C σ m' t hu']
    have hsum : ((argsOf t).map (costS o C σ m)).sum ≤ ((argsOf t).map (costS o C σ m')).sum :=
      Sites.LetsTame.sum_map_le fun a _ => costS_mono hC hm a
    split
    · have := hC (spine t).1 _ _ hsum; omega
    · omega
termination_by t => sizeOf t
decreasing_by exact argsOf_lt ‹_›

/-- `costS` reads `C` only at the functions of the calls of the term, and `σ` only for which constants it binds. -/
theorem costS_congr {o : Ops} {C C' : SmtTerm → Nat → Nat} {σ σ' : List (native_String × SmtType × SmtTerm)}
    (hk : ∀ s T, (σ.find? (fun e => e.1 == s && e.2.1 == T)).isSome = (σ'.find? (fun e => e.1 == s && e.2.1 == T)).isSome)
    (m : Nat) : ∀ t, (∀ u, SubIn t u → o.call u = true → C (spine u).1 = C' (spine u).1) →
      costS o C σ m t = costS o C' σ' m t
  | t, hC => by
    by_cases hu : ∃ s T, t = .UConst s T
    · obtain ⟨s, T, rfl⟩ := hu
      rw [costS_uconst, costS_uconst, hk]
      split
      · rfl
      · split
        · next hc => rw [hC _ .refl hc]
        · rfl
    have hu' : ∀ s T, t ≠ .UConst s T := fun s T h => hu ⟨s, T, h⟩
    rw [costS_eq o C σ m t hu', costS_eq o C' σ' m t hu']
    have hsum : ((argsOf t).map (costS o C σ m)).sum = ((argsOf t).map (costS o C' σ' m)).sum := by
      congr 1
      exact List.map_congr_left fun a ha => costS_congr hk m a fun u hu => hC u (.arg ha hu)
    rw [hsum]
    split
    · next hc => rw [hC _ .refl hc]
    · rfl
termination_by t => sizeOf t
decreasing_by exact argsOf_lt ‹_›

theorem costW_sub (o : Ops) (C : SmtTerm → Nat → Nat) {t u : SmtTerm} (h : SubIn t u) : costW o C u ≤ costW o C t := by
  induction h with
  | refl => exact Nat.le_refl _
  | arg ha _ ih => exact Nat.le_trans ih (Nat.le_of_lt (costW_arg o C ha))

theorem not_callIn_of_free {o : Ops} {P : SmtTerm → Prop} (hP : ∀ t, o.call t = true → P t) {b s : SmtTerm}
    (hs : CallIn o b s) : Free P b → False := by
  induction hs with
  | here hc => exact fun h => h.not (hP _ hc)
  | arg ha _ ih => exact fun h => ih (h.args _ ha)
  | body hb _ ih => exact fun h => ih (h.bodies _ hb)

/-- The calls of a tame term are among its operands: its binders' bodies have none. -/
theorem subIn_of_callIn_tame {o : Ops} {st : Bool} {t s : SmtTerm} (hs : CallIn o t s) :
    ∀ {v : Bool}, Sites.TameAt o st v t → Sites.QFree o t → SubIn t s := by
  induction hs with
  | here => exact fun _ _ => .refl
  | arg ha hs ih =>
    intro _ ht hq
    cases ht with
    | mk _ _ _ _ _ _ _ _ _ _ hargs => exact .arg ha (ih (hargs _ ha) (hq.args _ ha))
    | closedQ _ _ _ hc => exact (not_callIn_of_free (fun _ h => h) hs (hc.args _ ha)).elim
    | quant hf _ _ hnc => exact absurd ⟨hf, hnc⟩ hq.not
  | body hb hs _ =>
    intro _ ht _
    cases ht with
    | mk _ _ _ _ _ _ _ _ hbody _ _ => exact (not_callIn_of_free (fun _ h => .inl h) hs (hbody _ hb)).elim
    | closedQ _ _ _ hc => exact (not_callIn_of_free (fun _ h => h) hs (hc.bodies _ hb)).elim
    | quant hf => obtain ⟨y, T, c, rfl⟩ := Sites.exists_of_isForall hf; simp [bodiesOf] at hb

/-! ## The declarations: templates of refinements in a declaration order -/

/-- The refinements' templates of the functions, in the order of `rank`, with the parameters (`keys`, the constants
that the templates' instances substitute). -/
structure Decls where
  rank : SmtTerm → Nat
  tmpl : SmtTerm → SmtTerm × SmtTerm
  keys : SmtTerm → List (native_String × SmtType × SmtTerm)

/-- The cost of the refinements of a function where its parameters cost `m`, to the depth `k` of the order. -/
def Decls.C (o : Ops) (D : Decls) : Nat → SmtTerm → Nat → Nat
  | 0 => fun _ _ => 0
  | k + 1 => fun F m => 4 * (costS o (D.C o k) (D.keys F) m (D.tmpl F).1 + costS o (D.C o k) (D.keys F) m (D.tmpl F).2)

/-- The cost of the refinements of `F`, at the depth of its rank. -/
def Decls.cost (o : Ops) (D : Decls) (F : SmtTerm) (m : Nat) : Nat := D.C o (D.rank F + 1) F m

theorem Decls.C_mono (o : Ops) (D : Decls) : ∀ k F m m', m ≤ m' → D.C o k F m ≤ D.C o k F m'
  | 0, _, _, _, _ => Nat.le_refl _
  | k + 1, F, m, m', hm => by
    simp only [Decls.C]
    have h1 := costS_mono (o := o) (σ := D.keys F) (D.C_mono o k) hm (D.tmpl F).1
    have h2 := costS_mono (o := o) (σ := D.keys F) (D.C_mono o k) hm (D.tmpl F).2
    omega

theorem Decls.cost_mono (o : Ops) (D : Decls) (F : SmtTerm) {m m' : Nat} (hm : m ≤ m') : D.cost o F m ≤ D.cost o F m' :=
  D.C_mono o _ F m m' hm

/-- The calls of the templates are of functions of lower rank. -/
def Decls.Lower (o : Ops) (D : Decls) : Prop :=
  ∀ F u, (SubIn (D.tmpl F).1 u ∨ SubIn (D.tmpl F).2 u) → o.call u = true → D.rank (spine u).1 < D.rank F

/-- **The cost of a function's refinements doesn't depend on the depth, past its rank.** -/
theorem Decls.C_stable {o : Ops} {D : Decls} (hD : D.Lower o) :
    ∀ k G, D.rank G < k → D.C o k G = D.cost o G := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G hG
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    funext m
    simp only [Decls.cost, Decls.C]
    have hk : ∀ s T, ((D.keys G).find? (fun e => e.1 == s && e.2.1 == T)).isSome =
        ((D.keys G).find? (fun e => e.1 == s && e.2.1 == T)).isSome := fun _ _ => rfl
    have hc : ∀ u, (SubIn (D.tmpl G).1 u ∨ SubIn (D.tmpl G).2 u) → o.call u = true →
        D.C o k' (spine u).1 = D.C o (D.rank G) (spine u).1 := fun u hu hcu => by
      have hr := hD G u hu hcu
      rw [ih k' (by omega) _ (by omega), ih (D.rank G) (by omega) _ hr]
    rw [costS_congr hk m _ (fun u hu => hc u (.inl hu)), costS_congr hk m _ (fun u hu => hc u (.inr hu))]

section
variable {o : Ops} (hO : Hyp o) {C : SmtTerm → Nat → Nat} (hC : ∀ f m m', m ≤ m' → C f m ≤ C f m')
include hO hC

/-- **A substituted term costs no more than the term where its parameters cost `m`**, where each term that `σ`
substitutes costs at most `m` and no parameter is applied: repeated parameters and the calls in the terms
substituted are paid for by `m`. -/
theorem costW_subst {σ : List (native_String × SmtType × SmtTerm)} {m : Nat}
    (hσ : ∀ e ∈ σ, costW o C e.2.2 ≤ m) : ∀ t, HeadsFixed σ t → costW o C (substSmt σ t) ≤ costS o C σ m t
  | t, hH => by
    by_cases hu : ∃ s T, t = .UConst s T
    · obtain ⟨s, T, rfl⟩ := hu
      simp only [substSmt, substConst, costS]
      cases hf : σ.find? (fun e => e.1 == s && e.2.1 == T) with
      | none => simp
      | some e => simpa using hσ e (List.mem_of_find?_eq_some hf)
    have hu' : ∀ s T, t ≠ .UConst s T := fun s T h => hu ⟨s, T, h⟩
    rw [costS_eq o C σ m t hu', costW_eq, Inox.Bridge.argsOf_substSmt σ t hu', List.map_map]
    have hsum : ((argsOf t).map (costW o C ∘ substSmt σ)).sum ≤ ((argsOf t).map (costS o C σ m)).sum :=
      Sites.LetsTame.sum_map_le fun a ha => costW_subst hσ a fun u hu => hH u (.arg ha hu)
    have hcall : o.call (substSmt σ t) = o.call t ∧ (o.call t = true → (spine (substSmt σ t)).1 = (spine t).1) := by
      by_cases hA : ∃ f a, t = .Apply f a
      · obtain ⟨f, a, rfl⟩ := hA
        have hs := spine_substSmt σ f (hH _ .refl f a rfl)
        simp only [substSmt, spine, hs]
        exact ⟨hO.callHead _ _ _ _ hs, by simp⟩
      · have h1 : o.call t = false := by
          cases hc : o.call t
          · rfl
          · obtain ⟨f, a, h, -⟩ := hO.callApp t hc; exact absurd ⟨f, a, h⟩ hA
        have h2 : o.call (substSmt σ t) = false := by
          cases hc : o.call (substSmt σ t)
          · rfl
          · obtain ⟨f, a, h, -⟩ := hO.callApp _ hc
            cases t <;> simp [substSmt] at h
            all_goals first | exact absurd ⟨_, _, rfl⟩ hA | exact absurd ⟨_, _, rfl⟩ hu
        exact ⟨h2.trans h1.symm, fun h => by rw [h1] at h; cases h⟩
    rw [hcall.1]
    split
    · next hc => rw [hcall.2 hc]; have := hC (spine t).1 _ _ hsum; omega
    · omega
termination_by t => sizeOf t
decreasing_by exact argsOf_lt ‹_›

/-- **Replacing a subterm by a constant that heads no call doesn't raise the cost.** -/
theorem costW_replaceT {a b : SmtTerm} (hbl : argsOf b = []) (hbh : Headless o b) (hbc : o.call b = false) :
    ∀ (n : Nat) (t : SmtTerm), costW o C (replaceT a b n t) ≤ costW o C t
  | 0, _ => Nat.le_refl _
  | n + 1, t => by
    unfold replaceT
    split
    · have h1 := costW_eq o C b
      rw [hbl, hbc] at h1
      have h2 := costW_eq o C t
      simp at h1
      omega
    · rw [run_mapArgsM_pure]
      have hl : ((argsOf t).map (replaceT a b n)).length = (argsOf t).length := by simp
      have hsum : (((argsOf t).map (replaceT a b n)).map (costW o C)).sum ≤ ((argsOf t).map (costW o C)).sum := by
        rw [List.map_map]; exact Sites.LetsTame.sum_map_le fun x _ => costW_replaceT hbl hbh hbc n x
      have hcall : o.call (withArgsOf t ((argsOf t).map (replaceT a b n))) = true →
          o.call t = true ∧ (spine (withArgsOf t ((argsOf t).map (replaceT a b n)))).1 = (spine t).1 := by
        intro hc
        by_cases hA : ∃ g c, t = .Apply g c
        · obtain ⟨g, c, rfl⟩ := hA
          simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ] at hc ⊢
          rcases Sites.spine_replaceT hbl n g with h' | h' | h'
          · rw [hO.callHead _ _ g c h'] at hc; exact ⟨hc, by simp [spine, h']⟩
          · rw [hbh _ _ h'] at hc; cases hc
          · rw [Sites.headless_of_ne hO h' _ _ rfl] at hc; cases hc
        · rw [hO.not_call fun g c hw => by obtain ⟨g', c', h'⟩ := Sites.withArgsOf_apply hw; exact hA ⟨g', c', h'⟩] at hc
          cases hc
      rw [costW_eq o C (withArgsOf t _), argsOf_withArgsOf t _ hl, costW_eq o C t]
      split
      · next hc =>
        obtain ⟨hc', hs⟩ := hcall hc
        simp only [hc', ↓reduceIte, hs]
        have := hC (spine t).1 _ _ hsum
        omega
      · split <;> omega

/-- **Replacing subterms by constants that head no call doesn't raise the cost.** -/
theorem costW_rc {s s' : SmtTerm} (h : Sites.Rc o s s') : costW o C s' ≤ costW o C s := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ hb _ ih =>
    have hc : ∀ w U, o.call (.UConst w U) = false := fun w U => by
      cases hc : o.call (.UConst w U)
      · rfl
      · obtain ⟨_, _, h, _⟩ := hO.callApp _ hc; cases h
    exact (costW_replaceT hO hC (by simp [argsOf]) hb (hc _ _) _ _).trans ih

omit hC in
/-- **A refinement costs less than a quarter of its call**: the refinement of a call of `F` is an instance of the
template of `F`, whose parameters are bound to subterms of the call's arguments and are not applied. -/
theorem Decls.refine_lt {D : Decls} (hD : D.Lower o) {x u t : SmtTerm} (hc : o.call x = true)
    {σ : List (native_String × SmtType × SmtTerm)}
    (hk : ∀ s T, (σ.find? (fun e => e.1 == s && e.2.1 == T)).isSome =
      ((D.keys (spine x).1).find? (fun e => e.1 == s && e.2.1 == T)).isSome)
    (hσ : ∀ e ∈ σ, ∃ a ∈ argsOf x, SubIn a e.2.2)
    (ht : t = (D.tmpl (spine x).1).1 ∨ t = (D.tmpl (spine x).1).2) (hu : u = substSmt σ t) (hH : HeadsFixed σ t) :
    4 * costW o (D.cost o) u < costW o (D.cost o) x := by
  have hC : ∀ F m m', m ≤ m' → D.cost o F m ≤ D.cost o F m' := fun F _ _ h => D.cost_mono o F h
  set F := (spine x).1
  set m := ((argsOf x).map (costW o (D.cost o))).sum
  have hσ' : ∀ e ∈ σ, costW o (D.cost o) e.2.2 ≤ m := fun e he => by
    obtain ⟨a, ha, hs⟩ := hσ e he
    exact Nat.le_trans (costW_sub o _ hs) (Sites.le_sum_of_mem (List.mem_map_of_mem ha))
  have h1 := costW_subst hO hC hσ' t hH
  have hcg : ∀ v, SubIn t v → o.call v = true → D.cost o (spine v).1 = D.C o (D.rank F) (spine v).1 :=
    fun v hv hcv => (D.C_stable hD _ _ (hD F v (ht.elim (fun e => .inl (e ▸ hv)) fun e => .inr (e ▸ hv)) hcv)).symm
  rw [costS_congr hk m t hcg] at h1
  have hx : D.cost o F m = D.C o (D.rank F + 1) F m := rfl
  simp only [Decls.C] at hx
  rw [costW_eq o _ x]
  simp only [hc, ↓reduceIte]
  rw [show D.cost o (spine x).1 ((argsOf x).map (costW o (D.cost o))).sum = D.cost o F m from rfl, hx]
  subst hu
  rcases ht with rfl | rfl <;> omega

/-- **The refinements of the calls are instances of the templates of their functions, in a declaration order**:
the calls of a function's templates are of functions declared before it (`Lower`); the refinement of a call is its
function's template with the parameters bound to subterms of the call's arguments, and the parameters are not
applied (`HeadsFixed`); a refinement with calls is tame, without lets, and its binders are deep. -/
structure TruthDecl (o : Ops) (D : Decls) : Prop where
  lower : D.Lower o
  inst : ∀ x h f, o.truthOf x = some (h, f) → o.call x = true ∧ ∃ σ : List (native_String × SmtType × SmtTerm),
    (∀ s T, (σ.find? (fun e => e.1 == s && e.2.1 == T)).isSome =
      ((D.keys (spine x).1).find? (fun e => e.1 == s && e.2.1 == T)).isSome) ∧
    (∀ e ∈ σ, ∃ a ∈ argsOf x, SubIn a e.2.2) ∧
    HeadsFixed σ (D.tmpl (spine x).1).1 ∧ HeadsFixed σ (D.tmpl (spine x).1).2 ∧
    h = substSmt σ (D.tmpl (spine x).1).1 ∧ f = substSmt σ (D.tmpl (spine x).1).2
  shape : ∀ x u, Sites.TruthU o x u → ¬ Free (fun s => o.call s = true) u →
    Sites.TameS o false u ∧ Sites.DeepR u ∧ Sites.LetFree u ∧ Sites.QFree o u

/-- What the generator makes of the arguments of a term costs no more than they do. -/
def OutCost (o : Ops) (μ : SmtTerm → Nat) : Prop :=
  ∀ s as, List.Forall₂ (Sites.Out o) (argsOf s) as → μ (withArgsOf s as) ≤ μ s

omit hC in
/-- **The cost pays for the refinements**, where the declarations are in order. -/
theorem budget_cost {D : Decls} (hT : TruthDecl o D) (hout : OutCost o (costW o (D.cost o))) (e₀ : SmtTerm) :
    Sites.Budget o e₀ (costW o (D.cost o)) := by
  intro L x u _ hu
  by_cases hf : Free (fun s => o.call s = true) u
  · exact .inl hf
  right
  obtain ⟨h, f, ht, hu'⟩ := hu
  obtain ⟨hts, hdr, hlf, hqf⟩ := hT.shape x u ⟨_, _, ht, hu'⟩ hf
  obtain ⟨hc, σ, hk, hσ, hH1, hH2, rfl, rfl⟩ := hT.inst x h f ht
  refine ⟨costW o (D.cost o) u, ?_, ?_, hts, hdr, hlf⟩
  · have h1 := termSize_le_costW o (D.cost o) u
    have h2 : 4 * costW o (D.cost o) u < costW o (D.cost o) x := hu'.elim
      (fun e => D.refine_lt hO hT.lower hc hk hσ (.inl rfl) e hH1)
      (fun e => D.refine_lt hO hT.lower hc hk hσ (.inr rfl) e hH2)
    omega
  · intro s hs s' hr as ha
    have hC : ∀ F m m', m ≤ m' → D.cost o F m ≤ D.cost o F m' := fun F _ _ h => D.cost_mono o F h
    exact (hout s' as ha).trans ((costW_rc hO hC hr).trans (costW_sub o _ (subIn_of_callIn_tame hs hts hqf)))

end

end Inox.Rules.Coverage.Gen
