/- Copyright 2009-2026 EPFL, Lausanne -/
module
public import Inox.Rules.Coverage.GeneratorShaped
public import Inox.Rules.Coverage.GeneratorOutSize

@[expose] public section

/-!
# What the generator makes of a shaped term is shaped

`rec_shaped`: what `rec` gives back of a term of the shape `Shaped` (tame, without quantifiers with calls, with
`Bare` let values, with operands that are calls or have bottoms that head no call, with conjunctions and disjunctions
in Logos's form, and with shaped conjuncts without variables in its quantifiers) is of that shape, and is a call or
has a bottom that heads no call where the term is (`HeadOk`). So are the arguments of the calls that the generator
makes of such arguments (`Sites.Out.shaped`).

Case by case, `rec` gives back: the term itself (where it is simple, or at the floor where it has no calls), a fresh
constant, what it gives back of a part (the body of an assumption, of a let with the marks of its variables replaced
by constants that head no call: `shaped_rt`), the operation of the term of what it gives back of the operands
(`shaped_op`: the function of an application stays a chain of applications, `chain_rec`), the negation of what it
gives back, `impliesC` of what it gives back of the operands of an implication, `andC` or `orC` of a group of parts
of a conjunction or a disjunction, or `andC` of the constants and of what it gives back of the conjuncts without
variables of a quantifier. `GeneratorShaped` has the lemmas of the constructions.

Beside `Sites.Hyp` and `ReplHyp`, the operations need `ShapeHyp`: an application of a chain of applications is not
special, nor an operation of other operands than those of a term that isn't special, an implication or a fresh
constant (`inoxOps_shapeHyp`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Sites Sites.LetsTame

/-- What `rec_shaped` needs of the operations beside `Hyp`: which of the terms that `rec` builds are special. -/
structure ShapeHyp (o : Ops) : Prop where
  /-- an application of a chain of applications is not special -/
  chainSpecial : ∀ f a, Chain o f → o.special (.Apply f a) = false
  /-- an operation of other operands, of a term that is no application and isn't special, isn't special -/
  specialOp : ∀ t as, (∀ f x, t ≠ .Apply f x) → o.special t = false → o.special (withArgsOf t as) = false
  specialImp : ∀ x y, o.special (.imp x y) = false
  specialFresh : ∀ n pfx T, o.special (o.fresh n pfx T) = false

namespace Sites

section
variable {o : Ops} {st : Bool} (hO : Hyp o) (hS : ShapeHyp o)

/-- What `rec` gives back of `e`: a shaped term that is a call or has a bottom that heads no call where `e` is. -/
def ShapeOut (o : Ops) (st : Bool) (e c : SmtTerm) : Prop := Shaped o st c ∧ (HeadOk o e → HeadOk o c)

theorem forall₂_mem_r {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ b ∈ l', ∃ a ∈ l, R a b
  | _, _, .nil, _, hb => by simp at hb
  | _, _, .cons hab h, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, h'⟩ := forall₂_mem_r h b hb
      exact ⟨a, by simp [ha], h'⟩

include hO in
/-- Terms of the same chain of applications are calls alike. -/
theorem call_eq_of_spine {t u : SmtTerm} (h : spine t = spine u) : o.call t = o.call u := by
  by_cases ht : ∃ f a, t = .Apply f a
  · obtain ⟨f, a, rfl⟩ := ht
    by_cases hu : ∃ g b, u = .Apply g b
    · obtain ⟨g, b, rfl⟩ := hu
      simp only [spine, Prod.mk.injEq] at h
      exact hO.callHead f a g b (Prod.ext h.1 (by omega))
    · rw [spine_of_ne fun g b h => hu ⟨g, b, h⟩] at h
      simp only [spine, Prod.mk.injEq] at h; omega
  · rw [spine_of_ne fun f a h => ht ⟨f, a, h⟩] at h
    by_cases hu : ∃ g b, u = .Apply g b
    · obtain ⟨g, b, rfl⟩ := hu
      simp only [spine, Prod.mk.injEq] at h; omega
    · rw [spine_of_ne fun g b h => hu ⟨g, b, h⟩] at h
      simp only [Prod.mk.injEq] at h
      rw [h.1]

theorem Chain.markOf {f : SmtTerm} (h : Chain o f) : markOf f = none := by
  cases h with
  | leaf h0 => cases f <;> simp_all [argsOf, Gen.markOf]
  | app => rfl

include hO hS in
/-- **The generator keeps the function of an application a chain of applications.** -/
theorem chain_rec : ∀ (n : Nat) (p : SmtTerm) (fs : List SmtTerm) (f : SmtTerm) (pol : Option Bool) (s : St),
    Chain o f → Chain o (rec o n p fs f pol s).1
  | 0, p, fs, f, pol, s, hc => by
    rw [rec, floor_fst (o := o)]
    split
    · exact hc
    · obtain ⟨w, U, h⟩ := hO.freshLeaf s.next "floor" (o.sortOf f)
      rw [h]; exact .leaf (by simp [argsOf]) (by simp [bodiesOf])
  | n + 1, p, fs, f, pol, s, hc => by
    cases hc with
    | leaf h hb =>
      by_cases hs : o.special f = true
      · unfold rec; simp only [hs, ↓reduceIte]; exact .leaf h hb
      rw [Bool.not_eq_true] at hs
      rw [rec_op_fst hO n p fs f pol s hs (.inr ⟨h, hb⟩)]
      simp only [mapArgsM, h, List.mapM_nil, bind, StateT.bind, pure, StateT.pure, withArgsOf_of_nil f [] h]
      exact .leaf h hb
    | app hs hg =>
      rename_i g b
      rw [rec_op_fst hO n p fs _ pol s hs (.inl ⟨g, b, rfl⟩)]
      have ih := chain_rec n p fs g none s hg
      rcases h1 : rec o n p fs g none s with ⟨g', s1⟩
      rw [h1] at ih
      simp only [mapArgsM, argsOf, List.mapM_cons, List.mapM_nil, bind, StateT.bind, pure, StateT.pure, h1]
      rcases rec o n p fs b none s1 with ⟨b', s2⟩
      simp only [withArgsOf, List.getD_cons_zero, List.getD_cons_succ]
      exact .app (hS.chainSpecial g' b' ih) ih

include hO hS in
theorem shaped_fresh (n : Nat) (pfx : String) (T : SmtType) : Shaped o st (o.fresh n pfx T) := by
  obtain ⟨w, U, h⟩ := hO.freshLeaf n pfx T
  have hs := hS.specialFresh n pfx T
  rw [h] at hs ⊢
  exact shaped_leaf (by simp [argsOf]) (by simp [bodiesOf]) hs

include hO hS in
theorem ao_fresh_shaped {e : SmtTerm} {pfx : String} {T : SmtType} : AllOut (G.fresh o pfx T) (ShapeOut o st e) :=
  fun s => by rw [run_fresh]; exact ⟨shaped_fresh hO hS _ _ _, fun _ => headOk_fresh hO _ _ _⟩

include hO hS in
theorem ao_floor_shaped {e t : SmtTerm} {T : SmtType} (ht : ShapeOut o st e t) : AllOut (G.floor o t T) (ShapeOut o st e) := by
  unfold G.floor
  refine ao_then fun _ => ?_
  split
  · exact ao_pure ht
  · exact ao_fresh_shaped hO hS

theorem bodiesOf_nil_of_shaped (hO : Hyp o) {e : SmtTerm} (he : Shaped o st e) : bodiesOf e = [] := by
  cases e
  case «exists» y T b => exact (he.not_exists hO y T b rfl).elim
  all_goals rfl

include hO hS in
/-- **The operation of a shaped term that is none of those that `rec` reads by cases, of what `rec` makes of the
operands, is shaped.** -/
theorem shaped_op {e : SmtTerm} {as : List SmtTerm} (he : Shaped o st e)
    (hi : ∀ c x y, e ≠ .ite c x y) (hand : ∀ x y, e ≠ .and x y) (hor : ∀ x y, e ≠ .or x y)
    (himp : ∀ x y, e ≠ .imp x y) (hnot : ∀ x, e ≠ .not x)
    (has : List.Forall₂ (fun a a' => Run o a a' ∧ ShapeOut o st a a') (argsOf e) as) :
    ShapeOut o st e (withArgsOf e as) := by
  have hlen : as.length = (argsOf e).length := has.length_eq.symm
  have hs : o.special e = false := he.tame.special
  have hb : bodiesOf e = [] := bodiesOf_nil_of_shaped hO he
  by_cases hA : ∃ f x, e = .Apply f x
  · obtain ⟨f, x, rfl⟩ := hA
    simp only [argsOf] at has
    obtain ⟨f', x', rfl, ⟨hfr, hf⟩, ⟨-, hx⟩⟩ : ∃ f' x', as = [f', x'] ∧ (Run o f f' ∧ ShapeOut o st f f') ∧
        (Run o x x' ∧ ShapeOut o st x x') := by
      cases has with
      | cons hf hr => cases hr with
        | cons hx hn => cases hn; exact ⟨_, _, rfl, hf, hx⟩
    simp only [withArgsOf, List.getD_cons_zero, List.getD_cons_succ]
    have hchain : Chain o f := hO.chain f x hs
    obtain ⟨n, p, fs, pol, s0, hfe⟩ := hfr
    have hc' : Chain o f' := hfe ▸ chain_rec hO hS n p fs f pol s0 hchain
    have hsp := spine_rec hO n p fs f pol s0 hchain
    rw [hfe] at hsp
    have happ := he.tame.app
    have hcf' : o.call f' = false := by
      rcases hsp with h | ⟨k, pfx, T, h⟩
      · rw [call_eq_of_spine hO h]; exact happ.1
      · by_cases hA' : ∃ g b, f' = .Apply g b
        · obtain ⟨g, b, rfl⟩ := hA'
          exact hO.freshHead k pfx T g b (by simpa [spine] using h)
        · rw [spine_of_ne fun g b h => hA' ⟨g, b, h⟩] at h
          simp only at h; rw [h]; exact hO.freshCall k pfx T
    have hhx : HeadOk o x := he.appArg _ .refl f x rfl
    refine ⟨shaped_node (hS.chainSpecial f' x' hc') (fun _ _ _ h => by cases h)
      (fun g y h => by cases h; exact ⟨hcf', Chain.markOf hc'⟩) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h) (by simp [bodiesOf]) (by simp [isForall, asForall]) ?_
      (fun g y h => by cases h; exact hx.2 hhx) (fun _ h => by cases h), fun hh => ?_⟩
    · intro a ha
      simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨hf.1, .inr ⟨x', rfl⟩⟩
      · exact ⟨hx.1, .inl (hx.2 hhx)⟩
    · rcases hsp with h | ⟨k, pfx, T, h⟩
      · rcases hh with hh | hh
        · left; simpa [spine, h] using hh
        · right; rw [hO.callHead f' x' f x h]; exact hh
      · left; simp only [spine]; rw [h]; exact hO.freshHead k pfx T
  · have hA' : ∀ f x, e ≠ .Apply f x := fun f x h => hA ⟨f, x, h⟩
    have hne : ∀ f x, withArgsOf e as ≠ .Apply f x := fun f x h => by
      obtain ⟨g, b, h'⟩ := withArgsOf_apply h; exact hA' g b h'
    have hargs' : ∀ a' ∈ argsOf (withArgsOf e as), ∃ a ∈ argsOf e, Run o a a' ∧ ShapeOut o st a a' := by
      rw [argsOf_withArgsOf e as hlen]; exact forall₂_mem_r has
    refine ⟨shaped_node (hS.specialOp e as hA' hs) ?_ (fun f x h => (hne f x h).elim) ?_ ?_ ?_ ?_ ?_ ?_
      (fun f x h => (hne f x h).elim) ?_, fun hh => ?_⟩
    · intro c x y h; cases e <;> simp only [withArgsOf, reduceCtorEq] at h
      exact hi _ _ _ rfl
    · intro x y h; cases e <;> simp only [withArgsOf, reduceCtorEq] at h
      exact hand _ _ rfl
    · intro x y h; cases e <;> simp only [withArgsOf, reduceCtorEq] at h
      exact hor _ _ rfl
    · intro x y h; cases e <;> simp only [withArgsOf, reduceCtorEq] at h
      exact (himp _ _ rfl).elim
    · cases hbs : bodiesOf (withArgsOf e as) with
      | nil => rfl
      | cons b bs =>
        have := bodies_withArgsOf hlen (b := b) (by rw [hbs]; simp)
        rw [hb] at this; cases this
    · cases hq : isForall (withArgsOf e as)
      · rfl
      · obtain ⟨y, T, b, h⟩ := exists_of_isForall hq
        cases e <;> simp only [withArgsOf, reduceCtorEq] at h
        exact (hnot _ rfl).elim
    · intro a' ha'
      obtain ⟨a, ha, -, h1, h2⟩ := hargs' a' ha'
      exact ⟨h1, .inl (h2 (he.tame.headOk ha fun y h => hA' a y h))⟩
    · intro x h; cases e <;> simp only [withArgsOf, reduceCtorEq] at h
      exact (himp _ _ rfl).elim
    · by_cases h0 : argsOf e = []
      · rw [withArgsOf_of_nil e as h0]; exact hh
      · exact headOk_of_ne hO hne fun s T h => h0 (by rw [withArgsOf_uconst e as h]; rfl)

/-! ### The replacement of the marks of lets -/

include hO in
theorem headOk_rt {m bd : SmtTerm} (hbd : ∃ s T, bd = .UConst s T) (hbh : Headless o bd) (k : Nat) {t : SmtTerm}
    (ht : HeadOk o t) : HeadOk o (replaceT m bd k t) := by
  have hbl : argsOf bd = [] := by obtain ⟨s, T, rfl⟩ := hbd; rfl
  have hbA : ∀ f c, bd ≠ .Apply f c := fun f c h => by rw [h] at hbl; simp [argsOf] at hbl
  rcases rt_view (m := m) (bd := bd) k t with ⟨_, _, hb⟩ | ⟨_, hj⟩
  · rw [hb]; left; rw [spine_of_ne hbA]; exact hbh
  · rw [hj]
    by_cases hA : ∃ g c, t = .Apply g c
    · obtain ⟨g, c, rfl⟩ := hA
      simp only [argsOf, List.map_cons, List.map_nil, withArgsOf, List.getD_cons_zero, List.getD_cons_succ]
      rcases spine_replaceT hbl (k - 1) g with h' | h' | h'
      · rcases ht with ht | ht
        · left
          have h1 : (spine (replaceT m bd (k - 1) g)).1 = (spine g).1 := by rw [h']
          simp only [spine] at ht ⊢; rw [h1]; exact ht
        · right; rw [hO.callHead _ _ g c h']; exact ht
      · left; simp only [spine]; rw [h']; exact hbh
      · left; simp only [spine]; exact headless_of_ne hO h'
    · have hA' : ∀ g c, t ≠ .Apply g c := fun g c h => hA ⟨g, c, h⟩
      have hW : ∀ g c, withArgsOf t ((argsOf t).map (replaceT m bd (k - 1))) ≠ .Apply g c := fun g c h => by
        obtain ⟨g', c', h'⟩ := withArgsOf_apply h; exact hA' g' c' h'
      by_cases hU : ∃ s T, t = .UConst s T
      · obtain ⟨s, T, rfl⟩ := hU
        simpa [argsOf, withArgsOf] using ht
      · exact headOk_of_ne hO hW fun s T h => hU ⟨s, T, withArgsOf_uconst _ _ h⟩

include hO in
/-- **The replacement of the mark of a let variable by a constant that heads no call keeps a term shaped.** -/
theorem shaped_rt (hR : ReplHyp o) {m : SmtTerm} {w : native_String} {T : SmtType} (hmv : (letVarOf m).isSome = true)
    (hbh : Headless o (.UConst w T)) {b : SmtTerm} (hb : Shaped o st b) (k : Nat) :
    Shaped o st (replaceT m (.UConst w T) k b) := by
  have hm := ite_of_letVarOf hmv
  have hbd : ∃ s U, SmtTerm.UConst w T = .UConst s U := ⟨w, T, rfl⟩
  have hbare : Bare o (.UConst w T) := .mk (fun h => h hbh) (by simp [argsOf]) (by simp [bodiesOf])
  refine .of (tameF_rtC hO hR hmv hbare hb.tame k) ⟨qfree_rt hm hbd k b hb.qfree,
    letsOk_replaceT hO hbd hbare k hb.letsOk, ?_, ?_, ?_⟩
  · intro u hu f x he
    rcases subIn_rt hbd hu k b rfl with rfl | ⟨u0, hu0, ⟨j, rfl⟩⟩
    · cases he
    · obtain ⟨f0, x0, rfl, -, rfl⟩ := rt_apply hbd he
      exact headOk_rt hO hbd hbh _ (hb.appArg _ hu0 f0 x0 rfl)
  · intro u hu
    rcases subIn_rt hbd hu k b rfl with rfl | ⟨u0, hu0, ⟨j, rfl⟩⟩
    · exact kept_leaf (by simp [argsOf])
    · have hk := hb.kept u0 hu0
      refine ⟨andKept_rt (P := fun _ _ => True) hm hbd (fun _ _ _ _ _ => trivial) hk.1 trivial,
        orKept_rt (P := fun _ _ => True) hm hbd (fun _ _ _ _ _ => trivial) hk.2.1 trivial, fun x he => ?_⟩
      obtain ⟨c, x0, rfl, -, hx0⟩ := rt_imp hbd he
      exact hk.2.2 c (by rw [rt_bool hbd hx0.symm])
  · intro u hu hq
    rcases subIn_rt hbd hu k b rfl with rfl | ⟨u0, hu0, ⟨j, rfl⟩⟩
    · simp [isForall, asForall] at hq
    · have hf0 := rt_forall hbd hq
      rw [rt_forall_eq hm hf0]
      exact hb.conj u0 hu0 hf0

/-! ### The cases of `rec` -/

theorem ao_mapArgsM {r : SmtTerm → G SmtTerm} {e : SmtTerm} {R : SmtTerm → SmtTerm → Prop} {P : SmtTerm → Prop}
    (hr : ∀ a ∈ argsOf e, AllOut (r a) (R a)) (hP : ∀ as, List.Forall₂ R (argsOf e) as → P (withArgsOf e as)) :
    AllOut (mapArgsM r e) P := by
  unfold mapArgsM
  exact ao_bind (ao_mapM hr) fun as has => ao_pure (hP as has)

theorem ao_recOp' {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm} {P : SmtTerm → Prop}
    (h : AllOut (mapArgsM r e) P) : AllOut (recOp o r p fs e) P := by
  unfold recOp
  refine ao_bind h fun res hres => ?_
  split
  · split
    · exact ao_pure hres
    · split
      · exact ao_then fun _ => ao_pure hres
      · exact ao_pure hres
  · exact ao_pure hres

theorem ao_recTruth' {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm} {p : SmtTerm}
    {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool} {P : SmtTerm → Prop} (h : AllOut (recOp o r p fs e) P) :
    AllOut (recTruth o r rq p fs e pol) P := by
  unfold recTruth
  refine ao_bind h fun call hc => ?_
  split
  · exact ao_pure hc
  · split
    · exact ao_then fun _ => ao_then fun _ => ao_pure hc
    · exact ao_then fun _ => ao_then fun _ => ao_pure hc
    · exact ao_then fun _ => ao_then fun _ => ao_then fun _ => ao_pure hc

include hO hS in
theorem ao_recCons' {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm} :
    AllOut (recCons o r p fs e) (ShapeOut o st e) := by
  unfold recCons
  refine ao_then fun res => ?_
  refine ao_bind (ao_fresh_shaped (st := st) (e := e) hO hS) fun v hv => ?_
  refine ao_then fun _ => ao_then fun _ => ao_then fun _ => ?_
  split
  · split
    · exact ao_pure hv
    · split
      · exact ao_then fun _ => ao_then fun _ => ao_pure hv
      · exact ao_pure hv
  · exact ao_pure hv

/-- The parts of a shaped conjunction are shaped, and calls or of bottoms that head no call. -/
theorem shaped_andParts {x y q : SmtTerm} (he : Shaped o st (.and x y)) (hq : q ∈ andParts (.and x y)) :
    Shaped o st q ∧ HeadOk o q :=
  ⟨he.sub (subIn_andPartsT hq) (tame_andParts he.tame hq), headOk_andParts he.tame rfl hq⟩

theorem shaped_orParts {x y q : SmtTerm} (he : Shaped o st (.or x y)) (hq : q ∈ orParts (.or x y)) :
    Shaped o st q ∧ HeadOk o q :=
  ⟨he.sub (subIn_orPartsT hq) (tame_orParts he.tame hq), headOk_orParts he.tame rfl hq⟩

include hO hS in
theorem ao_recAnd_shaped {n : Nat} {p : SmtTerm} {fs : List SmtTerm} {pol : Option Bool} {x y : SmtTerm}
    (he : Shaped o st (.and x y)) : AllOut (recAnd o n p fs (andParts (.and x y)) pol) (ShapeOut o st (.and x y)) := by
  cases n with
  | zero =>
    rw [recAnd]
    have : andOf (andParts (.and x y)) = .and x y := by
      rw [andOf_eq_foldr]; exact ((he.kept _ .refl).1 rfl).1
    rw [this]; exact ao_floor_shaped hO hS ⟨he, id⟩
  | succ n =>
    rw [recAnd]
    split
    · rename_i z hz
      have hz' : z ∈ (simpleGroups o fs (andParts (.and x y)) conjunctsF).map andC := by
        rw [hz]; exact List.mem_singleton_self z
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz'
      have := shaped_andC hO (ys := g) fun q hq => shaped_andParts he ((simpleGroups_sublist hg).subset hq)
      exact ao_pure ⟨this.1, fun _ => this.2⟩
    · exact ao_bind (ao_fresh_shaped hO hS) fun r hr => ao_then fun _ => ao_then fun _ => ao_pure hr

include hO hS in
theorem ao_recOr_shaped {n : Nat} {p : SmtTerm} {fs : List SmtTerm} {pol : Option Bool} {x y : SmtTerm}
    (he : Shaped o st (.or x y)) : AllOut (recOr o n p fs (orParts (.or x y)) pol) (ShapeOut o st (.or x y)) := by
  cases n with
  | zero =>
    rw [recOr]
    have : orOf (orParts (.or x y)) = .or x y := by
      rw [orOf_eq_foldr]; exact ((he.kept _ .refl).2.1 rfl).1
    rw [this]; exact ao_floor_shaped hO hS ⟨he, id⟩
  | succ n =>
    rw [recOr]
    split
    · rename_i z hz
      have hz' : z ∈ (simpleGroups o fs (orParts (.or x y)) negatedF).map orC := by
        rw [hz]; exact List.mem_singleton_self z
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz'
      have := shaped_orC hO (ys := g) fun q hq => shaped_orParts he ((simpleGroups_sublist hg).subset hq)
      exact ao_pure ⟨this.1, fun _ => this.2⟩
    · exact ao_bind (ao_fresh_shaped hO hS) fun r hr => ao_then fun _ => ao_then fun _ => ao_pure hr

include hO hS in
theorem ao_recOrImp_shaped {n : Nat} {p : SmtTerm} {fs : List SmtTerm} {pol : Option Bool} {l r : SmtTerm}
    (he : Shaped o st (.imp l r)) : AllOut (recOr o n p fs [.not l, r] pol) (ShapeOut o st (.imp l r)) := by
  have hl := he.arg (x := l) (by simp [argsOf]) (by simp [visited, argsOf])
  have hr := he.arg (x := r) (by simp [argsOf]) (by simp [visited, argsOf])
  have hhl : HeadOk o l := he.tame.headOk (by simp [argsOf]) (fun _ h => by cases h)
  have hhr : HeadOk o r := he.tame.headOk (by simp [argsOf]) (fun _ h => by cases h)
  have hparts : ∀ q ∈ [SmtTerm.not l, r], Shaped o st q ∧ HeadOk o q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact shaped_not hO hl hhl
    · exact ⟨hr, hhr⟩
  cases n with
  | zero =>
    rw [recOr]
    refine ao_floor_shaped hO hS ⟨shaped_orOf hO hparts ?_ (by simp), fun _ =>
      headOk_of_ne hO (fun _ _ h => by simp [orOf] at h) (fun _ _ h => by simp [orOf] at h)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => (by cases h), fun (h : SmtTerm.Boolean false = r) => (he.kept _ .refl).2.2 l (by rw [← h])⟩
  | succ n =>
    rw [recOr]
    split
    · rename_i z hz
      have hz' : z ∈ (simpleGroups o fs [.not l, r] negatedF).map orC := by
        rw [hz]; exact List.mem_singleton_self z
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz'
      have := shaped_orC hO (ys := g) fun q hq => hparts q ((simpleGroups_sublist hg).subset hq)
      exact ao_pure ⟨this.1, fun _ => this.2⟩
    · exact ao_bind (ao_fresh_shaped hO hS) fun r hr => ao_then fun _ => ao_then fun _ => ao_pure hr

include hO hS in
theorem ao_recForall_shaped {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm} {p e : SmtTerm} {pol : Option Bool}
    (hf : isForall e = true) (he : Shaped o st e)
    (hr : ∀ c pol', Shaped o st c → HeadOk o c → AllOut (r p c pol') (ShapeOut o st c)) :
    AllOut (recForall o r p e pol) (ShapeOut o st e) := by
  have hconj := he.conj e .refl hf
  unfold quantConjs at hconj
  unfold recForall
  rw [hO.noLift] at hconj ⊢
  simp only [List.mapM_nil, pure_bind]
  generalize hfv : forallVars e = vb at hconj
  obtain ⟨vs, b'⟩ := vb
  dsimp only at hconj ⊢
  refine ao_bind (ao_mapM (R := fun _ y => Shaped o st y ∧ HeadOk o y) fun ca hca => ?_) fun res hres => ao_pure ?_
  · obtain ⟨c, args⟩ := ca
    dsimp only
    split
    · rename_i hnil
      obtain ⟨hc, hhc⟩ := hconj (c, args) hca (List.isEmpty_iff.mp hnil)
      exact ao_mono (hr c pol hc hhc) fun _ h => ⟨h.1, h.2 hhc⟩
    · have hB : Shaped o st (SmtTerm.Boolean true) ∧ HeadOk o (SmtTerm.Boolean true) :=
        ⟨shaped_bool hO true, headOk_of_ne hO (fun _ _ h => by cases h) (fun _ _ h => by cases h)⟩
      have hF : ∀ {pfx : String} {T : SmtType}, AllOut (G.fresh o pfx T) (fun y => Shaped o st y ∧ HeadOk o y) :=
        fun s => by rw [run_fresh]; exact ⟨shaped_fresh hO hS _ _ _, headOk_fresh hO _ _ _⟩
      split
      · exact ao_then fun _ => ao_pure hB
      · refine ao_bind hF fun i hi => ?_
        ao_rest hi
      · refine ao_bind hF fun i hi => ?_
        ao_rest hi
  · have hys : ∀ y ∈ res, Shaped o st y ∧ HeadOk o y := fun y hy => by
      obtain ⟨_, _, h⟩ := forall₂_mem_r hres y hy; exact h
    have := shaped_andC hO hys
    exact ⟨this.1, fun _ => this.2⟩

include hO hS in
set_option maxHeartbeats 2000000 in
/-- **What `rec` gives back of a shaped term is shaped**, and a call or of a bottom that heads no call where the
term is (`ShapeOut`). -/
theorem rec_shaped (hR : ReplHyp o) : ∀ n : Nat,
    (∀ p fs e pol, Shaped o st e → AllOut (rec o n p fs e pol) (ShapeOut o st e)) ∧
    (∀ p fs ms b pol, (∀ m ∈ ms, LetsOk o m) → Shaped o st b → AllOut (recLets o n p fs ms b pol) (ShapeOut o st b))
  | 0 => ⟨fun p fs e pol he => by rw [rec]; exact ao_floor_shaped hO hS ⟨he, id⟩,
      fun p fs ms b pol _ hb => by rw [recLets]; exact ao_floor_shaped hO hS ⟨hb, id⟩⟩
  | n + 1 => by
    obtain ⟨ihrec, ihlets⟩ := rec_shaped hR n
    have harg : ∀ p fs pol (e : SmtTerm), Shaped o st e → (∀ c x y, e ≠ .ite c x y) → (∀ x y, e ≠ .and x y) →
        (∀ x y, e ≠ .or x y) → (∀ x, e ≠ .not x) → ∀ a ∈ argsOf e,
        AllOut (rec o n p fs a pol) (fun a' => Sites.Run o a a' ∧ ShapeOut o st a a') :=
      fun p fs pol e he hi hand hor hnot a ha s => by
        have hv : a ∈ visited e := by
          rw [visited_eq (by cases e <;> first | rfl | exact absurd rfl (hand _ _))
            (by cases e <;> first | rfl | exact absurd rfl (hor _ _))]; exact ha
        have hq : isForall e = false := by
          cases hf : isForall e
          · rfl
          · obtain ⟨y, T, b, rfl⟩ := exists_of_isForall hf; exact (hnot _ rfl).elim
        exact ⟨⟨n, p, fs, pol, s, rfl⟩, ihrec p fs a pol (he.arg ha hv hq) s⟩
    have hop : ∀ p fs (e : SmtTerm), Shaped o st e → (∀ c x y, e ≠ .ite c x y) → (∀ x y, e ≠ .and x y) →
        (∀ x y, e ≠ .or x y) → (∀ x y, e ≠ .imp x y) → (∀ x, e ≠ .not x) →
        AllOut (recOp o (fun a => rec o n p fs a none) p fs e) (ShapeOut o st e) :=
      fun p fs e he hi hand hor himp hnot =>
        ao_recOp' (ao_mapArgsM (harg p fs none e he hi hand hor hnot) fun as has =>
          shaped_op hO hS he hi hand hor himp hnot has)
    refine ⟨fun p fs e pol he => ?_, fun p fs ms b pol hms hb => ?_⟩
    · unfold rec
      have hs : o.special e = false := he.tame.special
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        obtain ⟨z, hez⟩ := assumeOf_some hab
        have hb : Shaped o st b := he.arg (by rw [hez]; simp [argsOf]) (by rw [hez]; simp [visited, argsOf])
          (by rw [hez]; simp [isForall, asForall])
        have hhb : HeadOk o b := he.tame.headOk (by rw [hez]; simp [argsOf]) (fun _ h => by rw [hez] at h; cases h)
        have hB : AllOut (rec o n p fs b pol) (ShapeOut o st e) :=
          ao_mono (ihrec p fs b pol hb) fun _ h => ⟨h.1, fun _ => h.2 hhb⟩
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]; exact ao_then fun _ => ao_pure ⟨he, id⟩
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · ao_rest hB
          · split
            · ao_rest hB
            · ao_rest hB
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb =>
        obtain ⟨marks, b⟩ := mb
        obtain ⟨c, z, hez, -, hms, -, -⟩ := letOf_some hl
        have hb : Shaped o st b := he.arg (by rw [hez]; simp [argsOf]) (by rw [hez]; simp [visited, argsOf])
          (by rw [hez]; simp [isForall, asForall])
        have hhb : HeadOk o b := he.tame.headOk (by rw [hez]; simp [argsOf]) (fun _ h => by rw [hez] at h; cases h)
        have hc : LetsOk o c := by
          have := he.letsOk; rw [hez] at this
          exact Free.arg (a := c) (Free.arg (a := .xor c (.Boolean true)) this (by simp [argsOf])) (by simp [argsOf])
        exact ao_mono (ihlets p fs _ _ pol (fun m hm => free_of_letMarks hc (hms ▸ hm)) hb)
          fun _ h => ⟨h.1, fun _ => h.2 hhb⟩
      | none =>
      dsimp only
      cases e
      all_goals dsimp only
      all_goals try (
        unfold recTail
        split
        · rename_i x hx; rw [hO.noQuotArg] at hx; cases hx
        · split
          · exact ao_recTruth' (hop p fs _ he (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
              (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h))
          · split
            · exact ao_recCons' hO hS
            · exact hop p fs _ he (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
                (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h))
      case eq a b =>
        cases hq : o.quotEq (.eq a b)
        · dsimp only
          unfold recTail
          split
          · rename_i x hx; rw [hO.noQuotArg] at hx; cases hx
          · split
            · exact ao_recTruth' (hop p fs _ he (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
                (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h))
            · split
              · exact ao_recCons' hO hS
              · exact hop p fs _ he (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
        · dsimp only
          refine ao_then fun _ => ao_then fun _ => ao_bind (ao_fresh_shaped (st := st) (e := .eq a b) hO hS) fun qe hqe => ?_
          ao_rest hqe
      case not x =>
        split
        · rename_i hf
          exact ao_recForall_shaped hO hS hf he fun c pol' hc _ => ihrec p fs c pol' hc
        · rename_i hf
          have hx : Shaped o st x := he.arg (by simp [argsOf]) (by simp [visited, argsOf]) (by simpa using hf)
          have hhx : HeadOk o x := he.tame.headOk (by simp [argsOf]) (fun _ h => by cases h)
          exact ao_bind (ihrec p fs x _ hx) fun x' hx' =>
            ao_pure (by have h := shaped_not hO hx'.1 (hx'.2 hhx); exact ⟨h.1, fun _ => h.2⟩)
      case imp l r =>
        split
        · exact ao_recOrImp_shaped hO hS he
        · have hl := he.arg (x := l) (by simp [argsOf]) (by simp [visited, argsOf])
          have hr := he.arg (x := r) (by simp [argsOf]) (by simp [visited, argsOf])
          have hhl : HeadOk o l := he.tame.headOk (by simp [argsOf]) (fun _ h => by cases h)
          have hhr : HeadOk o r := he.tame.headOk (by simp [argsOf]) (fun _ h => by cases h)
          exact ao_bind (ihrec p fs l none hl) fun l' hl' => ao_bind (ihrec p fs r none hr) fun r' hr' =>
            ao_pure (by
              have h := shaped_impliesC hO hS.specialImp 1000 hl'.1 (hl'.2 hhl) hr'.1 (hr'.2 hhr)
                (fun h => by cases h)
              exact ⟨h.1, fun _ => h.2⟩)
      case and x y => exact ao_recAnd_shaped hO hS he
      case or x y => exact ao_recOr_shaped hO hS he
      case ite c t el =>
        split
        · exact ao_pure ⟨he, id⟩
        · refine ao_then fun _ => ao_then fun _ => ao_bind (ao_fresh_shaped (st := st) (e := .ite c t el) hO hS) fun r hr => ?_
          ao_rest hr
    · cases ms with
      | nil => rw [recLets]; exact ihrec p fs b pol hb
      | cons m ms =>
        rw [recLets]
        split
        · exact ihlets p fs ms b pol (fun m' hm' => hms m' (by simp [hm'])) hb
        · rename_i x v hm
          have hv : Bare o v := by
            have := Free.not (hms m (by simp))
            by_contra hn; exact this ⟨x, v, hm, hn⟩
          refine ao_bind (ao_rec_headless hO n p fs v none hv) fun re hre =>
            ao_bind (ao_letBound_headless hO hre) fun bd hbd => ?_
          obtain ⟨w, T, rfl, hbh⟩ := hbd
          have hmv : (letVarOf m).isSome = true := by rw [hm]; rfl
          have hbh' : Headless o (.UConst w T) := by simpa [spine] using hbh
          exact ao_mono (ihlets p fs ms _ pol (fun m' hm' => hms m' (by simp [hm']))
              (shaped_rt hO hR hmv hbh' hb 1000))
            fun _ h => ⟨h.1, fun hh => h.2 (headOk_rt hO ⟨w, T, rfl⟩ hbh' 1000 hh)⟩

include hO hS in
/-- **What the generator makes of a shaped term is shaped**, and a call or of a bottom that heads no call where the
term is. -/
theorem Run.shaped (hR : ReplHyp o) {a c : SmtTerm} (ha : Shaped o st a) (h : Run o a c) : ShapeOut o st a c := by
  obtain ⟨n, p, fs, pol, s, rfl⟩ := h
  exact (rec_shaped hO hS hR n).1 p fs a pol ha s

include hO hS in
/-- **The arguments that the generator makes of shaped arguments are shaped.** -/
theorem Out.shaped (hR : ReplHyp o) {a c : SmtTerm} (ha : Shaped o st a) (h : Out o a c) : ShapeOut o st a c :=
  Run.shaped hO hS hR ha h.run

end

end Sites

end Inox.Rules.Coverage.Gen
