/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Generator
public import Inox.Rules.EnablesCheck
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The calls of a template are reached

The generator (`Generator.lean`) puts each call of a source expression in a clause under the blocker of
the path that leads to it. The check of an `Enables` step (`enablesSemBQ` of `Inox/Rules/EnablesCheck.lean`)
accepts a call under a blocker where, under the literals that the blocker makes known, evaluation goes through
it: the body of a call whose guard holds reaches it (`reachedBy`, `reachesBody`), which `reachesW` decides on
the body as the equation of the function has it, where a condition is read by its value under the literals
(`red`).

- `Reach L top e c` says it on the source `e` that the generator walks, with the assumptions and the lets
  marked (`markAssumes`), case by case as `rec` walks it: evaluating `e` goes through the call `c`, where the
  conditions `L` have their values. `plainOf` is the term of the equation, without the marks.
- `reachesW_of_reach`: where `red` gives the conditions of `L` their values under the literals `K`, `reachesW`
  finds the call in the plain term, for any `K` and any view `w` of the terms (the substitution of the
  arguments of a call). `reachesBody_of_reach`, `reachedBy_of_reach` and `enablesSemBQ_of_reached` lift it to
  the check.
- `Holds K t`: the literals that `lits` makes of `t` are in `K`, where `t` is a conjunction of such terms. It is
  what the definition `(= b (and g c))` of a blocker gives the literals under `b` (`Paths.under`). `Dec K x v`:
  `red` gives `x` the value `v` under `K` (`red_of_dec`, where `K` doesn't contradict itself, `Coherent`).
  `dec_of_holds_andC`, `dec_of_holds_negate` and their kin take the conditions that the generator builds
  (`andC`, `orC`, `notC`, `negate`) to the plain ones of the source.

## Where the checker looks less far than the generator

These are the cases of `rec` that `Reach` has no constructor for, or whose conditions `Dec` doesn't give; the
check of a call there rests on other parts of the checker, or fails:

- the condition of an assumption, `(ite (xor c false) b b)`: `reachesW` doesn't enter `xor`, and the equation's
  term has no assumptions. Only `condReached` (`bodyCondCalls`, on the expression of the body) finds these
  calls;
- the value of a let variable (`recLets`): the generator evaluates it at the let, under the path of the let, where
  the plain term has it only where the variable is used, under the conditions of these places. A call in a value
  whose variable is only used under a condition, or only in the condition of an assumption, is not reached there;
- the operands of the operators that `reachesW` doesn't enter, which `recOp` walks (`entered` against
  `argsOf`): `xor`, `_at_purify`, `to_real`, `to_int`, `is_int`, `abs`, `divisible`, `int_pow2`, `int_log2`,
  `div_total`, `mod_total`, `qdiv_total`, `map_diff`, `concat`, `repeat`, `bvnand`, `bvnor`, `bvxnor`,
  `bvcomp`, the string operators other than `str.len`, `str.++` and `str.substr`, and `seq.nth`;
- a path under a disjunction: the else branch of an `ite` whose condition is a conjunction, the then branch of
  one whose condition is a disjunction, an operand of a disjunction after a conjunction. The blocker's
  definition makes the disjunction true, which gives neither of its sides a value (`red` can't decide the
  conjunction), so `reachedBy` doesn't reach the call. The checker splits these disjunctions
  (`reachedInCases`, `openOr`), which is not proved here to find the call;
- the else branch of an `ite` whose condition is an `ite` (`negate` keeps it an `ite`, which `lits` doesn't
  split);
- a conjunction or a disjunction of one operand that isn't simple: `recAnd` and `recOr` keep it as it is, so its
  calls are under the path of the whole, without the conditions inside it.

Besides, `red_of_dec` asks that the literals be coherent (`Coherent`, which a valuation that respects the
connectives gives, `coherent_of_valuation`): under literals that contradict each other in a way that `clashK`
doesn't see, the path can't be taken, but the check may still refuse its calls.

What is left to link: that each call that `rec` puts under the blocker of a path has a `Reach` derivation on the
source whose conditions are those that the definitions of the blockers on the way give (`holds_path`,
`closeK_def`), with the call of the certificate the plain call at the arguments of the call whose body it is,
or that with the definitions in place (`Paths.normCall`), and where a condition mentions symbols that the
generator made (the results of `ite`, of conjunctions and of lets), that these are put in place
(`Paths.withNorm`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

/-! ## The term of the equation -/

/-- The branch that a mark of `markAssumes` is read as: the body `b` of an assumption `(ite (xor c false) b b)`,
the value `v` of a let variable `(ite (xor (= "x" "x") true) v v)` and the body `b` of a let, `(ite (xor (= v v)
true) b b)`. -/
def markOf : SmtTerm → Option SmtTerm
  | .ite (.xor _ (.Boolean false)) b _ => some b
  | .ite (.xor c (.Boolean true)) b e =>
    if (letVarOf (.ite (.xor c (.Boolean true)) b e)).isSome || (letOf (.ite (.xor c (.Boolean true)) b e)).isSome
    then some b else none
  | _ => none

theorem markOf_lt {t b : SmtTerm} (h : markOf t = some b) : sizeOf b < sizeOf t := by
  unfold markOf at h
  split at h
  · cases h; simp; omega
  · split at h
    · cases h; simp; omega
    · cases h
  · cases h

/-- The source `t` without its marks (`markOf`): the term that the equation of a function has, whose body
is read without its assumptions (`dropAssumes`), and whose lets Logos replaces by their values. -/
def plainOf (t : SmtTerm) : SmtTerm :=
  match _h : markOf t with
  | some b => plainOf b
  | none => withArgsOf t ((argsOf t).attach.map fun ⟨a, _⟩ => plainOf a)
termination_by sizeOf t
decreasing_by
  · exact markOf_lt _h
  · exact argsOf_lt ‹_›

theorem plainOf_mark {t b : SmtTerm} (h : markOf t = some b) : plainOf t = plainOf b := by
  rw [plainOf]; split
  · next b' h' => rw [h] at h'; cases h'; rfl
  · next h' => rw [h] at h'; cases h'

theorem plainOf_none {t : SmtTerm} (h : markOf t = none) :
    plainOf t = withArgsOf t ((argsOf t).map plainOf) := by
  rw [plainOf]; split
  · next b' h' => rw [h] at h'; cases h'
  · simp only [List.map_attach_eq_pmap, List.pmap_eq_map]

theorem plainOf_apply (f a : SmtTerm) : plainOf (.Apply f a) = .Apply (plainOf f) (plainOf a) := by
  rw [plainOf_none (by simp [markOf])]; rfl

theorem plainOf_and (x y : SmtTerm) : plainOf (.and x y) = .and (plainOf x) (plainOf y) := by
  rw [plainOf_none (by simp [markOf])]; rfl

theorem plainOf_or (x y : SmtTerm) : plainOf (.or x y) = .or (plainOf x) (plainOf y) := by
  rw [plainOf_none (by simp [markOf])]; rfl

theorem plainOf_imp (x y : SmtTerm) : plainOf (.imp x y) = .imp (plainOf x) (plainOf y) := by
  rw [plainOf_none (by simp [markOf])]; rfl

theorem plainOf_ite {x a b : SmtTerm} (h : markOf (.ite x a b) = none) :
    plainOf (.ite x a b) = .ite (plainOf x) (plainOf a) (plainOf b) := by
  rw [plainOf_none h]; rfl

theorem isCall_plainOf : ∀ {f : SmtTerm}, isCall f = true → isCall (plainOf f) = true
  | .Apply f _, h => by rw [plainOf_apply]; exact isCall_plainOf (f := f) h
  | .UConst _ _, _ => by rw [plainOf_none (by simp [markOf])]; rfl

/-! ## Evaluation reaches a call -/

/-- The operands of `t` that `reachesW` enters, for the operators other than applications, `ite`, `and`, `or`
and `=>`: those that it evaluates in any case. `recOp` walks `argsOf t`, which has more (see the module's notes). -/
def entered : SmtTerm → List SmtTerm
  | .not x | .uneg x | .bvneg x | .bvnot x | .extract _ _ x | .zero_extend _ x | .sign_extend _ x
  | .ubv_to_int x | .sbv_to_int x | .int_to_bv _ x | .str_len x | .set_singleton x => [x]
  | .eq x y | .plus x y | .neg x y | .mult x y | .div x y | .qdiv x y | .mod x y | .lt x y | .gt x y
  | .leq x y | .geq x y | .bvadd x y | .bvsub x y | .bvmul x y | .bvudiv x y | .bvurem x y | .bvult x y
  | .bvugt x y | .bvule x y | .bvuge x y | .bvsdiv x y | .bvsrem x y | .bvsmod x y | .bvslt x y
  | .bvsgt x y | .bvsle x y | .bvsge x y | .bvand x y | .bvor x y | .bvxor x y | .bvshl x y | .bvashr x y
  | .bvlshr x y | .str_concat x y | .set_union x y | .set_inter x y | .set_minus x y | .set_member x y
  | .set_subset x y | .select x y => [x, y]
  | .str_substr x y z | .store x y z => [x, y, z]
  | _ => []

theorem entered_sub_argsOf {t a : SmtTerm} (h : a ∈ entered t) : a ∈ argsOf t := by
  cases t <;> simp_all [entered, argsOf]

/-- Evaluating the source `e`, where the conditions `L` have the values that they have with it, goes through
the call `c` (in its plain form, `plainOf`), following the cases of `rec`: a call that `recOp` keeps and the
arguments that it walks, the bodies of assumptions and of lets and the values of let variables where they are
used (`markOf`), the condition of an `ite` and the branch that the conditions take (the paths `b1`, `b2`
of `rec`), the operands of a conjunction after those that hold (`andChain`), of a disjunction after those
that don't (`orChain`), and of an implication after its premise holds (`rec` reads it as the disjunction of
`(not l)` and `r`). `top` says that `e` is not the function of an application. -/
inductive Reach (L : List (SmtTerm × Bool)) : Bool → SmtTerm → SmtTerm → Prop
  | call {f a : SmtTerm} : isCall f = true → Reach L true (.Apply f a) (plainOf (.Apply f a))
  | fn {top : Bool} {f a c : SmtTerm} : Reach L false f c → Reach L top (.Apply f a) c
  | arg {top : Bool} {f a c : SmtTerm} : Reach L true a c → Reach L top (.Apply f a) c
  | mark {top : Bool} {e b c : SmtTerm} : markOf e = some b → Reach L top b c → Reach L top e c
  | iteCond {top : Bool} {x a b c : SmtTerm} : markOf (.ite x a b) = none → Reach L true x c →
      Reach L top (.ite x a b) c
  | iteThen {top : Bool} {x a b c : SmtTerm} : markOf (.ite x a b) = none → (x, true) ∈ L →
      Reach L true a c → Reach L top (.ite x a b) c
  | iteElse {top : Bool} {x a b c : SmtTerm} : markOf (.ite x a b) = none → (x, false) ∈ L →
      Reach L true b c → Reach L top (.ite x a b) c
  | andL {top : Bool} {x y c : SmtTerm} : Reach L true x c → Reach L top (.and x y) c
  | andR {top : Bool} {x y c : SmtTerm} : (x, true) ∈ L → Reach L true y c → Reach L top (.and x y) c
  | orL {top : Bool} {x y c : SmtTerm} : Reach L true x c → Reach L top (.or x y) c
  | orR {top : Bool} {x y c : SmtTerm} : (x, false) ∈ L → Reach L true y c → Reach L top (.or x y) c
  | impL {top : Bool} {x y c : SmtTerm} : Reach L true x c → Reach L top (.imp x y) c
  | impR {top : Bool} {x y c : SmtTerm} : (x, true) ∈ L → Reach L true y c → Reach L top (.imp x y) c
  | op {top : Bool} {e a c : SmtTerm} : a ∈ entered e → Reach L true a c → Reach L top e c

theorem Reach.mono {L L' : List (SmtTerm × Bool)} (hL : ∀ l ∈ L, l ∈ L') {top : Bool} {e c : SmtTerm}
    (h : Reach L top e c) : Reach L' top e c := by
  induction h with
  | call hf => exact .call hf
  | fn _ ih => exact .fn ih
  | arg _ ih => exact .arg ih
  | mark hm _ ih => exact .mark hm ih
  | iteCond hm _ ih => exact .iteCond hm ih
  | iteThen hm hx _ ih => exact .iteThen hm (hL _ hx) ih
  | iteElse hm hx _ ih => exact .iteElse hm (hL _ hx) ih
  | andL _ ih => exact .andL ih
  | andR hx _ ih => exact .andR (hL _ hx) ih
  | orL _ ih => exact .orL ih
  | orR hx _ ih => exact .orR (hL _ hx) ih
  | impL _ ih => exact .impL ih
  | impR hx _ ih => exact .impR (hL _ hx) ih
  | op ha _ ih => exact .op ha ih

theorem markOf_of_entered {e a : SmtTerm} (h : a ∈ entered e) : markOf e = none := by
  cases e <;> simp_all [entered, markOf]

/-- `reachesW` enters the operands of `entered`. -/
theorem reachesW_entered (w : SmtTerm → SmtTerm) (K : List (SmtTerm × Bool)) (c : SmtTerm) (top : Bool)
    {e a : SmtTerm} (ha : a ∈ entered e) (h : reachesW w K c true (plainOf a) = true) :
    reachesW w K c top (plainOf e) = true := by
  rw [plainOf_none (markOf_of_entered ha)]
  cases e <;> simp only [entered, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl <;> simp [argsOf, withArgsOf, reachesW, h]

/-- **Where `red` gives the conditions of `L` their values under the literals `K`, `reachesW` finds the
call in the plain term**, as the terms are seen through `w`: the substitution of the arguments of a call for
the parameters of its function in `reachesBody`, or none. -/
theorem reachesW_of_reach (w : SmtTerm → SmtTerm) (K : List (SmtTerm × Bool)) {L : List (SmtTerm × Bool)}
    (hL : ∀ x b, (x, b) ∈ L → red K (w (plainOf x)) = .Boolean b) {top : Bool} {e c : SmtTerm}
    (h : Reach L top e c) : reachesW w K (w c) top (plainOf e) = true := by
  induction h with
  | call hf =>
    rw [plainOf_apply]
    simp [reachesW, isCall_plainOf hf]
  | fn _ ih => rw [plainOf_apply]; simp [reachesW, ih]
  | arg _ ih => rw [plainOf_apply]; simp [reachesW, ih]
  | mark hm _ ih => rw [plainOf_mark hm]; exact ih
  | iteCond hm _ ih => rw [plainOf_ite hm]; simp [reachesW, ih]
  | iteThen hm hx _ ih => rw [plainOf_ite hm]; simp [reachesW, ih, hL _ _ hx]
  | iteElse hm hx _ ih => rw [plainOf_ite hm]; simp [reachesW, ih, hL _ _ hx]
  | andL _ ih => rw [plainOf_and]; simp [reachesW, ih]
  | andR hx _ ih => rw [plainOf_and]; simp [reachesW, ih, hL _ _ hx]
  | orL _ ih => rw [plainOf_or]; simp [reachesW, ih]
  | orR hx _ ih => rw [plainOf_or]; simp [reachesW, ih, hL _ _ hx]
  | impL _ ih => rw [plainOf_imp]; simp [reachesW, ih]
  | impR hx _ ih => rw [plainOf_imp]; simp [reachesW, ih, hL _ _ hx]
  | op ha _ ih => exact reachesW_entered w K _ _ ha ih

/-! ## The check of the `Enables` steps -/

/-- The body of the equation `e` of the function of the call `c'` reaches the call: its term is the plain term of
the source `src` (`plainOf`) that reaches `c₀` under the conditions `L`, which `red` gives their values to at
the arguments of `c'`. -/
theorem reachesBody_of_reach {eqs : List Equation} {K : List (SmtTerm × Bool)} {c' : SmtTerm} {e : Equation}
    (he : e ∈ eqs) {lhs src : SmtTerm} (ht : __eo_to_smt e.term = .eq lhs (plainOf src))
    (hh : smtHead lhs = smtHead c') (hp : paramsB e.params (smtArgs c') = true) {L : List (SmtTerm × Bool)}
    (hL : ∀ x b, (x, b) ∈ L →
      red K (substSmt (bindParams e.params (smtArgs c')) (plainOf x)) = .Boolean b)
    {c₀ : SmtTerm} (h : Reach L true src c₀) :
    reachesBody eqs K (substSmt (bindParams e.params (smtArgs c')) c₀) c' = true := by
  unfold reachesBody
  rw [List.any_eq_true]
  refine ⟨e, he, ?_⟩
  rw [ht]
  simp only [hh, hp, decide_true, Bool.true_and]
  exact reachesW_of_reach _ K hL h

/-- `reachedBy` finds a call that the body of a call of `J` whose guard the literals make true reaches. -/
theorem reachedBy_of_body (eqs : List Equation) (base : List Eo.Term)
    (alls : List (native_String × SmtType × SmtTerm)) {J : List (SmtTerm × SmtTerm)} {K : List (SmtTerm × Bool)}
    {c : SmtTerm} {j : SmtTerm × SmtTerm} (hj : j ∈ J) (hk : known K j.1 = some true)
    (hb : reachesBody eqs K c j.2 = true) : reachedBy eqs base alls J K c = true := by
  unfold reachedBy reachedBy0
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact .inl (.inr ⟨j, hj, hk, hb⟩)

/-- `reachedBy` finds a call that a base clause reaches, whose term is the plain term of a source that reaches
it under conditions to which `red` gives their values. -/
theorem reachedBy_of_base (eqs : List Equation) {base : List Eo.Term}
    (alls : List (native_String × SmtType × SmtTerm)) (J : List (SmtTerm × SmtTerm)) {K : List (SmtTerm × Bool)}
    {t : Eo.Term} (ht : t ∈ base) {src : SmtTerm} (hs : __eo_to_smt t = plainOf src) {L : List (SmtTerm × Bool)}
    (hL : ∀ x b, (x, b) ∈ L → red K (plainOf x) = .Boolean b) {c : SmtTerm} (h : Reach L true src c) :
    reachedBy eqs base alls J K c = true := by
  unfold reachedBy reachedBy0
  simp only [Bool.or_eq_true, List.any_eq_true]
  refine .inl (.inl (.inl ⟨t, ht, ?_⟩))
  rw [hs]
  exact reachesW_of_reach id K hL h

/-- **The check of an `Enables` step accepts** where, under each blocker, for each call that the target guards,
the literals clash (`clashK`, the path can't be taken) or `reachedBy` finds the call. -/
theorem enablesSemBQ_of_reached (s : CondSrc) (p : Paths) (J cands : List (SmtTerm × SmtTerm)) (c : Eo.Term)
    (bs : List Eo.Term)
    (h : ∀ b ∈ bs, ∀ q ∈ cands, q.1 = __eo_to_smt c →
      clashK (p.withNorm (p.under (__eo_to_smt b))) = true ∨
        reachedBy p.eqs p.base p.alls (J ++ J.map fun j => (j.1, p.normCall j.2))
          (p.withNorm (p.under (__eo_to_smt b))) q.2 = true) :
    enablesSemBQ s p J cands c bs = true := by
  unfold enablesSemBQ
  simp only [Bool.or_eq_true, List.all_eq_true]
  refine .inr fun b hb c' hc' => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc'
  have hq' := List.mem_filter.mp hq
  rcases h b hb q hq'.1 (of_decide_eq_true hq'.2) with h | h
  · refine .inr ?_
    unfold reachedInCases
    simp [h]
  · simp [h]

/-- **A call that a template puts under the blocker `b` of a path passes the check**, where the target guards
it with the call `j` of `J` whose guard holds under `b`: the body of the function of `j`, the plain term of the
source `src`, reaches the call at the arguments of `j`, under conditions that `red` gives their values. -/
theorem enablesSemBQ_of_reach (s : CondSrc) (p : Paths) (J cands : List (SmtTerm × SmtTerm)) (c : Eo.Term)
    (bs : List Eo.Term)
    (h : ∀ b ∈ bs, ∀ q ∈ cands, q.1 = __eo_to_smt c →
      let K := p.withNorm (p.under (__eo_to_smt b))
      clashK K = true ∨
        ∃ j ∈ J, known K j.1 = some true ∧ ∃ e ∈ p.eqs, ∃ lhs src, __eo_to_smt e.term = .eq lhs (plainOf src) ∧
          smtHead lhs = smtHead j.2 ∧ paramsB e.params (smtArgs j.2) = true ∧
          ∃ L c₀, (∀ x v, (x, v) ∈ L →
              red K (substSmt (bindParams e.params (smtArgs j.2)) (plainOf x)) = .Boolean v) ∧
            Reach L true src c₀ ∧ q.2 = substSmt (bindParams e.params (smtArgs j.2)) c₀) :
    enablesSemBQ s p J cands c bs = true := by
  refine enablesSemBQ_of_reached s p J cands c bs fun b hb q hq hqc => ?_
  rcases h b hb q hq hqc with h | ⟨j, hj, hk, e, he, lhs, src, ht, hh, hp, L, c₀, hL, hr, hq2⟩
  · exact .inl h
  · refine .inr (reachedBy_of_body _ _ _ (List.mem_append_left _ hj) hk ?_)
    rw [hq2]
    exact reachesBody_of_reach he ht hh hp hL hr

/-! ## The values of the conditions under the literals -/

theorem mem_of_known : ∀ {K : List (SmtTerm × Bool)} {t : SmtTerm} {v : Bool}, known K t = some v → (t, v) ∈ K
  | [], _, _, h => by simp [known] at h
  | q :: K, t, v, h => by
    unfold known at h
    split at h
    · next hq => cases h; exact List.mem_cons.mpr (.inl (by rw [← hq]))
    · exact List.mem_cons_of_mem _ (mem_of_known h)

theorem known_of_mem : ∀ {K : List (SmtTerm × Bool)} {t : SmtTerm} {v : Bool}, (t, v) ∈ K → (known K t).isSome
  | [], _, _, h => by simp at h
  | q :: K, t, v, h => by
    unfold known
    split
    · rfl
    · next hq =>
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl hq
      · exact known_of_mem h

/-- `red` looks a term up in the literals before it reduces it. -/
theorem red_of_known {K : List (SmtTerm × Bool)} {t : SmtTerm} {v : Bool} (h : known K t = some v) :
    red K t = .Boolean v := by
  have hl : ∀ r, lookupOr K t r = .Boolean v := fun r => by simp [lookupOr, h]
  unfold red
  split <;> exact hl _

/-- `red` of a term that the literals give no value to. -/
theorem red_lookup_none {K : List (SmtTerm × Bool)} {t r : SmtTerm} (h : known K t = none) : lookupOr K t r = r := by
  simp [lookupOr, h]

/-- `red` gives `x` the value `v` under the literals `K`, as far as the reduction goes: `x` is a literal of
`K`, a Boolean, or a connective of terms that it gives values to. -/
inductive Dec (K : List (SmtTerm × Bool)) : SmtTerm → Bool → Prop
  | mem {t : SmtTerm} {v : Bool} : (t, v) ∈ K → Dec K t v
  | lit (v : Bool) : Dec K (.Boolean v) v
  | not {x : SmtTerm} {v : Bool} : Dec K x v → Dec K (.not x) (!v)
  | andT {x y : SmtTerm} : Dec K x true → Dec K y true → Dec K (.and x y) true
  | andF {x y : SmtTerm} {vx vy : Bool} : Dec K x vx → Dec K y vy → (vx && vy) = false → Dec K (.and x y) false
  | orT {x y : SmtTerm} {vx vy : Bool} : Dec K x vx → Dec K y vy → (vx || vy) = true → Dec K (.or x y) true
  | orF {x y : SmtTerm} : Dec K x false → Dec K y false → Dec K (.or x y) false
  | impT {x y : SmtTerm} {vx vy : Bool} : Dec K x vx → Dec K y vy → (!vx || vy) = true → Dec K (.imp x y) true
  | impF {x y : SmtTerm} : Dec K x true → Dec K y false → Dec K (.imp x y) false

/-- The literals don't contradict what they give: no term gets both values. -/
def Coherent (K : List (SmtTerm × Bool)) : Prop := ∀ t v, Dec K t v → Dec K t (!v) → False

/-- A valuation of the terms that the connectives respect, and that gives each literal its value, makes the
literals coherent: they are those of a model. -/
theorem coherent_of_valuation {K : List (SmtTerm × Bool)} (ν : SmtTerm → Bool) (hK : ∀ q ∈ K, ν q.1 = q.2)
    (hb : ∀ v, ν (.Boolean v) = v) (hn : ∀ x, ν (.not x) = !ν x) (ha : ∀ x y, ν (.and x y) = (ν x && ν y))
    (ho : ∀ x y, ν (.or x y) = (ν x || ν y)) (hi : ∀ x y, ν (.imp x y) = (!ν x || ν y)) : Coherent K := by
  have sound : ∀ {t v}, Dec K t v → ν t = v := by
    intro t v h
    induction h with
    | mem h => exact hK _ h
    | lit v => exact hb v
    | not _ ih => rw [hn, ih]
    | andT _ _ ihx ihy => rw [ha, ihx, ihy]; rfl
    | andF _ _ hv ihx ihy => rw [ha, ihx, ihy, hv]
    | orT _ _ hv ihx ihy => rw [ho, ihx, ihy, hv]
    | orF _ _ ihx ihy => rw [ho, ihx, ihy]; rfl
    | impT _ _ hv ihx ihy => rw [hi, ihx, ihy, hv]
    | impF _ _ ihx ihy => rw [hi, ihx, ihy]; rfl
  intro t v h h'
  have := (sound h).symm.trans (sound h')
  cases v <;> cases this

theorem typeof_boolean (v : Bool) : __smtx_typeof (.Boolean v) = .Bool := rfl

/-- **`red` gives the terms that the literals decide their values**, where the literals are coherent. -/
theorem red_of_dec {K : List (SmtTerm × Bool)} (hK : Coherent K) {t : SmtTerm} {v : Bool} (h : Dec K t v) :
    red K t = .Boolean v := by
  have top : ∀ {t : SmtTerm} {v v' : Bool}, Dec K t v → known K t = some v' → red K t = .Boolean v := by
    intro t v v' h hk
    rw [red_of_known hk]
    have h' := Dec.mem (mem_of_known hk)
    cases v <;> cases v' <;> first | rfl | exact (hK _ _ h h').elim
  induction h with
  | mem h =>
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp (known_of_mem h)
    exact top (.mem h) hv'
  | lit v =>
    cases hk : known K (.Boolean v) with
    | some v' => exact top (.lit v) hk
    | none => unfold red; rw [red_lookup_none hk]; rfl
  | not hx ih =>
    cases hk : known K (.not _) with
    | some v' => exact top (.not hx) hk
    | none => unfold red; rw [red_lookup_none hk, ih]; rfl
  | andT hx hy ihx ihy =>
    cases hk : known K (.and _ _) with
    | some v' => exact top (.andT hx hy) hk
    | none => unfold red; rw [red_lookup_none hk, ihx, ihy]; simp [andR, typeof_boolean]
  | andF hx hy hv ihx ihy =>
    cases hk : known K (.and _ _) with
    | some v' => exact top (.andF hx hy hv) hk
    | none =>
      unfold red; rw [red_lookup_none hk, ihx, ihy]
      revert hv; rename_i vx vy; cases vx <;> cases vy <;> simp [andR, typeof_boolean]
  | orT hx hy hv ihx ihy =>
    cases hk : known K (.or _ _) with
    | some v' => exact top (.orT hx hy hv) hk
    | none =>
      unfold red; rw [red_lookup_none hk, ihx, ihy]
      revert hv; rename_i vx vy; cases vx <;> cases vy <;> simp [orR, typeof_boolean]
  | orF hx hy ihx ihy =>
    cases hk : known K (.or _ _) with
    | some v' => exact top (.orF hx hy) hk
    | none => unfold red; rw [red_lookup_none hk, ihx, ihy]; simp [orR, typeof_boolean]
  | impT hx hy hv ihx ihy =>
    cases hk : known K (.imp _ _) with
    | some v' => exact top (.impT hx hy hv) hk
    | none =>
      unfold red; rw [red_lookup_none hk, ihx, ihy]
      revert hv; rename_i vx vy; cases vx <;> cases vy <;> simp [impR, typeof_boolean]
  | impF hx hy ihx ihy =>
    cases hk : known K (.imp _ _) with
    | some v' => exact top (.impF hx hy) hk
    | none => unfold red; rw [red_lookup_none hk, ihx, ihy]; simp [impR, typeof_boolean]

/-! ## The conditions that the generator builds, and the plain ones

The definition `(= b (and g c))` of the blocker of a path makes the literals of `(and g c)` known under `b`
(`Paths.under`, `closeK_def`): `Holds K t`, for the conditions `t` that the generator builds with `andC`, and
`Fails K t` for those that are false. These give the plain conditions of the source their values (`Dec`). -/

/-- The literals that `lits` makes of `t` having the value `v` are in `K`. -/
def LitsIn (K : List (SmtTerm × Bool)) (t : SmtTerm) (v : Bool) : Prop := ∀ l ∈ lits t v, l ∈ K

theorem LitsIn.self {K : List (SmtTerm × Bool)} {t : SmtTerm} {v : Bool} (h : LitsIn K t v) : (t, v) ∈ K :=
  h _ (by unfold lits; exact List.mem_cons_self)

theorem LitsIn.and {K : List (SmtTerm × Bool)} {x y : SmtTerm} (h : LitsIn K (.and x y) true) :
    LitsIn K x true ∧ LitsIn K y true :=
  ⟨fun l hl => h l (by unfold lits; simp [hl]), fun l hl => h l (by unfold lits; simp [hl])⟩

theorem LitsIn.or {K : List (SmtTerm × Bool)} {x y : SmtTerm} (h : LitsIn K (.or x y) false) :
    LitsIn K x false ∧ LitsIn K y false :=
  ⟨fun l hl => h l (by unfold lits; simp [hl]), fun l hl => h l (by unfold lits; simp [hl])⟩

theorem LitsIn.not {K : List (SmtTerm × Bool)} {x : SmtTerm} {v : Bool} (h : LitsIn K (.not x) v) :
    LitsIn K x (!v) :=
  fun l hl => h l (by unfold lits; simp [hl])

/-- `t` holds by the literals `K`: they have those of `t` (`lits`), or `t` is a conjunction of such terms. -/
inductive Holds (K : List (SmtTerm × Bool)) : SmtTerm → Prop
  | lits {t : SmtTerm} : LitsIn K t true → Holds K t
  | and {x y : SmtTerm} : Holds K x → Holds K y → Holds K (.and x y)
  | tt : Holds K (.Boolean true)

/-- `t` fails by the literals `K`: they have those of `t` being false, or `t` is a disjunction of such terms. -/
inductive Fails (K : List (SmtTerm × Bool)) : SmtTerm → Prop
  | lits {t : SmtTerm} : LitsIn K t false → Fails K t
  | or {x y : SmtTerm} : Fails K x → Fails K y → Fails K (.or x y)
  | ff : Fails K (.Boolean false)

section
variable {K : List (SmtTerm × Bool)}

theorem Holds.dec {t : SmtTerm} (h : Holds K t) : Dec K t true := by
  induction h with
  | lits h => exact .mem h.self
  | and _ _ ihx ihy => exact .andT ihx ihy
  | tt => exact .lit true

theorem Fails.dec {t : SmtTerm} (h : Fails K t) : Dec K t false := by
  induction h with
  | lits h => exact .mem h.self
  | or _ _ ihx ihy => exact .orF ihx ihy
  | ff => exact .lit false

theorem Holds.and_inv {x y : SmtTerm} (h : Holds K (.and x y)) : Holds K x ∧ Holds K y := by
  cases h with
  | lits h => exact ⟨.lits h.and.1, .lits h.and.2⟩
  | and hx hy => exact ⟨hx, hy⟩

theorem Fails.or_inv {x y : SmtTerm} (h : Fails K (.or x y)) : Fails K x ∧ Fails K y := by
  cases h with
  | lits h => exact ⟨.lits h.or.1, .lits h.or.2⟩
  | or hx hy => exact ⟨hx, hy⟩

/-- No literal says that `false` holds. -/
def NoFalse (K : List (SmtTerm × Bool)) : Prop := (.Boolean false, true) ∉ K
/-- No literal says that `true` fails. -/
def NoTrue (K : List (SmtTerm × Bool)) : Prop := (.Boolean true, false) ∉ K

theorem not_holds_false (hF : NoFalse K) : ¬ Holds K (.Boolean false) := by
  intro h; cases h with
  | lits h => exact hF h.self

theorem not_fails_true (hT : NoTrue K) : ¬ Fails K (.Boolean true) := by
  intro h; cases h with
  | lits h => exact hT h.self

theorem holds_foldr_and : ∀ {xs : List SmtTerm}, Holds K (xs.foldr .and (.Boolean true)) → ∀ x ∈ xs, Holds K x
  | [], _, _, hx => by simp at hx
  | y :: ys, h, x, hx => by
    have h := Holds.and_inv h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact holds_foldr_and h.2 x hx

theorem fails_foldr_or : ∀ {xs : List SmtTerm}, Fails K (xs.foldr .or (.Boolean false)) → ∀ x ∈ xs, Fails K x
  | [], _, _, hx => by simp at hx
  | y :: ys, h, x, hx => by
    have h := Fails.or_inv h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact fails_foldr_or h.2 x hx

theorem holds_andOf {xs : List SmtTerm} (h : Holds K (andOf xs)) : ∀ x ∈ xs, Holds K x := by
  cases xs with
  | nil => simp
  | cons y ys => exact holds_foldr_and h

theorem fails_orOf {xs : List SmtTerm} (h : Fails K (orOf xs)) : ∀ x ∈ xs, Fails K x := by
  cases xs with
  | nil => simp
  | cons y ys => exact fails_foldr_or h

/-- A view of the terms that keeps the connectives, the comparisons and the Booleans, as the substitution of
the arguments of a call for the parameters of its function does (`homo_substSmt`). -/
structure Homo (w : SmtTerm → SmtTerm) : Prop where
  bool : ∀ b, w (.Boolean b) = .Boolean b
  not : ∀ x, w (.not x) = .not (w x)
  and : ∀ x y, w (.and x y) = .and (w x) (w y)
  or : ∀ x y, w (.or x y) = .or (w x) (w y)
  imp : ∀ x y, w (.imp x y) = .imp (w x) (w y)
  lt : ∀ x y, w (.lt x y) = .lt (w x) (w y)
  leq : ∀ x y, w (.leq x y) = .leq (w x) (w y)
  gt : ∀ x y, w (.gt x y) = .gt (w x) (w y)
  geq : ∀ x y, w (.geq x y) = .geq (w x) (w y)

theorem homo_id : Homo id := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
  fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem homo_substSmt (σ : List (native_String × SmtType × SmtTerm)) : Homo (substSmt σ) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Homo.foldr_and {w : SmtTerm → SmtTerm} (hw : Homo w) : ∀ xs : List SmtTerm,
    w (xs.foldr .and (.Boolean true)) = (xs.map w).foldr .and (.Boolean true)
  | [] => hw.bool true
  | x :: xs => by simp only [List.foldr_cons, List.map_cons, hw.and, hw.foldr_and xs]

theorem Homo.foldr_or {w : SmtTerm → SmtTerm} (hw : Homo w) : ∀ xs : List SmtTerm,
    w (xs.foldr .or (.Boolean false)) = (xs.map w).foldr .or (.Boolean false)
  | [] => hw.bool false
  | x :: xs => by simp only [List.foldr_cons, List.map_cons, hw.or, hw.foldr_or xs]

/-- A predicate that conjunctions of its terms and `true` have holds of a term whose operands as Logos reads
them (`andParts`) it holds of. -/
theorem of_andParts {P : SmtTerm → Prop} (hand : ∀ x y, P x → P y → P (.and x y)) (htt : P (.Boolean true)) :
    ∀ {e : SmtTerm}, (∀ q ∈ andParts e, P q) → P e := by
  intro e h
  cases e
  case and x y => exact hand x y (h x (by simp [andParts])) (of_andParts hand htt fun q hq => h q (by simp [andParts, hq]))
  case Boolean b =>
    cases b
    · exact h _ (by simp [andParts])
    · exact htt
  all_goals exact h _ (by simp [andParts])

/-- The same of disjunctions (`orParts`) and `false`. -/
theorem of_orParts {P : SmtTerm → Prop} (hor : ∀ x y, P x → P y → P (.or x y)) (hff : P (.Boolean false)) :
    ∀ {e : SmtTerm}, (∀ q ∈ orParts e, P q) → P e := by
  intro e h
  cases e
  case or x y => exact hor x y (h x (by simp [orParts])) (of_orParts hor hff fun q hq => h q (by simp [orParts, hq]))
  case Boolean b =>
    cases b
    · exact hff
    · exact h _ (by simp [orParts])
  all_goals exact h _ (by simp [orParts])

theorem holds_of_andParts {e : SmtTerm} (h : ∀ q ∈ andParts e, Holds K q) : Holds K e :=
  of_andParts (fun _ _ => .and) .tt h

theorem fails_of_orParts {e : SmtTerm} (h : ∀ q ∈ orParts e, Fails K q) : Fails K e :=
  of_orParts (fun _ _ => .or) .ff h

/-- A term is true where all the operands of its conjunction as Logos reads it (`andParts`) are. -/
theorem dec_of_andParts {e : SmtTerm} (h : ∀ q ∈ andParts e, Dec K q true) : Dec K e true :=
  of_andParts (P := (Dec K · true)) (fun _ _ => .andT) (.lit true) h

/-- A term is false where all the operands of its disjunction as Logos reads it (`orParts`) are. -/
theorem dec_of_orParts {e : SmtTerm} (h : ∀ q ∈ orParts e, Dec K q false) : Dec K e false :=
  of_orParts (P := (Dec K · false)) (fun _ _ => .orF) (.lit false) h

end

/-- What `simpler` keeps: each term but `unit`, unless `stop` is kept. -/
theorem simpler_complete {u st q : SmtTerm} {es : List SmtTerm} (hq : q ∈ es) (hu : q ≠ u) :
    st ∈ simpler u st es ∨ q ∈ simpler u st es := by
  unfold simpler
  simp only [List.mem_eraseDups]
  split
  · next i hi =>
    left
    obtain ⟨hlt, hst, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    have := beq_iff_eq.mp hst
    rw [← this]
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩
  · right
    exact List.mem_filter.mpr ⟨hq, by simpa using hu⟩

/-- The operands that `andC` reads of `e`. -/
def andFlat (e : SmtTerm) : List SmtTerm := match e with
  | .and _ _ => andParts e
  | e => [e]

/-- The operands that `orC` reads of `e`. -/
def orFlat (e : SmtTerm) : List SmtTerm := match e with
  | .or _ _ => orParts e
  | e => [e]

theorem andC_eq (es : List SmtTerm) : andC es = match simpler (.Boolean true) (.Boolean false) (es.flatMap andFlat) with
    | [] => .Boolean true
    | [x] => x
    | xs => andOf xs := rfl

theorem orC_eq (es : List SmtTerm) : orC es = match simpler (.Boolean false) (.Boolean true) (es.flatMap orFlat) with
    | [] => .Boolean false
    | [x] => x
    | xs => orOf xs := rfl

theorem andParts_sub_andFlat {e q : SmtTerm} (h : q ∈ andParts e) : q ∈ andFlat e := by
  cases e
  case Boolean v => cases v <;> simp_all [andParts, andFlat]
  all_goals simp_all [andParts, andFlat]

theorem orParts_sub_orFlat {e q : SmtTerm} (h : q ∈ orParts e) : q ∈ orFlat e := by
  cases e
  case Boolean v => cases v <;> simp_all [orParts, orFlat]
  all_goals simp_all [orParts, orFlat]

section
variable {K : List (SmtTerm × Bool)}

/-- **Where the conjunction that `andC` builds holds, each of its operands does**, as the terms are seen through
`w`, unless the literals say that `false` holds. -/
theorem holds_andC (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w) {es : List SmtTerm}
    (h : Holds K (w (andC es))) : ∀ e ∈ es, Holds K (w e) := by
  rw [andC_eq] at h
  have hres : ∀ x ∈ simpler (.Boolean true) (.Boolean false) (es.flatMap andFlat), Holds K (w x) := by
    generalize simpler (.Boolean true) (.Boolean false) (es.flatMap andFlat) = xs at h ⊢
    rcases xs with _ | ⟨y, _ | ⟨z, zs⟩⟩
    · simp
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact h
    · intro x hx
      have h : Holds K (w ((y :: z :: zs).foldr .and (.Boolean true))) := h
      rw [hw.foldr_and] at h
      exact holds_foldr_and h _ (List.mem_map_of_mem hx)
  have hflat : ∀ q ∈ es.flatMap andFlat, Holds K (w q) := by
    intro q hq
    by_cases ht : q = .Boolean true
    · subst ht; rw [hw.bool]; exact .tt
    · rcases simpler_complete hq ht with hf | hq'
      · exact (not_holds_false hF (by have := hres _ hf; rwa [hw.bool] at this)).elim
      · exact hres _ hq'
  intro e he
  exact of_andParts (P := fun t => Holds K (w t)) (fun x y hx hy => by rw [hw.and]; exact .and hx hy)
    (by rw [hw.bool]; exact .tt) fun q hq => hflat q (List.mem_flatMap.mpr ⟨e, he, andParts_sub_andFlat hq⟩)

/-- **Where the disjunction that `orC` builds fails, each of its operands does**, as the terms are seen through
`w`, unless the literals say that `true` fails. -/
theorem fails_orC (hT : NoTrue K) {w : SmtTerm → SmtTerm} (hw : Homo w) {es : List SmtTerm}
    (h : Fails K (w (orC es))) : ∀ e ∈ es, Fails K (w e) := by
  rw [orC_eq] at h
  have hres : ∀ x ∈ simpler (.Boolean false) (.Boolean true) (es.flatMap orFlat), Fails K (w x) := by
    generalize simpler (.Boolean false) (.Boolean true) (es.flatMap orFlat) = xs at h ⊢
    rcases xs with _ | ⟨y, _ | ⟨z, zs⟩⟩
    · simp
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact h
    · intro x hx
      have h : Fails K (w ((y :: z :: zs).foldr .or (.Boolean false))) := h
      rw [hw.foldr_or] at h
      exact fails_foldr_or h _ (List.mem_map_of_mem hx)
  have hflat : ∀ q ∈ es.flatMap orFlat, Fails K (w q) := by
    intro q hq
    by_cases ht : q = .Boolean false
    · subst ht; rw [hw.bool]; exact .ff
    · rcases simpler_complete hq ht with hf | hq'
      · exact (not_fails_true hT (by have := hres _ hf; rwa [hw.bool] at this)).elim
      · exact hres _ hq'
  intro e he
  exact of_orParts (P := fun t => Fails K (w t)) (fun x y hx hy => by rw [hw.or]; exact .or hx hy)
    (by rw [hw.bool]; exact .ff) fun q hq => hflat q (List.mem_flatMap.mpr ⟨e, he, orParts_sub_orFlat hq⟩)

end

/-- `negate n e` is a condition whose holding gives `e` the value false under the literals (`dec_of_holds_negate`):
it doesn't negate a conjunction, which it makes a disjunction, of which the literals give neither side, nor an
`ite`, which it keeps. -/
def negClear : Nat → SmtTerm → Bool
  | 0, _ => true
  | n + 1, e => match e with
    | .imp _ b => negClear n b
    | .or _ _ => (orParts e).all (negClear n)
    | .and _ _ => false
    | .ite _ _ _ => false
    | _ => true

section
variable {K : List (SmtTerm × Bool)}

theorem dec_of_holds_not {e : SmtTerm} (h : Holds K (.not e)) : Dec K e false := by
  cases h with
  | lits h => exact .mem h.not.self

/-- **Where the negation that the generator builds (`negate`) holds, the plain condition is false**, as the terms
are seen through `w`, where it doesn't negate a conjunction or an `ite` (`negClear`), and the literals don't say
that `false` holds. -/
theorem dec_of_holds_negate (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w) : ∀ (n : Nat) (e : SmtTerm),
    negClear n e = true → Holds K (w (negate n e)) → Dec K (w e) false
  | 0, e, _, h => dec_of_holds_not (by unfold negate at h; rwa [hw.not] at h)
  | n + 1, e, hc, h => by
    unfold negate at h
    split at h
    · rw [hw.not]; exact Dec.not h.dec
    · next a b =>
      have hs := holds_andC hF hw h
      simp only [negClear] at hc
      rw [hw.imp]
      exact .impF (hs a (by simp)).dec (dec_of_holds_negate hF hw n b hc (hs _ (by simp)))
    · next x y =>
      have hs := holds_andC hF hw h
      simp only [negClear, List.all_eq_true] at hc
      exact of_orParts (P := fun t => Dec K (w t) false) (fun x y hx hy => by rw [hw.or]; exact .orF hx hy)
        (by rw [hw.bool]; exact .lit false)
        fun q hq => dec_of_holds_negate hF hw n q (hc q hq) (hs _ (List.mem_map_of_mem hq))
    · simp [negClear] at hc
    · rw [hw.geq] at h; rw [hw.lt]
      cases h with
      | lits h => exact .mem (h _ (by unfold lits; simp))
    · rw [hw.gt] at h; rw [hw.leq]
      cases h with
      | lits h => exact .mem (h _ (by unfold lits; simp))
    · rw [hw.leq] at h; rw [hw.gt]
      cases h with
      | lits h => exact .mem (h _ (by unfold lits; simp))
    · rw [hw.lt] at h; rw [hw.geq]
      cases h with
      | lits h => exact .mem (h _ (by unfold lits; simp))
    · simp [negClear] at hc
    · next b =>
      rw [hw.bool] at h ⊢
      cases b
      · exact .lit false
      · exact (not_holds_false hF h).elim
    · exact dec_of_holds_not (by rwa [hw.not] at h)

/-- `notC` is `negate` to the depth 1000. -/
theorem dec_of_holds_notC (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w) {e : SmtTerm}
    (hc : negClear 1000 e = true) (h : Holds K (w (notC e))) : Dec K (w e) false :=
  dec_of_holds_negate hF hw 1000 e hc h

/-- **The conditions that `andC` builds give each of their operands the value true.** -/
theorem dec_of_holds_andC (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w) {es : List SmtTerm}
    (h : Holds K (w (andC es))) : ∀ e ∈ es, Dec K (w e) true :=
  fun e he => (holds_andC hF hw h e he).dec

/-- The condition `andC (andParts x)` that `recAnd` builds of a simple conjunction `x` gives `x` the value
true. -/
theorem dec_of_holds_andC_parts (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w) {x : SmtTerm}
    (h : Holds K (w (andC (andParts x)))) : Dec K (w x) true :=
  of_andParts (P := fun t => Dec K (w t) true) (fun a b ha hb => by rw [hw.and]; exact .andT ha hb)
    (by rw [hw.bool]; exact .lit true) (dec_of_holds_andC hF hw h)

/-- The condition `notC (orC (orParts x))` under which `recOr` goes past a simple disjunction `x` gives `x` the value
false. -/
theorem dec_of_fails_orC_parts (hT : NoTrue K) {w : SmtTerm → SmtTerm} (hw : Homo w) {x : SmtTerm}
    (h : Fails K (w (orC (orParts x)))) : Dec K (w x) false :=
  of_orParts (P := fun t => Dec K (w t) false) (fun a b ha hb => by rw [hw.or]; exact .orF ha hb)
    (by rw [hw.bool]; exact .lit false) fun e he => (fails_orC hT hw h e he).dec

/-- Literals that don't clash (`clashK`) say neither that `false` holds nor that `true` fails. -/
theorem noFalse_of_clashK (h : clashK K = false) : NoFalse K := by
  intro hm
  have : clashK K = true := by
    unfold clashK
    simp only [Bool.or_eq_true, List.any_eq_true]
    exact .inl ⟨_, hm, by simp⟩
  simp [this] at h

theorem noTrue_of_clashK (h : clashK K = false) : NoTrue K := by
  intro hm
  have : clashK K = true := by
    unfold clashK
    simp only [Bool.or_eq_true, List.any_eq_true]
    exact .inl ⟨_, hm, by simp⟩
  simp [this] at h

end

/-! ## The literals under a blocker -/

section
variable (defs : List (SmtTerm × SmtTerm))

/-- One round of `closeK`: the literals of the definitions of the constants that `K` makes true. -/
def closeStep (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  K.flatMap fun p => if p.2 then (defs.filter fun d => decide (d.1 = p.1)).flatMap fun d => lits d.2 true else []

theorem closeK_succ (n : Nat) (K : List (SmtTerm × Bool)) : closeK defs (n + 1) K = K ++ closeK defs n (closeStep defs K) :=
  rfl

theorem closeK_sub : ∀ (n : Nat) {K : List (SmtTerm × Bool)}, ∀ l ∈ K, l ∈ closeK defs n K
  | 0, _, _, h => h
  | n + 1, _, _, h => by rw [closeK_succ]; exact List.mem_append_left _ h

theorem closeStep_mono {X Y : List (SmtTerm × Bool)} (h : ∀ l ∈ X, l ∈ Y) : ∀ l ∈ closeStep defs X, l ∈ closeStep defs Y := by
  intro l hl
  obtain ⟨q, hq, hl⟩ := List.mem_flatMap.mp hl
  exact List.mem_flatMap.mpr ⟨q, h q hq, hl⟩

theorem closeK_mono : ∀ (n : Nat) {X Y : List (SmtTerm × Bool)}, (∀ l ∈ X, l ∈ Y) →
    ∀ l ∈ closeK defs n X, l ∈ closeK defs n Y
  | 0, _, _, h => h
  | n + 1, _, _, h => by
    intro l hl
    rw [closeK_succ] at hl ⊢
    rcases List.mem_append.mp hl with hl | hl
    · exact List.mem_append_left _ (h l hl)
    · exact List.mem_append_right _ (closeK_mono n (closeStep_mono defs h) l hl)

/-- **The definition of a constant that the literals make true makes its own literals known**, one round
deeper: `closeK` follows the definitions `(= b (and g c))` of the blockers of a path back to its start. -/
theorem closeK_def {K : List (SmtTerm × Bool)} {b d : SmtTerm} (hb : (b, true) ∈ K) (hd : (b, d) ∈ defs)
    (n : Nat) : ∀ l ∈ closeK defs n (lits d true), l ∈ closeK defs (n + 1) K := by
  intro l hl
  rw [closeK_succ]
  refine List.mem_append_right _ (closeK_mono defs n (fun l hl => ?_) l hl)
  refine List.mem_flatMap.mpr ⟨(b, true), hb, ?_⟩
  simp only [ite_true]
  exact List.mem_flatMap.mpr ⟨(b, d), List.mem_filter.mpr ⟨hd, by simp⟩, hl⟩

end

/-- The literals under the blocker `g` have those that `closeK` makes of it. -/
theorem under_sub (p : Paths) (g : SmtTerm) :
    ∀ l ∈ closeK (p.defs ++ p.ones) (p.defs.length + p.ones.length) (lits g true), l ∈ p.under g := by
  intro l hl
  unfold Paths.under
  exact List.mem_append_left _ (List.mem_append_left _ hl)

/-- The literals of `Paths.withNorm` have the literals. -/
theorem withNorm_sub (p : Paths) (K : List (SmtTerm × Bool)) : ∀ l ∈ K, l ∈ p.withNorm K :=
  fun _ h => List.mem_append_left _ h

/-- Where the literals hold of a blocker `b` of a path, the definition of the blocker, `(= b (and g c))`, gives
both its path `g` and its condition `c`. -/
theorem holds_path {K : List (SmtTerm × Bool)} (hF : NoFalse K) {w : SmtTerm → SmtTerm} (hw : Homo w)
    {g c : SmtTerm} (h : Holds K (w (andC [g, c]))) : Holds K (w g) ∧ Holds K (w c) :=
  ⟨holds_andC hF hw h g (by simp), holds_andC hF hw h c (by simp)⟩

/-- `reachesW_of_reach`, where the literals decide the conditions of the path (`Dec`) and are coherent. -/
theorem reachesW_of_reach_dec (w : SmtTerm → SmtTerm) {K : List (SmtTerm × Bool)} (hK : Coherent K)
    {L : List (SmtTerm × Bool)} (hL : ∀ x b, (x, b) ∈ L → Dec K (w (plainOf x)) b) {top : Bool} {e c : SmtTerm}
    (h : Reach L top e c) : reachesW w K (w c) top (plainOf e) = true :=
  reachesW_of_reach w K (fun x b hx => red_of_dec hK (hL x b hx)) h

end Inox.Rules.Coverage.Gen
