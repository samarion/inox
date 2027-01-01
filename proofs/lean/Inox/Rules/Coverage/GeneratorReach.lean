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

end Inox.Rules.Coverage.Gen
