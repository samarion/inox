/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.QuotientClauses
import Inox.TypedTerms.SetParts

/-!
# The clauses of the typings of sets of quotients

The solver unfolds the typing of a set of values of a quotient into that of an element of it and that of
the others, down to some depth. The element of a set `a` is `map_diff a ∅`, and the unfolding states that
it is its own class. The typing of the others is a call of a typing symbol, a function that nothing
defines. `setX` gives the clauses that these steps follow from, for the terms of the steps:

- `t`, where `t` is a call of a typing symbol;
- `(or (= a ∅) (= e (g e)))`, where `e` is `map_diff a ∅` and `g` the class function of a quotient, for the
  sets `a` that `ownSetB` accepts: variables of the query that are sets of values that are their own
  classes, these without some elements, and the symbols that the steps define as such sets.

`setX_holds` proves that each holds in every intended model of a solution of the query where the typing
symbols hold of every value and the elements of these variables are their own classes.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.TypedTerms

/-- The definitions `(= c t)` among the clauses of the steps of `r`. -/
def stepDefs (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  (r.fresh.flatMap Step.clauses).filterMap fun t => match __eo_to_smt t with
    | .eq c u => some (c, u)
    | _ => none

/-- The term is a set of values of the quotient `q` that are their own classes, where the variables `ys`
are: one of these variables, such a set without an element, or a symbol that is defined as such a set, at
most `n` steps away. -/
def ownSetB (D : List Data) (q : ClassSig) (Γ : List (Id × Ty)) (ys : List Id)
    (defs : List (SmtTerm × SmtTerm)) : Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, t =>
    ys.any (fun y => (match Γ.lookup y with
        | some T => tyBeq T (.SetType (.ADTType q.d []))
        | none => false) && decide (t = .UConst (nm y) (trT D (.SetType (.ADTType q.d []))))) ||
      (match t with
        | .set_minus a (.set_singleton e) =>
          decide (__smtx_typeof e = trT D (.ADTType q.d [])) && ownSetB D q Γ ys defs n a
        | _ => false) ||
      defs.any fun p => decide (p.1 = t) && ownSetB D q Γ ys defs n p.2

/-- The clauses of the elements that the terms `ts` choose of sets of values of the quotient `q`. -/
def elemClauses (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ys : List Id)
    (defs : List (SmtTerm × SmtTerm)) (ts : List SmtTerm) (q : ClassSig) : List SmtTerm :=
  match classShape D S q with
  | none => []
  | some k => ts.filterMap fun t => match t with
    | .map_diff a (.set_empty T) =>
      let c := SmtTerm.or (.eq a (.set_empty T)) (.eq t (k.cls D t))
      if decide (T = trT D (.ADTType q.d [])) && ownSetB D q Γ ys defs 100 a &&
        decide (__smtx_typeof c = .Bool) then some c else none
    | _ => none

/-- The type is one of `valTyB`, or one of sets of such types, at any depth. -/
def valSetB (D : List Data) (T : Ty) : Bool :=
  (kind D T).isSome && noReal T
where
  noReal : Ty → Bool
    | .SetType A => noReal A
    | T => noRealB T

/-- The calls among the terms `ts` of the functions `gs`, which hold of every value. -/
def trueCalls (D : List Data) (S : List Sig) (gs : List Id) (ts : List SmtTerm) : List SmtTerm :=
  if dataCheck D && realFreeB D then
    ts.filter fun t => match t with
      | .Apply f a => S.any fun s => gs.contains s.name && !s.prop && match s.params with
        | [(_, A)] => decide (f = ClassShape.head D s) && valSetB D A && decide (__smtx_typeof a = trT D A)
        | _ => false
      | _ => false
  else []

/-- The clauses of the typings of sets of values of the quotients `qs`, for the terms of the steps of `r`,
where the functions `gs` hold of every value and the elements of the variables `ys` are their own
classes. -/
def setX (r : TermSteps) (gs ys : List Id) (qs : List ClassSig) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let ts := ((stepTerms r).flatMap quotSubterms).eraseDups
  trueCalls D S gs ts ++
    qs.flatMap (elemClauses D S (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ys (stepDefs r) ts)

section Sound

variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- A set without one of its elements is one of others of its elements. -/
theorem hasV_minus_of (hD : DataOk D) {A B : Ty} {xs : List Value} {v : Value} {p : Value → Prop}
    (hw : HasV D (.SetV B xs) (.SetType A)) (hp : ∀ x ∈ xs, p x) (hv : HasV D v A) :
    ∃ ys, HasV D (.SetV A ys) (.SetType A) ∧ (∀ y ∈ ys, p y) ∧
      __smtx_model_eval_set_minus (trV D (.SetV B xs)) (__smtx_model_eval_set_singleton (trV D v)) =
        trV D (.SetV A ys) := by
  obtain ⟨_, _, e, hB, hF, hxs⟩ := hasV_set hw
  cases e
  have hSE : SetEl D A := by have := hasV_fragTy hw; simp only [FragTy] at this; exact this.2
  have hv' := agrees_trV hD default _ _ hv
  rw [singleton_eq, hv'.1, trV, trVl_eq, hB, minus_eq default _ (elems_ok hD default hxs)
    (by simpa using ⟨hv'.2, hv'.1⟩)]
  obtain ⟨ys, hys, hk⟩ := exists_allP (f := trV D) (Q := fun y => HasV D y A ∧ p y)
    (ws := (xs.map (trV D)).filter fun w => !decide (w ∈ [trV D v])) fun j hj => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hj).1
      exact ⟨y, ⟨hxs y hy, hp y hy⟩, rfl⟩
  exact ⟨ys, hasV_set_of hF hSE fun y hy => (hys y hy).1, fun y hy => (hys y hy).2,
    by rw [trV, trVl_eq, erase_frag hF, ← hk]⟩

variable (G O P D) in
/-- The value of the term is a set of values of `q` that are their own classes. -/
def OwnSet (q : ClassSig) (M : SmtModel) (a : SmtTerm) : Prop :=
  ∃ B xs, HasV D (.SetV B xs) (.SetType (.ADTType q.d [])) ∧ (∀ x ∈ xs, ClassOf G O P q x x) ∧
    __smtx_model_eval M a = trV D (.SetV B xs)

theorem ownSetB_sound (hty : LogosTyping) (hD : dataCheck D = true) (hR : realFreeB D = true)
    {q : ClassSig} (hv : valTyB D (.ADTType q.d []) = true) {Γ : List (Id × Ty)} {ys : List Id}
    {defs : List (SmtTerm × SmtTerm)} {M : SmtModel} (hw : model_wf M)
    (hys : ∀ y ∈ ys, Γ.lookup y = some (.SetType (.ADTType q.d [])) →
      OwnSet G O P D q M (.UConst (nm y) (trT D (.SetType (.ADTType q.d [])))))
    (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true) :
    ∀ (n : Nat) (t : SmtTerm), ownSetB D q Γ ys defs n t = true → OwnSet G O P D q M t
  | 0, _, h => by simp [ownSetB] at h
  | n + 1, t, h => by
    have ih := ownSetB_sound hty hD hR hv hw hys hdefs n
    simp only [ownSetB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨y, hy, hT, rfl⟩ | h) | ⟨p, hp, rfl, h⟩
    · split at hT
      · next T hl => exact hys y hy (tyBeq_eq _ _ hT ▸ hl)
      · cases hT
    · split at h
      · next a e =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨he, ha⟩ := h
        obtain ⟨B, xs, h1, h2, h3⟩ := ih a ha
        obtain ⟨v, hvT, hev⟩ := val_of_typed hty hD hR hv hw he
        obtain ⟨zs, g1, g2, g3⟩ := hasV_minus_of (dataOk_of_check hD) h1 h2 hvT
        refine ⟨_, zs, g1, g2, g3 ▸ ?_⟩
        rw [__smtx_model_eval.eq_def]
        simp only
        rw [h3]
        conv => lhs; arg 2; rw [__smtx_model_eval.eq_def]
        simp only
        rw [hev]
      · cases h
    · obtain ⟨B, xs, h1, h2, h3⟩ := ih p.2 h
      refine ⟨B, xs, h1, h2, (eval_eq_true_eq (hdefs p hp) fun r hr => ?_).trans h3⟩
      rw [h3] at hr
      exact trV_ne_regLanV D _ _ hr

theorem elemClauses_hold (hty : LogosTyping) {Γ : List (Id × Ty)} {ys : List Id}
    {defs : List (SmtTerm × SmtTerm)} {ts : List SmtTerm} {q : ClassSig} {M : SmtModel}
    (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    (hys : ∀ y ∈ ys, Γ.lookup y = some (.SetType (.ADTType q.d [])) →
      OwnSet G O P D q M (.UConst (nm y) (trT D (.SetType (.ADTType q.d [])))))
    (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true) :
    ∀ c ∈ elemClauses D S Γ ys defs ts q, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold elemClauses at hc
  split at hc
  · cases hc
  next k hk =>
  obtain ⟨fx, -, -, hg, hgn, hgp, hgs, -, -, -, -, hD, hR, hvd, -, -, -⟩ := classShape_spec hk
  obtain ⟨t, -, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  · next a T =>
    dsimp only at hc
    split at hc
    · next h =>
      cases hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, ha⟩, ho⟩ := h
      obtain ⟨B, xs, h1, h2, h3⟩ := ownSetB_sound hty hD hR hvd hw hys hdefs _ _ ha
      obtain ⟨m, hm⟩ : ∃ m, trV D (.SetV B xs) = .Set m := ⟨_, by rw [trV]⟩
      have hem := h3.trans hm
      have hD' := dataOk_of_check hD
      refine or_true hty hw ho ?_
      by_cases h0 : m = .default (trT D (.ADTType q.d [])) (.Boolean false)
      · left
        show __smtx_model_eval_eq _ _ = _
        rw [hem, h0, eval_set_empty]
        exact Inox.Fresh.eval_eq_self _
      · right
        have hag := agrees_trV hD' M.usortDom _ _ h1
        have h := choose_mem hw.2.2.2 (hm ▸ hag.1) (hm ▸ hag.2) h0
        obtain ⟨_, _, e, hB, -, hxs⟩ := hasV_set h1
        cases e
        rw [trV, trVl_eq, hB, SmtValue.Set.injEq] at hm
        subst hm
        obtain ⟨y, hy, h⟩ := List.mem_map.mp (mem_of_setOf h)
        have hey := (eval_choose (T := trT D (.ADTType q.d [])) hem).trans h.symm
        have hcy := eval_cls hg hgn hgp hgs hC (hxs y hy) (h2 y hy) hey
        show __smtx_model_eval_eq _ _ = _
        rw [hey, hcy]
        exact Inox.Fresh.eval_eq_self _
    · cases hc
  · cases hc

theorem noReal_sound : ∀ {T : Ty}, valSetB.noReal T = true → NoReal T
  | .SetType A, h => by
    unfold valSetB.noReal at h
    simpa only [NoReal] using noReal_sound h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .ADTType _ _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h | .PropType, h | .TupleType _, h | .MapType _ _, h | .BagType _, h =>
    noRealB_sound (by simpa only [valSetB.noReal] using h)

/-- A term of the sort of a type of `valSetB` has the value of one of the type. -/
theorem val_of_typedSet (hty : LogosTyping) (hD : dataCheck D = true) (hR : realFreeB D = true)
    {T : Ty} (hT : valSetB D T = true) {M : SmtModel} (hw : model_wf M) {u : SmtTerm}
    (hu : __smtx_typeof u = trT D T) : ∃ v, HasV D v T ∧ __smtx_model_eval M u = trV D v := by
  simp only [valSetB, Bool.and_eq_true] at hT
  have hF := fragTy_of_kind (foData_of_check hD) hT.1
  obtain ⟨h1, h2⟩ := hty.1 M u hw (hu ▸ trT_ne (dataOk_of_check hD) hF)
  exact typed_inv1 (dataOk_of_check hD) (realFree_of hR) hF (noReal_sound hT.2) (h1.trans hu) h2

theorem trueCalls_hold (hty : LogosTyping) {gs : List Id} {ts : List SmtTerm} {M : SmtModel}
    (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    (hgs : ∀ g ∈ gs, ∀ v, ∃ n, fcall G O P n g [] [] [v] = .Ok (.BoolV true)) :
    ∀ c ∈ trueCalls D S gs ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold trueCalls at hc
  split at hc
  · next hD =>
    simp only [Bool.and_eq_true] at hD
    have hc := (List.mem_filter.mp hc).2
    split at hc
    · next f a =>
      obtain ⟨s, hs, hc⟩ := List.any_eq_true.mp hc
      simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hc
      obtain ⟨⟨hg, hp⟩, hc⟩ := hc
      split at hc
      · next x A hps =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨rfl, hA⟩, ha⟩ := hc
        obtain ⟨v, hv, hev⟩ := val_of_typedSet hty hD.1 hD.2 hA hw ha
        obtain ⟨n, hn⟩ := hgs _ hg v
        have h := (hC n).1 s hs hp [] [v] _ (by rw [hps]; exact .cons hv .nil) hn
        simp only [List.map_cons, List.map_nil, applyAll] at h
        rw [ClassShape.head, eval_apply_plain M rfl, hev, h]
        rfl
      · cases hc
    · cases hc
  · cases hc

/-- **The clauses of the typings of sets of quotients hold** in the intended models of a solution `env` of
the query of `r`, where the functions `gs` hold of every value and the elements of the variables `ys` are
their own classes. -/
theorem setX_holds (hty : LogosTyping) {r : TermSteps} {gs ys : List Id} {qs : List ClassSig} {env : Env}
    (hgs : ∀ g ∈ gs, ∀ v, ∃ n, fcall G O P n g [] [] [v] = .Ok (.BoolV true))
    (hys : ∀ q ∈ qs, ∀ y ∈ ys,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y =
        some (.SetType (.ADTType q.d [])) →
      ∃ B xs, lookup_var (env_vars env) y = .Ok (.SetV B xs) ∧
        HasV (dataOf r) (.SetV B xs) (.SetType (.ADTType q.d [])) ∧ ∀ x ∈ xs, ClassOf G O P q x x) :
    ∀ M, Inox.Rules.Intended G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env r M →
      Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ setX r gs ys qs, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro M hM hsat c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact trueCalls_hold hty hsat.1 hM.1.1 hgs c hc
  · obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
    refine elemClauses_hold hty hsat.1 hM.1.1 (fun y hy hT => ?_) (fun p hp => ?_) c hc
    · obtain ⟨B, xs, h1, h2, h3⟩ := hys q hq y hy hT
      exact ⟨B, xs, h2, h3, hM.1.2.1 y _ hT _ h1⟩
    · obtain ⟨t, ht, he⟩ := List.mem_filterMap.mp hp
      obtain ⟨st, hst, ht⟩ := List.mem_flatMap.mp ht
      have h := hsat.2 t (clause_mem_extend hst ht)
      split at he
      · next c u hcu =>
        cases he
        rw [← hcu]; exact h
      · cases he

end Sound

end Inox.Certify
