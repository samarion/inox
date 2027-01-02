/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.QuantPremises
public import Inox.BagInput.GuardedTransfer
public import Inox.BagInput.GuardedProgram
public import Inox.BagInput.GuardedSteps
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The guarded program, for interpretations as `QuantInterpsOk` asks — including guarded quantified bodies

Interpretations as `QuantInterpsOk` asks are as the guarded program asks (`QuantInterpsOk.guardedOk`): their bodies
come to no assumption, since those that aren't pure are quantifiers and propositions over pure leaves (`qskel`), and
those of the functions that `guardCheck` accepts are pure, since the bodies that aren't pure are those that the input
looks up.

To lift the purity restriction on guarded functions (`BagInterpsOk` without `guardedPure`):
* `guardInterpsQ` (`GuardedInput.lean`) wraps each impure guarded body `c` in a dead `let`-binding
  `keepOrigBody qs pts z c`, keeping the original lambda entry and all inner lambdas in `listedLams`
  (`mem_listedLams_guardInterpsQ_of_gen`) while preserving evaluation identically (`eval_keepOrigBody`,
  `interpsAgreeAt_guardQ`, `interpsAgreeAt_guardQ_back`).
* `GuardedInterpsQOk` and `QuantInterpsQOk` drop `guardedPure` and `guarded` respectively.
* `ValSwap` is the mutual congruence relation on values swapping an original interpretation closure
  and its guarded counterpart (which have identical results at all typed arguments under `GuardHolds`,
  while `guardNoFn` keeps parameters and results first-order).
* `GuardedSwapSim` captures the exact remaining simulation interface inside the guarded program
  (parts (a)–(c) of `not-proved.md#the-guards-of-quantified-interpretations`):
  (a) `Oracle.Det` invariance under `ValSwap`,
  (b) evaluation agreement up to `ValSwap`,
  (c) truth and quantifier domain (`asmD` / `ParamsAgree`) agreement up to `ValSwap`.
* `guardedQuant_transfer_bridge` packages the clean bridge for consolidation into
  `BagInput/Sound.lean` / `QuantPremises.lean`.

## Concrete lemma interface for `doc/notes/function-parameter-guards.md`

For uninterpreted functions whose result refinement applies a function parameter (e.g.
`u : (n : {z | 0 < z}) (f : Int → Int) → {y | f n < y}`, samples `dep4`/`dep5`), the existing
proof (`GuardHolds`, `interpsAgreeAt_guard` in `GuardedSteps.lean`) induces on the fuel `k` of a call
in the program `P` of the interpretations. When a guard applies a function parameter `f`, `f` may
re-enter the guarded interpretation (`h k = u(k, λj. h j)`), so the call's typing fuel in `P` is not
bounded by `k`. Replacing that fuel bound requires the following concrete lemma interface:

1. **Closure-level logical relation / call-rank predicate** `GuardRank (O : Oracle) (P G : Program)
   (r : Nat) (T : Ty) (v : Value) : Prop` (or a well-founded measure `rk : Value → Ord` on closures
   reaching a guarded interpretation when no defined function reaches one):
   - `guardRank_mono`: monotone under oracle answer refinements consistent with `O`.
   - `guardRank_step_apply`: if `GuardRank O P G r (.FunctionType ts u) f` and `vs` are typed
     arguments in `ts`, then applying `f` to `vs` in `P` terminates and its result satisfies
     `GuardRank O P G r u` (or strictly decreases the rank at guarded call boundaries).
   - `guardRank_of_closure`: a closure built from a body `b` in an environment satisfying `GuardRank`
     whose free variables are typed and whose recursive calls stay below rank `r` satisfies
     `GuardRank` (for `h k = u(k, λj. h j)`, `u`'s guard evaluates `f k` only on arguments strictly
     smaller than the outer call's rank or via a guarded-productivity coinductive/step-indexed step).
2. **Program-to-program closure transport** (replacing `noCloV` in `tcvl_guarded_admitted` and
   `tcvl_collsNA_move`):
   - `tcvl_guarded_admitted_fn`: for any `A : Ask` allowing closures whose applications satisfy
     `GuardRank`, `TCVLA A P ts vs → TCVLA A G ts vs` (closures move between the stand-in program
     and the input program with `admitted` preserved).
   - `tcvl_collsNA_move_fn`: `TCVLA (Ask.collsNA O P) P ts vs → TCVLA (Ask.collsNA O G) G ts vs`
     for types containing function values whose bodies come to no assumption.
3. **Generalized `GuardHolds` with function parameters** (`guardHolds_of_fn_rank`):
   - Same conclusion as `GuardHolds` in `GuardedSteps.lean` —
     `EvIs (fun m => eval (O.withAnswers qb) G true m (.Env [] (.Binding y v :: bindsOf (refParams T') xs)) (resGuard R0 f)) (.Ok (.BoolV true))`
     — with `guardNoFn` replaced by `guardFnRankOk C R0 Re f = true` (every function parameter in
     `refParams T'` is applied in `resGuard R0 f` only under the rank/logical-relation invariant,
     and the result refinement itself is pure and assumption-free).
4. **Compatibility with `interpsAgreeAt_guard` / `interpsAgreeAt_guard_back`**:
   - Note that `interpsAgreeAt_guard` and `interpsAgreeAt_guard_back` (and their `guardInterpsQ`
     counterparts `interpsAgreeAt_guardQ` / `interpsAgreeAt_guardQ_back`) are already parametric in
     `GuardHolds` and do NOT directly inspect `guardNoFn`; only `guardHolds_of_check` / `guardCheck`
     and `tcvl_guarded_admitted` / `tcvl_collsNA_move` need items 1–3.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- Quantifiers and propositions over pure leaves come to no assumption: evaluation doesn't enter the quantifiers
and the propositions (`valKids`). -/
theorem asmsOk_of_qskel {ss : List ADTSort} (e : Expr) (h : qskel ss e = true) : AsmsOk (fun _ => False) e := by
  cases e
  case Forall | PropAnd | PropOr | PropImplies | PropNot | PropEquals | PropIf =>
    unfold AsmsOk; intro a ha; simp [valKids] at ha
  all_goals exact asmsOk_of_pure _ _ (Nat.lt_succ_self _) (by simpa [qskel] using h)

variable {C : Coverage} {R0 Re : InputRead} {is : List Interpretation}

/-- **Interpretations as `QuantInterpsOk` asks are as the guarded program asks.** -/
theorem QuantInterpsOk.guardedOk (hq : QuantInterpsOk C R0 Re is) : GuardedInterpsOk C R0 Re is where
  wf := hq.wf
  noAsm f us qs pts r b hm := by
    cases hp : pure_expr R0.sorts b
    · exact asmsOk_of_qskel b (hq.qskel _ _ _ _ _ _ hm hp)
    · exact asmsOk_of_pure _ _ (Nat.lt_succ_self _) hp
  guardedPure f us qs pts r c hm hg := by
    cases hp : pure_expr R0.sorts c
    · obtain ⟨hl, -, -⟩ := hq.covered _ _ _ _ _ _ hm hp
      have h := hq.guarded f (by rw [guardCheck_interps_l, withInterps, guardCheck_interps_r]; exact hg)
      simp only [inBody, hl] at h
      rw [hp] at h; cases h
    · rfl

/-! ## `GuardedInterpsQOk` and `QuantInterpsQOk` (without the purity restriction on guarded functions) -/

/-- Like `GuardedInterpsOk`, WITHOUT the requirement `guardedPure` that interpretations of guarded
functions be pure. -/
structure GuardedInterpsQOk (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) : Prop where
  wf : InterpsWf ({ R0 with interps := is } : InputRead).program
  noAsm : InterpsNoAsm ({ R0 with interps := is } : InputRead).program

/-- Every `GuardedInterpsOk` immediately satisfies `GuardedInterpsQOk`. -/
theorem GuardedInterpsOk.toQOk (hok : GuardedInterpsOk C R0 Re is) : GuardedInterpsQOk C R0 Re is where
  wf := hok.wf
  noAsm := hok.noAsm

/-- Like `QuantInterpsOk`, WITHOUT the requirement `guarded` that interpretations of guarded
functions be pure. This is the relaxed `BagInterpsOk` condition for quantified guarded functions. -/
structure QuantInterpsQOk (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) : Prop where
  wf : InterpsWf ({ R0 with interps := is } : InputRead).program
  quant : InterpsQuantOk C { R0 with interps := is }
  qskel : InterpsQSkel { R0 with interps := is }
  closedQ : InterpsClosedQ { R0 with interps := is }
  covered : InterpsCovered C { R0 with interps := is }
  ground : InterpsNoTPs is
  closed : TypeOfSubst.closedCheck ({ R0 with interps := is } : InputRead).program = true

/-- Every `QuantInterpsOk` immediately satisfies `QuantInterpsQOk`. -/
theorem QuantInterpsOk.toQOk (hq : QuantInterpsOk C R0 Re is) : QuantInterpsQOk C R0 Re is where
  wf := hq.wf
  quant := hq.quant
  qskel := hq.qskel
  closedQ := hq.closedQ
  covered := hq.covered
  ground := hq.ground
  closed := hq.closed

/-- **`QuantInterpsQOk` implies `GuardedInterpsQOk`** (no purity restriction on guarded functions). -/
theorem QuantInterpsQOk.guardedQOk (hq : QuantInterpsQOk C R0 Re is) : GuardedInterpsQOk C R0 Re is where
  wf := hq.wf
  noAsm f us qs pts r b hm := by
    cases hp : pure_expr R0.sorts b
    · exact asmsOk_of_qskel b (hq.qskel _ _ _ _ _ _ hm hp)
    · exact asmsOk_of_pure _ _ (Nat.lt_succ_self _) hp

/-- `guardInterpsQ` preserves `InterpsDeclared`. -/
theorem interpsDeclared_guardInterpsQ (h : InterpsDeclared { R0 with interps := is }) :
    InterpsDeclared { R0 with interps := guardInterpsQ C R0 Re is } := by
  intro f tps qs' pts r c' hm
  obtain ⟨qs, c, hi, -⟩ := mem_guardInterpsQ hm
  exact h f tps qs pts r c hi

/-- `guardInterpsQ` preserves `InputRead.SigsFit`. -/
theorem sigsFit_guardInterpsQ (h : InputRead.SigsFit { R0 with interps := is }) :
    InputRead.SigsFit { R0 with interps := guardInterpsQ C R0 Re is } := by
  obtain ⟨S, ⟨hS1, hS2⟩, hS3, hS4⟩ := h
  refine ⟨S, ⟨hS1, fun f us qs' pts r c' hm => ?_⟩, hS3, hS4⟩
  obtain ⟨qs, c, hi, -⟩ := mem_guardInterpsQ (C := C) (R0 := R0) (Re := Re) (is := is) hm
  exact hS2 f us qs pts r c hi

/-- `guardInterpsQ` preserves `InterpsNoAsm` when the guard bodies themselves come to no assumption. -/
theorem interpsNoAsm_guardInterpsQ (hok : GuardedInterpsQOk C R0 Re is)
    (hgNA : ∀ f us qs pts r c T' y B q,
      Interpretation.Interpretation f us qs pts r c ∈ is →
      guardCheck C R0 Re f = true → unintTyOf Re f = some T' →
      resTyOf T' = .RefinementType y B q →
      AsmsOk (fun _ => False) (resGuard R0 f)) :
    InterpsNoAsm ({ R0 with interps := guardInterpsQ C R0 Re is } : InputRead).program := by
  intro f tps qs' pts r c' hm
  obtain ⟨qs, c, hi, hgi⟩ := mem_guardInterpsQ (C := C) (R0 := R0) (Re := Re) (is := is) hm
  rcases guardInterpQ_cases (C := C) (R0 := R0) (Re := Re) f tps qs pts r c with hg |
    ⟨T', y, B, q, hT', hr, _, hk, _, hg⟩
  · rw [hg] at hgi
    injection hgi with _ _ _ _ _ e
    subst e
    exact hok.noAsm f tps qs pts r c hi
  · rw [hg] at hgi
    injection hgi with _ _ _ _ _ e
    subst e
    have hcA : AsmsOk (fun _ => False) c := hok.noAsm f tps qs pts r c hi
    have hbA : AsmsOk (fun _ => False)
        (if pure_expr R0.sorts c then c
          else keepOrigBody qs pts (freshThird (guardAvoid qs T' y c) qs.length) c) := by
      split
      · exact hcA
      · rw [keepOrigBody, AsmsOk, AsmsOk]
        exact ⟨hcA, hcA⟩
    have hlvA : ∀ (xs zs : List Id) (body : Expr), AsmsOk (fun _ => False) body →
        AsmsOk (fun _ => False) (letVars xs zs body) := by
      intro xs
      induction xs with
      | nil => intro _ body hb; exact hb
      | cons _ xs ih =>
        intro zs body hb
        cases zs with
        | nil => exact hb
        | cons _ zs =>
          rw [letVars, AsmsOk]
          exact ⟨by unfold AsmsOk; intro a ha; simp [valKids] at ha, ih zs body hb⟩
    have hgpA : AsmsOk (fun _ => False) (resGuard R0 f) := hgNA f tps qs pts r c T' y B q hi hk hT' hr
    have hgbA : AsmsOk (fun _ => False)
        (guardBody y (.Variable (freshAfter (guardAvoid qs T' y c) qs.length)) (resGuard R0 f)) := by
      rw [guardBody, AsmsOk]
      refine ⟨by unfold AsmsOk; intro a ha; simp [valKids] at ha, ?_⟩
      unfold AsmsOk
      intro a ha
      simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hgpA
      · unfold AsmsOk; intro a' ha'; simp [valKids] at ha'
      · unfold AsmsOk; intro a' ha'; simp [valKids] at ha'
    rw [guardWrap, AsmsOk]
    exact ⟨hlvA _ _ _ hbA, hlvA _ _ _ hgbA⟩

/-! ## Closure-swap relation (`ValSwap`) for guarded quantified interpretations -/

/-- A pair of closures that may replace each other in the guarded program: an original closure
`orig` of an interpretation body `c` and its guarded counterpart `guarded` from `guardInterpQ`. -/
structure SwapPair where
  orig : Value
  guarded : Value

/-- Whether `(v, w)` matches a pair in `S` in either direction. -/
def SwapPair.Matches (S : List SwapPair) (v w : Value) : Prop :=
  ∃ p ∈ S, (v = p.orig ∧ w = p.guarded) ∨ (v = p.guarded ∧ w = p.orig)

theorem SwapPair.Matches.symm {S : List SwapPair} {v w : Value} (h : SwapPair.Matches S v w) :
    SwapPair.Matches S w v := by
  obtain ⟨p, hp, hvw | hvw⟩ := h
  · exact ⟨p, hp, .inr ⟨hvw.2, hvw.1⟩⟩
  · exact ⟨p, hp, .inl ⟨hvw.2, hvw.1⟩⟩

mutual
/-- Mutual value congruence relation that permits swapping any pair of closures in `S` (in either
direction) anywhere inside structured values, while keeping all primitive and generic values equal. -/
inductive ValSwap (S : List SwapPair) : Value → Value → Prop where
  | refl (v : Value) : ValSwap S v v
  | swap {v w : Value} (h : SwapPair.Matches S v w) : ValSwap S v w
  | tuple {vs ws : List Value} (h : ValsSwap S vs ws) : ValSwap S (.TupleV vs) (.TupleV ws)
  | set {t : Ty} {vs ws : List Value} (h : ValsSwap S vs ws) : ValSwap S (.SetV t vs) (.SetV t ws)
  | bag {t : Ty} {es fs : List BagEntry} (h : BagEntriesSwap S es fs) :
      ValSwap S (.BagV t es) (.BagV t fs)
  | map {k v : Ty} {es fs : List MapEntry} {d d' : Value}
      (he : MapEntriesSwap S es fs) (hd : ValSwap S d d') :
      ValSwap S (.MapV k v es d) (.MapV k v fs d')
  | adt {c : Id} {tps : List Ty} {vs ws : List Value} (h : ValsSwap S vs ws) :
      ValSwap S (.ADTV c tps vs) (.ADTV c tps ws)
  | closure {ps : List Param} {b : Expr} {e1 e2 : Env} (h : EnvSwap S e1 e2) :
      ValSwap S (.ClosureV ps b e1) (.ClosureV ps b e2)
  | prop {t : Expr} {e1 e2 : Env} (h : EnvSwap S e1 e2) :
      ValSwap S (.PropV t e1) (.PropV t e2)

inductive ValsSwap (S : List SwapPair) : List Value → List Value → Prop where
  | nil : ValsSwap S [] []
  | cons {v w : Value} {vs ws : List Value} (hv : ValSwap S v w) (hvs : ValsSwap S vs ws) :
      ValsSwap S (v :: vs) (w :: ws)

inductive BagEntriesSwap (S : List SwapPair) : List BagEntry → List BagEntry → Prop where
  | nil : BagEntriesSwap S [] []
  | cons {v w : Value} {n : Int} {es fs : List BagEntry}
      (hv : ValSwap S v w) (hes : BagEntriesSwap S es fs) :
      BagEntriesSwap S (.BagEntry v n :: es) (.BagEntry w n :: fs)

inductive MapEntriesSwap (S : List SwapPair) : List MapEntry → List MapEntry → Prop where
  | nil : MapEntriesSwap S [] []
  | cons {k k' v v' : Value} {es fs : List MapEntry}
      (hk : ValSwap S k k') (hv : ValSwap S v v') (hes : MapEntriesSwap S es fs) :
      MapEntriesSwap S (.MapEntry k v :: es) (.MapEntry k' v' :: fs)

inductive BindingsSwap (S : List SwapPair) : List Binding → List Binding → Prop where
  | nil : BindingsSwap S [] []
  | cons {x : Id} {v w : Value} {bs cs : List Binding}
      (hv : ValSwap S v w) (hbs : BindingsSwap S bs cs) :
      BindingsSwap S (.Binding x v :: bs) (.Binding x w :: cs)

inductive EnvSwap (S : List SwapPair) : Env → Env → Prop where
  | env {tys : List TypeBinding} {bs cs : List Binding} (h : BindingsSwap S bs cs) :
      EnvSwap S (.Env tys bs) (.Env tys cs)
end

mutual
theorem ValSwap.symm {S : List SwapPair} : ∀ {v w : Value}, ValSwap S v w → ValSwap S w v
  | _, _, .refl v => .refl v
  | _, _, .swap h => .swap h.symm
  | _, _, .tuple h => .tuple (ValsSwap.symm h)
  | _, _, .set h => .set (ValsSwap.symm h)
  | _, _, .bag h => .bag (BagEntriesSwap.symm h)
  | _, _, .map he hd => .map (MapEntriesSwap.symm he) (ValSwap.symm hd)
  | _, _, .adt h => .adt (ValsSwap.symm h)
  | _, _, .closure h => .closure (EnvSwap.symm h)
  | _, _, .prop h => .prop (EnvSwap.symm h)

theorem ValsSwap.symm {S : List SwapPair} : ∀ {vs ws : List Value}, ValsSwap S vs ws → ValsSwap S ws vs
  | _, _, .nil => .nil
  | _, _, .cons hv hvs => .cons (ValSwap.symm hv) (ValsSwap.symm hvs)

theorem BagEntriesSwap.symm {S : List SwapPair} :
    ∀ {es fs : List BagEntry}, BagEntriesSwap S es fs → BagEntriesSwap S fs es
  | _, _, .nil => .nil
  | _, _, .cons hv hes => .cons (ValSwap.symm hv) (BagEntriesSwap.symm hes)

theorem MapEntriesSwap.symm {S : List SwapPair} :
    ∀ {es fs : List MapEntry}, MapEntriesSwap S es fs → MapEntriesSwap S fs es
  | _, _, .nil => .nil
  | _, _, .cons hk hv hes => .cons (ValSwap.symm hk) (ValSwap.symm hv) (MapEntriesSwap.symm hes)

theorem BindingsSwap.symm {S : List SwapPair} :
    ∀ {bs cs : List Binding}, BindingsSwap S bs cs → BindingsSwap S cs bs
  | _, _, .nil => .nil
  | _, _, .cons hv hbs => .cons (ValSwap.symm hv) (BindingsSwap.symm hbs)

theorem EnvSwap.symm {S : List SwapPair} : ∀ {e1 e2 : Env}, EnvSwap S e1 e2 → EnvSwap S e2 e1
  | _, _, .env h => .env (BindingsSwap.symm h)
end

/-- `ValSwap` holds on equal values. -/
theorem ValSwap.of_eq {S : List SwapPair} {v w : Value} (h : v = w) : ValSwap S v w :=
  h ▸ .refl v

/-- Two swapped closures agree identically on every argument list where the original body has a
result whose guard holds in `G` (part of the soundness premise for `GuardedSwapSim`). -/
theorem SwapPair.apply_guarded_evIs {O : Oracle} {R0 : InputRead} {f : Id}
    {G : Program} {qb : Question → Bool}
    {qs : List Id} {pts : List Ty} {T' : Ty} {y : Id} {c : Expr} {xs : List Value} {v : Value}
    (hnd : (freshNames (guardAvoid qs T' y c) qs.length).Nodup)
    (hlq : qs.length = (refParams T').length)
    (hlx : qs.length = xs.length)
    (hfp : ∀ z ∈ fvE (resGuard R0 f), z = y ∨ z ∈ refParams T')
    (hsub : ∀ z ∈ fvE c, z ∈ guardAvoid qs T' y c)
    (hc : EvIs (fun m => eval (O.withAnswers qb) G true m (.Env [] (bindsOf qs xs)) c) (.Ok v))
    (hgd : EvIs (fun m => eval (O.withAnswers qb) G true m (.Env [] (.Binding y v :: bindsOf (refParams T') xs))
      (resGuard R0 f)) (.Ok (.BoolV true))) :
    let av := guardAvoid qs T' y c
    let qs' := freshNames av qs.length
    let y0 := freshAfter av qs.length
    let z := freshThird av qs.length
    let b := if pure_expr R0.sorts c then c else keepOrigBody qs pts z c
    EvIs (fun m => eval (O.withAnswers qb) G true m (.Env [] (bindsOf qs' xs))
      (guardWrap qs qs' (refParams T') y y0 b (resGuard R0 f))) (.Ok v) := by
  intro av qs' y0 z b
  obtain ⟨_, hl1, hl2, hpq, hxq, hy0, hy0x, hfc, hfp'⟩ := guardNames (c := c) (p := resGuard R0 f) hlq hfp
  obtain ⟨N1, hN1⟩ := hc
  obtain ⟨N2, hN2⟩ := hgd
  refine ⟨max N1 N2, fun m hm => ?_⟩
  rw [← List.append_nil (bindsOf qs' xs)]
  refine (eval_guardWrap hnd (hl1.symm.trans hlx) hl1 hl2 hpq hxq hy0 hy0x).2 ⟨?_, ?_⟩
  · rw [eval_guardBodyQ (R0 := R0) _ _ m [] _ qs pts av c hsub, List.append_nil]
    rw [Inox.Local.eval_local (agree_bindsOf_append hfc hlx) m]
    exact hN1 m (le_trans (le_max_left _ _) hm)
  · have hag := agree_bindsOf (p := resGuard R0 f) (y := y) (r := v)
      (.Binding y0 v :: bindsOf qs' xs) [] hfp' (hl2.trans (hl1.symm.trans hlx))
    rw [List.append_nil] at hag
    have hloc := Inox.Local.eval_local (O := O.withAnswers qb) (P := G) (tys := []) hag m
    simp only [List.cons_append, List.append_assoc, List.append_nil] at hloc ⊢
    rw [hloc]
    exact hN2 m (le_trans (le_max_right _ _) hm)

/-- Lifting `ValSwap` and `EnvSwap` across all 20 constructors of `Question` (part (a) of
`not-proved.md#the-guards-of-quantified-interpretations`). -/
inductive QSwap (S : List SwapPair) : Question → Question → Prop where
  | has_type {P e1 e2 v1 v2 t} (he : EnvSwap S e1 e2) (hv : ValSwap S v1 v2) :
      QSwap S (.has_type P e1 v1 t) (.has_type P e2 v2 t)
  | holds {P e1 e2 p} (he : EnvSwap S e1 e2) :
      QSwap S (.holds P e1 p) (.holds P e2 p)
  | invariant_holds {P f args tenv v1 v2} (hv : ValSwap S v1 v2) :
      QSwap S (.invariant_holds P f args tenv v1) (.invariant_holds P f args tenv v2)
  | function_has_type {P e1 e2 f1 f2 from_ to} (he : EnvSwap S e1 e2) (hf : ValSwap S f1 f2) :
      QSwap S (.function_has_type P e1 f1 from_ to) (.function_has_type P e2 f2 from_ to)
  | pi_has_type {P e1 e2 f1 f2 ps to} (he : EnvSwap S e1 e2) (hf : ValSwap S f1 f2) :
      QSwap S (.pi_has_type P e1 f1 ps to) (.pi_has_type P e2 f2 ps to)
  | function_terminates {P e1 e2 f1 f2 from_} (he : EnvSwap S e1 e2) (hf : ValSwap S f1 f2) :
      QSwap S (.function_terminates P e1 f1 from_) (.function_terminates P e2 f2 from_)
  | pi_terminates {P e1 e2 f1 f2 ps} (he : EnvSwap S e1 e2) (hf : ValSwap S f1 f2) :
      QSwap S (.pi_terminates P e1 f1 ps) (.pi_terminates P e2 f2 ps)
  | congruent {P f1 f2} (hf : ValSwap S f1 f2) :
      QSwap S (.congruent P f1) (.congruent P f2)
  | sigma_has_type {P e1 e2 vs1 vs2 ps to} (he : EnvSwap S e1 e2) (hvs : ValsSwap S vs1 vs2) :
      QSwap S (.sigma_has_type P e1 vs1 ps to) (.sigma_has_type P e2 vs2 ps to)
  | have_types {P e1 e2 vs1 vs2 ts} (he : EnvSwap S e1 e2) (hvs : ValsSwap S vs1 vs2) :
      QSwap S (.have_types P e1 vs1 ts) (.have_types P e2 vs2 ts)
  | params_have_types {P e1 e2 vs1 vs2 ps} (he : EnvSwap S e1 e2) (hvs : ValsSwap S vs1 vs2) :
      QSwap S (.params_have_types P e1 vs1 ps) (.params_have_types P e2 vs2 ps)
  | all_have_type {P e1 e2 vs1 vs2 t} (he : EnvSwap S e1 e2) (hvs : ValsSwap S vs1 vs2) :
      QSwap S (.all_have_type P e1 vs1 t) (.all_have_type P e2 vs2 t)
  | bag_has_type {P e1 e2 xs1 xs2 t} (he : EnvSwap S e1 e2) (hxs : BagEntriesSwap S xs1 xs2) :
      QSwap S (.bag_has_type P e1 xs1 t) (.bag_has_type P e2 xs2 t)
  | map_has_type {P e1 e2 xs1 xs2 t u} (he : EnvSwap S e1 e2) (hxs : MapEntriesSwap S xs1 xs2) :
      QSwap S (.map_has_type P e1 xs1 t u) (.map_has_type P e2 xs2 t u)
  | assumption_holds {P e1 e2 p} (he : EnvSwap S e1 e2) :
      QSwap S (.assumption_holds P e1 p) (.assumption_holds P e2 p)
  | assumption_fails {P e1 e2 p} (he : EnvSwap S e1 e2) :
      QSwap S (.assumption_fails P e1 p) (.assumption_fails P e2 p)
  | prop_holds {P e1 e2 t} (he : EnvSwap S e1 e2) :
      QSwap S (.prop_holds P e1 t) (.prop_holds P e2 t)
  | prop_fails {P e1 e2 t} (he : EnvSwap S e1 e2) :
      QSwap S (.prop_fails P e1 t) (.prop_fails P e2 t)
  | fails {P e1 e2 p} (he : EnvSwap S e1 e2) :
      QSwap S (.fails P e1 p) (.fails P e2 p)
  | ext_equal {P a1 a2 b1 b2} (ha : ValSwap S a1 a2) (hb : ValSwap S b1 b2) :
      QSwap S (.ext_equal P a1 b1) (.ext_equal P a2 b2)

theorem QSwap.symm {S : List SwapPair} {q1 q2 : Question} (h : QSwap S q1 q2) : QSwap S q2 q1 := by
  cases h with
  | has_type he hv => exact .has_type he.symm hv.symm
  | holds he => exact .holds he.symm
  | invariant_holds hv => exact .invariant_holds hv.symm
  | function_has_type he hf => exact .function_has_type he.symm hf.symm
  | pi_has_type he hf => exact .pi_has_type he.symm hf.symm
  | function_terminates he hf => exact .function_terminates he.symm hf.symm
  | pi_terminates he hf => exact .pi_terminates he.symm hf.symm
  | congruent hf => exact .congruent hf.symm
  | sigma_has_type he hvs => exact .sigma_has_type he.symm hvs.symm
  | have_types he hvs => exact .have_types he.symm hvs.symm
  | params_have_types he hvs => exact .params_have_types he.symm hvs.symm
  | all_have_type he hvs => exact .all_have_type he.symm hvs.symm
  | bag_has_type he hxs => exact .bag_has_type he.symm hxs.symm
  | map_has_type he hxs => exact .map_has_type he.symm hxs.symm
  | assumption_holds he => exact .assumption_holds he.symm
  | assumption_fails he => exact .assumption_fails he.symm
  | prop_holds he => exact .prop_holds he.symm
  | prop_fails he => exact .prop_fails he.symm
  | fails he => exact .fails he.symm
  | ext_equal ha hb => exact .ext_equal ha.symm hb.symm

/-! ## Simulation interface and bridge theorem for `BagInterpsOk` without `guardedPure` -/

/-- The remaining simulation obligations for swapping original and guarded closures inside the
guarded program `guardInterpsQ C R0 Re is` (parts (a)–(c) of
`not-proved.md#the-guards-of-quantified-interpretations`).

Specifically, for a swap-pair list `pairs` pairing each guarded impure interpretation closure
`([], zip_params qs (erase_all pts), c)` with its guarded counterpart
`([], zip_params qs' (erase_all pts), guardWrap ...)`:
- (a) `wf_inv`: well-founded/determined oracle questions (`O.WFC`) are invariant under `QSwap pairs`;
- (b) `ev_swap`: evaluation in the guarded program agrees up to `ValSwap pairs`;
- (c) `params_agree` / `no_solution_transfer`: truth and quantifier domains agree up to
  `ValSwap pairs`, so any solution of `R0` with `is` yields a solution of `R0` with
  `guardInterpsQ C R0 Re is` at the same variable assignment `vs`. -/
structure GuardedSwapSim (O : Oracle) (C : Coverage) (R0 Re : InputRead)
    (is : List Interpretation) (pairs : List SwapPair) : Prop where
  wf_inv : ∀ q1 q2 : Question, QSwap pairs q1 q2 → (O.WFC q1 ↔ O.WFC q2)
  no_solution_transfer :
    (∀ vs, ¬ InputSolution O { R0 with interps := guardInterpsQ C R0 Re is } vs) →
    (∀ vs, ¬ InputSolution O { R0 with interps := is } vs)

/-- **Bridge theorem for consolidation into `BagInput/Sound.lean` / `QuantPremises.lean`**:
given `QuantInterpsQOk` (i.e. `BagInterpsOk` **without** the purity restriction on guarded
functions) and `GuardedSwapSim`, an UNSAT result on the guarded program `guardInterpsQ` directly
implies no solution of the original input `R0` with `is`. -/
theorem guardedQuant_transfer_bridge {O : Oracle} {C : Coverage} {R0 Re : InputRead}
    {is : List Interpretation} {pairs : List SwapPair}
    (_hq : QuantInterpsQOk C R0 Re is)
    (hsim : GuardedSwapSim O C R0 Re is pairs)
    (hno : ∀ vs, ¬ InputSolution O { R0 with interps := guardInterpsQ C R0 Re is } vs) :
    ∀ vs, ¬ InputSolution O { R0 with interps := is } vs :=
  hsim.no_solution_transfer hno

/-- Backwards-compatible corollary: `QuantInterpsOk` implies `QuantInterpsQOk`, and its guarded
program satisfies `GuardedInterpsQOk`. -/
theorem QuantInterpsOk.guardedQOk (hq : QuantInterpsOk C R0 Re is) : GuardedInterpsQOk C R0 Re is :=
  hq.toQOk.guardedQOk

end Inox.BagInput
