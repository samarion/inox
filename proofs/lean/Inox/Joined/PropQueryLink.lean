/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PolLink
public import Inox.Lowered.Eval
public import Inox.Lowered.Values
public import Inox.Typing
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The propositions of the input lowered to propositions of the query

An expression of the query may be a proposition that calls predicates, such as the negation of a
call of a predicate of the query on what the input calls its predicate on. `qLow` is the lowering
by polarity (`PolLow`) whose contexts (`QCtx`) say whether they are at the top of the query and how
the variables in scope are lowered. Its leaves are left to `leaf`, the conditions of the assumptions
of the query that hold to `Gq`, and the calls of the predicates of the input are lowered to calls of
the predicates of the query that they are linked with (`prs`), whose arguments are lowered at the
kinds of the parameters (`predCallLow`). `predPairOk` checks that the body of the predicate of the
query is the lowering, at both polarities, of that of the predicate of the input, in the context of
its parameters. `qLow_ok`: where the leaves and the conditions are sound, and the arguments are
lowered soundly (`lowersCheck`), the lowering is sound (`PolLow.Ok`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false

/-- The contexts of `qLow`: whether at the top of the query, and the lowering of the variables in
scope. -/
abbrev QCtx := Bool × (Id → Option (Expr × LK))

/-- A call of a predicate of the input lowered to a call of the predicate of the query that it is
linked with (`prs`: the predicate of the input, that of the query and the kinds of the parameters),
whose arguments are lowered at the kinds of the parameters. -/
def predCallLow (S : LSig) (prs : List (Id × Id × List LK)) (γ : QCtx) (e e' : Expr) : Bool :=
  match e, e' with
  | .FunctionInvocation f _ args, .FunctionInvocation g [] args' =>
    prs.any fun p => p.1 == f && p.2.1 == g &&
      lowersCheck S 1000 γ.2 (.Tuple args) (.Tuple args') (.tuple p.2.2)
  | _, _ => false

/-- The lowering of the propositions of the input with the leaves `leaf`, the conditions `Gq` and
the calls of `predCallLow`, in the contexts that `Inv` relates environments by. -/
def qLow (S : LSig) (prs : List (Id × Id × List LK)) (leaf : QCtx → Bool → Expr → Expr → Bool)
    (Gq : QCtx → Expr → Bool) (Inv : QCtx → Env → Env → Prop) : PolLow QCtx where
  Inv := Inv
  L := leaf
  Lc := fun γ _ => predCallLow S prs γ
  Gq := Gq
  extI := fun _ _ _ => none
  extQ := fun _ _ _ => none
  extB := fun _ _ _ _ _ => none

/-- `qLow` with no relation of environments, for the checks. -/
abbrev qLowB (S : LSig) (prs : List (Id × Id × List LK)) (leaf : QCtx → Bool → Expr → Expr → Bool)
    (Gq : QCtx → Expr → Bool) : PolLow QCtx :=
  qLow S prs leaf Gq fun _ _ _ => True

/-- The lowering doesn't read the relation of environments. -/
theorem low_inv_eq {C : Type} (K : PolLow C) (I : C → Env → Env → Prop) :
    ∀ n γ b e e', ({ K with Inv := I } : PolLow C).low n γ b e e' = K.low n γ b e e' := by
  intro n
  induction n with
  | zero => intro γ b e e'; simp only [PolLow.low.eq_1]
  | succ n ih =>
    have hl : ∀ γ b es es', ({ K with Inv := I } : PolLow C).lows n γ b es es' = K.lows n γ b es es' := by
      intro γ b es
      induction es with
      | nil => intro es'; cases es' <;> simp only [PolLow.lows]
      | cons e es ihs => intro es'; cases es' <;> simp only [PolLow.lows, ih, ihs]
    intro γ b e e'
    rw [PolLow.low.eq_def, PolLow.low.eq_def]
    simp only [ih, hl]

/-- The predicate `p.1` of the input is linked to the predicate `p.2.1` of the query, of no type
parameters, of distinct parameters and of as many parameters as kinds `p.2.2` as it: the body of
the input is a proposition under assumptions (`pchain`), and is lowered by `K`, at both
polarities, to that of the query, in the context of the parameters. -/
def predPairOk (K : PolLow QCtx) (Ps Pqs : List FunDef) (p : Id × Id × List LK) : Bool :=
  match lookup_fun Ps p.1, lookup_fun Pqs p.2.1 with
  | .Ok (.FunDef f0 _ ps _ _ b), .Ok (.FunDef g0 tp' ps' _ _ b') =>
    f0 == p.1 && g0 == p.2.1 && tp'.isEmpty && decide ps'.Nodup && ps.length == p.2.2.length &&
      ps'.length == p.2.2.length && pchain b &&
      K.low 1000 (false, paramsCtx ps ps' p.2.2) true b b' &&
      K.low 1000 (false, paramsCtx ps ps' p.2.2) false b b'
  | _, _ => false

theorem predPairOk_sound {K : PolLow QCtx} {Ps Pqs : List FunDef} {p : Id × Id × List LK}
    (h : predPairOk K Ps Pqs p = true) :
    ∃ tparams ps pts rt b ps' pts' rt' b',
      lookup_fun Ps p.1 = .Ok (.FunDef p.1 tparams ps pts rt b) ∧
      lookup_fun Pqs p.2.1 = .Ok (.FunDef p.2.1 [] ps' pts' rt' b') ∧ ps'.Nodup ∧
      ps.length = p.2.2.length ∧ ps'.length = p.2.2.length ∧ pchain b = true ∧
      ∀ c : Bool, K.low 1000 (false, paramsCtx ps ps' p.2.2) c b b' = true := by
  unfold predPairOk at h
  split at h
  · next f0 tp ps pts rt b g0 tp' ps' pts' rt' b' hf hg =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hch⟩, hT⟩, hF⟩ := h
    refine ⟨tp, ps, pts, rt, b, ps', pts', rt', b', hf, hg, hnd, hl1, hl2, hch, fun c => ?_⟩
    cases c
    · exact hF
    · exact hT
  · cases h

section Sound
variable {Gs G : Graph} {O : Oracle} {Ps Pqs : List FunDef} {cs cs' : List Constructor}
  {ss ss' : List ADTSort} {is is' : List Interpretation} {eqm eqm' : FunctionEquality}
  {ft ft' : FunctionTypes} {S : LSig} {prs : List (Id × Id × List LK)}
  {leaf : QCtx → Bool → Expr → Expr → Bool} {Gq : QCtx → Expr → Bool}
  {K : CMap} {C : Codes} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {CT : DCodes}
  {Itop : Env → Env → Prop}

/-- The relation of environments of `qLow`: at the top, that of `Itop`, and in any context, that
the variables in scope have values that relate (`EnvOk`). -/
def qInv (G : Graph) (O : Oracle) (Pq : Program) (K : CMap) (C : Codes)
    (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals) (CT : DCodes)
    (Itop : Env → Env → Prop) (γ : QCtx) (env env' : Env) : Prop :=
  (γ.1 = true → Itop env env') ∧ ∃ B, EnvOk G O Pq K C T Cd B γ.2 env env' CT

/-- The lowering of the propositions of the input is sound where its leaves and the conditions
that it says hold are, and the expressions are lowered soundly (`lowersCheck`), with the
predicates of the input and of the query that it links (`predPairOk`) answered by none of the
graphs. -/
theorem qLow_ok (hO : O.Sound)
    (hpairs : ∀ p ∈ prs, predPairOk (qLowB S prs leaf Gq) Ps Pqs p = true)
    (hGs : ∀ p ∈ prs, Gs p.1 = none) (hG : ∀ p ∈ prs, G p.2.1 = none)
    (hleaf : ∀ γ env env', qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γ env env' →
      ∀ b e e', leaf γ b e e' = true → ∀ f,
      ftruth Gs O (.Program Ps cs ss is eqm ft) f env e = .Ok b →
      EvAt (fun m => ftruth G O (.Program Pqs cs' ss' is' eqm' ft') m env' e') b)
    (hGq : ∀ γ env env', qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γ env env' →
      ∀ p', Gq γ p' = true → EvAt (fun m => ftruth G O (.Program Pqs cs' ss' is' eqm' ft') m env' p') true)
    (hVal : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
      EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B Γ env E' CT →
      lowersCheck S 1000 Γ e e' k = true →
      feval Gs O (.Program Ps cs ss is eqm ft) fuel env e = .Ok v →
      Has T Cd k v ∧ ∃ v', VK K C k v v' CT ∧ ∃ B' : Int, ∀ m, B' ≤ m →
        feval G O (.Program Pqs cs' ss' is' eqm' ft') m E' e' = .Ok v') :
    (qLow S prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop)).Ok Gs G O
      (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft') := by
  have hlowEq : ∀ n γ c e e', (qLow S prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop)).low n γ c e e' =
      (qLowB S prs leaf Gq).low n γ c e e' := low_inv_eq (qLowB S prs leaf Gq) _
  refine ⟨hleaf, hGq, fun _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h),
    fun _ _ _ _ _ _ _ _ _ h => (by cases h), ?_⟩
  intro γ env env' hI b e e' hLc
  simp only [qLow] at hLc
  unfold predCallLow at hLc
  split at hLc
  swap
  · cases hLc
  next f tps args g args' =>
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hLc
  simp only [Bool.and_eq_true, beq_iff_eq] at hpe
  obtain ⟨⟨rfl, rfl⟩, hla⟩ := hpe
  obtain ⟨tparams, ps, pts, rt, body, ps', pts', rt', body', hf, hg, hnd, hl1, hl2, hch, hlow⟩ :=
    predPairOk_sound (hpairs p hp)
  refine ⟨p.1, tps, args, rfl, hGs p hp, tparams, ps, body, ⟨pts, rt, hf⟩, hch, ?_⟩
  intro fuel vs hvs
  obtain ⟨B, hEo⟩ := hI.2
  have htup : feval Gs O (.Program Ps cs ss is eqm ft) fuel env (.Tuple args) = .Ok (.TupleV vs) := by
    simp only [fevalA, hvs]
  obtain ⟨hHas, t', rt1, B', hB'⟩ := hVal env' B γ.2 env _ _ _ fuel _ hEo hla htup
  obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt1
  obtain ⟨bs0, hbs0⟩ := Inox.Typing.bind_all_of_length ps vs (by rw [← (vks_length hvrs).2, hl1])
  obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs0
  refine ⟨(false, paramsCtx ps ps' p.2.2), 1000, body', .Env (bind_types [] [] (env_types env')) bs',
    fun tys bs hbs => ?_, by rw [hlowEq]; exact hlow b, fun h => ?_⟩
  · rw [hbs0] at hbs
    cases hbs
    exact ⟨fun h => (by cases h), 0, envOk_params hl 0⟩
  · exact call_of_body (tparams := []) (tps := []) hO (hG p hp) ⟨pts', rt', hg⟩
      ⟨B', fun m hm => eval_tuple_inv (hB' m hm)⟩ hbs' h

end Sound

end Inox.Joined
