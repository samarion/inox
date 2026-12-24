/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PolLink
public import Inox.Joined.LemmaLink
public import Inox.Lowered.Eval
public import Inox.Lowered.Lower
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
    (Gq : QCtx → Expr → Bool) (Inv : QCtx → Env → Env → Prop)
    (U : QCtx → Expr → Option (QCtx × Expr) := fun _ _ => none)
    (Di : QCtx → Expr → Bool := fun _ _ => true) : PolLow QCtx where
  Inv := Inv
  L := leaf
  Lc := fun γ _ => predCallLow S prs γ
  Gq := Gq
  extI := fun _ _ _ => none
  extQ := fun _ _ _ => none
  extB := fun _ _ _ _ _ => none
  U := U
  Di := Di

/-- `qLow` with no relation of environments, for the checks. -/
abbrev qLowB (S : LSig) (prs : List (Id × Id × List LK)) (leaf : QCtx → Bool → Expr → Expr → Bool)
    (Gq : QCtx → Expr → Bool) (U : QCtx → Expr → Option (QCtx × Expr) := fun _ _ => none)
    (Di : QCtx → Expr → Bool := fun _ _ => true) : PolLow QCtx :=
  qLow S prs leaf Gq (fun _ _ _ => True) U Di

/-- The lowerings of propositions and of bodies don't read the relation of environments. -/
theorem low_blow_inv_eq {C : Type} (K : PolLow C) (I : C → Env → Env → Prop) :
    ∀ n, (∀ γ b e e', ({ K with Inv := I } : PolLow C).low n γ b e e' = K.low n γ b e e') ∧
      (∀ γ b e e', ({ K with Inv := I } : PolLow C).blow n γ b e e' = K.blow n γ b e e') := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun γ b e e' => by simp only [PolLow.low.eq_1],
      fun γ b e e' => by simp only [PolLow.blow.eq_1]⟩
  | succ n ih =>
    have hl : ∀ γ b es es', ({ K with Inv := I } : PolLow C).lows n γ b es es' = K.lows n γ b es es' := by
      intro γ b es
      induction es with
      | nil => intro es'; cases es' <;> simp only [PolLow.lows]
      | cons e es ihs => intro es'; cases es' <;> simp only [PolLow.lows, ih.1, ihs]
    refine ⟨fun γ b e e' => ?_, fun γ b e e' => ?_⟩
    · rw [PolLow.low.eq_def, PolLow.low.eq_def]
      simp only [ih.1, ih.2, hl]
    · rw [PolLow.blow.eq_def, PolLow.blow.eq_def]
      simp only [ih.1, ih.2]

/-- The lowering doesn't read the relation of environments. -/
theorem low_inv_eq {C : Type} (K : PolLow C) (I : C → Env → Env → Prop) :
    ∀ n γ b e e', ({ K with Inv := I } : PolLow C).low n γ b e e' = K.low n γ b e e' :=
  fun n => (low_blow_inv_eq K I n).1

/-- The lowering of bodies doesn't read the relation of environments. -/
theorem blow_inv_eq {C : Type} (K : PolLow C) (I : C → Env → Env → Prop) :
    ∀ n γ b e e', ({ K with Inv := I } : PolLow C).blow n γ b e e' = K.blow n γ b e e' :=
  fun n => (low_blow_inv_eq K I n).2

/-- The predicate `p.1` of the input is linked to the predicate `p.2.1` of the query, of no type
parameters, of distinct parameters and of as many parameters as kinds `p.2.2` as it: the body of
the input is lowered by `K` as a body (`blow`: a proposition under assumptions, a conditional, a
call...), at both polarities, to that of the query, in the context of the parameters. -/
def predPairOk (K : PolLow QCtx) (Ps Pqs : List FunDef) (p : Id × Id × List LK) : Bool :=
  match lookup_fun Ps p.1, lookup_fun Pqs p.2.1 with
  | .Ok (.FunDef f0 _ ps _ _ b), .Ok (.FunDef g0 tp' ps' _ _ b') =>
    f0 == p.1 && g0 == p.2.1 && tp'.isEmpty && decide ps'.Nodup && ps.length == p.2.2.length &&
      ps'.length == p.2.2.length &&
      K.blow 1001 (false, paramsCtx ps ps' p.2.2) true b b' &&
      K.blow 1001 (false, paramsCtx ps ps' p.2.2) false b b'
  | _, _ => false

/-- The lemma `p.1` of the input is linked to the function `p.2.1` of the query, of no type
parameters, of distinct parameters and of as many parameters as kinds `p.2.2` as it, whose body
assumes a proposition `q'` and gives `true`: the body of the input, not a proposition of its own
form, is lowered by `K` to `q'`, at both polarities, in the context of the parameters. -/
def lemmaPairOk (K : PolLow QCtx) (Ps Pqs : List FunDef) (p : Id × Id × List LK) : Bool :=
  match lookup_fun Ps p.1, lookup_fun Pqs p.2.1 with
  | .Ok (.FunDef f0 _ ps _ _ b), .Ok (.FunDef g0 tp' ps' _ _ (.PropAssume q' (.BooleanLiteral true))) =>
    f0 == p.1 && g0 == p.2.1 && tp'.isEmpty && decide ps'.Nodup && ps.length == p.2.2.length &&
      ps'.length == p.2.2.length && !propForm b &&
      K.low 1001 (false, paramsCtx ps ps' p.2.2) true b q' &&
      K.low 1001 (false, paramsCtx ps ps' p.2.2) false b q'
  | _, _ => false

set_option linter.unusedTactic false in
theorem lemmaPairOk_sound {K : PolLow QCtx} {Ps Pqs : List FunDef} {p : Id × Id × List LK}
    (h : lemmaPairOk K Ps Pqs p = true) :
    ∃ tparams ps pts rt b ps' pts' rt' q',
      lookup_fun Ps p.1 = .Ok (.FunDef p.1 tparams ps pts rt b) ∧
      lookup_fun Pqs p.2.1 = .Ok (.FunDef p.2.1 [] ps' pts' rt'
        (.PropAssume q' (.BooleanLiteral true))) ∧ ps'.Nodup ∧
      ps.length = p.2.2.length ∧ ps'.length = p.2.2.length ∧ propForm b = false ∧
      ∀ c : Bool, K.low 1001 (false, paramsCtx ps ps' p.2.2) c b q' = true := by
  unfold lemmaPairOk at h
  split at h
  · next f0 tp ps pts rt b g0 tp' ps' pts' rt' q' hf hg =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hpf⟩, hT⟩, hF⟩ := h
      refine ⟨tp, ps, pts, rt, b, ps', pts', rt', q', hf, hg, hnd, hl1, hl2, hpf, fun c => ?_⟩
      cases c
      · exact hF
      · exact hT
  · cases h

theorem predPairOk_sound {K : PolLow QCtx} {Ps Pqs : List FunDef} {p : Id × Id × List LK}
    (h : predPairOk K Ps Pqs p = true) :
    ∃ tparams ps pts rt b ps' pts' rt' b',
      lookup_fun Ps p.1 = .Ok (.FunDef p.1 tparams ps pts rt b) ∧
      lookup_fun Pqs p.2.1 = .Ok (.FunDef p.2.1 [] ps' pts' rt' b') ∧ ps'.Nodup ∧
      ps.length = p.2.2.length ∧ ps'.length = p.2.2.length ∧
      ∀ c : Bool, K.blow 1001 (false, paramsCtx ps ps' p.2.2) c b b' = true := by
  unfold predPairOk at h
  split at h
  · next f0 tp ps pts rt b g0 tp' ps' pts' rt' b' hf hg =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hT⟩, hF⟩ := h
    refine ⟨tp, ps, pts, rt, b, ps', pts', rt', b', hf, hg, hnd, hl1, hl2, fun c => ?_⟩
    cases c
    · exact hF
    · exact hT
  · cases h

/-- An expression lowered (`lower`), where `lowersCheck` accepts its lowering: the expression of
the query and its kind. -/
def lowChk (S : LSig) (lc : List Param → Expr → Option Id) (Γ : Id → Option (Expr × LK))
    (e : Expr) : Option (Expr × LK) :=
  match lower S lc 1000 Γ e with
  | some (e', k) => if lowersCheck S 1000 Γ e e' k then some (e', k) else none
  | none => none

/-- An argument of a call lowered (`lowChk`): one under an assumption as the expression that it
assumes the condition of, whose value it has where it has one, or else as it is. -/
def lowArg (S : LSig) (lc : List Param → Expr → Option Id) (Γ : Id → Option (Expr × LK)) :
    Expr → Option (Expr × LK)
  | .Assume p x => (lowChk S lc Γ x).or (lowChk S lc Γ (.Assume p x))
  | a => lowChk S lc Γ a

/-- The arguments of a call lowered (`lowArg`): the expressions of the query and their kinds. -/
def lowArgs (S : LSig) (lc : List Param → Expr → Option Id) (Γ : Id → Option (Expr × LK)) :
    List Expr → Option (List (Expr × LK))
  | [] => some []
  | a :: as => match lowArg S lc Γ a, lowArgs S lc Γ as with
    | some p, some ls => some (p :: ls)
    | _, _ => none

theorem lowChk_ok {S : LSig} {lc : List Param → Expr → Option Id} {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (h : lowChk S lc Γ e = some (e', k)) :
    lowersCheck S 1000 Γ e e' k = true := by
  unfold lowChk at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- An assumption that has a value has that of the expression that it assumes the condition of. -/
theorem fevalA_assume_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env}
    {p x : Expr} {v : Value} (h : fevalA A G O P f env (.Assume p x) = .Ok v) :
    fevalA A G O P f env x = .Ok v := by
  rw [fevalA] at h
  split at h
  · split at h
    · exact h
    · cases h
  · cases h
  · cases h

/-- An argument that `lowArg` lowers has the value of an expression that `lowersCheck` lowers to
its lowering. -/
theorem lowArg_ok {S : LSig} {lc : List Param → Expr → Option Id} {Γ : Id → Option (Expr × LK)}
    {a a' : Expr} {k : LK} (h : lowArg S lc Γ a = some (a', k)) :
    ∃ e, lowersCheck S 1000 Γ e a' k = true ∧ ∀ (A : Asm) (G : Graph) (O : Oracle) (P : Program)
      (f : Int) (env : Env) (v : Value), fevalA A G O P f env a = .Ok v →
        fevalA A G O P f env e = .Ok v := by
  cases a
  case Assume p x =>
    simp only [lowArg] at h
    cases hx : lowChk S lc Γ x with
    | some r =>
      rw [hx] at h
      change some r = some (a', k) at h
      cases h
      exact ⟨x, lowChk_ok hx, fun _ _ _ _ _ _ _ hv => fevalA_assume_ok hv⟩
    | none =>
      rw [hx] at h
      change lowChk S lc Γ (.Assume p x) = some (a', k) at h
      exact ⟨_, lowChk_ok h, fun _ _ _ _ _ _ _ hv => hv⟩
  all_goals (simp only [lowArg] at h; exact ⟨_, lowChk_ok h, fun _ _ _ _ _ _ _ hv => hv⟩)

/-- The calls of the functions `ufs` of the input that the query unfolds into their bodies: the
body of the function, in the context that lowers each of its parameters as the argument of the call
is lowered (`lowArgs`). The body is then lowered as a body (`PolLow.blow`), with less fuel than the
call. -/
def unfoldQ (S : LSig) (lc : List Param → Expr → Option Id) (Ps : List FunDef) (ufs : List Id)
    (γ : QCtx) : Expr → Option (QCtx × Expr)
  | .FunctionInvocation f _ args =>
    if f ∈ ufs then
      match lookup_fun Ps f, lowArgs S lc γ.2 args with
      | .Ok (.FunDef f0 _ ps _ _ b), some ls =>
        if f0 = f ∧ ps.length = ls.length then some ((false, fun x => (ps.zip ls).lookup x), b)
        else none
      | _, _ => none
    else none
  | _ => none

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
graphs, and the calls that `U` unfolds (`hU`) are of functions of the input, whose bodies it gives,
in contexts that relate the environments of the bodies to that of the call. -/
theorem qLow_okU {U : QCtx → Expr → Option (QCtx × Expr)} {Di : QCtx → Expr → Bool} (hO : O.Sound)
    (hpairs : ∀ p ∈ prs, predPairOk (qLowB S prs leaf Gq U Di) Ps Pqs p = true)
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
        feval G O (.Program Pqs cs' ss' is' eqm' ft') m E' e' = .Ok v')
    (hU : ∀ γ env env', qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γ env env' →
      ∀ e γb body, U γ e = some (γb, body) →
      ∃ f tps args, e = .FunctionInvocation f tps args ∧ Gs f = none ∧
        ∃ tparams params, FunIn f tparams params body (.Program Ps cs ss is eqm ft) ∧
        ∀ fuel vs, feval_list Gs O (.Program Ps cs ss is eqm ft) fuel env args = .Ok vs →
          ∀ tys bs, bind_all params vs = .Ok bs →
            qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γb (.Env tys bs) env') :
    (qLow S prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop) U Di).Ok Gs G O
      (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft') := by
  have hblowEq : ∀ n γ c e e', (qLow S prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop) U Di).blow n γ c e e' =
      (qLowB S prs leaf Gq U Di).blow n γ c e e' := blow_inv_eq (qLowB S prs leaf Gq U Di) _
  refine ⟨hleaf, hGq, fun _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h),
    fun _ _ _ _ _ _ _ _ _ h => (by cases h), ?_, hU⟩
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
  obtain ⟨tparams, ps, pts, rt, body, ps', pts', rt', body', hf, hg, hnd, hl1, hl2, hlow⟩ :=
    predPairOk_sound (hpairs p hp)
  refine ⟨p.1, tps, args, rfl, hGs p hp, tparams, ps, body, ⟨pts, rt, hf⟩, ?_⟩
  intro fuel vs hvs
  obtain ⟨B, hEo⟩ := hI.2
  have htup : feval Gs O (.Program Ps cs ss is eqm ft) fuel env (.Tuple args) = .Ok (.TupleV vs) := by
    simp only [fevalA, hvs]
  obtain ⟨hHas, t', rt1, B', hB'⟩ := hVal env' B γ.2 env _ _ _ fuel _ hEo hla htup
  obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt1
  obtain ⟨bs0, hbs0⟩ := Inox.Typing.bind_all_of_length ps vs (by rw [← (vks_length hvrs).2, hl1])
  obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs0
  refine ⟨(false, paramsCtx ps ps' p.2.2), 1001, body', .Env (bind_types [] [] (env_types env')) bs',
    fun tys bs hbs => ?_, by rw [hblowEq]; exact hlow b, fun h => ?_⟩
  · rw [hbs0] at hbs
    cases hbs
    exact ⟨fun h => (by cases h), 0, envOk_params hl 0⟩
  · exact call_of_body (tparams := []) (tps := []) hO (hG p hp) ⟨pts', rt', hg⟩
      ⟨B', fun m hm => eval_tuple_inv (hB' m hm)⟩ hbs' h

/-- `qLow_okU` with no calls unfolded. -/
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
      (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft') :=
  qLow_okU hO hpairs hGs hG hleaf hGq hVal (fun _ _ _ _ _ _ _ h => by cases h)

/-- The parameters of a function bound to the values of the arguments of a call, whose lowerings
`lowArgs` accepts, relate to the lowered arguments. -/
theorem lowArgs_envOk
    (hVal : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
      EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B Γ env E' CT →
      lowersCheck S 1000 Γ e e' k = true →
      feval Gs O (.Program Ps cs ss is eqm ft) fuel env e = .Ok v →
      Has T Cd k v ∧ ∃ v', VK K C k v v' CT ∧ ∃ B' : Int, ∀ m, B' ≤ m →
        feval G O (.Program Pqs cs' ss' is' eqm' ft') m E' e' = .Ok v')
    {lc : List Param → Expr → Option Id} {Γ : Id → Option (Expr × LK)} {B : Int} {env E' : Env}
    (hE : EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B Γ env E' CT) {fuel : Int} :
    ∀ (args : List Expr) (ls : List (Expr × LK)), lowArgs S lc Γ args = some ls →
      ∀ (ps : List Id) (vs : List Value) (bs : List Binding) (tys : List TypeBinding),
      feval_list Gs O (.Program Ps cs ss is eqm ft) fuel env args = .Ok vs →
      bind_all ps vs = .Ok bs →
      ∃ B', EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B'
        (fun x => (ps.zip ls).lookup x) (.Env tys bs) E' CT
  | [], ls, h, ps, vs, bs, tys, _, _ => by
    simp only [lowArgs, Option.some.injEq] at h
    subst h
    exact ⟨0, fun x y k hx => by simp at hx⟩
  | a :: as, ls, h, ps, vs, bs, tys, hvs, hbs => by
    simp only [lowArgs] at h
    split at h
    · next ak ls' ha hls =>
        obtain ⟨a', k⟩ := ak
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨e0, hck, hev⟩ := lowArg_ok ha
        rw [feval_listA] at hvs
        split at hvs
        · next v hv =>
          split at hvs
          · next vs' hvs' =>
            simp only [Result.Ok.injEq] at hvs
            subst hvs
            cases ps with
            | nil => simp [bind_all] at hbs
            | cons p ps' =>
              rw [bind_all] at hbs
              split at hbs
              · next bs' hbs' =>
                simp only [Result.Ok.injEq] at hbs
                subst hbs
                obtain ⟨hHas, v', hvk, B1, hB1⟩ := hVal E' B Γ env e0 a' k fuel v hE hck
                  (hev _ _ _ _ _ _ _ hv)
                obtain ⟨B2, hB2⟩ := lowArgs_envOk hVal hE as ls' hls ps' vs' bs' tys hvs' hbs'
                refine ⟨max B1 B2, fun x y k2 hx => ?_⟩
                by_cases hxp : x = p
                · subst hxp
                  simp only [List.zip_cons_cons, List.lookup, beq_self_eq_true,
                    Option.some.injEq, Prod.mk.injEq] at hx
                  obtain ⟨rfl, rfl⟩ := hx
                  exact ⟨v, by simp [env_vars, lookup_var], hHas, v', hvk,
                    fun m hm => hB1 m (le_trans (le_max_left _ _) hm)⟩
                · have hb : (x == p) = false := by simpa using hxp
                  have hx' : (ps'.zip ls').lookup x = some (y, k2) := by
                    simpa only [List.zip_cons_cons, List.lookup, hb] using hx
                  obtain ⟨u, hu, hHu, u', hvu, hu'⟩ := hB2 x y k2 hx'
                  refine ⟨u, ?_, hHu, u', hvu, fun m hm => hu' m (le_trans (le_max_right _ _) hm)⟩
                  simp only [env_vars] at hu ⊢
                  simp [lookup_var, hxp, hu]
              · cases hbs
              · cases hbs
          · cases hvs
          · cases hvs
        · cases hvs
        · cases hvs
    · cases h

/-- The calls that `unfoldQ` unfolds are of functions of the input, answered by none of the graphs,
whose bodies it gives, in contexts that relate the parameters to the lowered arguments. -/
theorem unfoldQ_ok {lc : List Param → Expr → Option Id} {ufs : List Id}
    (hGu : ∀ f ∈ ufs, Gs f = none)
    (hVal : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
      EnvOk G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd B Γ env E' CT →
      lowersCheck S 1000 Γ e e' k = true →
      feval Gs O (.Program Ps cs ss is eqm ft) fuel env e = .Ok v →
      Has T Cd k v ∧ ∃ v', VK K C k v v' CT ∧ ∃ B' : Int, ∀ m, B' ≤ m →
        feval G O (.Program Pqs cs' ss' is' eqm' ft') m E' e' = .Ok v') :
    ∀ γ env env', qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γ env env' →
      ∀ e γb body, unfoldQ S lc Ps ufs γ e = some (γb, body) →
      ∃ f tps args, e = .FunctionInvocation f tps args ∧ Gs f = none ∧
        ∃ tparams params, FunIn f tparams params body (.Program Ps cs ss is eqm ft) ∧
        ∀ fuel vs, feval_list Gs O (.Program Ps cs ss is eqm ft) fuel env args = .Ok vs →
          ∀ tys bs, bind_all params vs = .Ok bs →
            qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop γb (.Env tys bs) env' := by
  intro γ env env' hI e γb body h
  cases e
  case FunctionInvocation f tps args =>
    simp only [unfoldQ] at h
    split at h
    · next hf =>
      split at h
      · next f0 tp ps pts rt b ls hl hls =>
        split at h
        · next hc =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨rfl, -⟩ := hc
          refine ⟨f0, tps, args, rfl, hGu f0 hf, tp, ps, ⟨pts, rt, hl⟩, fun fuel vs hvs tys bs hbs => ?_⟩
          obtain ⟨B, hE⟩ := hI.2
          exact ⟨fun h => (by cases h), lowArgs_envOk hVal hE args ls hls ps vs bs tys hvs hbs⟩
        · cases h
      · cases h
    · cases h
  all_goals simp [unfoldQ] at h

/-- The lemmas `lps` of the input that `lemmaPairOk` links to functions of the query, answered by
none of the graphs: a call of one that holds or fails (`r`, read as a proposition from its
result), at arguments that relate to those of the query, is one of the query that gives `true` or
is stuck at any fuel from `1` on (`Source.lem`). -/
theorem lemmaPairs_sound {U : QCtx → Expr → Option (QCtx × Expr)} {Di : QCtx → Expr → Bool}
    (hO : O.Sound)
    (hK : (qLow S prs leaf Gq (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop) U Di).Ok
      Gs G O (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft'))
    {lps : List (Id × Id × List LK)}
    (hpairs : ∀ p ∈ lps, lemmaPairOk (qLowB S prs leaf Gq U Di) Ps Pqs p = true)
    (hGs : ∀ p ∈ lps, Gs p.1 = none) (hG : ∀ p ∈ lps, G p.2.1 = none)
    {f g : Id} {ks : List LK} (hf : (f, g, ks) ∈ lps) {vs vs' : List Value}
    (hHas : Has T Cd (.tuple ks) (.TupleV vs)) (hvrs : VKs K C ks vs vs' CT)
    (tps tps' : List Ty) (tenv tenv' : List TypeBinding) {n : Int} {r : Bool}
    (h : leafT (fcall Gs O (.Program Ps cs ss is eqm ft) n f tps tenv vs) (fun t penv =>
      if n ≤ 0 then .OutOfFuel else if propForm t then
        ftruth Gs O (.Program Ps cs ss is eqm ft) (n - 1) penv t else .Stuck) = .Ok r)
    {m : Int} (hm : 0 < m) :
    fcall G O (.Program Pqs cs' ss' is' eqm' ft') m g tps' tenv' vs' =
      if r then .Ok (.BoolV true) else .Stuck := by
  obtain ⟨tparams, ps, pts, rt, b, ps', pts', rt', q', hfl, hgl, hnd, hl1, hl2, hpf, hlow⟩ :=
    lemmaPairOk_sound (hpairs _ hf)
  obtain ⟨bs0, hbs0⟩ := Inox.Typing.bind_all_of_length ps vs (by rw [← (vks_length hvrs).2, hl1])
  obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs0
  have hlow' := (low_inv_eq (qLowB S prs leaf Gq U Di)
    (qInv G O (.Program Pqs cs' ss' is' eqm' ft') K C T Cd CT Itop) 1001
    (false, paramsCtx ps ps' ks) r b q').trans (hlow r)
  exact PolLow.lemma_call hO hK (hGs _ hf) ⟨pts, rt, hfl⟩ hpf (hG _ hf) ⟨pts', rt', hgl⟩ hbs'
    (fun bs hbs => by
      rw [hbs0] at hbs
      cases hbs
      exact ⟨fun h => (by cases h), 0, envOk_params hl 0⟩) hlow' h hm

end Sound

end Inox.Joined
