/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PolBack
public import Inox.Joined.PropQueryLink
public import Inox.Lowered.LowersBack
public import Inox.Lowered.CheckSound
public import Inox.Lowered.Check
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The calls of lemmas of the query come from lemmas of the input that hold

The lowering of the propositions of the input by `qLow` has a converse (`PolLow.OkBack`, so
`PolLow.back`) where the lowering of expressions has one (`Inox.Lowered.BackHyps`), its leaves
aren't propositions (a quantifier of the query skips the instances that get stuck, see
`Inox.Lowered.QD`), it drops only assumptions that hold in every environment, it unfolds only calls
at variables in scope (the input evaluates the arguments that the body may not read) and the
functions of the query that it calls predicates of the input through are answered by no graph
(`qLow_okBack`).

Then a call of a lemma of the query, which `lemmaPairOk` links to a lemma of the input, that
returns gives a call of the lemma of the input that holds, from some fuel on (`lemmaPairs_back`),
under partial functions: the converse of `lemmaPairs_sound`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false

section Back
variable {G : Graph} {O : Oracle} {Ps Pqs : List FunDef} {cs cs' : List Constructor}
  {ss ss' : List ADTSort} {is is' : List Interpretation} {eqm eqm' : FunctionEquality}
  {ft ft' : FunctionTypes} {S : LSig} {prs : List (Id × Id × List LK)}
  {leaf : QCtx → Bool → Expr → Expr → Bool} {C : Codes} {Cd : Vals} {CT : DCodes}
  {Itop : Env → Env → Prop} {U : QCtx → Expr → Option (QCtx × Expr)} {Di : QCtx → Expr → Bool}

/-- `backHyps_of` at `S.lemSig`, from what it needs at `S` but `Source` and `BackExtra`, which it
needs at `S.lemSig`: the functions, lemmas and refinements of results that `S.lemSig` drops need
nothing. -/
theorem backHyps_lemSig {G : Graph} [G.Reads] [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}
    {Cd : Vals} {CT : DCodes} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hC : Ctors Ps P S)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r,
      unintEval noGraph O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f [] = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f [] t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.cmap C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt noGraph O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd noGraph G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hUnG : TypsOkT noGraph G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hPS : PartialOk noGraph G O Ps P S C Cd CT) (hpS : partialFns Ps = true)
    (hSrc : Source noGraph G O Ps P S.lemSig C Cd CT) (hX : BackExtra G O Ps P S.lemSig C Cd CT) :
    BackHyps G O Ps P S.lemSig C Cd CT :=
  backHyps_of (S := S.lemSig) hO hTW (fun _ _ _ _ _ h => by cases h) hC.lemSig
    (fun _ _ _ _ _ h => by cases h) hSrc hApp hUn hUnT hGF { hLamC with } hInl
    ⟨fun _ _ _ _ _ h => by simp [LSig.uref, LSig.lemSig] at h, hUnG⟩ hMerge (fun h => absurd rfl h) hPS hpS hX

/-- Variables in scope have values. -/
theorem vars_eval {K : CMap} {T : Id → List Ty → Option (Id × List LK)} {P' : Program} {B : Int}
    {Γ : Id → Option (Expr × LK)} {env env' : Env} (hE : EnvOk G O P' K C T Cd B Γ env env' CT)
    {Gs : Graph} {P : Program} :
    ∀ args : List Expr, (∀ a ∈ args, ∃ x y k, a = .Variable x ∧ Γ x = some (y, k)) →
      ∃ vs, vs.length = args.length ∧ ∀ n, feval_list Gs O P n env args = .Ok vs
  | [], _ => ⟨[], rfl, fun n => by rw [feval_listA]⟩
  | a :: as, h => by
    obtain ⟨x, y, k, rfl, hx⟩ := h a (List.mem_cons_self ..)
    obtain ⟨v, hv, -⟩ := hE x y k hx
    obtain ⟨vs, hl, hvs⟩ := vars_eval hE as fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨v :: vs, by simp [hl], fun n => ?_⟩
    rw [feval_listA, fevalA, hv]
    simp only
    rw [hvs n]

/-- The call of a function whose value holds or fails when read holds or fails so with more fuel. -/
theorem ctruth_up (hO : O.Sound) {Gs : Graph} {P : Program} {n0 n : Int} (hn : n0 ≤ n) {f : Id}
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} {b : Bool}
    (h : ctruthA (asmC Gs O P) Gs O P n0 f tps tenv vs = .Ok b) :
    ctruthA (asmC Gs O P) Gs O P n f tps tenv vs = .Ok b := by
  unfold ctruthA at h ⊢
  cases hc : fcallA (asmC Gs O P) Gs O P n0 f tps tenv vs with
  | Ok v =>
    rw [hc] at h
    rw [(fcall_mono_allA hO (Asm.Le.refl _) hn f tps tenv vs).ok hc]
    exact leafT_rdA_mono hO (Asm.Le.refl _) hn h
  | Stuck => rw [hc] at h; cases h
  | OutOfFuel => rw [hc] at h; cases h

/-- The lowering of the propositions of the input by `qLow`, with no condition of an assumption of
the query taken to hold of its own, has a converse where the lowering of expressions has one
(`BackHyps`), its leaves are lowered expressions that aren't propositions (`hleaf`), it drops only
assumptions that hold in every environment (`hDi`), the predicates of the input and of the query
that it links are lowered so (`hpairs`), those of the query answered by no graph (`hG`), and the
calls that `U` unfolds are at variables in scope, at as many arguments as the parameters of the
function (`hUb`). -/
theorem qLow_okBack [G.Reads] [G.Unfolds]
    (H : BackHyps G O (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft') S C Cd CT)
    (hS0 : S.at [] = S)
    (hleaf : ∀ γ b e e', leaf γ b e e' = true →
      lowersCheck S 1000 γ.2 e e' (propK e) = true ∧ propForm e = false)
    (hDi : ∀ γ p, Di γ p = true → S.holdsP p = true)
    (hpairs : ∀ p ∈ prs, predPairOk (qLowB S prs leaf (fun _ _ => false) U Di) Ps Pqs p = true)
    (hG : ∀ p ∈ prs, G p.2.1 = none)
    (hUb : ∀ γ e q, U γ e = some q → ∃ f tps args, e = .FunctionInvocation f tps args ∧
      (∀ a ∈ args, ∃ x y k, a = .Variable x ∧ γ.2 x = some (y, k)) ∧
      ∀ tparams params, FunIn f tparams params q.2 (.Program Ps cs ss is eqm ft) →
        params.length = args.length) :
    (qLow S prs leaf (fun _ _ => false)
      (qInv G O (.Program Pqs cs' ss' is' eqm' ft') S.cmap C S.kinds Cd CT Itop) U Di).OkBack
      noGraph G O (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft') := by
  have hO := H.hO
  have hL0 : ∀ {Γ e e' k}, lowersCheck S 1000 Γ e e' k = true → Lowers (S.at []) Γ e e' k :=
    fun h => by rw [hS0]; exact (lowers_sound S 1000).1 _ _ _ _ h
  refine ⟨?_, fun _ _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the leaves
    intro γ env env' hI b e e' hL m hm
    obtain ⟨hlc, hpf⟩ := hleaf γ b e e' hL
    obtain ⟨B, hEo⟩ := hI.2
    exact truth_leaf H (Asm.Le.refl _) Inox.FLocal.asmC_local (asBack_asmC H) hpf (hL0 hlc) hEo
      (tyOk_nil _ _) hm
  · -- the assumptions that the lowering drops
    intro γ env env' _ p hp
    exact H.holds p (hDi γ p hp) env
  · intro _ _ _ _ _ _ _ h
    simp [qLow] at h
  · intro _ _ _ _ _ _ _ _ _ h
    simp [qLow] at h
  · -- the calls of the predicates of the input
    intro γ env env' hI b e e' hLc
    simp only [qLow] at hLc
    unfold predCallLow at hLc
    split at hLc
    swap
    · cases hLc
    next f tps args g args' =>
    refine ⟨rfl, fun A' hA' j v hv => ?_⟩
    obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hLc
    simp only [Bool.and_eq_true, beq_iff_eq] at hpe
    obtain ⟨⟨rfl, rfl⟩, hla⟩ := hpe
    obtain ⟨tparams, ps, pts, rt, body, ps', pts', rt', body', hf, hg, hnd, hl1, hl2, hlow⟩ :=
      predPairOk_sound (hpairs p hp)
    obtain ⟨vs', hvs', hc⟩ := fevalA_call_inv hv
    obtain ⟨hj0, bs', hbs', hbody⟩ := fcallA_inv' (hG p hp) ⟨pts', rt', hg⟩ hc
    have htup : feval G O (.Program Pqs cs' ss' is' eqm' ft') j env' (.Tuple args') =
        .Ok (.TupleV vs') :=
      (feval_mono_allA hO hA' (le_refl j) _ env').ok (by simp only [fevalA, hvs'])
    obtain ⟨B, hEo⟩ := hI.2
    obtain ⟨n0, tv, htv, hHas, hVK⟩ := lowers_back H (hL0 hla) hEo (tyOk_nil _ _) htup
    obtain ⟨vs, rfl⟩ : ∃ vs, tv = .TupleV vs := by
      cases tv <;> simp only [VK] at hVK
      exact ⟨_, rfl⟩
    obtain ⟨vs'', hvv, hvrs⟩ := vk_tuple_inv hVK
    cases hvv
    have hvs : feval_list noGraph O (.Program Ps cs ss is eqm ft) n0 env args = .Ok vs :=
      eval_tuple_inv htv
    obtain ⟨bs0, hbs0⟩ := Inox.Typing.bind_all_of_length ps vs
      (by rw [← (vks_length hvrs).2, hl1])
    obtain ⟨bs1, hbs1, hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs0
    rw [hbs'] at hbs1
    cases hbs1
    refine ⟨p.1, tps, args, rfl, rfl, tparams, ps, body, ⟨pts, rt, hf⟩, n0, vs, bs0, hvs, hbs0,
      (false, paramsCtx ps ps' p.2.2), 1001, body', .Env (bind_types [] [] (env_types env')) bs',
      j - 1, by omega, by omega, ⟨fun h => (by cases h), 0, envOk_params hl 0⟩, ?_, hbody⟩
    exact (blow_inv_eq (qLowB S prs leaf (fun _ _ => false) U Di) _ 1001 _ b body body').trans
      (hlow b)
  · -- the calls that the lowering unfolds
    intro γ env env' hI e γb body hU f tps args he tparams params hFI
    obtain ⟨f', tps', args', he', hvars, hlen⟩ := hUb γ e (γb, body) hU
    rw [he] at he'
    cases he'
    obtain ⟨B, hEo⟩ := hI.2
    obtain ⟨vs, hl, hvs⟩ := vars_eval hEo (Gs := noGraph) (P := .Program Ps cs ss is eqm ft) args
      hvars
    obtain ⟨bs, hbs⟩ := Inox.Typing.bind_all_of_length params vs (by rw [hl, hlen _ _ hFI])
    exact ⟨0, vs, bs, hvs 0, hbs⟩
  · -- the conditions of conditionals
    intro γ env env' hI c c' n t hpf hL hft
    obtain ⟨hlc, -⟩ := hleaf γ true c c' hL
    obtain ⟨B, hEo⟩ := hI.2
    rw [ftruthA_leaf _ _ _ _ _ _ hpf] at hft
    cases hv : feval noGraph O (.Program Ps cs ss is eqm ft) n env c with
    | Stuck => rw [hv] at hft; cases hft
    | OutOfFuel => rw [hv] at hft; cases hft
    | Ok v =>
      rw [hv] at hft
      have hLw := hL0 hlc
      change LowersAt (S.at []) [] γ.2 c c' (propK c) at hLw
      obtain ⟨hHas, -⟩ := (H.bothAt n.toNat hLw).1 B env env' hEo (tyOk_nil _ _) n
        (Int.self_le_toNat n) v hv
      simp only [propK, hpf] at hHas
      rcases leafT_ok_inv hft with rfl | ⟨t', penv, rfl, -⟩
      · exact ⟨n, hv⟩
      · cases hHas with
        | prim h => simp [Inox.Encoded.IsPrim] at h

/-- The lemmas `lps` of the input that `lemmaPairOk` links to functions of the query, answered by
none of the graphs: where a call of one of the query returns, at arguments that relate to those of
the input, the call of the lemma of the input holds, from some fuel on. The converse of
`lemmaPairs_sound`, under partial functions. -/
theorem lemmaPairs_back (hO : O.Sound)
    (hK : (qLow S prs leaf (fun _ _ => false)
      (qInv G O (.Program Pqs cs' ss' is' eqm' ft') S.cmap C S.kinds Cd CT Itop) U Di).Ok
      noGraph G O (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft'))
    (hKb : (qLow S prs leaf (fun _ _ => false)
      (qInv G O (.Program Pqs cs' ss' is' eqm' ft') S.cmap C S.kinds Cd CT Itop) U Di).OkBack
      noGraph G O (.Program Ps cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft'))
    {lps : List (Id × Id × List LK)}
    (hpairs : ∀ p ∈ lps,
      lemmaPairOk (qLowB S prs leaf (fun _ _ => false) U Di) Ps Pqs p = true)
    (hG : ∀ p ∈ lps, G p.2.1 = none)
    {f g : Id} {ks : List LK} (hf : (f, g, ks) ∈ lps) {vs vs' : List Value}
    (hHas : Has S.kinds Cd (.tuple ks) (.TupleV vs)) (hvrs : VKs S.cmap C ks vs vs' CT)
    (tps tps' : List Ty) (tenv tenv' : List TypeBinding) {m : Int} {q : Value}
    (h : fcall G O (.Program Pqs cs' ss' is' eqm' ft') m g tps' tenv' vs' = .Ok q) :
    ∃ N, ∀ n, N ≤ n →
      leafT (fcall noGraph O (.Program Ps cs ss is eqm ft) n f tps tenv vs) (fun t penv =>
        if n ≤ 0 then .OutOfFuel else if propForm t then
          ftruth noGraph O (.Program Ps cs ss is eqm ft) (n - 1) penv t else .Stuck) = .Ok true := by
  obtain ⟨tparams, ps, pts, rt, b, ps', pts', rt', q', hfl, hgl, hnd, hl1, hl2, hpf, hlow⟩ :=
    lemmaPairOk_sound (hpairs _ hf)
  obtain ⟨bs0, hbs0⟩ := Inox.Typing.bind_all_of_length ps vs (by rw [← (vks_length hvrs).2, hl1])
  obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs0
  have hlow' := (low_inv_eq (qLowB S prs leaf (fun _ _ => false) U Di)
    (qInv G O (.Program Pqs cs' ss' is' eqm' ft') S.cmap C S.kinds Cd CT Itop) 1001
    (false, paramsCtx ps ps' ks) true b q').trans (hlow true)
  obtain ⟨n, hn⟩ := PolLow.lemma_call_back hO hK hKb (tq := []) (tps := tps) (tenv := tenv)
    (tps' := tps') (tenv' := tenv') rfl ⟨pts, rt, hfl⟩ (hG _ hf) ⟨pts', rt', hgl⟩ hbs' hbs0
    (fun bs hbs => by
      rw [hbs0] at hbs
      cases hbs
      exact ⟨fun h => (by cases h), 0, envOk_params hl 0⟩) hlow' h
  exact ⟨n, fun n' hn' => ctruth_up hO hn' hn⟩

end Back

end Inox.Joined
