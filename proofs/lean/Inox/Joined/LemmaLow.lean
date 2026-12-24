/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
public import Inox.Joined.LemmaBack
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The lowering of the bodies of lemmas of the link has a converse

`Link.lemLow` lowers the bodies of the lemmas of the input with leaves that aren't propositions
(`npLeaf`), unfolding only calls at variables in scope (`Link.lemU`) and dropping only assumptions
that hold in every environment. Its leaves and unfolded calls are those of `pqLeaf` and `unfoldQ`
(`npLeaf_pqLeaf`, `lemU_unfoldQ`, for the soundness of the lowering), and they are what
`qLow_okBack` needs of them (`npLeaf_back`, `lemU_back`), so that a call of a lemma of the query
that returns gives a call of the lemma of the input that holds (`lemLow_lem_back`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false

theorem npLeaf_pqLeaf {S : LSig} {γ : QCtx} {b : Bool} {e e' : Expr}
    (h : npLeaf S γ b e e' = true) : pqLeaf S γ b e e' = true := by
  simp only [npLeaf, Bool.and_eq_true] at h
  exact h.1

theorem npLeaf_back {S : LSig} {γ : QCtx} {b : Bool} {e e' : Expr}
    (h : npLeaf S γ b e e' = true) :
    lowersCheck S 1000 γ.2 e e' (propK e) = true ∧ propForm e = false := by
  simp only [npLeaf, pqLeaf, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

theorem lemU_unfoldQ {R : InputRead} {L : Link} {γ : QCtx} {e : Expr} {q : QCtx × Expr}
    (h : L.lemU R γ e = some q) :
    unfoldQ (L.sig R).lemSig L.lamCode R.funs (L.pqUfs R) γ e = some q := by
  unfold Link.lemU at h
  split at h
  · exact h
  · cases h

theorem lowArgs_length {S : LSig} {lc : List Param → Expr → Option Id}
    {Γ : Id → Option (Expr × LK)} : ∀ {args : List Expr} {ls : List (Expr × LK)},
    lowArgs S lc Γ args = some ls → ls.length = args.length
  | [], ls, h => by simp only [lowArgs, Option.some.injEq] at h; subst h; rfl
  | a :: as, ls, h => by
    simp only [lowArgs] at h
    split at h
    · next a' k ls' _ hls =>
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        simp [lowArgs_length hls]
      · cases h
    · cases h

/-- The calls that `Link.lemU` unfolds are at variables in scope, at as many arguments as the
parameters of the function. -/
theorem lemU_back {R : InputRead} {L : Link} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {γ : QCtx} {e : Expr}
    {q : QCtx × Expr} (h : L.lemU R γ e = some q) :
    ∃ f tps args, e = .FunctionInvocation f tps args ∧
      (∀ a ∈ args, ∃ x y k, a = .Variable x ∧ γ.2 x = some (y, k)) ∧
      ∀ tparams params, FunIn f tparams params q.2 (.Program R.funs cs ss is eqm ft) →
        params.length = args.length := by
  unfold Link.lemU at h
  split at h
  swap
  · cases h
  next hv =>
  cases e
  case FunctionInvocation f tps args =>
    refine ⟨f, tps, args, rfl, fun a ha => ?_, fun tparams params hFI => ?_⟩
    · simp only [varArgs, List.all_eq_true] at hv
      have h1 := hv a ha
      split at h1
      · next x =>
        obtain ⟨⟨y, k⟩, hx⟩ := Option.isSome_iff_exists.mp h1
        exact ⟨x, y, k, rfl, hx⟩
      · cases h1
    · simp only [unfoldQ] at h
      split at h
      · split at h
        · next f0 tp ps pts rt b ls hl hls =>
          split at h
          · next hc =>
            simp only [Option.some.injEq] at h
            subst h
            obtain ⟨rfl, hlen⟩ := hc
            obtain ⟨pts', rt', hl'⟩ := hFI
            rw [hl] at hl'
            simp only [Result.Ok.injEq, FunDef.FunDef.injEq] at hl'
            rw [← hl'.2.2.1, hlen, lowArgs_length hls]
          · cases h
        · cases h
      · cases h
  all_goals simp [varArgs] at hv

/-- Where the lowering of expressions with the signature without lemmas has a converse
(`BackHyps`) and that of the bodies of lemmas (`Link.lemLow`) is sound, and its predicates and
lemmas are linked (`predPairOk`, `lemmaPairOk`) to functions of the query that no graph answers, a
call of a lemma of the query that returns gives a call of the lemma of the input that holds, from
some fuel on. -/
theorem lemLow_lem_back {G : Graph} [G.Reads] [G.Unfolds] {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    {cs cs' : List Constructor} {ss ss' : List ADTSort} {is is' : List Interpretation}
    {eqm eqm' : FunctionEquality} {ft ft' : FunctionTypes} {Pqs : List FunDef} {C : Codes}
    {Cd : Vals} {CT : DCodes} {Itop : Env → Env → Prop}
    (H : BackHyps G O (.Program R.funs cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft')
      (L.sig R).lemSig C Cd CT)
    (hK : (qLow (L.sig R).lemSig (L.predPairs R) (npLeaf (L.sig R).lemSig) (fun _ _ => false)
      (qInv G O (.Program Pqs cs' ss' is' eqm' ft') (L.sig R).lemSig.cmap C (L.sig R).lemSig.kinds
        Cd CT Itop) (L.lemU R) (fun _ p => (L.sig R).lemSig.holdsP p)).Ok
      noGraph G O (.Program R.funs cs ss is eqm ft) (.Program Pqs cs' ss' is' eqm' ft'))
    (hpairs : ∀ p ∈ L.predPairs R, predPairOk (L.lemLow R) R.funs Pqs p = true)
    (hGp : ∀ p ∈ L.predPairs R, G p.2.1 = none)
    (hlems : ∀ p ∈ L.lemPairs R, lemmaPairOk (L.lemLow R) R.funs Pqs p = true)
    (hGl : ∀ p ∈ L.lemPairs R, G p.2.1 = none)
    {f g : Id} {ks : List LK} (hf : (f, g, ks) ∈ L.lemPairs R) {vs vs' : List Value}
    (hHas : Has (L.sig R).lemSig.kinds Cd (.tuple ks) (.TupleV vs))
    (hvrs : VKs (L.sig R).lemSig.cmap C ks vs vs' CT)
    (tps tps' : List Ty) (tenv tenv' : List TypeBinding) {m : Int} {q : Value}
    (h : fcall G O (.Program Pqs cs' ss' is' eqm' ft') m g tps' tenv' vs' = .Ok q) :
    ∃ N, ∀ n, N ≤ n →
      leafT (fcall noGraph O (.Program R.funs cs ss is eqm ft) n f tps tenv vs) (fun t penv =>
        if n ≤ 0 then .OutOfFuel else if propForm t then
          ftruth noGraph O (.Program R.funs cs ss is eqm ft) (n - 1) penv t else .Stuck) =
        .Ok true :=
  lemmaPairs_back hO hK
    (qLow_okBack H rfl (fun _ _ _ _ h => npLeaf_back h) (fun _ _ h => h) hpairs hGp
      (fun _ _ _ h => lemU_back h))
    hlems hGl hf hHas hvrs tps tps' tenv tenv' h

end Inox.Joined
