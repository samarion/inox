/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.AppResults
import Inox.Joined.LamRuns

/-!
# The calls of the query come from those of the input, under partial functions

Where a call of the query of a function of the input that the link accepts has a value, at the
lowerings of values of the input, the call of the function of the input has a value there, whose
lowering is the value of the query (`def_call_back`, the converse of `def_call`), under partial
functions. This is the converse of the lowering (`Inox.Lowered.lowers_back`) for the graph of the
link: its applications of function values and its calls of uninterpreted functions answer only
where those of the input halt (`link_backExtra`, from `AppsTruth` and `CodesTruth`).

The quantifiers of the assumptions of the input need a truth there (`Inox.Lowered.QD`): an
assumption of a quantifier whose body diverges at one instance makes the input diverge, while the
query skips the instance (see `QD`). Assumptions without quantifiers have one (`QD`'s constructors
other than `forall_`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- The signature of the link that the check accepts reads the applications, the uninterpreted
functions, the kinds and the constructors as that of the link does. -/
theorem accepted_sig_parts [FunTyping] (L : Link) (R : InputRead) (r : TermSteps) :
    ((L.accepted R r).sig R).apps = (L.sig R).apps ∧
      ((L.accepted R r).sig R).unints = (L.sig R).unints ∧
      ((L.accepted R r).sig R).unintsT = (L.sig R).unintsT ∧
      ((L.accepted R r).sig R).kinds = (L.sig R).kinds ∧
      ((L.accepted R r).sig R).ctors = (L.sig R).ctors := by
  rcases accepted_cases L R r with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- The quantifiers of the assumptions of the input have a truth (`QD`), at the lowering of the
link. -/
def AssumesQD (G : Graph) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) : Prop :=
  ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' a a' : Expr} {k : LK},
    Lowers (((L.accepted R r).sig R).at Θ) Γ (.PropAssume p a) (.PropAssume p' a') k →
    ∀ (B : Int) (env env' : Env), EnvOk G O (linkProgram R r L) ((L.accepted R r).sig R).ctors
      (codesT O R.program (linkCd O R.program)) ((L.accepted R r).sig R).kinds (CodeTy O R L) B Γ
      env env' (linkCT O (linkCd O R.program) R L) →
      TyOk O Θ env → QD O R.program env p

/-- The graph of the link answers the applications of function values and the calls of
uninterpreted functions only where those of the input halt. -/
theorem link_backExtra (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hL : LinkTruth O R r L G) (hAsQ : AssumesQD G O R r L) :
    BackExtra G O R.program (linkProgram R r L) ((L.accepted R r).sig R)
      (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
      (linkCT O (linkCd O R.program) R L) where
  app g ks k hg w hw j B hj hB vs vs' hHas hvks := by
    obtain ⟨ha, -, -, hk, hc⟩ := accepted_sig_parts L R r
    rw [ha] at hg
    rw [hk] at hHas
    rw [hc] at hvks
    obtain ⟨gg, hgg, -, hq⟩ := hL.apps g ks k hg w hw j B hj hB vs vs' hHas hvks
    refine ⟨gg, hgg, fun q hq' => ?_⟩
    obtain ⟨n, v, hv, -⟩ := hq q hq'
    exact ⟨n, by rw [fapply_of_apply hO (decides hO hRsp hTW _) hv]; simp⟩
  unint f c g hu ks k hg := by
    obtain ⟨ha, hun, -, hk, hc⟩ := accepted_sig_parts L R r
    rw [hun] at hu
    rw [ha] at hg
    simp only [Link.sig] at hu
    split at hu
    · next c0 g0 hc0 hg0 hθ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨⟨f', tps, T⟩, hfd⟩ := (hL.codes f c0 g0 (mem_of_lookup hc0) hg0).1
      obtain ⟨gc, j, hgc, hj, hcase⟩ := (hL.codes f c0 g0 (mem_of_lookup hc0) hg0).2 f' tps T hfd
      refine ⟨gc, j, hgc, hj, fun vs vs' hHas hvks => ?_⟩
      rcases hcase with ⟨w, B, hcd, hjB, hB, -, -, hU⟩ | ⟨hn, -⟩
      · rw [hk] at hHas
        rw [hc] at hvks
        obtain ⟨gg, hgg, -, hq⟩ := hL.apps g0 ks k hg w hcd j B hjB hB vs vs' hHas hvks
        refine ⟨gg, hgg, fun q hq' => ?_⟩
        obtain ⟨n, v, hv, -⟩ := hq q hq'
        have h1 := hU n vs v (fapply_of_apply hO (decides hO hRsp hTW _) hv)
        rw [hθ, Option.getD_none, unintEval_at] at h1
        exact ⟨n, by rw [h1]; simp⟩
      · exact absurd hθ hn
    · cases hu
  unintT f θ c g hu ks k hg := by
    obtain ⟨ha, -, hunT, hk, hc⟩ := accepted_sig_parts L R r
    rw [hunT] at hu
    rw [ha] at hg
    simp only [Link.sig] at hu
    split at hu
    · next c0 g0 θ0 hc0 hg0 hθ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl, rfl⟩ := hu
      obtain ⟨⟨f', tps, T⟩, hfd⟩ := (hL.codes f c0 g0 (mem_of_lookup hc0) hg0).1
      obtain ⟨gc, j, hgc, hj, hcase⟩ := (hL.codes f c0 g0 (mem_of_lookup hc0) hg0).2 f' tps T hfd
      refine ⟨gc, j, hgc, hj, fun vs vs' hHas hvks => ?_⟩
      rcases hcase with ⟨w, B, hcd, hjB, hB, -, -, hU⟩ | ⟨-, hst⟩
      · rw [hk] at hHas
        rw [hc] at hvks
        obtain ⟨gg, hgg, -, hq⟩ := hL.apps g0 ks k hg w hcd j B hjB hB vs vs' hHas hvks
        refine ⟨gg, hgg, fun q hq' => ?_⟩
        obtain ⟨n, v, hv, -⟩ := hq q hq'
        have h1 := hU n vs v (fapply_of_apply hO (decides hO hRsp hTW _) hv)
        rw [hθ, Option.getD_some] at h1
        exact ⟨n, by rw [h1]; simp⟩
      · obtain ⟨gg, hgg, hs⟩ := hst vs'
        exact ⟨gg, hgg, fun q hq => by rw [hs] at hq; cases hq⟩
    · cases hu
  assumeQ := hAsQ

/-- Where the call of the query of the function `g` that a function `f` of the input is lowered to
has a value, at the lowerings of values bound to the names `ids`, the call of `f` has a value in
the input, under partial functions, which it lowers to: the converse of `def_call`. -/
theorem def_call_back (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hL : LinkTruth O R r L G) (htot : R.total = false) (hAsQ : AssumesQD G O R r L)
    {f g : Id} {ks : List LK} {k : LK}
    (hf : (L.sig R).funs f = some (g, ks, k)) {θ : List Ty}
    (hθ : ∀ θ', (L.sig R).finst f = some θ' → TysAt [] θ θ') {ids : List Id} (hnd : ids.Nodup)
    (hidl : ids.length = ks.length) {vs ws : List Value} {bs : List Binding}
    (hbs : bind_all ids vs = .Ok bs) (hlen : ids.length = ws.length)
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs))
    (hvks : VKs (L.sig R).ctors (codesT O R.program (linkCd O R.program)) ks vs ws
      (linkCT O (linkCd O R.program) R L)) {m : Int} {q : Value}
    (hq : fcall G O (linkProgram R r L) m g [] [] ws = .Ok q) :
    ∃ n a, eval O R.program true n (.Env [] bs) (.FunctionInvocation f θ (ids.map .Variable)) =
        .Ok a ∧ Has (L.sig R).kinds (CodeTy O R L) k a ∧
      VK (L.sig R).ctors (codesT O R.program (linkCd O R.program)) k a q
        (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨bs', hbs'⟩ := bind_all_ok' (ids := ids) (vs := ws) hlen
  let Γ : Id → Option (Expr × LK) := fun x => ((ids.zip ks).lookup x).map fun k => (.Variable x, k)
  have hc : ((L.accepted R r).sig R).ctors = (L.sig R).ctors ∧
      ((L.accepted R r).sig R).kinds = (L.sig R).kinds ∧
      ((L.accepted R r).sig R).finst = (L.sig R).finst := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl⟩
  have hf' : ((L.accepted R r).sig R).funs f = some (g, ks, k) := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> exact hf
  have hlow : Lowers (((L.accepted R r).sig R).at []) Γ
      (.FunctionInvocation f θ (ids.map .Variable))
      (.FunctionInvocation g [] (ids.map .Variable)) k :=
    .call hf' (fun θ' h => hθ θ' (by rw [← hc.2.2]; exact h))
      (lowers_vars (forall2_imp_mem (lookup_zip_kinds hnd hidl) fun x k' _ h => by
        simp only [Γ, h, Option.map_some]))
  have hEnv : EnvOk G O (linkProgram R r L) ((L.accepted R r).sig R).ctors
      (codesT O R.program (linkCd O R.program)) ((L.accepted R r).sig R).kinds (CodeTy O R L) 0 Γ
      (.Env [] bs) (.Env [] bs') (linkCT O (linkCd O R.program) R L) := by
    rw [hc.1, hc.2.1]
    intro x y k' hx
    obtain ⟨k1, hk1, he⟩ := Option.map_eq_some_iff.mp hx
    cases he
    obtain ⟨v1, w1, h1, h2, h3, h4⟩ := lookup_kinds hbs hbs' hvs hvks x k' hk1
    exact ⟨v1, by simpa [env_vars] using h1, h3, w1, h4,
      fun _ _ => by rw [fevalA]; simpa [env_vars] using h2⟩
  have hpS : partialFns R.program = true := by simp [InputRead.program, partialFns, htot]
  have H := hL.truth.back hpS (link_backExtra hO hRsp hTW hL hAsQ)
  have hl := Inox.Lowered.feval_list_vars (G := G) (O := O) (P := linkProgram R r L) (n := m)
    (env := .Env [] bs') (forall2_imp_mem (bind_lookups hnd hbs') fun x _ _ h => by
      simpa [env_vars] using h)
  have hv : feval G O (linkProgram R r L) m (.Env [] bs')
      (.FunctionInvocation g [] (ids.map .Variable)) = .Ok q := by
    rw [fevalA]
    simp only [hl]
    exact hq
  obtain ⟨n, a, ha, hHas, hVK⟩ := lowers_back H hlow hEnv (tyOk_nil _ _) hv
  rw [hc.2.1] at hHas
  rw [hc.1] at hVK
  exact ⟨n, a, Inox.Truth.feval_sound_guarded hO hTW ha, hHas, hVK⟩

end Sound

end Inox.Joined
